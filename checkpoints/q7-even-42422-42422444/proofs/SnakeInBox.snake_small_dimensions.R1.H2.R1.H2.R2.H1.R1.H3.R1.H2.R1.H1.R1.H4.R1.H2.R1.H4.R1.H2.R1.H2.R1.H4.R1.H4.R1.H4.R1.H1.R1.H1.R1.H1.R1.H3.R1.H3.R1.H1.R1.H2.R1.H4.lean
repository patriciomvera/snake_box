import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s31934 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 3892740136) (lf 15100813469) (lf 15100813469)) (node (lf 8412634141899923931268) (lf 1117018059967332410) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108012517094375590) (lf 7305658325498614562824) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 13490069641) (lf 94567328546860) (lf 13490069641) (lf 13490069641)) (node (lf 3288670217) (lf 1080990361923141672) (lf 3288670217) (lf 3288670217)) (node (lf 112713499443340) (lf 8412724216084984234060) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175186096) (lf 6272613642368306118676) (lf 16175186096) (lf 16175186096))) (node (node (lf 10805715081) (lf 136348502523962) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564880044) (lf 963875879145439284) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134471) (lf 1103466580496564236) (lf 14430134471) (lf 14430134471)) (node (lf 3162371) (lf 101166210482214) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 774704901304713244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 7896161326730020814902) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424395685918) (lf 1103478676869480486) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309873))) (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 105557411708968) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 9371864829330008408128) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121000009) (lf 7305793433487435923464) (lf 8121000009) (lf 8121000009))) (node (node (lf 95118293082253) (lf 116557561364532) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702989) (lf 1116987273641361452) (lf 3288702989) (lf 3288702989)) (node (lf 14966972619) (lf 8486511196778003169364) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 8191048005539336503318) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 963880277192015879) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1117002666804314164) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761481) (lf 1103475377126588436) (lf 1761481) (lf 1761481)) (node (lf 3293449) (lf 891817192172601406) (lf 3293449) (lf 3293449))) (node (node (lf 2214830093) (lf 1116978477548339228) (lf 2214830093) (lf 2214830093)) (node (lf 4362592289) (lf 918839882200645690) (lf 4362592289) (lf 4362592289)) (node (lf 9371954918371161129118) (lf 1103512762401538096) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 864776899690758172) (lf 4630585349) (lf 4630585349)) (node (lf 125355869642914) (lf 1080969471201902632) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436416069) (lf 8043699260418551283784) (lf 5436416069) (lf 5436416069)) (node (lf 15168258218) (lf 7010429357724455305228) (lf 15168258218) (lf 15168258218))) (node (node (lf 647199) (lf 100064618299446) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 9371900847131911159852) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461164236816) (lf 9371972930014716657754) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114800375) (lf 828753601236353050) (lf 17114800375) (lf 17114800375))) (node (node (lf 47830836371475) (lf 1144030862645379156) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505322647) (lf 1117010363385823284) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 1103489670912180246) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 8191246189211708604484) (lf 3162391) (lf 3162391))) (node (node (lf 6375612447) (lf 9371810766343270563868) (lf 6375612447) (lf 6375612447)) (node (lf 6644342851) (lf 1035937872303685690) (lf 6644342851) (lf 6644342851)) (node (lf 15369789635) (lf 6124949611188743929864) (lf 15369789635) (lf 15369789635)) (lf 3342673))) (node (node (node (lf 1105927) (lf 112159246352424) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 1026937269984591912) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698520779) (lf 8486484168583169130568) (lf 14698520779) (lf 14698520779)) (node (lf 140203907735759) (lf 828753600296828940) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695919) (lf 109955995090955) (lf 1695919) (lf 1695919)) (node (lf 62126769446959) (lf 1144014369366392884) (lf 62126769446959) (lf 62126769446959)) (node (lf 186922681647172) (lf 1103464381204840456) (lf 186922681647172) (lf 186922681647172)) (node (lf 1999068) (lf 8191246169420499304480) (lf 1999068) (lf 1999068))) (node (node (lf 1237129) (lf 1117018061242564708) (lf 1237129) (lf 1237129)) (node (lf 483381) (lf 1144040757645852724) (lf 483381) (lf 483381)) (node (lf 15101305037) (lf 1103489671583268896) (lf 15101305037) (lf 15101305037)) (lf 3326241)) (node (node (lf 14966841503) (lf 9371954881531346681884) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 1026938369496236090) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 6125039683181291503624) (lf 7449927751) (lf 7449927751)) (lf 3244383)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 12953329809) (lf 116553870114856) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 1144040757645852730) (lf 1630279) (lf 1630279)) (node (lf 8121016421) (lf 8781397851398063046664) (lf 8121016421) (lf 8121016421))) (node (node (lf 221195) (lf 100059182432267) (lf 221195) (lf 221195)) (node (lf 10994520702001000833034) (lf 1144046255204073512) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1695823) (lf 9150611993433217990732) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 828753600833699860) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 139647305891898) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1035933474257109044) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 1103475376589717516) (lf 16577650887) (lf 16577650887)) (node (lf 3260675) (lf 891803991053746214) (lf 3260675) (lf 3260675))) (node (node (lf 120407194820755) (lf 8486276978811053899804) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372719) (lf 9371909859828724056118) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202833862863) (lf 1103478677137915946) (lf 140202833862863) (lf 140202833862863)) (lf 3522869))) (node (node (node (lf 1597575) (lf 9060024331) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 117653516009512) (lf 15235113123) (lf 15235113123)) (node (lf 7896134315035445444742) (lf 9150566950839874437184) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121098281) (lf 8191246156226359771144) (lf 8121098281) (lf 8121098281))) (node (node (lf 112710479093893) (lf 119852807651339) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 900814488306401324) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 8412697199984778100822) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 882806692101259286) (lf 2007253) (lf 2007253))) (node (node (lf 7748434236364146507923) (lf 1026930675263766600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 1026932871938015284) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843413) (lf 1103489670777962516) (lf 1843413) (lf 1843413)) (node (lf 3244301) (lf 891820490707484740) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 864776894657544220) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 1008911876090232890) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332689952801) (lf 134703731900490) (lf 53332689952801) (lf 53332689952801)) (lf 3293511))) (node (node (node (lf 2483200005) (lf 1035913685262712860) (lf 2483200005) (lf 2483200005)) (node (lf 30239321546787) (lf 1008916274136809512) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490512069) (lf 9371864833728054919240) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574767) (lf 666609716033650700) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187975) (lf 900819990092513334) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 8855464070661142249516) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 9371972933313251541088) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 8191210137324945391642) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777044238822162438) (lf 1035945571099918422) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925142) (lf 1117012562409111604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 1103469879971020826) (lf 122610245066907) (lf 122610245066907)) (lf 3293463)) (node (node (lf 4228112407) (lf 8412616103305648078876) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 981896874993221690) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 7231790284410349322248) (lf 15504007331) (lf 15504007331)) (lf 3473749))) (node (node (node (lf 581639) (lf 123154362794024) (lf 581639) (lf 581639)) (node (lf 1035927981061849222) (lf 1026938369496236072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 9150593976835685220424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 882806691430170636) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 116557561364538) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 116553870164020) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832804037) (lf 1103473177297993736) (lf 14832804037) (lf 14832804037)) (node (lf 1720444884563640414) (lf 792723699739787300) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12416360585) (lf 1117019160754192486) (lf 12416360585) (lf 12416360585)) (node (lf 532525) (lf 864791188308705334) (lf 532525) (lf 532525)) (node (lf 14832738461) (lf 1103512761327796256) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 53330676293661) (lf 94561490010152) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571876035) (lf 1026940568519524410) (lf 125907571876035) (lf 125907571876035)) (node (lf 56631493189671) (lf 6125057697579801018376) (lf 56631493189671) (lf 56631493189671)) (lf 3375457)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 125351036878888) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 7527172407557188288576) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584145481) (lf 855785093397463048) (lf 7584145481) (lf 7584145481))) (node (node (lf 1269899) (lf 9328607284) (lf 1269899) (lf 1269899)) (node (lf 11745452195) (lf 900814488306352172) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 8043744303011894837332) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 891813891221798932) (lf 2007267) (lf 2007267))) (node (node (lf 5570207763) (lf 1008911878707740736) (lf 5570207763) (lf 5570207763)) (node (lf 3691405347) (lf 918844280247222324) (lf 3691405347) (lf 3691405347)) (node (lf 135804653068487) (lf 1103489670241091596) (lf 135804653068487) (lf 135804653068487)) (node (lf 3482023) (lf 101166478917674) (lf 3482023) (lf 3482023))) (node (node (lf 981871590588432522) (lf 900805692213329948) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117023) (lf 8412724203990356328502) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610245099679) (lf 134701583564842) (lf 122610245099679) (lf 122610245099679)) (lf 3522871))) (node (node (node (lf 1335443) (lf 136348502523915) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 126450682773544) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 9371954901322555981888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605658472488) (lf 5534689831825006821388) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 7526974222789667537028) (lf 125351036878859) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768634421388) (lf 1008900880973905964) (lf 96768634421388) (lf 96768634421388)) (node (lf 62127843418185) (lf 8486529212276024311894) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 8191210135125922136086) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122309) (lf 1144024265575612488) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802505339063) (lf 1026937269984591924) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843401) (lf 1103466581167652886) (lf 1843401) (lf 1843401)) (node (lf 3211535) (lf 108863999836230) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489084564) (lf 981870486714007580) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115624272048) (lf 1116998268757737530) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321437) (lf 134702925742142) (lf 15101321437) (lf 15101321437)) (lf 3244363))) (node (node (node (lf 11074084997) (lf 9328558120) (lf 11074084997) (lf 11074084997)) (node (lf 30239724199971) (lf 1117002666804314152) (lf 30239724199971) (lf 30239724199971)) (node (lf 110514207752328) (lf 8855392028460266979400) (lf 110514207752328) (lf 110514207752328)) (node (lf 110621361578709332299202606) (lf 6125012663782550487052) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302667) (lf 1008906381149601846) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 864791188308672564) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 8855473108646722584676) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 828753601639006240) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 1035947770123173978) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 1080987063388209204) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253801626) (lf 1103489671180615706) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244315)) (node (node (lf 10805829783) (lf 8412670146501176623132) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 963886874261880890) (lf 14161600707) (lf 14161600707)) (node (lf 6778560549) (lf 828744803935240200) (lf 6778560549) (lf 6778560549)) (lf 3408215))) (node (node (node (lf 1630343) (lf 126453166161960) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 1080983764853276712) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 9150611991234194735176) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762097385646) (lf 999900281742016524) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288473609) (lf 119852807700491) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 125351036928052) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470535) (lf 1103486371437723656) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310388927) (lf 891802891542118436) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1319049) (lf 1144050653854679160) (lf 1319049) (lf 1319049)) (node (lf 368669) (lf 7527136373262611120182) (lf 368669) (lf 368669)) (node (lf 69825498701915) (lf 134702523777060) (lf 69825498701915) (lf 69825498701915)) (lf 3162411)) (node (node (lf 10625756967207516225552) (lf 918828887084204072) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907840344261) (lf 1144034160575987770) (lf 125907840344261) (lf 125907840344261)) (node (lf 127008828350631) (lf 7010501413119470108680) (lf 127008828350631) (lf 127008828350631)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 139646432870440) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 8486403099391829803072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912811049) (lf 101164197216264) (lf 6912811049) (lf 6912811049))) (node (node (lf 42334217805837) (lf 109960223064116) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 1008900880973856812) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 8265123246295321624660) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8191246162823429537812) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 1035933476740448320) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 1008916274136809524) (lf 3557072917) (lf 3557072917)) (node (lf 16711868629) (lf 1103503963892465676) (lf 16711868629) (lf 16711868629)) (node (lf 3178761) (lf 909828291610361904) (lf 3178761) (lf 3178761))) (node (node (lf 2214830107) (lf 1008892084880834588) (lf 2214830107) (lf 2214830107)) (node (lf 1144019871287591070) (lf 8855464076158700388406) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202699579551) (lf 1103489672657010736) (lf 140202699579551) (lf 140202699579551)) (lf 3350935))) (node (node (node (lf 1089541) (lf 85771235524636) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 900825483422728232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 8855473088855513284672) (lf 40136939708425) (lf 40136939708425)) (node (lf 15235375275) (lf 6124985642184786214924) (lf 15235375275) (lf 15235375275))) (node (node (lf 385041) (lf 136348502523956) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 1116987273641410604) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 8412724223781565628506) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 6272613645666841002010) (lf 8523800631) (lf 8523800631))) (node (node (lf 10537312389) (lf 963886874261880843) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841239) (lf 1144030862041055284) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1103475377260806166) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 122058139484240) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 1080949679992553500) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 963880277192015930) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 134705073340496) (lf 6913040483) (lf 6913040483)) (lf 3211601))) (node (node (node (lf 13221601413) (lf 105562176487464) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 1026932871938015272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500821782538) (lf 8486466154184659615816) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16175194319) (lf 6272613637970259607564) (lf 16175194319) (lf 16175194319))) (node (node (lf 1433735) (lf 105562176487482) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1026920777309929524) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 9150666050922397696102) (lf 14698569923) (lf 14698569923)) (node (lf 25233924214) (lf 882806692772347936) (lf 25233924214) (lf 25233924214))) (node (node (lf 100615985488019) (lf 1080987064931844192) (lf 100615985488019) (lf 100615985488019)) (node (lf 136352328261814) (lf 1117018059967332404) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853205) (lf 1103475377931894816) (lf 14832853205) (lf 14832853205)) (lf 3178785)) (node (node (lf 12819095707) (lf 9371909845535072895004) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1080980466318344250) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 6125012661583527231496) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391835))) (node (node (node (lf 79791760605864921497911300) (lf 139647037456424) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751782921) (lf 1035953265466703912) (lf 2751782921) (lf 2751782921)) (node (lf 112713566560397) (lf 9371981927318366765128) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 6272586620770541846548) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 126452897726522) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 139646432919604) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248672326) (lf 1103503963624030216) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204243271870) (lf 855785095410728998) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1269787) (lf 900805692213231644) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 8486403093894271664182) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701855) (lf 1103492970386636836) (lf 69825498701855) (lf 69825498701855)) (lf 3309867)) (node (node (lf 12953329823) (lf 1080958476085461032) (lf 12953329823) (lf 12953329823)) (node (lf 125908377247941) (lf 1117015860944044090) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 6494001586253917896712) (lf 135805189808295) (lf 135805189808295)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 105557411659816) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670170696942895236) (lf 1144039658134208570) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 7453232278088559411208) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 900799099506311300) (lf 94567328596012) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 1117019159478976552) (lf 1400875) (lf 1400875)) (node (lf 120960038027404) (lf 8486511192379956658252) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175186096) (lf 828750302298767380) (lf 16175186096) (lf 16175186096))) (node (node (lf 11879456905) (lf 136347495383051) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 981890277923356724) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14967038151) (lf 1103469879031496716) (lf 14967038151) (lf 14967038151)) (node (lf 3187075) (lf 999900283486847014) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 774704901707366428) (lf 87421711769747) (lf 87421711769747)) (node (lf 96114251527134608856825886) (lf 8412670160794827784246) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658223678075989245982) (lf 134702523793446) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3375413))) (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 12013854883) (lf 109955995090984) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 8855392024062220468288) (lf 127007486173379) (lf 127007486173379)) (node (lf 8120999977) (lf 882780299124572168) (lf 8120999977) (lf 8120999977))) (node (node (lf 112710479126669) (lf 117656804573236) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 1144008871808237612) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 8486529211176512684116) (lf 16040714443) (lf 16040714443)) (node (lf 1108019663920054450) (lf 828753600967917590) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161207443) (lf 963880280480464968) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 1144024264971190324) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040023) (lf 1103478675661520916) (lf 2040023) (lf 2040023)) (node (lf 3326217) (lf 104465953325118) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397525) (lf 1144000075715215388) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 954868679756480570) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371954918370892693662) (lf 134702926594110) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 900805696441352220) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 1116998268757737512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 8265060189303468556360) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 100059450884107) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 8412679162496524402732) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 8855473103149164445786) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 8191102050933888303130) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447049751) (lf 981902375571374166) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 1144031961552699444) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350219) (lf 1103492969447112726) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211543) (lf 1071965570347958342) (lf 3211543) (lf 3211543))) (node (node (lf 2080595991) (lf 7527172387765978988572) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1080973869248479290) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 7305541231908302716936) (lf 15369789603) (lf 15369789603)) (lf 3375445))) (node (node (node (lf 73735) (lf 116557292929064) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 1117009263874179112) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198019) (lf 9371927884122838220872) (lf 13893198019) (lf 13893198019)) (node (lf 140203907735727) (lf 828759097855049740) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7600842271574581133446) (lf 109960491499578) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 105557411708980) (lf 35737416605737) (lf 35737416605737)) (node (lf 186922681647124) (lf 1103466580228128776) (lf 186922681647124) (lf 186922681647124)) (node (lf 2089087) (lf 6494001601647080685604) (lf 2089087) (lf 2089087))) (node (node (lf 1515671) (lf 1144039659006836836) (lf 1515671) (lf 1515671)) (node (lf 483373) (lf 1117024657037197364) (lf 483373) (lf 483373)) (node (lf 15101304989) (lf 1103492970118201376) (lf 15101304989) (lf 15101304989)) (lf 3195173)) (node (node (lf 8191210140627843104918) (lf 8486529180390187106332) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926090784102505085681668) (lf 1035945568885194810) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 828750301493461000) (lf 7449927719) (lf 7449927719)) (lf 3277151)))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 15101075617) (lf 117653515960360) (lf 15101075617) (lf 15101075617)) (node (lf 43435608825923) (lf 1117024657037197370) (lf 43435608825923) (lf 43435608825923)) (node (lf 6913040457) (lf 7305676339897124077576) (lf 6913040457) (lf 6913040457))) (node (node (lf 352267) (lf 100064886702132) (lf 352267) (lf 352267)) (node (lf 10994520702000933650442) (lf 819749693805723692) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 9371972922318135263308) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 7305658332095684329492) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 900825487650652224) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1080969471201902644) (lf 3691421747) (lf 3691421747)) (node (lf 14430036119) (lf 1103478675124649996) (lf 14430036119) (lf 14430036119)) (node (lf 3285391) (lf 8191246172719034187814) (lf 3285391) (lf 3285391))) (node (node (lf 711654513434574986) (lf 819740897712701468) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372703) (lf 8265123229802647207990) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202833862815) (lf 134702523826218) (lf 140202833862815) (lf 140202833862815)) (lf 3359031))) (node (node (node (lf 1204363) (lf 9060122635) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 119852807700520) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 9371927879724791709760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7583899689) (lf 8781541966586139164680) (lf 7583899689) (lf 7583899689))) (node (node (lf 112711552835717) (lf 119856096297012) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634470564) (lf 954857684640153644) (lf 96768634470564) (lf 96768634470564)) (node (lf 53331750412361) (lf 8486484176279750525014) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 891813891356016662) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1035937874518523976) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1080976068271767604) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711852233) (lf 1103492969312894996) (lf 16711852233) (lf 16711852233)) (node (lf 3260685) (lf 909834889216999492) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682637) (lf 900805692213379100) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691323553) (lf 1026926274868150330) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818512) (lf 16443179088) (lf 193520556818512) (lf 193520556818512)) (lf 3342663))) (node (node (node (lf 4630683653) (lf 1116978478555529244) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 1026930672914726952) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 8265096218100487585864) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584177088541540430) (lf 8191020978444014092300) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1302673) (lf 954863185621057590) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 9150611975841031946284) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 8855473106447699329120) (lf 5839151123) (lf 5839151123)) (node (lf 17114783959) (lf 891797393983979546) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777044239291965446) (lf 1117010364392734806) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 1144034160575987764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1103472078994309146) (lf 122610245001371) (lf 122610245001371)) (lf 3326231)) (node (node (lf 6375596055) (lf 8486403079600620503068) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1080976068271767610) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 7305577260705321746440) (lf 1859779) (lf 1859779)) (lf 3490133))) (node (node (node (lf 1122439) (lf 125353386082344) (lf 1122439) (lf 1122439)) (node (lf 1035927981531652230) (lf 1080981565829988392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 9371954905720602493000) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 891813890684928012) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473613) (lf 117656804573242) (lf 3288473613) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 117653516009524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295802005) (lf 1103475376321282056) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884563640382) (lf 855785095276511268) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220745) (lf 1144040758250029158) (lf 1220745) (lf 1220745)) (node (lf 532509) (lf 900819985864540214) (lf 532509) (lf 532509)) (node (lf 8265136760400524181660) (lf 1103473179177041956) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260711)) (node (node (lf 10625612834976808796176) (lf 819749693805658152) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289283) (lf 1035947767908483130) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 6272631650169745866760) (lf 61029808136231) (lf 61029808136231)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 126450682724392) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 7822320312737077985344) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584145449) (lf 882806691161735176) (lf 7584145449) (lf 7584145449))) (node (node (lf 1400971) (lf 105562176487476) (lf 1400971) (lf 1400971)) (node (lf 783720904639398026) (lf 954857684640104492) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 8265105231896812109908) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 101165002522644) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 1008911876090232843) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 954873077803057204) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 1103490769752735756) (lf 122609976533143) (lf 122609976533143)) (node (lf 3514795) (lf 891806190077001770) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 954848888547082268) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 8855446061760190873654) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202699612367) (lf 1103503965905731626) (lf 140202699612367) (lf 140202699612367)) (lf 3211583))) (node (node (node (lf 1597587) (lf 85770966990876) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 131948912001064) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 8486529200181396406336) (lf 1646665) (lf 1646665)) (node (lf 16040878283) (lf 5682263784414951669772) (lf 16040878283) (lf 16040878283))) (node (node (lf 7527046280383705464964) (lf 126452897726516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1026915279751823404) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 8855464093750886432854) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 891795194960723990) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931262867980292) (lf 1026932874287022156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 1035944469373550644) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040033) (lf 1103469879702585366) (lf 2040033) (lf 2040033)) (node (lf 3244303) (lf 999907981276201030) (lf 3244303) (lf 3244303))) (node (node (lf 990879889489084556) (lf 1008892084880883740) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624272032) (lf 1144019866924613690) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101321377) (lf 134703328395332) (lf 15101321377) (lf 15101321377)) (lf 3342667))) (node (node (node (lf 13221568645) (lf 100059182333963) (lf 13221568645) (lf 13221568645)) (node (lf 56628540137507) (lf 1144024264971190312) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663051) (lf 9150539933640156676168) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 6272586616372495335436) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 1035927978913873974) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 900819985864507444) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 9150621013826612281444) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 7305658338692754096160) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282224791) (lf 1144034161180262490) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184567) (lf 1117015860944044084) (lf 136902151184567) (lf 136902151184567)) (node (lf 990912328639266970) (lf 134700509823002) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277083)) (node (node (lf 12819112095) (lf 8043744272225569259548) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 1008922871206674490) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 7305586267904576503816) (lf 125909316706469) (lf 125909316706469)) (lf 3424599))) (node (node (node (lf 1122313) (lf 131950724382760) (lf 1122313) (lf 1122313)) (node (lf 2751782949) (lf 1026943867054456872) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 9371972920119112007752) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 891789697402585100) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 123154362794042) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849709) (lf 126450682773556) (lf 132503030849709) (lf 132503030849709)) (node (lf 47834326425623) (lf 1103489669972656136) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310257855) (lf 828755801064947750) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1515681) (lf 774704900767809564) (lf 1515681) (lf 1515681)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 1103486373316771876) (lf 53332690001999) (lf 53332690001999)) (lf 3195179)) (node (node (lf 10805829789) (lf 981879282806915112) (lf 10805829789) (lf 10805829789)) (node (lf 112713432342661) (lf 1026943867054456890) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805726941383) (lf 7305649318299359805448) (lf 135805726941383) (lf 135805726941383)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 1026920777309929512) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 8855337980866691924032) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121098341) (lf 999900281473581064) (lf 8121098341) (lf 8121098341))) (node (node (lf 80999653353768227677749252) (lf 109955995041803) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1026915279751774252) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8412697198885266473044) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 909808493958610964) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1144019867529101376) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 1026930672914726964) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761493) (lf 1103469879568367636) (lf 1761493) (lf 1761493)) (node (lf 3211529) (lf 101166881570864) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 1026906483658752028) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371810785588483047582) (lf 9371972910223507357750) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371954918371161194702) (lf 1103490772168654896) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3547567))) (node (node (node (lf 872488965) (lf 85770967138332) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 1008911876090232872) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416071) (lf 9150666030031676768320) (lf 5436416071) (lf 5436416071)) (node (lf 15973761226) (lf 6272559594774731063308) (lf 15973761226) (lf 15973761226))) (node (node (lf 647185) (lf 136347495333899) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 1144008871808286764) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 8486511200076538052698) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798679) (lf 828750302701420570) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295474325) (lf 1026937272333533268) (lf 14295474325) (lf 14295474325)) (node (lf 100617327796375) (lf 1026938369496236084) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 1103478675795738646) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 130854232637520) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 1116978477548388380) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 981894675969933370) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 134706147213392) (lf 6913024035) (lf 6913024035)) (lf 3244369))) (node (node (node (lf 11074183301) (lf 105562444922920) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 1117004865827602472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175256455500754599946) (lf 8855401035659521736776) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194287) (lf 828750301761896460) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695879) (lf 105557411708939) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1035927976698888244) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 9372063008604333998182) (lf 14698569875) (lf 14698569875)) (node (lf 16712130745) (lf 891813892027105312) (lf 16712130745) (lf 16712130745))) (node (node (lf 7896026205551422750854) (lf 1117015861950873696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228341787) (lf 1144039658134208564) (lf 4228341787) (lf 4228341787)) (node (lf 14832853197) (lf 1103478676466827296) (lf 14832853197) (lf 14832853197)) (lf 3211553)) (node (node (lf 14966579355) (lf 8265123215508996046876) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 1117009263874179130) (lf 46734412161093) (lf 46734412161093)) (node (lf 134155788124324) (lf 828747002958528520) (lf 134155788124324) (lf 134155788124324)) (lf 3440987))) (node (node (node (lf 9740205152082650513412) (lf 139646432772107) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786647049) (lf 1080989262411497512) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849485) (lf 9150666034429723279432) (lf 121509793849485) (lf 121509793849485)) (node (lf 7583965233) (lf 828747003763834900) (lf 7583965233) (lf 7583965233))) (node (node (lf 9731940489) (lf 126450682773515) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 900825483422728244) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856248672278) (lf 1103512759717183496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204243140798) (lf 882806693175001126) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 85231410240267290920763402) (lf 1026906483658653724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 8265060179407863906358) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 134701180911652) (lf 69825364451415) (lf 69825364451415)) (lf 3178801)) (node (node (lf 123708011454623) (lf 1116987273641295912) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182341) (lf 1144037459110920250) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 828753600028393480) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 109955995041832) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 1080990361923141690) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 747672310303211528) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 1026915282100977708) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 1144040757645852712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990904631520952460) (lf 9150593979034708475980) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175186096) (lf 7010483405318030360596) (lf 16175186096) (lf 16175186096))) (node (node (lf 11879587985) (lf 136348770959418) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564880016) (lf 1008911876090232884) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16577716439) (lf 1103472078054785036) (lf 16577716439) (lf 16577716439)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 7084324429206577840156) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251527134608588390430) (lf 8043744286519220420662) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195735) (lf 1103489671985922086) (lf 123710025195735) (lf 123710025195735)) (lf 3391797))) (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 112155286781992) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 9371909865326282195008) (lf 127008023044291) (lf 127008023044291)) (node (lf 6778593321) (lf 7453376393276635529224) (lf 6778593321) (lf 6778593321))) (node (node (lf 112711552868493) (lf 117653515960331) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 8412535047308448284716) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 9371972926716181774420) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 7305658333195195957270) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 981894678989979720) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 954875276826345524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101239497) (lf 134702523645972) (lf 15101239497) (lf 15101239497)) (node (lf 3178765) (lf 999903583229689918) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 819740897981153308) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362477601) (lf 963875879145439290) (lf 4362477601) (lf 4362477601)) (node (lf 9371950412022486253726) (lf 134703329247300) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 954848891969896476) (lf 2483134469) (lf 2483134469)) (node (lf 125355399856260) (lf 918844280247222312) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899512329) (lf 8486421118188385828936) (lf 4899512329) (lf 4899512329)) (node (lf 69826572574823) (lf 7305577262904345001996) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81605370723245044590002182) (lf 100064886734902) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 8412724198492798189612) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 8486529217773582450784) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 891813891624452122) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256632915856606773254) (lf 1008923973335646294) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 1026940568519524404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 134700241387542) (lf 121510733373595) (lf 121510733373595)) (lf 3227927)) (node (node (lf 4228112411) (lf 7822320292945868685340) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 1117002666804314170) (lf 6644359235) (lf 6644359235)) (node (lf 1892579) (lf 630578719991365640) (lf 1892579) (lf 1892579)) (lf 3391829))) (node (node (node (lf 188423) (lf 117656804573224) (lf 188423) (lf 188423)) (node (lf 819750800901554310) (lf 1144030862041055272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698537163) (lf 8412724213885960978504) (lf 14698537163) (lf 14698537163)) (node (lf 17114718439) (lf 792710505600253964) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 116557292929082) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 109955995090996) (lf 62125695672361) (lf 62125695672361)) (node (lf 186922681532436) (lf 1103469878763061256) (lf 186922681532436) (lf 186922681532436)) (node (lf 69826975096895) (lf 828753601907441700) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12416458901) (lf 1080990363735162982) (lf 12416458901) (lf 12416458901)) (node (lf 483357) (lf 1144046255204073524) (lf 483357) (lf 483357)) (node (lf 14832804045) (lf 134700912476192) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 1318945) (lf 8855464061865049227292) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1080981565829988410) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 7305631303900850290696) (lf 6912794663) (lf 6912794663)) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 8265006124671624773776) (lf 119852807651368) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 47833655337027) (lf 1144046255204073530) (lf 47833655337027) (lf 47833655337027)) (node (lf 6913040425) (lf 828759097586614280) (lf 6913040425) (lf 6913040425))) (node (node (lf 614411) (lf 9060171828) (lf 614411) (lf 614411)) (node (lf 11745468587) (lf 94561892728876) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 8855473095452583051340) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 8191102047635353419796) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812111379) (lf 900825483422728203) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1116998268757737524) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 134702523580428) (lf 122609976631495) (lf 122609976631495)) (node (lf 3318163) (lf 1071947978161913894) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 85765799706652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117047) (lf 8412697182392592056374) (lf 140200686117047) (lf 140200686117047)) (node (lf 122610245099727) (lf 1103489672254357546) (lf 122610245099727) (lf 122610245099727)) (lf 3408183))) (node (node (node (lf 1335435) (lf 112159246352395) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 123151745237032) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 8412724209487914467392) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8120770601) (lf 909801896888844296) (lf 8120770601) (lf 8120770601))) (node (node (lf 112711552966797) (lf 123154362794036) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634470540) (lf 963864884029112364) (lf 96768634470540) (lf 96768634470540)) (node (lf 62127843434569) (lf 8412724221582542372950) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523817079) (lf 101165136740374) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122323) (lf 1035937874786959432) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091751) (lf 1117004865827602484) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745097) (lf 134700107169812) (lf 1745097) (lf 1745097)) (node (lf 3326221) (lf 107764488208452) (lf 3326221) (lf 3326221))) (node (node (lf 121506572181645) (lf 954848888547131420) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 1035933474257109050) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556818464) (lf 134705074077790) (lf 193520556818464) (lf 193520556818464)) (lf 3162443))) (node (node (node (lf 4630814725) (lf 1144000076319801372) (lf 4630814725) (lf 4630814725)) (node (lf 56628003282983) (lf 1035937872303685672) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512009) (lf 8412670170690432434248) (lf 13490512009) (lf 13490512009)) (node (lf 13503521126143398363182) (lf 8781316788803793485836) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433745) (lf 963870384875814966) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 9371972904725949218860) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 9150621011627589025888) (lf 14698586323) (lf 14698586323)) (node (lf 17114783927) (lf 6125057710773940551712) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546408279781031942) (lf 1144031962157006934) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 1026943867054456884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253867210) (lf 1103473178505953306) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162395)) (node (node (lf 6375858207) (lf 9150485866255372320796) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 1117004865827602490) (lf 15235326147) (lf 15235326147)) (node (lf 1859747) (lf 666607517010395144) (lf 1859747) (lf 1859747)) (lf 3539285))) (node (node (node (lf 1237127) (lf 125353654517800) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 1008926169741606952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 8486529204579442917448) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718383) (lf 909828289194442764) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 117653516009483) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 119852807700532) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002017000365523092) (lf 1103478674856214536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563509310) (lf 882806693040783396) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1515669) (lf 1144040758518464614) (lf 1515669) (lf 1515669)) (node (lf 434221) (lf 918834384642457654) (lf 434221) (lf 434221)) (node (lf 1826911) (lf 1103475378200330276) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 10625756950164884652048) (lf 94561892663336) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311491) (lf 1080983764853276730) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 6493992579054663139336) (lf 131407143526599) (lf 131407143526599)) (lf 3440993)))) (node (node (node (node (lf 548899) (lf 3539321) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 131948911951912) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 7896107289032050409536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016393) (lf 891813890416492552) (lf 8121016393) (lf 8121016393))) (node (node (lf 1663115) (lf 105557411659787) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 963864884029063212) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 8412679184486756958292) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 7305793440084505690132) (lf 2007219) (lf 2007219))) (node (node (lf 5570224147) (lf 1026926277485690944) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 963880277192015924) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 1103492968776024076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 855785096081817648) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 963856087936040988) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019871287656622) (lf 9150593966940080570422) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202699612319) (lf 1103512761998884906) (lf 140202699612319) (lf 140202699612319)) (lf 3277119))) (node (node (node (lf 1597603) (lf 85770967089180) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 136347495383080) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 9150611986836148224064) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040878251) (lf 5903624713299868942348) (lf 16040878251) (lf 16040878251))) (node (node (lf 139275) (lf 126450682724363) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 1035922479140782124) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 9371972927815693402198) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800679) (lf 8191246163922941165590) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981046450943836164) (lf 1035940073541779532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 1080980466318344244) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040009) (lf 1103472078725873686) (lf 2040009) (lf 2040009)) (node (lf 3260687) (lf 1071965575314260038) (lf 3260687) (lf 3260687))) (node (node (lf 990878240020267148) (lf 1026906483658801180) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624206496) (lf 918844280247222330) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709958095008) (lf 134703462613062) (lf 123709958095008) (lf 123709958095008)) (lf 3391821))) (node (node (node (lf 10000375941) (lf 9060171816) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 954875276826345512) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 8043744296414825070664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 828747003226963980) (lf 16175194343) (lf 16175194343))) (node (node (lf 1695883) (lf 1116992772206690358) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 954863182198259764) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 9150666049822886068324) (lf 14430134467) (lf 14430134467)) (node (lf 9372063017957162926262) (lf 747685504442744864) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14429708439) (lf 1026943869403299936) (lf 14429708439) (lf 14429708439)) (node (lf 16711622839) (lf 1035953265466703924) (lf 16711622839) (lf 16711622839)) (node (lf 999919527894007962) (lf 1103472079396962336) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293467)) (node (node (lf 14966595743) (lf 8265105201110486532124) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 1026937269984591930) (lf 14161633475) (lf 14161633475)) (node (lf 134155788370116) (lf 675614716265152520) (lf 134155788370116) (lf 134155788370116)) (lf 3490135))) (node (node (node (lf 9740061023700435124228) (lf 136348502523944) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 1035951066443415592) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920055308) (lf 8855473093253559795784) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7584211025) (lf 5682272796012252938260) (lf 7584211025) (lf 7584211025))) (node (node (lf 3288604689) (lf 125351036928011) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607919) (lf 131948912001076) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641372183) (lf 1103490769484300296) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773386943) (lf 828759099599880230) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1515657) (lf 85765396955164) (lf 1515657) (lf 1515657)) (node (lf 35738356244535) (lf 8486367065097252634678) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 1103489671851704356) (lf 69825498701911) (lf 69825498701911)) (lf 3244331)) (node (node (lf 106113677910173) (lf 1008900880973791272) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377215173) (lf 1035951066443415610) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 738665111048454152) (lf 135805726941351) (lf 135805726941351)) (lf 3162479)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 1035927976698888232) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 8412634137495366893632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584129097) (lf 7305766411889671651336) (lf 7584129097) (lf 7584129097))) (node (node (lf 81000833945388945089052676) (lf 116557292929076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3020251149) (lf 1035922479140732972) (lf 3020251149) (lf 3020251149)) (node (lf 7449862223) (lf 8486484175180238897236) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 5903651740395191353366) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 918844284206678088) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1035937872303685684) (lf 1499191) (lf 1499191)) (node (lf 16711950551) (lf 1103472078591655956) (lf 16711950551) (lf 16711950551)) (node (lf 3227913) (lf 891809488611885104) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 1035913683047710748) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019320927797406) (lf 9371981917422762115126) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8265145767599913156766) (lf 1103492971191943216) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 85765799510027) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 1026926274868150312) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 9372026958916594040896) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973761194) (lf 6493920523659648335884) (lf 15973761194) (lf 15973761194))) (node (node (lf 253963) (lf 136348770959412) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 8412580083304722071596) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 8855446081551400173658) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798647) (lf 7010483408616565243930) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670533) (lf 1035944471588290644) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 1035945568885194804) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 134702523662358) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195157) (lf 891817185193279550) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 1144000075715264540) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1008916274136809530) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 5460866824533992112136) (lf 15504023779) (lf 15504023779)) (lf 3260753))) (node (node (node (lf 13221666949) (lf 109960223064104) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 963886874261880872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893214411) (lf 9371909869724328706120) (lf 13893214411) (lf 13893214411)) (node (lf 140203907735783) (lf 7010483400919983849484) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1433759) (lf 105562444922938) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 1080963973643681844) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 1103458883646619656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708437688) (lf 101165807829024) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237141) (lf 1035953267949748324) (lf 1237141) (lf 1237141)) (node (lf 34638576050203) (lf 1080990361923141684) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853149) (lf 134702523744288) (lf 14832853149) (lf 14832853149)) (lf 3244321)) (node (node (lf 12819095703) (lf 9371927859933582409756) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 1144030862041055290) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 7305604282303086018568) (lf 1892455) (lf 1892455)) (lf 3162463))) (node (node (node (lf 9740205152083120300038) (lf 139647305891880) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288670245) (lf 1117018059967332392) (lf 3288670245) (lf 3288670245)) (node (lf 121509793800333) (lf 9372026963314640552008) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792661942320) (lf 7010456383720266088468) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805715085) (lf 126453166161978) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 918839882200645684) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104419007622332438) (lf 1103463281961631756) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140203706269886) (lf 891813892429758502) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 85232590831888008332066826) (lf 1035913683047612444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 8855355989767643299894) (lf 34638576148527) (lf 34638576148527)) (node (lf 105784551419033653416149022) (lf 1103503965503078436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211569)) (node (node (lf 10805813393) (lf 1144008871808172072) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172896167502018) (lf 1035953265466703930) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 7010510420318724866056) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342703))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 112155286732840) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172896167501956) (lf 1117019159478976570) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584145509) (lf 8191102041038283653128) (lf 7584145509) (lf 7584145509))) (node (node (lf 106507) (lf 100064618266676) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 1117024657037197352) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120960037978252) (lf 8486529206778466173004) (lf 120960037978252) (lf 120960037978252)) (node (lf 1974448) (lf 6272640663966070390804) (lf 1974448) (lf 1974448))) (node (node (lf 792721505079361672) (lf 139647037456442) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1080969475564863632) (lf 1026926274868150324) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14967038103) (lf 1103473177566429196) (lf 14967038103) (lf 14967038103)) (node (lf 3227907) (lf 8191237165519779430438) (lf 3227907) (lf 3227907))) (node (node (lf 120407060603027) (lf 8412490002516081475612) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 8412679167994082541622) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195679) (lf 134701315129382) (lf 123710025195679) (lf 123710025195679)) (lf 3506485))) (node (node (node (lf 1335431) (lf 85770966892555) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 116553870164008) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 8855419045659984740416) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098313) (lf 891787498379329544) (lf 8121098313) (lf 8121098313))) (node (node (lf 95118293049477) (lf 119855827861556) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 864785690750566444) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 9371981933915436531796) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 8191102048734865047574) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 1008916276754251848) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 981896874993221684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711950549) (lf 1103486372243030036) (lf 16711950549) (lf 16711950549)) (node (lf 3195149) (lf 1071961177267748926) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 8412535038512355262492) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 981890277923356730) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 134703463465030) (lf 1843297) (lf 1843297)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 963856091224653852) (lf 4630618117) (lf 4630618117)) (node (lf 125355869642884) (lf 954873077803057192) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436416009) (lf 9150503904843137646664) (lf 5436416009) (lf 5436416009)) (node (lf 62129856897071) (lf 7453151215494289850380) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187979) (lf 864791193073483830) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 8486529189186280128556) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 8855464099248444571744) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 101165405175834) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777031044682629126) (lf 1026938372113596502) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925158) (lf 1080983764853276724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 1103503964563554326) (lf 122610245066955) (lf 122610245066955)) (lf 3277079)) (node (node (lf 6375596059) (lf 7896107269240841109532) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 1144024264971190330) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 828743704423596040) (lf 15504007363) (lf 15504007363)) (lf 3424597))) (node (node (node (lf 319495) (lf 119855827861544) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 981902372551442472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504387) (lf 8486511190180933402696) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 855785093665898508) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957193) (lf 116553870163979) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446953) (lf 112155286782004) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916741) (lf 1103472077786349576) (lf 14295916741) (lf 14295916741)) (node (lf 69826438225983) (lf 828759099465662500) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1319061) (lf 1117019160485757030) (lf 1319061) (lf 1319061)) (node (lf 532533) (lf 1144050653250650164) (lf 532533) (lf 532533)) (node (lf 14832803997) (lf 1103503965234642976) (lf 14832803997) (lf 14832803997)) (lf 3162407)) (node (node (lf 53330676293663) (lf 9371972895929856196636) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926681115941660810297348) (lf 1117010363385823290) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808365639) (lf 720650712538939400) (lf 61029808365639) (lf 61029808365639)) (lf 3342687)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 123151745187880) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 1144050653250650170) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121098343) (lf 7305703361494888349704) (lf 8121098343) (lf 8121098343))) (node (node (lf 1155211) (lf 3892740107) (lf 1155211) (lf 1155211)) (node (lf 11611234467) (lf 864785690750517292) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 9150666036628746534988) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 8781397857995132813332) (lf 2023669) (lf 2023669))) (node (node (lf 3422724115) (lf 918839882200645639) (lf 3422724115) (lf 3422724115)) (node (lf 3959873587) (lf 1144019866924613684) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 1103486371706159116) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 8781650069469870669862) (lf 3350935) (lf 3350935))) (node (node (lf 981871590655615114) (lf 864776894657495068) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 140200686117039) (lf 8855419040162426601526) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612375) (lf 1103490771766001706) (lf 140202699612375) (lf 140202699612375)) (lf 3424567))) (node (node (node (lf 1597579) (lf 123154362793995) (lf 1597579) (lf 1597579)) (node (lf 29140078370853) (lf 125351036928040) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093574) (lf 8486511185782886891584) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282160192310947151912) (lf 8781650052977196253192) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 6346382602072256233604) (lf 125353386082356) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119165653132) (lf 981879282807029804) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750395977) (lf 8486511197877514797142) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 999900282413105174) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 1117002667811340360) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 1008922871206674484) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040021) (lf 1103503964429336596) (lf 2040021) (lf 2040021)) (node (lf 3162383) (lf 909835988728627270) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 963856087936090140) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194036617376) (lf 1080969471201902650) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 193520556703776) (lf 134706147819630) (lf 193520556703776) (lf 193520556703776)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 9060122664) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 1080973869248479272) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490495625) (lf 8486457146985404858440) (lf 13490495625) (lf 13490495625)) (node (lf 13503584177088541343790) (lf 5682272791614206427148) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1695889) (lf 981884783385329718) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 100059450884148) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 9150666047623862812768) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 6272640670563140157472) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671546515) (lf 1008926172358901850) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 1035951066443415604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253867162) (lf 134702523695130) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195163)) (node (node (lf 10805829787) (lf 8412634117704157593628) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 1144026463994478650) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 6124994647185017716744) (lf 1876069) (lf 1876069)) (lf 3359063))) (node (node (node (lf 1368199) (lf 126452897726504) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 1026940568519524392) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 8855464086054305038408) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773452463) (lf 101164465651724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214731785) (lf 119855827861562) (lf 2214731785) (lf 2214731785)) (node (lf 91882494649641645491159056) (lf 123151745237044) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1761367) (lf 134702523547656) (lf 1761367) (lf 1761367)) (node (lf 140204310388959) (lf 101166076264484) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12416458889) (lf 1117024658312331376) (lf 12416458889) (lf 12416458889)) (node (lf 434205) (lf 1008906378532044854) (lf 434205) (lf 434205)) (node (lf 53332690034775) (lf 1103478676735262756) (lf 53332690034775) (lf 53332690034775)) (lf 3326247)) (node (node (lf 87046201075363972919820304) (lf 864785690750451752) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182403) (lf 1117012562409111610) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 828752500516749320) (lf 131407143526567) (lf 131407143526567)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 136347495333928) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 8412616123096857378880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121016361) (lf 909828288926007304) (lf 8121016361) (lf 8121016361))) (node (node (lf 1155085) (lf 105562444922932) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 981879282806980652) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 8486466160781729382484) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 891794095449096212) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 1035933476472012864) (lf 10134659219) (lf 10134659219)) (node (lf 100067571941522) (lf 981894675969933364) (lf 100067571941522) (lf 100067571941522)) (node (lf 14430150857) (lf 134699570298892) (lf 14430150857) (lf 14430150857)) (node (lf 3383707) (lf 891813893100847152) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 981870486713958428) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019871287656606) (lf 9371954895824997842998) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202699579599) (lf 134702523875376) (lf 140202699579599) (lf 140202699579599)) (lf 3309887))) (node (node (node (lf 7158066364012550996100) (lf 85765396856843) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 139646432919592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 9371972915721065496640) (lf 4899528773) (lf 4899528773)) (node (lf 16040681643) (lf 6051198665889813790732) (lf 16040681643) (lf 16040681643))) (node (node (lf 253969) (lf 131950724382772) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 1080958476085575724) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 9371981935014948159574) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800663) (lf 6125039693076896153626) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537312403) (lf 1080976069815566412) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841255) (lf 1117009263874179124) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867253227720) (lf 1103473178237517846) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3293455) (lf 111063023091786) (lf 3293455) (lf 3293455))) (node (node (lf 990879889489035404) (lf 1035913683047759900) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115221553312) (lf 954873077803057210) (lf 106115221553312) (lf 106115221553312)) (node (lf 1859683) (lf 134703731048522) (lf 1859683) (lf 1859683)) (lf 3178833))) (node (node (node (lf 11074117765) (lf 9328607272) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 1008918473160097832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175202411205714526218) (lf 8265105225299742343240) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114734831) (lf 7010456379322219577356) (lf 17114734831) (lf 17114734831))) (node (node (lf 1302663) (lf 1144014369970962486) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 963870381587218484) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 9372026978707803340900) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 8191102054232423186464) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 1035951068658057312) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 1080989262411497524) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 1103473178908606496) (lf 15101305051) (lf 15101305051)) (lf 3326235)) (node (node (lf 10671579287) (lf 8412679153700431380508) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 1035944469373550650) (lf 15235375299) (lf 15235375299)) (node (lf 134155788370084) (lf 6051225685288554807304) (lf 134155788370084) (lf 134155788370084)) (lf 3359067))) (node (node (node (lf 9740205138888510980100) (lf 136348770959400) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288670247) (lf 1117015860944044072) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849541) (lf 9150620998433449492552) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210993) (lf 6125012668180596998164) (lf 7584210993) (lf 7584210993))) (node (node (lf 5436088337) (lf 125353654517818) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 136347495383092) (lf 106114751766673) (lf 106114751766673)) (node (lf 65426780905495) (lf 134699301863432) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204243271902) (lf 792724799251415078) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 828750302433935496) (lf 85765799608348) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823350956091) (lf 7527172402059630149686) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690001951) (lf 1103490771363348516) (lf 53332690001951) (lf 53332690001951)) (lf 3260715)) (node (node (lf 123705863954589) (lf 1026915279751708712) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571875973) (lf 1080987063388209210) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 6272640657369000624136) (lf 131407143297191) (lf 131407143297191)) (lf 3244399)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 1080963973643681832) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 8855355995265201438784) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584129065) (lf 855758701360300040) (lf 7584129065) (lf 7584129065))) (node (node (lf 81000834017446539126980612) (lf 116553870114827) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1080958476085526572) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 8855419056655101018196) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 7010456384819777716246) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 954873081225707592) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680279) (lf 1080973869248479284) (lf 34638307680279) (lf 34638307680279)) (node (lf 1843415) (lf 1103473178103300116) (lf 1843415) (lf 1843415)) (node (lf 3260681) (lf 882809992917844030) (lf 3260681) (lf 3260681))) (node (node (lf 2214830101) (lf 1080949679992504348) (lf 2214830101) (lf 2214830101)) (node (lf 1581121) (lf 900825483422728250) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194654) (lf 134701986218032) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 85771235573788) (lf 2483101701) (lf 2483101701)) (node (lf 94569074278532) (lf 1035933474257109032) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528713) (lf 7896125307828606435400) (lf 4899528713) (lf 4899528713)) (node (lf 15973564586) (lf 828743704692031500) (lf 15973564586) (lf 15973564586))) (node (node (lf 385055) (lf 139647037456436) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 8412634126500250615852) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 8486529214475047567450) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986667575) (lf 6272640667264605274138) (lf 7986667575) (lf 7986667575))) (node (node (lf 954848892909928580) (lf 1117009264881107028) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 1080981565829988404) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275482) (lf 1103486372377247766) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227925) (lf 891820483728162884) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 7379562406379015110684) (lf 4228128799) (lf 4228128799)) (node (lf 5570601027) (lf 1026930672914726970) (lf 5570601027) (lf 5570601027)) (node (lf 1876195) (lf 5903588682303826657288) (lf 1876195) (lf 1876195)) (lf 3293521))) (node (node (node (lf 13221798021) (lf 109960491499560) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1008922871206674472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 8265123239698251857992) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192058063) (lf 6272640659568023879692) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695903) (lf 109960223064122) (lf 1695903) (lf 1695903)) (node (lf 35737416622121) (lf 1116992771199516724) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 1103463281693196296) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 891800692518862880) (lf 2007261) (lf 2007261))) (node (node (lf 1319063) (lf 1080989264223535204) (lf 1319063) (lf 1319063)) (node (lf 532539) (lf 1117019159478976564) (lf 532539) (lf 532539)) (node (lf 15101305045) (lf 1103486373048336416) (lf 15101305045) (lf 15101305045)) (lf 3277089)) (node (node (lf 14966579351) (lf 8412724189696705167388) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 1008923970718318650) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024071) (lf 6051252706886319079432) (lf 6913024071) (lf 6913024071)) (lf 3211615))) (node (node (node (lf 9731907717) (lf 94567060111404) (lf 9731907717) (lf 9731907717)) (node (lf 2751766537) (lf 1144039658134208552) (lf 2751766537) (lf 2751766537)) (node (lf 120960038027460) (lf 8486457149184428113996) (lf 120960038027460) (lf 120960038027460)) (node (lf 1974510) (lf 6125039689778361270292) (lf 1974510) (lf 1974510))) (node (node (lf 11879456909) (lf 131950724382778) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 954868679756480564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967038163) (lf 1103464381473275916) (lf 14967038163) (lf 14967038163)) (node (lf 1148553160883421374) (lf 909828290939273254) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85232590957989897477251082) (lf 1080949679992406044) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705591) (lf 9371864823832450269238) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 1103512761596231716) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244337)) (node (node (lf 12953329821) (lf 100059182432296) (lf 12953329821) (lf 12953329821)) (node (lf 7822338331541218279556) (lf 1080989262411497530) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071983720075411622) (lf 7231871349203642138632) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p31934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13b2041c06b01051b7635286dc9e9b02447a6418d812206320c5c091031510b6038842c885f01c4217442980e210a27b7c3cf1edd3d860288f609e9301bc7a4509f8eba07aa84ed03100e9426e044810d032a05ea801c0f12005426615c80f507460ba280dc1c52052406c0f55029838a019c1909028886301c421846e58dca1b623bbc5a10b46134c2a947538eee1d4a84bcff50f2f1f943cb47b38f321eca3a6c8170e9942560858144a1271744656509180661012847c19f03d942360e880e2a11700d420250518432091281fc06b00a2020a39ac5a703e1031639a80c48ecf019c81f47458ece027a399c063018a018c39988090e8a41440a25089887a421e33c84baa10b0e8c0f5508381164012840c0e301fe04140db507f8f421c62387c063011a1c3c82e507da03607c283dc3c308b53f0615e8fc0a0f31e8c3d7c8190f5d41de04982c901c51cbe03180c50e5e205c38c8079000a091a83ac2fb01c541ce03190729fdf03147f78146a0e701dc0038414a0e301bc16580e2a0df110c25c5067838a0224833506d8b4e12fa835c3a3137d41a6190876ca0cf044c1909004a0cb033c18250638076027a830c71d0ee9417624580630786417282fc06320bb10f420b5059a0b2031282dc7b709754166399871d00f11ce639c80c4a0af1b9c1c3505580c6051a829c37503d5414618e82649ebb16a47ae504f8e3a1eea826c72f0189091e12382589007206c401868ca097018c138803f00e9412638e877ea08f018c020844500ed41161d182eea08716a425f50418372032c06e86e70ca20e143398fcf873e0c123b6c0631fea1f943b68257002200147e74ff580c61c843a48ff48f2b1fe43ca503f8226070c045835d064205ec8148ff10ea13f6600b80c51fb21c123bcc7e50ef11e7e404879ea07b086c15647ab8f321eaa81dc36113551d9e3b380c4a073015c1539037843608fa398c73101893f6e1ae80c51fb605ea7aec0c5097e3d743975035859e19fa39ec03d00c603bc0ca80770e7a04ca819c0ff05fd40c680381ea9fcb08647f2502f86c22ffa816c06301ce026c03b902b8e3a1ca2814c11302890a161ae828496472c8c1b08bc6a04f13242b7853ea04b15bc66447ff80de1ffa811c2cd0731408626384e0a03f022c142501d80c603bc0de81eb028a406e7f8875c8eef1fe43bb50198f821e64396501781fe0aa417f4fff811e03fc1548ffe8e1b1c343e0501585960992389c7130f951ffe16587fe9f0b3e142d6501390421f6640d87d8a02316b47c286d8901f204440747378e6e03123e2c81b0f89403e35b85750dd940360ec839c903b207c40e8fa88e7b1cf440c871aa01712a42d0500986c2260a3b9c0c51fb21dca3b8c8170ee11da64048768a00f1d7438ec8090e39400e03382752005401603280c51fde05323bec7730efa0baa801c03d00e91c9e40c8726a0033ef41754fff80ae02ba7fec8190ee53fe60338ff89fd706ec0cb80c5013a1d9e39788170e491c3e3d5870d818a1c3c39c47038ece1db4381870d0e321ea47f54ffb8e6603127f5cfeb00f11e9640487a49ff3085412c4ff7878613d420e4ff580ea000c0a24fed9fda03123bec8190ef93fce7f780c48e171c2c0624ff190121d127f7c74510121cca385c70b0e693fb639b82ed0f031c343c04feb800e105a3a0c8170e813fa6032803f01de3f9e03a8fbb818a3eec38c4fe585ae01bc19682649fc71fe43a947478f421d62385c70b0e8e05127e5cfcb0ecd3f860e181449fbf205c3b34fdd86a20eda3a7c8190e9d1e8640b87a09fb71d3c7ecc8190e613f5e1d583989fab1d640f6418f8122063a7e9c0cb05fd3f463a387f90ed53f3e0a280751f9b1d047e5c8170e313f263ad8fc790321cf27e2c70d0ed93f0e07b81ea848f1db4062870d0e6d0906120801f048d064604881909f83085412b4191823e06427dfc2e91f7b03143bd8fbb902e1cba7dcc0cb019a0e727dbc06f05ae1ffe10c82648e231c443ff4fb5804200d411f4397812206421cac39701ba0e523c8c65d0df11c5638a87909f67088c11286a29f631f2c36c87138e26204a7d7cf9f0e2f1c5c40e4fad82ae0d2a7d5c0a3090d3ea635686ec8f0b206c3c247178e2e202c36c4fa78d76104427c4fa581c2168a7d1c6ad0db13e867b880369f3f1ae4376478b903e1e2a7cec5ab0f8a206c3f54f9b827606c27ccc81d103e1e0a7cbc4c709c53e562ad86e0900b201434647c790221f1a7c9c6c10df11f5e3e1881f0fad3e4608282fe9f1f1a343ed881110091f3e40f87ce9f1b0bf417a80e29f170b4c1494f898ab6118423f4f878b563e1640788110fd9175635385d49f0713142704f81803a00cc1ff4f7f8a261434094459f879e167a7becc050c2e28ca7bdc4a503be144c2ce4f7980e210ac36784289eef1e9c7bac7f90e8d3dce06a80db006d3dc610e821f0d453dbe038849f08513db633f8687059e3dae25480e29ed315842414f6783aa16727b2c48b09791f7640b87dc9ec715842434f6180d6040c0414f5f89721e847aec8170f6d3d6e16786708b3f025424f84688b37167c06f859a9eb315a43704f5784420a4a7aac5610dc13d4e2fb8f489ea31bac4058f4f903e20727a6c12703193d2e35986d889a3133c26880369e930884168826c9e8f15bc7a2c4c90a79321625884b51909) (ReplayFast.packedGroup 6 0x302680784e317af1f1c41141a38d862bcc1b78367136e2eb41ab86c30d8a2f8c3608c0902561aac0ff813b07662f5c1b984c509c61f0c7a781a30dd92ad636386c115e60dbc1b68367136e2ad45d6918383fe0d5c1d983b7059a0bdc1ce81d903ba06bc0bb80a717d714d404141a38d8a2f8c3608c090d3215b42bd857517d62fd42ab854f034616d28c0c6c70db945fe08c818a880f0f3c21543fd87fa0084203517d80b211e48bdc3c907fd45e62b885aca2ef13148bac7c509c145ce26684eca2e3055c3698514a2df1b4c1a4516d8d3a175c2ea805f07960ffa8b5c5bf0c7545a63e2857522cf1fac2d5516585a60e628b1c80d0db145862ad915f8d4e1b8283ac5c30b8200da331c2f320e9081633180e283ef08140fb80e2a2bb0be41da515b8d2218f28acc2f90d0d23ee2df85d6916b22d41b088faa2af0be43415155a04e1f6c8a9c80f0db115062638540a01b0b4c806515180ce1ea43d28fc51ff6003412c514f811e03f4071514d803a08fa8a5c55b0aa5438e1e3844908513b260f590e301353ac602c80b0870f0d741c34e9f9d3e3a860e18eb09d3f3a8474f81cb1d913a860e481c5039a3a82758c1c7038a3ac2732c0f301ce03c47325149878610fc83fc4171e9b41fc03c4549894a073c2868f4d0a9208142ce480780ca13d44038f770299451e021806501d2450c40091458e821c928a1c19d0135450615c83a3070144fe3538244a27b01040788281088a01e289dc5c50c7544e62b181b6a26f010421c8417226b41fc03b51338aae15840c6801d016144c602780b08b1b1634269854ca25f075c08f818a9e9b15247a6512d8cea1784326512b8d961be2894c09b21c607b2893c1c906420512892c4d30aae16142a641a38232073c0d1818aa24703b40238473013d1df614b82130ef940b615e821506ba0c8481651218066046c08e8431223f17b42f986a2a23b023c0da511b8ace1b821e9c3d307a21a8a7edc08b057e3f6a88cc56108fd445e21f85e500f644567e58258a0530c848148fd104ad444e1e683fea05b40b414551118cc21bda887c2cd020a0eac17f510d8ade07b2885c21120963f2c12b510986da04ca883c48f0fe1441603681dd01c5440e01d844308e601dc880d02b013943fe33586f6a1fb11cc25d50fb874e0e4a87cc5bf0ba943de32b863ea1670af410a808b00ce3fec3b490b2a11b01b484650f585823fea879c35d038a05ea878c1e11ed5005e3af8016a1df19c4876c5c50c8143ae1dd8414a1d3196407150e78c9a1e643b750e583da0274871c7270eb543861e68402a1a312a486850df86820ce435150dd856e178c86dc6770c993dae16d8f6aa1b316fc32050d78e7e1ca286ac5c50c01434e7e38134a1a31bd485e50cf88e60272866c03b00e9432e01a8244a193051c7e8825ea18f051c7ba8016a18b0f1c1ff50c3806a1002860c6a50dc142fe27a814c9fab1fc47ea505b8fe2416a85ec2db0ce142ee0c9813ea1731f9432750b7878e10c285ac295016542ce12b90b1863a0e4a857c4ef0bba10c2856c71d00f140b68168774a1570c6411b50a98776105a853c6cb0ded429625380e28efb0ad43be8286a1471bd416d839aa12b13e4844c7d50d1941ee08981bb0e521cac7f8875f028a07ac18e906f873e0e4a822c09b208a1ca2833c71d00f9418e1e38402a0bf06ac37043cd879a0f2c3515055838e1fc2826c0751f9a3f82822c71d00e9410e3f785aaa083131c1ed84e0a05b1da47e047939ffa1e4a1a6cfc10ed63dd47f04345868a1a6c1a6473380de1cca7fbc49d20811d160438744848f019c1234feb81d23faa7f4c0f921111c3e249870e8e0701a4381481f837a3fa2142c08b0509206e079906e9033123c821481785724112408c08d20f520261619066900f12547fb473d821a1cf2402c087205920060de90948ffb06f482a47fb891a417a3fcc08720c501e6031807880eb018c03a407b80c601ea03bc06300ed01f6031807c82f702240bd425780ce095a04fc087013d0a1e045828682fb02240be41818112060220cc0690831105e03484168137021c04d4457811a115a20ac06908291076034841c883701a420d417f811205fa12dc06704b5097e033825e84b3019c12c425d80ce09720a6c0650299051e0328146829301940a4414b80ca052a0a2c06502891156046845488b3023422c409d810e0272145c08b0515116e046845a8513022c14447f5902220123e9c8110fa51e3e408878e8f6b206c3da470790121c1a39fc8090e7d1fc640b904c8e03205c38047ad902e1fd23cdc8170f591e263cd87888fdf1fc43f747d58fe21f523e5c7f10f951c2640f87088f331e643fe47e78f321f9a3e0c7990f811f963f287fa8fe71f943f947658fca1d923f1c7f90fc51d7e3fc875e8e0b2064382479d90321e723b1c8190ec51a36403868c8e13200434640178e12005a383c707002d1c1638280168e031c0400b509d81de018c84e50a186ba071415f83809f83019c7e04fe1822601947f0509b8376426a80ac06f20293e2e0498f8a88d3025423440b3811e02ca2ebc6a70bad3d4e0378f5284cb01bc132426d80de09b2134c06f04d1099e037826684d701bc135429381260a4a7abc0931ead10ae038842a82b701b40ad40b1811e02c2057c08f015d176e35385da8bb31a9c2ec44ed8d52)) (q (ReplayFast.packedGroup 6 0x81c0d94e9d812a02442ac8e9c9d6f47444824e9d899a154a73ac08f01260aba727ce51064239d474e819d1c9d394604780911d6e39dc0ce8e509cf344fc1574e53811e024c0488e531d72067473c5149892645228e2c2af1d7b006c01682449d0b025404990f69cbb188c30d88729caf023c0488e5d1cad1c5635987149cbb4714742819b1cb9395e72b8ebc8e2b0c9436c87151029472e8e591cf23af0d9441cc3611071475601d807720561fe2445c3611115474e0ff83b2a3a30d8445e51cf9cfa472c41f51cd91ba0d9c44851cb811e02440ae815f035d47260978890a38f195c3414e7d86de224272bce7d033a395a8e2c195032e39028e1c2d10442099a8e0d047237f3f340a251bd859641e252ac05901651a2e5308a5507ba291a344c6890d1613e2114c22704521a8a8ddc08b056a1cda83cc21904cd116e24983c3083a41e422d51b98b66168a8dbc06704221c028dac105075a0bfa8d9c5eb083546c60898c08a35f023424a87f0a35b0b0c0e68ffa9b7f03ac07a8dbea35703fc15280b2a35307640c551a7820a46960e980e2a34704148d0c1d501c5467e253842ea33b0b24151919b84360a4a8ccc3ab0725465e310861b18e924ce30786150c1231ba40ec81d101524768cb891d07be24ca8cbc3e107b624a289ac46f08da390a809d135082914fe809853ea32b129c37b519381fa39227a6c48d087a3d3420d5191807611bc04e518f8a7611528c6c5f704d9462e0e1811302f5462682784baa30b40ac04d518381260b4c07150bd85ae09927f9c10b022638ca7f7c125072d3ebe382871a981301947f74bb780be00da59fc6d10d452b9e15a8213052e0a1a56bc49b0bc2105a56ac67905dd2aee0eb811f02b52ad62818a93894a10ba203c49f080d26f60de8ff3029526be0ec82d3072526962d587eb0f8a10dc272430781fe02ca180c307019a0c024d1c37f1f5d26562b480ad036d262e4c58995142e187c5ac49958c52186c508498b96c6260e50a862316ad068e36086c70346260c1b2836106c6262c4ca85331332460c54c499586c20d941af868f131e264c582498b8d821b1c0d1898306be0d941b0836313461b14361868f13162c044c78ad10aea0dfc8078821104a1f143ec87ef0dc2159c2b4855d15fe2bf456b8b0293170d8c1b0836506ae262c4d7898093170d5c1af836506c20d8c4d19183133a26544c5857506fe403c41287ef167e0be44cf861312e9268e5878aa32306268a4c1c1a30d8e1b045498ab506de0db44d28983137a460c55d4ab58d8214cc57c898315dd2aae166839c934b2a4c0d186c70d820dbc4d291830a6626ca4d2c53315a9260e549835703461b1c3608aab06de0db44d28983135f07fc1d983b7059a0e7406581d903ba06c40d781770ad2013c05949a595560dbc54983570d86068c55a86c70d8a1b048c189af0aea26941db83b103ca0dcc8c249a5934a0be417889b912ee09ac322824f1e063c14570c4a91eb52aae54983570d86068c55a86c515d62aac570898d06e22a345db8ae707612ede4c68371151a15d41b9900f104a1fbc5738b3fa3120eda573c2f915ea184c5004ae18aea07fc1d98373201e208441287c50fb21fbc5704aab8d1e1b82549c6c70d8a1b043478a9315560dac1b3898d15d62b3c1bd853315de15d48078821104a1f143ec87ef0dc22b862b385690aba2ba45738ad715d92aae36081a315262b8c555853317512aae1b789a90d8e2da418586c5174a1b0c55a86ab0d1e15d455586e9104220943e287d90fde2b843704aab8d8a2e942ba86ab0d2e1a3c321863b0dc2114c2b3855d17462e9c2628f470fb61f4c55587f495c3159c2b4855d17462e845d38ad7898a13847a3846d0b552ab68c385750f8626b67a786e89327158c37041a38d82264c4d68a9302561b1c362868f03462bac5678ae306f60dac4c6813b0dc22ba42b18adb15dd068e3608993135a2a4c0d1812b0d8e1b14355868f06de0d9c4d48b69174a04ec1858ba30dc213142ae8563174e2ea42b791870f863d3c3e787090dd22aae2f384f895272ecc1b38af8935b264c0d1812b0d8a1b041ab89ad03fe04ec1db85330a6a2a4c17c8aab155a2b548c58af906da2aea56acaef06da2ac2556caad06da2baa555cae906da2aaa549cad5152618445de8bb723162ee256acc0d0c222f1a549cbe517b2462c5fb49ad86ae264c09586c50d822a4c1b789af137a14cc4d9918b0a5e26b2549c357132604ac36286c115f22bac2978ae9231614cc57749938a5e0d841b2812b0d8e1b143608a93134626544c5899306fe2b6c29989989527068c8c6835706c60d8409586c70d8a1b040ff83b3076e0dcc166839d01be07842998a9305f2464459f8ad515c22b6c56b4b3f8d821b141b0836306e62cfc549ca99152a2a4c56d8aa2967f0b341b986c70d8a1b0436182f9217a09ac6048b3f0c26282a604d191231e30228c8cb510c26283a8c7cadb16ca184c50c4c0996722cbc59a8a090aea30228c6c36106ca0d7c09586c70d8a1b04568898f161e2c041bf813b15fe2b6c2998b04a3172b6c2ba918706e61f141d987eb231307942d65187898a138a604c24f0c8a3c3a56dc4c51811068e36386c50d821b0c56d81a2a30b15d480785ad169f1fbc4124adb86c20d940958b61167a267456d813b06fe2ccc2628533169e) (ReplayFast.packedGroup 6 0x1b82919c6cf243948c635686e89c570c8416189bc905b12d4257843b00d601c4714882d00de38040368dd3095612dc06d80d700c205b40b98dcb1bca042c0de923109de168c37192330e161ce419087991c3a1bd43278e2aa46701bc038806b1c020b141618e2b0dea3872918c06b00e201b46e981bd021601bc70080d901ae302416282c3056e38ac70e8e0f0dea0e9c1cc482d80d601c467a808d011220b47128ddd0a9648a2917c0ad090d489e3649226a45b0f0c22a51b1838646c2914c0d7004a3d640c65221827e05da89bc5590dc1435e04e90d7026941fe4938e14926f01c4035843b1c292446038806b0876372a430c015000a41fa421c07100da01ac21d8dd28d8b210c89b891101b6035c291859d24421b144308869126a48743128954926b21a430c895690c312d42579229126e21849138619126948a63528f94a443210c89b891101b6035c29185a2a4331b0436e5137a26e14d490c513786ae210c36e86c30d8a244489b922f00de1794781521f88d6101289bc53512553e9e020807707ca1e7438d4ee9898a3e9a6fac2f9076d26b644c894586c2237a424c84910c5249e21e84431e51245e36383530db92446038806b0876111c714490ba0961c6412a87f091a30eec89b48c786ce231a456d04905d5212649e824f11951b1606d80d70d8a2122435c79d07c5212636085a2908737d4038806f0a6a14bc291884306ae1b6c1aa886b1092234490f8603115a190c4a689450d7248a2456c6bf00e201bc3018643115a246c1b388be915b48a4488836711592346038806f11a2233446b88d30d6e180c2d58643135a1fa2424c5dd2441210e291852f0a6a460472988431dd2234a421cdf51ca6460406b80db0a46168c29a80d9245e210c1cd8f251092242c35e84112461242e498837b1215212648b837b12d5210e06b8df501b6148c2d1922f0a5e14d436e86ab0d8648b491888430822255c49e85ab0fd60ecc3e281ff230e212409788b2908714bc29a891f124e16ac3f583b30f8a07fc8c38843025e2262918c94d128a25242d587e91e9e1784374522d86e648c49198411129a48b44a2523392d648b44ab5231926248b4493522f80e23cca916c6ab2457410c37652298dd2410e8218824a44f01c4037865d0c054896038806f087e09e4784485990b20d9c42748af85460bfa442c36111c921fe457887f045e08cc44252238aba1b8277bc8f306c222b246cc36111b13b9e13a82711dcd37d636086dd0a4614bc29a86c101b20324038806f00d60d5c1aa886b1bea4884301865d060a38141408ef6a44348844958957127a252446984c50d7e16ac3f587ed0f8a1f4c270843709f1488691086191245488630c8927123e16ac26287ed0fa63e9c90cc90b06ce22626fac86b1bea487c1278ee9919223444669219119537d606c80c900e201bc0358019004e180c90e865d048a0c141398ee9050237d290fc91706ce22ca90ec07100de486a435c07100de21a4432885d10c613142d587eb0fda1f143e98f831f4e0f7c437886b243716f43005219898a3e9c2d587cf0fd1485e037806d071a0d12839c71f0f4e10f48395141837e450290ac2b7048d1c0e3818258a4271a74350822aa42315740db520f897242b685687baa41b1e7c3d8520b9ee610aa904c4a70855481e33385c50bf5481623c9203879211a2900c6cd0df147fe15d80eb1ff547f67d98264a0af07341639056a3f7070c089814ca3f301940e58736a3ef0f5c35151f58a96167a8f9c2bd04bd47c602e84eb0809143e091850f02b545fe0d3917ea3df07240a651ed81f6020a72cce590c9947ae1b38af4a3d306cc89c8119072d479e0528482915f479c435822f115d479e11a8231109d479632e91e38d921bda8f0c6d30d45477e2b185b4a3bb1b341c686faa3b7074c8c1448588c212128e8c5bd0ba945ee2eb85d500be45ea88ac5bf051a18f2876c5710a7942461f483f7006d23fe00e9090916f025404990ec90e7220444881b5116e3a0c36e887311fe25a4309887690e721cc4b2861712dd23fe314860f10e122de4408891012a024c45b86c311fe445443b861f21b2258288ac0950126186c31490d910d923fe04a809312de21cc31190d912bd22de47f8881112222dc47f91150c520d844285115836a1b748e888ff9102224447f911510ad47660da91cf9d061b7288ac62b0c52238c29a89049107445403c48819102473c44151d78f9e13ea741c09501261a5c32047918d921e4273dc095012215742a84e538d861b72727c02d04c922061b1888091571a343e584e0914315a4241488b8caa1a0241fce831cf6065c71f41b5a3960d5c75b91d9107e06d4440c361110106d644581b51073023c00d8093005a091415741b59cfa034c0168265075a0e9c04780910d4e1b840da81af1c9e20e20dac12b23ae1acc0da855d0db220343e2836111423e5c45548b786c222da727ce531cae0d747274e7d811e024c1564891811e024c17c82ac907f0d5c75b88c523b2220c4488e7d107d224673a822d23b604ac448830b06361e2440a8f4aa3b7023c0498091035e0eb415651d986c6473a0dac08f0122159c09d81b49d73023c0488eb8a39f0db44484e818ca239663f287369c9f023c0488e4f1cad394e0498e531cb2065c0cd8e809cb3394c04780931c76065472c4eb98ac6))) (q (q (ReplayFast.packedGroup 6 0x180e38b86e88957010c4ac42518956180c49b8dcb1d8a3b2421d82508e0f07c41b581ec84a305cc085843300de01ac0308029003221a404380431c5a38146f38493078606f40ce80e90e0e11ac1ff84df0a5214bc09a8e0f0e761d04380825110011c1e0218087021606f4074870712b521a6219806b1b8a21a44884ec9803210cc76280291d920ffc2748f2e9d933b1423b8f2e8e0f1ca43938ff11d92051c061840d0e0d3cbe21989111d893c762a5818c9e2706f407a8c089de308fc2ec4ec98e863b243984ecb863a26ba707c10b18121fc4277873b1c1d3b2620781469d8b372c7624e95808639ce0ce80e91d91383e09a84df0a6d20ce4318833025e213a49bc06b1b9624dc70c4e0b88d60ffa383c043010e042c0de895b01d21ca43928ff10e0e1fc4128814490d300a400c847d10d1372e21f84aa8ecf072c27a8146895712ac0388767088e3cc26e4c4e90dc11d9e0b987669b87072c0a249a586d20baa416c445088e3cfa413c4df07fd1d9e2558767104d20a61b582e8904f01c42238ede8ecf37243b384ab0c0610cc038806f00da370c7848eb31e3a400c13a82b71052372a3b3cdc30ece3724255860300e201bc0368f311e123acc0858827073e0e9c4d2901c904f04ac03680711d66042c077803d08660364064802900320bfc4ca8445244a3cfc03a83ff0e36137c86947679b9212ac30180ef025610cc038806f00da01ac41381771c16370c7848eb31d961d9c1cf83a720363cf23b3c06d00e23acc0378f09007a036406b80610ece1c646e58741058620b4400476780da01c4759806f1e1203bc06c80d70192412c77882ff0552467414a8e731e26026c3b3907b1e79382e01280d70315372e0de810b01de00f403087190e361c7c3a087f11f8e1d7c3fe813503da13bc26f85a70ae61b1429b4dc98c06035c0388025032606546e1818b1d95370e22384aa90d313a41ff482f8ab6120a416d0b11e7912b60388019004e44fc6bb44ab80e201ac3018e1510d205cc6f284ab1c4e169c035807100da374c0de810b028e3fc43ae8cf501ae032407b81ed032606740ca8dc31bba44cc37044ab80d601c40368dd30c06385443481731bca06f408581471fe21d7471380f7095a07b40c9819d0956370a256c5a9105912ae07b806b00e201b46e981bd0216051c3a487811eea01bc70080c900c2006405784ab1c16372415284b5095a383c41782b7018912ae07b806b00e201b46e981bd0216051c7f8875d00de380406b802501160af460484ab03da062c0ca8ddc9b93032400c80af052a01bc038806b1c0237241528df31c1e09bc15b80f505d5256e0ce895a9b93032400c82a7015d371e04582150e09256e074809c92af1b4c1a74955805200642af895490d321a4294886900d601c467a8f5512ad25660ce90e492af10cc014801907fe3b1249ac04301d2435a434c06b00e238540b98de5086600a400c8e2712ae16a443486db0a5e3b14201921d126921a603580711c4e38540b98de512ae16a44ad862d10d1255e038806b09de036c06b8e290d8a20b42d1895b0c4e256430a922712ad180e038806b0c06371c74a8dc902da372a6e4c06b086e372274acdc70c0601c40358e949d8b01c40358e979c4638842208e269b9305b46e44e95a4863852711c43b1c45371e2228dc69b9b0a7c04f4dc7887e180c0388f2902da3a524a7c57d0fce1d2a301c60302da371c4a7843f00d637326e3c43b129d1c3638684bc929f01c44a78e9700e201ac2238dca929f05b4301c07100d6180c27592451b8d180e21986032475244648886e08c0710cc488860300e200a400c84e907fe15842ad8477245249549298e911e623cbc762853b02ce253c2d48edaa4ab01ac014801909d20ffc488855b245211dc2b08e191b8e385c6ed853b02ce253c2d48de2a4a710cc014801909d20ffc2b48025087a04fc74952518d621b62920c71309c148fe0788275056e1fc46048719000601d2919c215048d3fe615e8ff8a21709c488549558ac20ffa488c02900321aa435384028c072554488806b0c0605b470d46039222180c4aa806b0b6205b467786e092030d8448049559222255422183d900e248fa4aac603122210cc0388029003225542d8816d0a5248cc920495580e225540b68f3292ab10f44aa523b80520064919d15f080525560b68f388c07180c362895b12aa18544ab4955a476180c48892330d8a01ac4aa816d248710dc709495592b610cc27589550a6d48ce362843300e200a400c816d248613ac29b92330805493e1388eeea47f05b491f49558c2a255291dc911247601c4035816d247148ee488816d247526961908f3c922301c403589111b96111c74b4911887e24424aac62112ae48cc4aa491180d624446e6460380d6169c4168603134a3732926c7a70f4a3dd47fd800b028d26962d3860300e201ac4d2816d1c29492e12788749c4710dc71149a582da10cc0358603105a01bc6fd86c50052006421b85e51c2613ac29b84032466269449e52498b7a175a7f5c0891fd5491e1619068a47b22e41b7884a8c0748f40b6843f105a01c474b45ff8c061a5c2ff5245887e3a42921c445248310fc794523f9e6210e621c8f2ca47b20b421f923b80e23cc2416c07100d610ec4169239888e385286bc19d21ad48de3a08144905b111c416523588fa) (ReplayFast.packedGroup 6 0xf4c218532785b247f2992c5d52647017c11f5321819e168a7a8cf510db145563589154a63b038416a931ca63f12a42ce531da256167437e531b89aa4ada967c821259d459e8b3853ca63313543515169a2d23e0a98bc3db095e4c567ce90208f8f1f6c3e39020a59f1adc2ba92cea6270d5c90c53118aea4a42987d0910ba94c361ed8f82a6171fbc92953058b7a4c12984c6610cfd4c0e3679302a5774aec983c2d904c94c1621092baa60710843004f879f0e1b624abc15712ad490600f803507fd2cfe35385bd167d30be92086d8947728ec30b8c2e953b185c54e5301a3da05da97fc4290bfd2e7635686b30d5e2e7297ec4b3096a2c4297dd0270ade459a97cc4a109464b1a97bc6270c222d7a97ac2c901fe0c0a979d2f30c4e18a450252f3942a18b458f52f18c52185c5ae52ef89523d9a976c0cf0b394476048911ca5d703840678302a5d312a437c4fc9826a3f240f652e78ade459c7a352d182764b42972c6010bfa4b8e2538428a5c33dc411f52df80aa02ba654c57119514b761bd900e93eb08d411989f4a5b708d411989faa4ab159c92a52d9895e16aa4f9c23513e54b5e2bd8caca5ab08c450c52d38d9e1a8a778c22f14e5263e1188a0e930b26144c749ef846a08cc4f7498f9de2263a4c2c36706de26127d5c5691f5526261b78988958f0db45634a9d96120da454e52d183fe06da967d2c10dd14b36185880322c54b2e34786910bf54b2627a8e4a93fb08cc4fe52938d864a4a944c5750dd140d681a86868fab1fbc3ea87cb0d6e13142ba9288a58f1b0437b498586da26124c7c98106d2263a8fbc3d523ed4b1692485ff0d0a42c43ff43d7806a00841eb4ef186d63bc2961c55721813bc61b88a8e87af0f5c1e48ef0a583190c33f52bf8c861a0295ec3e11f054aee36785faa57320dc41ec36f06c220f241bc83706ca223a95bc6cb0d454986316861514f140ee930836f207526461b28990a56b186c3108b1ea4c7037c1cd4ca98aea32a25cfcb9f24c5454e3569152973f0d9c1b08b9ea567094449852b186ce2ebe1b08baea2cf1f648b3527f86c249fa100c20123d14abe1af8af2a55b4ab457b4b0595de0d7c58252ad86be2c32955c36117b52ec61b08bb097670d845d952a986ce2e9e1b08ba697e30d845f852a795da0d7c58152a586160c6a614c36718514a8e2b490c0a5431ae41bd86eaa53f07cc071499786ca265a94ec6c90c094a561eb9294a5370fc48e8529983ae047c0c6529787b2474294ac3c90ba94a3e2de928ea5270d5c36e52918d6a191437449e786de279a947c6c30bf54a361ab928b83f20eca876c5710aea3242263c4c721d94a2627084f9086a16aa943c4d70d451f5e26385410fae1382942c33d02ed32be2bd8caea507017c122505b81f2416a940c021048949fe1b38bb0a4fb0bdc1584ae995d20d841b38ba295d32ba41af8afe95f30d7c57c481d903a1b6293dc05f090d49e60e780e293670dbc4d9527786a20d1293ac251113149ce313907aa4cb26a49325271889e05da4cfcaf506ca267a937c6c10df549b608c813ea4d7073c106499993320dbc1b089b293332bbc1b28998908b21141b7889c93530d9c1b783611351266e578836513354996932926986d60d7c4c6526786be2802932c98f06ca2b8a931cafb06be2b92930c99106ca2b92907c0f3241d47a62b191e893471ae44d1512981d244a288bc279222d3f6e0e28fda895703a4255507381e641ca8ffc08723fd2b5607c8ad4a35b019c8d64aad8d6e2ab27a6c0f31e99201e0e58806870f0afc1c3512d893644b2814c2c32051448625391209fd312447f4470f81e61c3a79fc08f1e7d37360228dcc9b8f019c6e34e23887e388a242c55b090946ce24d91b2a32f18248cb50cf81da433a8d3c2cd234d46e60ea91b8a287010c8a1510381da440a142c2bf0509206607b8818902f03d440b481189262042402c03b1009489e1119226930f122c4c3493783b624da92fc1db1e39256e021895aa45f15a49174dbf81e236fa8c6c2d92319428e0f090a29003019440047f981ce1fe28f6c04f23d93d5e1688f56a4bb17ac176525ba15a206292cc4a905aa038a92bc4a50a06438a92ac13b09d9494e25985aaa48b0d9c1b088daa3bf081c8ef524384320992900c38d240148ee165826aa45300c400e8244a44f0cac1345225843209a2430c86104b547ce34f8600a16b03c417647039f9a01da176c8610e05079e3dd867905763fec25f84bb03ce11ac85a82eca26712a40f086f50b4144c610a91f2a1cb016c09f50d78c36183c5fe4cdb8d761ac435b8cdaa007187480150d38c3a18443138cd2a1631b442de85faa0f741ec3078629149941ee528861318ed41160818304989b2c6c626812f1391407636985130695406e8018c710c52292a801c62b0c4e29f2522c3e107be29127b5c6070c3a186c63b493398e224cc6364973807625ca79fc06b01f63daa797c0fb2261090e10d82429d9313342a7474581da12443a24ec58b9200da707cb591b970d846004987877a11b422a497381ce41124acc04d088217441f249378942152c2d04911922224dc4c08233130d24de1178231133524464b9897b046a25d21a1c5ff0bf60d0c367815a90d30b2c13348438112044c0e18fd88e7715a40db425180da09440358dcb1086375238bc6a71ea9)) (q (ReplayFast.packedGroup 6 0x4ac62ff934d1edd2a1631686151509061e0c392b0a3c3134c8f052ffa69a4bfa3bbc7770aa14d960709364a6d30b24167863ca6cf16fc9248655233a18f294fd29f22bd3c662df85d726c63c627e9c0dd1fa54a7e2b48567253e23ea9b2c0cf05fd0f5e353911b07ad433e02390ce87af1a9c37081ff07ad4c9634f821d26490f5e8ac83d6a53f16fc8bd929e91b307641cb43d78ad223ec1eb8139047e00d42e183ff0ba90f5e2ae856911f623640d7914d072e07641da919d07ad4536018914ca6c7017c2ea535d879200da558c36d15614d6e5a4836117dd4d6600587f0a6ab042c0a343d78b7e18f4320865907ae11a29a8c0ef03d50f561ea84688f071e0c1b38af8a67716fc78b52aba5560d6298bc0cb26754bde1a392ab82c60d3a8b7c157178e45bc93fc2d704cd386e35392228307060c0d881d10251236693f80571c36236411f85c30ba946c627a91b0a53f16fc8b5864104363d4270dce1b24ff23642ed527389ae04a2933c1850a9d48fe32a916aa4731b4490ece710d4547f65fc857517cd3b9e01e807697a731e430b8a52974706f460449bd937a37bc7738ee495ff2bfc1b08ba2965f2cbc1b08bd2a2730d2c892c1230d45376e6ed8f38a1db10ec91c44ff89fe14147b848d991b2016434380ff01663eb62b4915e9f331b4c9434f518c82196c1494f198b7e190481b85d69ce30c4c7384dbf80de03649ae4ab186c22ac24decdbf13793c5e7cc863c9ce30c5401b4e6785b2099a46cc8d91c370aa43434e178d5a3d42301c6ad0c053836033923e8b5f12bc2d74bb1a1da2ec26f1c3ff0b82175a46cc059015a23626edcf3b0dce3c8a6e8c361161d36fe13d826f1bf5236635385d70b82446c1ff489391260d9c46c4c99830604dc0f981ae99271b4c26b83150d4530a6614835f06ce2802614d35b140507de0fb8f990b7e307c2eb4c23978a0d845904c1fa33a1a1a521ca1706ce290a606d2ab166d2f760b581ae978f1b4c7d647878f0e2f72450c0ad11412ece8b8853683ef16fc0fb85d69763324c2bd8c98937b3bd47738e0c90b30c5c1e64815902a0d9c1af8af6902b2ec4586478786c22ce23c1cbb3161d1bae08d811d0d4507de93f85bf0baa07dc019823d0dd6159c2b4853507fd1bae860927e8dcb2ebc314935a8a7f159c0b981b6840307f494f41f79f32467411e828f012608040fb803700d601bc90e86c30da20d6442c83cba6b23bd413c8e0c83ef16fc7cc8093051a18dc15382010cce175411686430d4e0f2c29f85f523fa0f3419586dd0b7e190c7cc8093051a18dc116919d054e080433385d50d4e00a41f483ed079614fc2fa91fd079a0cec195833706120c741f783c707b208f41168193052a1bac0fb86e10aba1b942b685a1019606e40ed81d5010606bc095831b0f061e1c7a787cb09ca26f440a8a63246229924decf1b1e2e398c706843b100920566df82811c2e38546ed8e111ba20234034849302260ae438546e58a2a14da0fbc22d03260a542b181f7227206cc095831b06c21e0c3c48f4f102a1b948f48b2b0ada26f48928bc6937b26f451b4bc7a4621ba435b8be6937b303c3148c0c8dcb032c0ed80830dca3c6c7318e0d088e2012372cdbf137a0a044b98a37146a39c43728e66937b385c70a8e1b1c2237446f1808d092a01a427a82b913791bae9799351165a3c6c78c846f1cc514fe1f783cb07d20f1c01486010d561b0c36886cf24ce14dc2b181f7036e14fc2a6812b0ada4d546118bc68a7f499c014856303ee06dc0d9812b02f24d545e383610f061e247a788150dd21bac372853e978f0fa49338361178e303c3138c0c94770e5c0d7453f985214fc5f342019f320a9c11e8637051e0a342df867101be12a47b984a70baa0fa41f683cb07de2cac1008a3b22e214dc5b0c6c706a928ee353831714761a8a595c55d0a9928ee06f820103462cac1b38bb1147649cc60f4b2b96c22cac97b907a96c32d9c5b0861714313e662df86a70c82128c2ea83c91eb2488c2344c3d86c22152613c36111f123ce479857511d5246e1b3891a912722341af889298473e643744c1f987a307c60d8c23199a309a595cb4716a22c7c59a8b2b199b15c498b4a7794ee093c66653618d4e264a9aec06d01ae0e641a251e983ee038c05091e8a563136c2a74cb786ee2802357c6af196d49fe93392b124fe18a49ae52ad86c2302a933d361255a18a49338a02a6c32bd41af8b0aa6bf0d8451a535d86ce4d6e1b08a20a6b309dc1408dfaa6af17a4384535586c20c6c185836716d14d4e59584af163d4d465868b6305ce285a9a7c0a105ee0ab24fcc62313f14d3636785fca697182430d8b5ca69319e43865347878e10b29a2cb630c3a2c829a1c60b19b14d0631086230c36293a99fc2cd073529c63128a70a67b0db44fc453f8d6e15ec264853f0dd14cee06785a4a6733e341db5337884a17ea762c6cf0d46171c76243eb87d613b2967c7c5259d2076356881ca66b13149665153a01e454c41151d7a3ae202a614cc2916912b06560836d16714cce80c84b8a663187c52152cd8d664b3232ec65d0cfd4b561f083df18851f8e06287e30af9263e11a898e954702a439d49f3846627ca3fac30b0d7e1fd24fec9fd06da4b524fec9fd15454cbe1ab91d286ab0d5436e532d89421672852c07121494cae1ef8b10a653) (ReplayFast.packedGroup 6 0x7fc0bb8361025623ac56d88e4906720cc465881d06fe2392419c7d5119a20741bf88ea8fab1b5c36a85dd073e1aac36c8747898a203440588130f8a3d3c3e787ef0faa461c7c18fa9246213e42d585ad025e0eec0df849b01ee07ac3a384168fa3237c06d80d70646168c34c854f0aba0c9440143c580de01b493b43238646200c46f80d701b61674192868f24450c8e00b8ef71006237c193868f0646488c192c36106de20ea191c6ab0d921b3436c88130fde202c1cf83c506e61bc42d585ad01ee20cc128878b06160c8c1928c27049e17a40de807d0e3e1d7c1b781ea8bd301c40358e290bd638ba1e2c0d7004a0e5c0368e9f0d561b2436686d910261fbc40687c5073e0f142d585ad01ee094427e836111f2230442a88e5049e461c09884f180de01ac7038ec300ee065481843c584a214b44a2432790063bdc00b88df064e13c41e286c9184e1aac36686d9101a13d40e5856d0fa217a442588848bd30d842f447d18f8a461c3e8883386c223023e8c4df04a20e7c4198c3d049e1f42419c12b00da01ac9d48177049e07fc41943c58d920f1238ac2510a5a248a2f4c8eb0ade23ba27ec36111d513c640188df09e213f44a644f19dee15d42bb8802864f200c77b832709e215d42bbc361120d15ce036806b1282461c095812f02ee07fc42644f191be005c401832709e22334368894906a201c4037806d1d56179475144fd86c223ca278c94d06161c541bf88f2864f005c46f86c9064e0f164a4861710c90c9e36686c90dc6200c77b80170d5615dc2b7857309e2234c4a8830b24a21c54405878b064e0f14262884b12790f161cf82c30f9e094427e8709078a105c3d3879506c20e0a278c01710061aac27886d910161e2c3e784fd10920c2c19385e92599212635586d910161f3c27e88490bbe1c22424c6cd061a2302278cef70ade1b34364807100de01b426284f11d4a219c425884890cf01c4036806f1d4a1b34467824f10cd212e34791369007200c00b86c9109622ca187c30f0645212e30b884e9007005c77b88df1146036c06b85a3117e15d4401806f00e23c2c0368eb5103a3ccc1908351110d200e77b88df114622fc2ba80db01ae168c00b806f00da01ac4018e071d4e228c27986d7087e226445188bf0aea14b49cf889c90071aac2f288b30da2221c37984c510062272418c6430c05200e29692748de7207419091d724a1104e03683211d5d005e46f8ef7002e22e445186c50d8215d445f401791be036c06b892f2766252c4b88831002e167437786f308261b244b386cd11aa0c2c49f86ab10061aac347806f02da21d40979223109521d62628875230d200e49f84c500de009400c880323a6461c09f88758f863a3c2f387089063237c49793b312e21b3446a86c912ce252c49f839f00e201bc036924b1d4a14dc0a184330fa23bf2401c06d00d604ac097817703fe212a3e8c07100d601bc700816d02e63a2c769812f02621e3607781eb200e01da00bc92f2766237c4a5801712e21b3446a86c912ce24fc35584f50826177c18584c510061e3419344138d92259c366924b11a9005e46f892f2766252c77b89710a6e10cc36688d5127e131435586c912ce005c3e884fb028613e43f5830b0b5616b407b81e508261f0c41893570d5601bc746816d0e120ecc2f386f11e1d20c61cf806f00d604bc09881eb0eba21d438e824f00ee381a209c0f7098a0e7c037806b09c2461c09781eb0eba21d438e824f025b4e54703401786161314418839f00e201bc036806b00c21f148c3812f026204b442581ff10ea093c7858e071d4e3b5c2098143100603bc0f585bb002d25c646f892f2766252c49f84c51dee25c49d68537273f01c403593b510421f149cf84e0a76b1aac038806f00da1bb437483730c8617fc93b86d4a767237c77b86c50d824ec629a8251275d24be46f8ef704a224bc36286c10a564ebe4918575126124be128852d125d4eb64b885751295237e46f852124e9237e12883610a42237a9d5c6cb00e201b4269858f0a294ea6038806f1dfa13d478153a780de01b434f869706953ebe7d78078a74b13d480953a39f4645dc40653a18e3a01da9cfc3d908a14e761fa91d0a73717dc7335073891a41ca56ac2bb15a90e1e0e283869e7f078479f539986ce49a26e6c0eb1b99450e0749142830f15740c341e78efe079a485c06712153fde1638ff69c57019c715470b80ca1c2a926c06524994e5e0de9354a72b110c02080768ed71dac38f8075000a0962809d073087a3dd43fe80130006404a9c9c2f705e2038a337c6c90cde1be29c8c05d07fd162e2c585b4840b1984102538f859e468a9c6c391071e038a9c5c1e90b593e7e2b88f9ea4fb028493e5389812202542a953879ce23e629c2c15106954e0e34c869b02514e0607d80b2a6ff17041f785d48b1b15742c64de39bc6176a3a7c74f0e354df62fa86a2a6f707841cc458d9656154c2c681db01c54de63688600a43b1b44268921ca6ef159c8af53758b8608ec2eb523f8b7a45ec91f529f839e0e5a78bc1d3035d0f5e5dd8361162d07de94f83d711f616fc78b81f7263346743414cdb8c6e19fa369c6d326311abe66d86ae8f8f1f1c26353738cb64da4341537186be2a329b7c1db035d4db632a863ca50f1b3c943535d812a4d729b5c36117494d3606380d305fd)))) (q (q (q (ReplayFast.packedGroup 6 0x11ac2008dfea0b3025404986409bd7065c0f64dd7803600b4122809301220ddc48a889710b608cc6eb835d1bd538a636485c51c5137ce202845090bf22dc82c907d1be61834305853510bd37ce069801b005a37cc436507d92c2183443b505990e2034c00d802d1be7099c7008273048a37ca824c407090540b601a8033062d21d601984d9229621d42a650278126025486c4ebb8d4e3aea803d02b0ff13ad62228447087e36cc75a8db488bb117431d4fd7912222027e4d34b16aa183c5ab4fbda6562ca2787c10b0396051a785c02d0126006c0478e7911013bc62a58f669dc30ea48514ed781e603c46cf425b842209c412d4ed3894212a431d4ec9941e2d341188a989d87017c865840293eb27d47788ac48b0b161446c4ebb8552090275ac05f1d1d3a9e1088ea5856e0962750c47908093a7e0e4935498a703cc9ca4b218d4a1aa46298b21025e273274cc05320c53a3e35386a920c53a36502812f12f13a2e36f9080980f2d7c1b08c069cff1b7c34980d527121672433c0f910cd39de32b867e9cb720cc91d86809cab1714332863c9c9f1aa488d4e2f8a063dba714c6650bf536fe00f90c29a934e1c01b4cd989524e3a613c6cb0b321bea2fec6c90cca17f2187c24f061d14962028525080107be2d481ee95b7018c07882b50189231e45f827b118d2b663549136956f15c49184aa5821606f47e44a8b877a115c90683e492d7013c9c049418b8a4db249fc96b127e2502276c56709d927ee32a913a92e31b7c0d8496b833a25024b3c2c304b9210e2f2884292a7126c92e495181ce01e24a6d38d0df5252e4a58d49033a34024a5c19b032a340a4a2c9451c71252686a867091d3472447449459cee065c73f49419cb6065472a493f83363aea483c929120e29f45438607150524f653e8a17046a27ea497c22f04622d62494c929125e29ec3078a78927724ec56c822f154924ee1198231151524be304861b150124a630b86230c52334248dc05125c1241e4838cd50c26334a483c60d0c3e336247cc62519a923ce72780e2917f00fc45f48ef850201f246fc03f00ed235e01d809a91ab044c0a342918cd20a4431e422984520a4a469c4a10a96480a467c4a12405232e0de878c919314e40c648c7a0920ba245fc27b00e922ce1e18493082d226601d807690f30d8455b487583b6062a433c2bb1f7a2b52432ce411c6238cc71c902d1c75216601a803310b1218e0de907d0289217615a82ee90ab01442ea8244909b088416882649097040c16583049093127c1e784309087454420b8015801e0054123483b893a194a419c2d904d520c607888ad00f120ae2b785ac8e273e0c38992509007202c92847d5891612ea3e8c55d2181163e36586f70b1e1d3e25084688e8f17142fe446788ce153238ac05f26b91bce15b90b48dab03e4843468d83a63f5a344c06320b1181601e810d032a03bc2f4c17d0e9e01da2bbc46d12b113e61e7863d0b8a10c2278c49307861052265c10d037605f21e2c1cb217d0c8e2df863c84971564764412d81e201e2030cef701b6035c2d183c504960c8c45f925110163d3c80785750c060b1c93a882b10261fbc3e7880d0f8a1ac4037806b00c214b444e84c5230e3e0c80885ab09f613e410b81bd01ee12347fd870b0e3a1bcc096432389e2005c1e2824b06463bdc2bb85e924a2202c7a782510dae01c40378575201e180c1b9864309960e7c1bb92ab0d3e181447c457789e20f14125832301b6035c2d18ef702da05cc3448575106215da344c3230bd3235c1a8891a8aef0944037806d00d615d430185771d4e3b5c70385731d1915de038806d0bd617a47708eb51d3215ce0778801007a1c0a27ec71f00ed13c600b83c504963bdc928880b1e9e094435880db01ae168c038806d061615dc2ba900f25ba180c32184cb09e20c842f58eb489e301c4037806d1e163a9c2f384f30e11132e2ba86b100e201bc3a384cb10ba24ac30285bd0c4624a2265c07100de14b4431893d0c0a16f4311893a86473bdc928880b1e9e20343e2825101b6035c2d184cb09e20c8c498852d0ae513c677b80db01ae168c2bb925110163d3c038806f00da15d480786031e663c0c1b986430bca0d142ff88d28997036c06b85a31b7e231c77b925110163d3c48d832380de15d4191900e878b0f143628413920222e21e2cef727624eb2193c7a71eea051a191c4131e05092e27e88a2802f005c44942178216132c27d40178fa2036c46f80d70646168c19388031dee005c36b839f0d561b5429b8433078a1c5436c880b1e9e4ed436c88130fde202c3e7880d0fb21f14030894d1282254c43c9187098a40447a390270b5604c496684fb09f203dc0de83c3092605e427882170496210a1e2c6d50d561b441a883c506e620744a6894112d6241c2628573061a1f0c3e5868d0f9e177c344471591ae232c3ea88cc8dab1c5429680db01ae168c77b86d70d5601bc036806b2566094436c8603103a2494406880b10260b1c1b984c922aa1f643e787ef078a3a847a384fb09f216ac36a88c90bba0c843878e068fa30c8c41987d10a5a4aca3e8c8df06460c9c00b86d70fa21b54301806f00e2190c2ff47d190661f4406b806d00d600941a8818b03fe04ec0bb48338fa2237c06b8323064e200c77b801700da01ac012857710660d441e283730316) (ReplayFast.packedGroup 6 0x10cc3fa91ed105a216c2238cf290b70164747482d8876111c67a47f58cfe10cc36f86a70d5220b41fe87f5105f120c31b82ae905b111c67981751b491fd636f86a70d520ff402f84830792100a3e8c2c10c9d1dde36187478caa1d1a374cc09249a1b1600984148d6b1ad413c82731bdd1ad6772827f1bf5168691d884d1281146628c8ecd04f2377a28cc27f04e6378227fc37706f62dba1d0c5a10eee038a14dc125031505961d0829b02ca0e8414d8dec88b7280c4f78a3c874309f413f82731bf1059613b8de881b70dac1af89aa805f00bc2d890c0805f059487c802f0cfe195432c86430ada39dc29185a30b3607847c48ad91cee116c5b080db0d6a1ba441087c509fe312c62b83a11f0513fe35a86e910421f1427f928d182a304460b92bd182513fe35a86e9104a1fbc410938b09fd036e62780db188a0f8463644ff8d6a1ba441184ff0fa2272227fc5b90a3213fc3e889c489ff131427f45198fa2271a27fc7c509c20f8461f8b770fea2c4222dcc7918e61834529443798320d9c58e43a1a5aa31921aacbd72041059633f8659206a1a1c73b885b0a6614bc29185a30196078443b90c10ab64a341fe88fb115e436206dcc6718b231e462784c5259e1382017c687086e231421b802f09d24302017c67f0caa2ad4416843b087e00bc36d8e18805f19fc32a8ab5105a05940f0882f087e10ec70f8687206a10dc3628e050bca0c8406d8659005e468c6f386dd06aa0e841ab8b7482cb19fc32a8ab5105a10ec21f8687086e00bc32c903501b639dc35284ff01c6198c36280ff1c0a179428c84ef0a3a05942d0805f0a7223ec22d83fd08c238b228cd0350cfe196421b802f01b6038c73b8518905f20bc33f8655156a20b421f843b1ba920be33f8437005e196481a80db1cee077c283851901c5149e08987290e4a1cac7f8874d0ebe3f84829817a8a334c5c43885a2886f19fc32a8ab5105a388c33f8655156a20b40ba843708763cb227fc5270a32168a0b2c16511f63ed41ff823f1e3213fc230931682cb0ff420183c91ed220bc2d0402f803600bc8138165080520b6343882d10fa2316081889780a6020a43ec1751e521104798485b8a66148c2cd482d81b619fc32c90350d0e008c8d186551cee20b47138de50882388442d90c090e319fc32c868701b6149c2c386631eda03fc438887788c218cc43648719ed23c641fe486da2f60ff242dc0f709d216c442d86c51c4a3804245886d0b42166c89981df03b613bc70e8dd310123772416c0db0cfe196481a86870046468c32a8e770d4a20b42238edf01de1b8427485b10d8a3c2413c88710b4244cc0dc81df1e7a491c759487190b621b62ad83fd10bf23ec8ce90d890b711dc2a188ce8d8b46f447d86c504da1b1e00f803508051b1635286c70dba099c913801f21c1036e128867f0caa216c362851d01b6035c038806f1cee24ac86089550aae157c2b090f90b4a247c48e8f070bca3d0242dc6c50a3a39dc42d82511262248c2bd892490b74b0c362ce77002e1b142b68ef700e201b41288931275e15c428a84d31249008e01191cd00460d7c1b0889680473f5c011902710b621b4314895e90b739740114857a52e3e0a011c02301aa00bc015801b005a41642e2920b10a31484218477781aa034404a80910eed210615f870a8fbf1a6c34f85fa8b0743bc31f4085887e20b2011c0851d6e2d842c1802310b60d9c4284023a39e160c13c802282cb03540688e9d0a4e14642ce402381a603441c9802301aa031c479808f012214bc0b68173035e05949cc884082cb023c04881651cae39444a2835d11d1160e48b91d8853709e4140827f1dc50596047809301223afc72f819703363b3c0b28e86810b409c042858305351e4e34d91f28ca738dc2e88e428b07031c00d8bea864f168c2ab85528537258404988770c1a187c4b4894112dd02161938085116e217c329907d0bc21794371831d01a6023c00d8093005a024490c8267048a37a46fb8dd91b823824109829b0b0637f41c387930509160e371832f0dea373c2c18e068ca725a447e89170fbd0c9e04288b701a60344193896912da23f448b839912320ddc069801b005a099c43882451bfa09cc6f84327810a22dc42f85e5064e183443b80d301a200b448b839904ce21f442b8dd71bf90c9e06980d1005a25844b188f7122e0e6448a837704ce37f2042c8b710be3a0c04283270bca25a42f286dd036a194a3efc35f1231194e48c835f11f90c9e069802d04da03540688093012237dc6ec83270ce20e746fe8fd706ba2374462837b12110c9e04a80930c7d0216069802d04da025404986e3010a0c9c6fb8e031c12124c1e185e10582194c4ae87f721ee1e944b2861d082d021604283278bca25744b485e5064d0216042895d12d20c9e29a892d0c4a21c2042c0d3005a09b404291cb1b9d0216069802d04da02547018493011e37040488dd9012637dc371806901aa034404281130386160c70386f51bfa0afc1ae832709de1f7c2ce853903023f8c06280ed1c091f7e2d98e051bc203b40cb8fda864f02446ec81c30226025470187df08660c9c27847df812637dc0488dd91bfa0d74017801b11c6182c21b8961128e37fc28c84028b0702446ec81c3012a380c1e18493005e006c27a853b0b061f843ef87a50f5e105422a8433086e)) (q (ReplayFast.packedGroup 6 0x201468389310f761c744a3c27900f924c633988190976346424481db029d24b63548d551aea34144028193033a3474491c05d027d130608b86a70d520aa46ba805909821d5e1e48ea08983045c1548d7500b20a946b6808b1aaa018c02686df0d4e1aa434982f30ce635e424584c100ee000c01e8d1d027e069c0c980ad1a96154c7ed83fd122a10140dd8d730a620f1c49187570e7205f4160853b1afe44cc6be49239aee1eac3e0905d103217746be82672266248a260c48b0e321c8c3d087c1103212ec6be846b24ae24546bb905d0bba17941338d6a822f0bcc17c82950ce60f64020892d022e0aa46bd844300ee1c7439187bb09821f546bc44c1855201dc38c874d1af60a946b6804d0d520bcc33987ab0f8220646be84a11262251c235922f0156130425d813f24be169c2488d1d1a9635fc84d913306ba35ca498c5390a9624c46a5494788d2167c01a83b91aee2504133848d082e25162f28d6a926306ec35480770c0a1c6468e874d00aa04fc0c9817d0226057469a4117852a0be4179892d00820f6402686df0d5219cc24381171a2e341422182a310e201dc39187c1103234648ad84a90faa345423485390a9634040d981bb0c0a439467e47d588da1f5208bc04d052a20b40208931022e35ea498c0410d5201dc402871b0326067439390e5224634b2496c0411aaa359480b84431a06045e08b912292571b9c624492594260d8451849239afe35dc6b582c504f2254a48ac6a70d52007c8454183858a09e4397414f8d4e0bec3319077011e471208bd3a10e5101360a7816d009a045c0798daa822f053c08b8d3d009a1a9c9148d7103060094015866302ce357424481090066007435286a90ce636ac49184031b4a245422187190e461d043e087fd097e13bc2d385368307037c0a781170232353c35392291ae2013401882f3030607846d6804d004a00ac1798031029e045c35392291ae204646a78183234e35740778d3d0386042401989150e321c7c3a085150ece051c0cb8da709de343421882a5128114560e18f751fc61d7c0a3910d02f9060e69e868f0d2a0d246d182651b0609c41089028829f013403986a72452042434a86a50d260be428a81b9029e04a40e7817706b20c740c18d1d1a6a355401e8145123b03bc47ecf750e3e20b403b4183809a00fc01885150d2a1a4c0a7812903b21a3c17c86a5009a01cc0e7817706b20d3c18e81db0372042436f86a9121216d44748bb30866060c03b91bf1a8923a69cd867e8307145434a8693029e04a402681cf03b61b7c0c182fb0ce610cc4744515809a1a9c914803105e614540a8815f02c6047c1328d5d12e2353c6b88d251b060654138831912e9145608486a724520134012802b0cc624242448033003a1aa433988fd1af6347469a803d0a2a10cc48f80771aee1c6439187410f821d9c25d8d7d08d612842028d7908da35d228ac4890d4e1a3c35286a90d26100c6ba8443272a1c8c3e084bb097e11b42d38d790a6e128424f851491fb1a4c02680250056198c48484890d1e1a9435482fb0ce600fc48e8923105a23f433f8077094e1c8c28a87c120da14da491c04d007e12240398033003a1a9c35486730866247c03b87230f8212ec2358df2923b013408480250056198c48482fb1a8a247438c8741123e36d43b388fd1b71247e253867e923b013448ac82d11bd242607980ef11c735940b98daa8feb413c03b404d85f600740268083004a00ac348868f05e619fc3fa865f01c6238c226860091c700c480a814f0d1e1a54349817502d60d240ec81288feb1fd4179803104ce0be417d804d0d1e1a5447188ff02a205d41a548ff8d4a0d646d385e51b05238e33f801d010600cc25388508feb0bec00e804d0106113402686a724521fd40ba8d708feb0bec026801d01061a9c227817502c214840b588fd1b4a36b469e8da70ba213d4658404d99ee1aa4353804d11fe11ac00e803308061fd448482f905f624640a88ce1063a0424012802b0ce619fc66c8cf9091e072c0a2874b0f8212ec0768cdd015a059c471404d92120be448c815119c2019418e86a72452339c0848025005600c414a8cf3009a19fc2e88cd919f2072c0a287430e4e1d8c8918cdd054a33ac04582130e0a08e41dd827319ea4e6c67449098fea245448449198d4a0d64677491582da33ba484c2f905f619cc47e8cdf19ca03dc67c88190b521eec3de8ff10ebe0704084801d03da06544848d4f19de047c0418d3d0ece11346d349098d4a0d6418e8151100205d467048e98d4e48a4484803f11d1242607986a724520a5448480770e361c8c39387630f8224546b38d7d228609fc68c82a51b26084c8554915891e00cc00e86a70d52206425d846b0162101468184731ac124260798d1d1a3634bc13f925a91fb009401586950d263db40ef81db0251238e34a869311c607440e7812891ef406425d48f388de06746b148e38a620832417c67f0d4e1aa41fe882f08060f2447148e9807a3472471c6910dbe120c152864090ef3a34523482f8d521a9c1fe86df00be02ac417482d85f610cc3fa8877105a36cc6da843f112e33da46ed1c3237a0aba416c82d10ee1fd421986df0d4e1aa433f8cf71b663ad41fe885b105d21de222887690fb127440f48778fea20b467b4871806a008473c482d8fea05d46d547f58882) (ReplayFast.packedGroup 6 0xcbc196831d027e0a9408b803f009a0a5441688df0e321c6c3a08fdf0ec608dc885825b017e0b1413885dd04223f0411c8d390bca052c2e88d951b1e13bc6c684a7216d08de3548d3710023f8468f8d4d034e2572102c1a905f21a941ac820d065a081418e813f054a045c01f8d591aae09c47e08fdf0e3212b2106c20505f21a940d48359063a045c01f816302da08346af8d1b1a66072408581451eea1c7c416827f00f5083610681a90d4a0be40b182371a7e0afc0df80ef022e084c04586950d1e0d641a7806f027e00fc14a882d11be09fc38c871b0d121dc43b18489050a08e40a78d310ba2076c6a08d470eae12546a1423781de045c1068213035205b401f82950632349c15f882d11be09fc38c871b0ee21d8c80f8361046d0c66077811705f21a940d48359063a00fc47e8800841b0be435281a906b2058c0b68205063a04fc1528117007e34e46908d59123a2002102c173035107ce045884083531aa4026813f063206a4152808f022e0bec17982f9052a362c1098d25041a064c0d281f31a9e04340af82051b460a143a990f2840b34f46a78d8b0d1e1a54339839307320c741a586e31fc201bc8388749040a12243f287d11b5d083618c815f0d52013409f831903520a946c5808f022e0bec17c86731a4a34f4109808b00c60a546d589090982083493581b903aa074c6a78dad1b46123c15f87730509130603185a70b6636b424785e90e321edc260846b097917a66d681cb0216022c3a087f126aa1d9c15f82bd05824ea46d38da31b5e129c8d341a98352257218cc11704fe0c62260c6a70d52237c9ca843307fa369218ccd5d01de045c09f82a51b16084c01f82fb052a01d438d87230ec61f0411c82370bd213040c98319034e353c0dd836721390c6618c8d248bd319cc23585d11b4a1d5c6d48dab091612ec219843d10b6369a260ceb10ba23692256c82d00f504fe08b803f05f220b409f80f300ee1c643a084ad1a1a1a941ac816d063a33f40b981631a06200467f44ad827e03cc4168117045a0abc14a91d508de12b44168295100a04fc0798117007e01dc8ea8719045a0abc031804d098205b42f44661837a052a2f4c82d052a04fc07991d508de045c11682af19b634aa260c193010e06740b988f31296497c8d48d671abe123c0e686370fe20b1c6b444ad99b636a209fc82d022e08b4157804d0d520be414a84ad02ce130409f805d0bd2039c8ea880511321c6433091a911c6065c43b8d6091c721dc6a8466181ce021c0318db11aca19840df81971aa618dc92f8dbb1b720b1c24e87f090ef1a9c13f85d110e328f41b38a108bd31a9c688827f0ba228f41b5897a8983064c4028d16895b34b441682951a2e20140ce88e282f73f7c38c904a822f20b42f480f302f6130415188710d4e3af408b82f30ce621dc49689551a224e5439187c109761224247848d1a3212b48d1495590ee19fc0bd84c10d4e017c12282191a0e17a436f86a9054621c42028483004e03cc75e811705f60bcc251908d029e469c13c8cff0372491c687492d8d4e1aa4235892d1263017c202492d9a1201cc688804108da34548ad892d128246f49048d071a26085415e9116925b128c2288521128210c243bc5e902f613041518871022e013435482fb05f20a54496893108e620140c990e51a52066c6a8926b0a6221da498c0f323a924b607986a70d52017c496482f81ce47522f4c82d02f6345c2f484c08cc336dc2388db28bd300ec1518295128246f46c38d91042a0af413c828720c22542260cd7b02f6341401d882d01ce0be403b87230f820a54402819323aa11ac08b86a70d520bec339846f08e635e46ba83c9098210146bb805d091a347425f819b0b4e49ac6a544c1889220ba0bdc2a9126217a40bd84330886216c6ba417b8bd224c426082a9054a35b4045811705f60bcc3308193034a06a46a58d1d007a0434038808f00c619fc2538cd900ee453c84691a71afa1c640dc8d351ae6123c3a0874d0fe205ec1be81448cc317a4038893109820aa41528d6d0116023c08b8063009a1aa4179895d1a3a00f4330801f22b6129c66c939b229e35f46b580770372123c15e8fba8cc30bec05885e900e224c426082a9011e045c026867312aa19fc2478cd91af917a649884c10552045c039804d0d520bec3398d77087a19fc2f484510cc221dc68e895d80aa04fa43bc6a70d522c84626862310ed19861548d770ce60bcc17d804d022e1304498867f0bd235d41dd8041087a12341528d6d011e018c0c981a50352352c68e810d00ee3f6c38d8d731b8e074c3468d6b0cc241c22f4c43d091a0aa404786a70d5201643ab8d7912aa10147588029032606940d48cd91a9634746be810d007a14ec0e385e892ab1aa423580ad097604fc3dd8d1d0e3a3b9a3abc0590d4e1aa43ab4931855235ea260c2a901e635ea08bc2f305f2045c07780e71aaa405c6814117905a045c35386a905e60be414a84c11af636cc80b82a300be345c438892da43e4752260c117009a1aa414a84c1125a24c46b08d11100a064c0ce90e51a5124c615188710d4e1aa414a805f080a11ac49891d51a0524c6353805f048a086410780270d520a8c438840508d6013414a893121ca47546848d0719fa0af401e80770e321dc414349318d4e1aa4438840508d61b7c14a81930366))) (q (q (ReplayFast.packedGroup 6 0x1932008c1c900ca0c842f48ffb200a1da4008825e8bd3002c00690c8884b10942f4496f8cf2416a19ec8dd1c99084e04585f71c8a01a407280cf0196033406382131b7a04044e48e491c6a38f4246867b056a0a5c13e896f2001084e2fb8e4501ca00fc21f827f00f21c6439082130f0238f415a829705d619ec72442139c92084c24684911c8a17dc7264213820a38d472480e5019e032c3a087a1007e17740458cfd0426391421e8f4d0ff6258427780130e3e1d7c5b780bf057e0b047208e4d0bde17d419e8e3109ea0514725831d0dea428c2d1839f0e690cf619e815b024244925b7c063103e1fc471881bb037e38cc720833d1575084e0828e351c920394067803f00c6022c2fb8e4d0582111c40f87f112c238c40e08aa70bba08b438c87211fbe1fcc1098e390bee393413f84470cea18bc87186528427084c15e827104b12c867e58078869b040c6de81051c6a392407280cd164238e45b7834d04cd2dbe07281031b7a39240828e35164238e40668b731c8a2dbc1334b73820a38d40818dbd037a022c0318e4901ca033c065843d202613d446f84ef1c961c64391871d0fe21f044e282c11c82393486886f50ce641b42d14b6f81ca040c6de8e49020a38d45908e390446089401a80cf19fa0d3c218434d99fa122c246848f1c8e3914725834d10912c8604581bd057a09c4885881f248e0c7424784911c7e39047258e4d15c70e9c8514ad7856a0a5c83788c692d313bc27a896895ab10fc20d4aa78a26392a529c48f1eb90c9e0f086f50c6e0c9c2d24a47a1f638fa51ece3f1fca38da50ec3bd08ad2726035810301c5271e0df82b90fe1271604582bf1ff526961e68bb692e338fc1998e3092df06f44b6c1611c6125a60ad8e3092cb11341a78429019e020a4b1d0f125912586079807892bf03e433d84be92ab10f44a9c1711b79252e14b826f05d524fe1998e3e925b0cb471f491d9fc238ca48cc44b112d2426045923291ff38ec4d78e3282df05bc71f48fd82ea38fa479c0f9058a09d421e895291d3123472448e38bc609dc7fc876f0f32437446ec4911c91220e33b85e304ee0adc441800d21ce0962441c2b700ce091c800820f042a0a547c58e3a8307178c42d818290ef38d40af8e3090b70004006888290a30234245872e90871bd48dc484182e638fa41fd0691c6120b637185a29003470c71d47d184f638da3bec2bb01f21234034843b0efa1f4456a828104ee09f46de8e3f1c7238dc0b78fe51c6a39040df880115ae003c39c87992259200615d87a90fca44b23e8c7d1050209dc13e8dbd1c7e38e471b816f1fca38d41d18e408fa31df415d867901f226923bec2bb0ef61eb4896477382c638fa3a9c6f5073917a628584288a1b02840db450984fa1df2260c20506c60da457144ad927e20fa1a7c5090a021a8a1a6c50d0a223eca18ccf4b173509ce5b9837f175108de2ae9266840b0d9c1b68361154d053e0a78e9b08e239220a7c47308da391a09fc35d0515045e07990ad0fa9013601a82250bae1012024c117009201346728173022e33bc026c175009205c46ae4049822e0be4026831d123205ac17c86a5009a0c741ac8d25052a01246868117123219cc6d5813f02c234f209fd1430e5a1f043948ff1033a010c07486a506b21aa40de9397225213bc2d38537089a113c2198da71b4a123487e404985f21a94026831d06b2349408b891900d60bec15282a923da013c6c58d710116084c0248161089a113c69e83191b56369c6d28065037a042c6d180f7091a0eec15f8fd8809b079408b82f9052a04fc037820504e6246467b8ce101ee06f4026817719be0cb48a3810b100233c466e8743054a0aa47fe8ceb19ce084c0f982850912123c671814f03b633e2026c2f9022e09cc1028ce119ee246409f806f009a1a3c34a82fb05e605b41a48237069e2374133834d006a1224428842a869f098447442378d1e1a5410282f9022e09cc48c816d0692338467b813f00de013417d8cf5091a0d3411b813e869b06f407b86a9011e0a944ae81a719d6064c671808b02263f843858ff105821d7467d81ed21e216a467c427382d604fc1398175040a0d3442690151a7a35c469282af1b16083c032810b100201248f6808b0e86113422787051b4e0eec6d2434d827e09cc0ba820500de1a3c34a82fb05e60d2418c801f0456099a18cc175010614c4226844f0a4219fc6b88319069a36ac2d48dac869b1a9c69e8da71b4a36b427a9092863343c40f08e7e84e701441064205822e0584102423791ba08ae32a867e8353129c0d4420d8d4e41420d4d39b0bee00d4218413f822e04fc67481751b0504fe08b813f035208160b18cee8353058409fc13f022e0a540d4820519c233748a3816d19bd081609f81750353045c347869505f20a541a589191a1a34f48a3816b1a4904fe0f281170d1e1a5417c813f040a0d2c0d48918840b1a5434882a9054a08ac34786a505f20d641a7867f022e0aa41028071054a0134253814f03b208346708ceb19c609cc1a6420d80e2023c36f804f23da05a4225803712e20f3c23f8f2e840b339c0d4c44d23d904fe41682a9054a045c17c813f035209cc0ba8ce6835305d46708ceb19ee33d40de82bd01ee1234421413f8d1e1a443008695069623fc6b882731439045e10280ef03520be43528359041a) (ReplayFast.packedGroup 6 0x13d472581e103b60e167208e331fe60b0c190838491c739244048e35091a03dc809834c90133924246807b1c7205bc0e781d503a636f47198e4b1c8203cc27a8808918f3f3403e4577857a15da43dc07b1c72019c0dc8fe7011238cc0eb81d910f5060e13c82c5030521f603d8e390372077c0f08e31248e390243dc83f1c81106631b8e468283111c0a043ad81ea03c41aec9531c69056607888be81af07740ec891d1c6101ee1a680d700f6074471a80ef00c6077c72581dd1c820eb40dc80750e3a05644268e3b138a084e2478e4882b324fc03d40d780f6037406b80d119fa00fc0208e371c86086413382650da20cec0ac89a480f723f403d413f925a390203dce311b7a04fc03d4141891e1a2203dce3503a639040ea8e4b039e38cc1d680dd0282099c132807b0bba0c747268fe1093a0b1c3a488e30f2e1f94078887a828338d40e98e41039e38cc1d680df01ba035c06882211c760d7410081f912ee0dac510413f9b7a0eb407781411c9a01ec10c8e37007e01d438c8741027e06e40ec82131fe6051a0a0cdbd01de0eb40dc88dd028210640008003007e1c2c71b82bb058215de71e919d1c7510661d6814101de06e420c8075001646fa20cc063075a06e40778141209a3f9c71982c703b239021d6c8fd1b7a032c06e827f050238dc71f8e3d248641e4199832d1c6204fc71a83ad236a0c14151894080f74e6c72280dd04ca054c718807b09ea392c0f081d50aee38d203dc0dd04ca054c718831d04ce17740dc814b0e963dd43d5871f11fa36f421f807b000e106243dcff71c79088e27a841a8283190c18e80cb01ba0994426826b043238ec71b808b058215dc11181411b7915de71f8175027d0e16044870a844b003c71d841d0bba470a09fcdbd01de03741128e4d070a04fc13f8e37248646f461f831d0bba391421f89651c96076c7198fe10e963dd43d5871f00ee001c3fd8e48827f0e141128e4d1b7a03bc72081b901ba018c2bb831d0ffe38dc01f883304ca213403a85f7041e38ec38c871d1c8a0afc4e287710932392c0ed813f1c6515de1128e4d1b7a03bc0dc80df10f638dc01f904d00ea38cc38c871b03b61d043ce8e4b0296051427784f5002639142fb90e31092390c72385771c9121ee1128e4d1b7a03bc61f8e45087e259403e8e4b0e32076c3bfc74112390e161128e4d1b7a03bc72081b901be037471e82b907460a043bf831d070a3fd437187970f02450484c82ef052a19cc7ab86711c7617dc1ae8e451c6625940ed8e4a8eff36f41408e4107460ae407792431c6e00fc46382971c763d4c7a48e450bba18dc8a48e46844b36f40778e410372037443e82251c66076c72586e710f638f433b8281070a205c18e877f24861c7445f8e3690f736f407782251c66076c725849d10fa06e406e80d701a2018c67e887b04fe38dc71f8219248625948de831d066a0cac72285f10d46049c4d28e43208e47049ac871890f7392c24e887b063a1ffc71b8c4b903e3126426808b1c7521ee7208e4b0dce127432180ef03723fd43cb87e51fee177437e91bd10f6207c71b438581de0e8c1409097070930fe06e85f720f1259607784f50932404c724496385460c0a112c64312c60894110863c92c721f46de88dd11c7044c04481b901ba1cca43ec0dd1b7a02e416082c7057638ec7208e3d044207740ec8e311c66467471b803f04fe4134428c31d04c91c3e038802301c6460c16b82cd1c7638e44718e3c86870b1413c8489094a127c3288e4b1c92391c22380f310a215e425f422383a6078471a887d1c95050611185c9006a007c67e814112ca39120a0c01f010610cc1108e3b1c9a0b04045826104320b5c2e480310bba102424d814108361c3c71881dd06851c3e0b78e35037a493407b8e48828300c4277832f1c62050427a81e11c95050671b8e3109ea392c107802d004e038c2508e491c8e05041a6c8fd1b7905061e18069007e417438787a302821c12109c2211c76086471b802d004e0d342fb821312c639121a6c2211c76086471b84ef006a00b40138c191c8a13d472584a921e21bd41a691b9020d30662538430982f0b0472682b51c7a084c1a6432f83ba056a0f9c31d00e601a424680f303e61c6438e87a11fbe0cbc0b18e3110c238e419691c31c822fac71d4861887e09e42f2886083e710f407988ef00fa237c71e82791c6e38e410c87ff066607cc718432f891a36f407985dd11a2390c21e806908121fec82e841b001e001c0098e4709de01dc38c87230e821d347ef87c1065e058c71884f5182a392c0a184a10fe2305c25d84bf08d6169c4678e290a72152c2d18e3303c206041be8e40982f19ec33a8e3d1c9a2b8c7209127057e38e44b3c84d1c750cbe18e8c151c620ccc1978e391c8209e44b34c15828a06f4609c1731c6907ce07982cb0876008c037848d063a0cb419a832b04ce39042ee81c911a2390c0f98e3711be1c643d087410ff6004c0a241f3839233f44d2805f047e042415181f31c752fae0e489c497af04148464bb780de0cec35183cd0246134426e4a1d891628725d9c67b0fa92dde219844508560f1c7214b758bba39245b9c2d11c76022c1658e3d05b2393403282b301f2124433c8e58884b393433c849101f2177415980e109de10842128e3100ca07240088e3905a238ec8dd8b6f8fca)) (q (ReplayFast.packedGroup 6 0x2dc06081cb037a070c0ee8e4b1c6a38cc71e816f024a049c6de82831c7209d40a48431092e447c8c984f98e1e39320a4c7731c6204242778148892f077471e80b9006601ec67e84310bba447c12e8e4d0ede19e43e08799097e19442d3882c85070b5c14143818ee638c40848144867b1dcc7188109039205120eec7731c6204240ee82cf05960b341648e4d1c72390471d85e322623f143a4912685133f4489841dd8ee638c405c8109004a00ac03d80e3139203940828e491b7a38d40de81450e163dd4000871f03b90a0e015802500f6038c3b98e31006233f40e581bd0386392c71a8e330a9204940918266829b022c3b98e310172042401881c9029a38f41418e3905960a2438582e391ba39342fb826685130b2c142c03110a10a0e3b98e310392022c03280b906420a0c24484a5094e03147258e4d0f2a415a0c0c5f90ed905363b98e310392022c03280b9021200cc1428e47030238e41908289029a3fec2458e488513122425284a72376392c1718e4c830306047198127024a1dcc71881c900ca00c467e81230512038424484a5094e09b48dd8e4b1c9a0c74171c79720ad0a2667e81811c6604940938123050a391c0458033006210c4215887b09de10cc24b82891c9a0c748c64285830238cc0938125006600c467e849f050a38e40918431085613bc219875505131dcc71881c9017204248f787430e923dd47fe87970e3e0e048a08e3502de36f41458289000a0b8c03c4285893e0a0e3b98e31039202e40848033042a0c840a68775051505367f88769029a42bc89841818ee638c40e48373050604240bc8285030213e419e8e3904ee219227cc4a5093e392c29d8e46867b022c05c87731c620724032828302f20cf40628f7523761f94019803109f2393443d85dd21b521ee3b98e31039202e40848033006210c42778863a00a1d5618e826889f30b642fb8754867b1dcc019803109120cf48c685f7062a49cc218433d8912393424e84971c96391c27c863d0d3e3dfa142c7731c620724045806501721d447f18ff1018a0a1471c886305b20cf2431c4890ee638c401980310eaa20262fb833c8eab09b4218831d09de47ea142c7550f2e1de43a88769042a0c84142825705c64282403c77d1c911a3671c85f980f609dc13c8e3d139236f228ac8e91c89109e0aa8e48824717c42fc86a281730acc01880b904ca1a3472685151c8a02e4061810900f633f418e8315100e17742f786650cce109c7cc812309b638c42d28e4b078a1d2c3d5822308763922403c0b90566200601882668d1b02e4159803104ca0b1c3468e408e0700cc018918d0bee18cc18a87028a2b02e428a813f062a02e40198cfd058e0afc7268e3b0bee18d4381cf9918311a3649680b88a2b02e4159803104c9143e4038e30884f17bc9be40b99c720adc71e807b00560acc21389c91b7a0b0c7208025234e38d40718e49057a38ec1628e4d018602e4019803119fa3e2c31a82f70726459418a8f990dea0e143328e4b0246306471893a51c89109e71c8e49057a38ec15b8e3d058639041628e4d01720acc084807b19fa12a47258427073a1a341cc831d062a38d41cf83a70c6a16a489c834110c638c2213c2c50cd639321c2c6f10c6a1a8a1aec6f70d2e18ea1a1c1c114a5097e2f182c504f209643b787c10f320d0a0bdc5c90c8600d4018807b19fa05ec718815b0a1e109c36784211f664bfa0bdc49102aa1774032835d02f638e41108e3b01160b0433a8e5882f70d740aa820f005a01ec162825f0116023471d8e470592086c24f8e37139236f4138817b04b1097e162806509220554107807b1ff61da412f83211c7e390416690fa86bb00b401381cb037a07247258e351c8212948d3425583921c740328155138a38ec38c87a10016004c3f882c31c7223f46de91c30bba17dc3fd8e44849b07240328155000e093438c871d0f421d040a5814509de002c00981cf1c9a06a4722848d0ff627142ee8800849b05540eec44700ed001e0e4806502aa00040038003007e051471b874b1fe246f43d585dd0ff639142fb8e4d039f12441638ffa825b09d40964199a49a105206bc503085101ee1a6807b088e392203dce4902aa01ec71c80d7091e392c0cc8dbd04f221f20ccce4901ae122c723848f1c962024722844d1c5d035e1a68e4902aa01ec71c80d7011200040058e3303ae07647188e410e06449a06bc1cf1c6a39240aa80d700f638e40dc827910fa1cbc72582c31c8207740ec8e311c663fcc03e871f033214520e8c7c10971073e724815500f638e40dc81d1039e074c1c28e3082ab03cc07b835c81af17744048e4501ae36f42268154830718dc71d415582de38d44048e451c9201ec71c80df085610bc20383c707a213bc7238481011a44d40aa8e311c5639040ec81e11c661554725853b1881035e2ee88091c8a037c06b818308560f1c43d8e4281af01ec71c82c304aa093472088c701ad21ee724807b1c72019c0dc8041272a21ec38c824f0e821fc4044800b1c6605140eb8e3083072024722807b1c7206e42248e4304f2060c0208e4d0d121066045808d083238ea404c07b1c72202471881dd1c820b0c72481d11c6a03dc48e8dbd087a123449f827905d924fe03d85e51c712476404896c91c710d487548099c92123403d8e390372202471a80f711c6) (q (ReplayFast.packedGroup 6 0x39040e48ffb0f4a02dc56a8e44851304a405a8e4b05a238ec04580b9059638f41d687731c62019416b8e4103921ce43d982830fe21d64070810900f60e8c1448c08827f02d4725812905a238ec04580b9059638f41d687731c62019416b8e4103921ce43d982830fe21d640708109006201ec09f8e350746218c144c1c909de1cd42ce4283817638cc05b8e450a72152c4088e46827f04a41688e3b011602e41658e3d075a1dcc718806505ae39040e487390f66038405a8e4b017638cc05b8e45027e13bc2d982251ece391c29c8810827f04a41658e3d075a1dcc71882d71c8207241688e3b011602e4084803110c504a60948e49016e39143b98e31021200c447e8dbd087a20042ee841b0f4e3dd4132831d23de04fa094c34d0ee638c42778e49084e02e4084803102521ccc0e48e410062060a136c4a9108508962508ef0825302dc722843d016a392c05d8e33006601ec04680011c8e01dc250854b08d21c8c2ce846b0f82169c25c40b5806202d471c812905ae214405a8e3902520b5c3b98e31039602dc72284f5017638cc0938125017204240188cfd078a1d2c3d58427200a022c046800f1c76391c20e85dd04da18e419f86a283bb177413341299c8202dc72281090ee638c409483c50e961eac7f880b51c72072c27a80650172109c80289c5044904a605a8e39063a1dcc71881cb006209a45ba8264816b077471e80b71c8a0a0c72685eb05121dcc71881cb09ea02e403d8129016a17a4008831d05c504a62138128851302dc72287731c62042416482cd1c763904190828907890a0e3b98e31039602dc72284f501720424213828283bb1dcc71881cb016e391427a80b902120eb40ee8e4d0507106460441dd875a1dcc71881cb016e391427a80b90bd609dc00a41298ee638c405c81cb016e391427a8109181100568a88015083902ee05d8128829305d46de40bb8292393405d8e390ee638c40e18089016e391405c8109084e39242468e3f23621c2c725831d06422b8c72041299c7a0eb43b98e31038602e4044806503ba1ce43f380bb1c7204a471f83211c820c7414181491c9a01ec3a98e4b073a02dc72287731c6213d40e1807b0dc616041c983a91c6a16a472441dd8ee638c405d8e3902520c84720831d1c7a0a0c0a48e4d016e391403d84990ea6392a094ce3d075a07740944283875a052472680bb1c721dcc71880b71c8a0b6c720832111d204a20a4c0b71c8a0a1414180bb1c721dcc71882cd1c820c8421381488507109c14142e3948e3902141c0b71c8a0a0c142c8071c790a0e3b98e31017638e40a48e3f06423904141807b21f5052605b81491c890a0e05b8e4509361dcc71881c3011202e4084831d084e1c2a05dc03101760a0c1d688691c790a0e05d81dd00621d5409441dd816e145205dc03101760b5c0c1c92d04c9053637a93168293126c094c7731c6202240e180d7821202e438540bb9c8202dc72288e90ee602dc0bc80bb05b2109c2f785dd1c62070c0448e4500ca02e40848033003a0094015803100f633f439b8739018a1e5c3d58f75050a0f148fd8e4b09de12a4724843b082e0f0c72380d70dc6169426d923904c9035e1c3818281774e0c3ef85fb0d3a04a205bc8fd1b7a07742ee8149063a1dcc71880b900660094015814d1c720c847208e3f017602dc0e581bd0386392c71a8e33094a0ea44d791a71c7638f410a827504b23f7c38c807d0866035a05dc14d1c721dcc71881490642390405c81dd0bba02ec47e8dbd05060c7403d8e3f05c60e0687d8e3c85c71dcc71888fd1b7a02ec0ee85dd0172042401983ad04ea0b8c253876b1eea051c27784290866216c39742e3875a02ec3b98e3102920c8472088831c990a0e16682d31c7a38ec1d682751211053647e8dbd017607740a4831d0ee638c403280310bee405442682651c9a38f471d82d70cee0eb41408e41039205348dd83750f02217205dc34d017612240a4831d005600c403d8283019a0a0413c8e3d20e238e2141c265050502ee17180bb018212240ee85dd0ee638c405c8109006601f4219842909de051c7ba876b101238e2171c0730912052418e87731c621c647ef8e490916124424788411c8e393472582e31c720c8413c83811c8238fc5718106870307742ee81490ee638c4012807b06423fe472091831c7507760ee8e48867b01040aa81170976391c23591f4850709e471c41dd80660774218828302aa00cc0ee842b0ee638c40e5848f067a11346de433d806607742158433086213bc3b98e31017204240a38c091eea000427e41dd8ee638c405c81090912129424f8e4b1c8e39240e5808d02aa302472481550ee638c40328489094a392c0e580b9093e391c04687f10e3200cc277842d0892113472193951b7905260a484a51c961dcc7188489039639240aa81090172127c723808d0e1505267248033029210a40ee82838a06392a0eec1550066052421585dd0852135c27787731c6202e40848cfd0396123c80280890bd238cc71c81250245052621981491eea1c7c2268dbd050638e40ee8e3d075a23ba171ccfd09221c0c72641dd8062077416582e2850711346de81491eea1c7c3a48fc5086602e419e82831c7a02ec0ee4283886602e413c828300f10cf613a812d0507001412b414988661dcc718803300f633f419e8e410702) (ReplayFast.packedGroup 6 0xadc1d688fd1b7a09d43b980b71c82050472280710922122c7268e47012a43c20a0ce4901ae04fc71c82b711fa36f413a83ad087a12342f282ec827f050409f82d91c9a035c724867905ba23f46de86850502111c5274141827e0b6472680d71c9219e424882d11c76022c16b8e410566034c03783ad11fa36f4008807b08660a5c71b821905921df472281411c9604a42ee842104c6056c71881c916e5050647e8dbd00c600440e681410fe200e43db8246859323f46de828101ad0a5e01f827b00f21c643b88ae6827f392403780d705ba01ec01180e3027e23f46de844701ae19ec14082dd052e39142fb841f0d0a293a14bc5dd11fa36f422380d7075a1df472684a31c8e41743d5872311dd060e15a818281af035c71e41178082110c08b42858592258a141c2c9115d09b642687ff055d097e21e8960829f110c0a783bd12c2088e38c817b8f36115a06cc271042200fc4b082390eca1c8206bc8fd1b7a03642ee80d701b2008c03d85e30bca39347228155859e429206cc8fd1b7a05540378e3904f221bc0aa817b01b107ce01f8b2082f71b44038806f0f2601b41a58e4511fa36f40f98e4881b338fc0aa817b00e201bc2ff80d900f62b8c1d3839b23ca0c120bdc8fd1b7a01bc71c827900da109c72082c3016d055601188fd1b7a004403d8cfd04da055413c827f050a38e471b8e3f20e21ffc10c83351fca12241958427134a390c222817b11a239120bdce431c823934252849f083e392c37f8481029e24aa0aac26d1c9a008c47e8dbd00f60a0c0aa8e390bfe097c83b80e31c76109c166808b1ff239043b48fdf0e3201f447e8dbd088a390c92b88dd235a392a0aac28304da3934011807b20e205ec72287df1c9223f46de843f0046004467e8155044638dc3ff82190da22694721814900821eac391896082f7122400884a5093e108c20f8e491c96391c14b80391ee609840bd4297811a23f46de82cb00f63924223867502aa018c67e8961022e1c84391871d1c861fcc3e0862f103212ec2e78e3508d60ff4273812302be38c40e581cf1c820eac19b8392850723f46de828301af035c71c42899f66099a111c8fd1b7a10fc01f8489002201ec8a480791c8e1c6425087a11c96106c111897112d10a0e1368e4d11fa36f403d82c504be41dc71d84271ff23f7c38c82891c8a126c141428991fa36f45bb828884bf0b1447e8dbd0912109c1418e451c9219d412f82151c7646741088e36850710fc176426d804623f46de807b059e39240718155088e129c2518e451c8e41743d5872305060a148a4803f1c6e46f41368e38850b23f46de827904fe38e48de8e368507008c72488fd1b7a128c72384a71c8a41743d587230952392c223815504da38e42fa807711fa36f40088cfd0006010401f8e431c6e1ffc10c89a5063a0cec287426d91fa251c6de424d954e38c2123c037078e0f3c7218e4708821f520c1c29705d505be15d8ffa8293123421a90a8828707040e58876827f38f433d83ad04ce08641108e370a1238ea094d257088e140c72188490082391c06b8e3d050219ec08b40d7a476392405dce3f063a0ccc1968e31049a390205cc275075a419a05bce31039220fa05ac3a5147100c68d48e3280570b2c0c14015838246ba008c0b71c8a23a47248011002a38d2008c0b71c8a04a471c8955005600940088e4d016a392c66c8e3d006205bc6de85e50de500c60088e4d025238e405a8e4b004a00ac00a8e3502de33646de82751c7900560088e4d0832109c01887731c6202e40848ba2802302d472580bb084e00c405b8e450ee638c405c8109005601ec00a8e3d1c92004471a81bd202636f44e484a11c8e023460440118176005471e8e4900621dcc71881291c72109c05c80b71c8a17ac0088e41075604144aa8305236619cc5b787a8802b02dc72281291c7217ac21380310ee638c405c8277002a06f471a816f1b7a23cc72440bb806204a471c80b71c8a1dcc71880b9084e02ec72685eb002239041668284817700c40948e390ee638c405c810905b60b547208e3b03920c848414031884e02dc72287731c6213bc0948e39016a392c05d8e33021200c40de81c9028638d4720816f0b6609b46de82251c9a391c2f583c31c921fec3d38f75182a38fa018c1291c7202dc72282831c8200c416682d305b638f471d8e4d011608542f58277242900c62778031083204fc72640318ee638c40948e3901ae38fc18e82831c8202dc7228065017201ec7fd871d05c600c41c08275029100c60948e39017638cc3b98e3100ca02e40188909048e38ec1088f8b135e38dc8ce8295073e3efc71e42e3849e1044144c07d0699035e3b98e3109de02e408480d685071dcc71884ef025238e405c81090642035e06b8e4d08321c2a06bc0d70ee638c405c81090e1604fe05b8e45025238e42f58643016a392c05d8e33004a00ac03d808b011a22d471d8e470942152c07193170c724a7206bc1291c7202d472580bb1c6602dc722807b01c2035c045808d1c76391c16a854b1c9a169431c85eb253a22d206bc77301ae38c2094c0b51c961dcc7188065017201ec09480e105a20b5c1658e3b1c8238f404581c9075a1ce43d98283051238d409f84ef0b66167209fc2891c6a05bc6de813f0bba1dcc718806502520b2c71e83ad01720b4471d808b05ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc7401881811c7100c6724800b91d2391447e8dbd091e12447258e4d0bee04a2002c2190172033413388dd1c92393424685f71c89000e00580051c72000c006c92d11fa36f47db814e80071dcc7188003048e000c12687190f421dc400580051c72003406b8e3d00620cdc19f80bd1c8a048c71b8ae71c7608841588f8a824702e48c980cd0192031c0088cfd0432050c72181dd029102f605c91930ee638c40e58e4b038638cc47e8dbd19fa04a42a48122806302e400187731c62070c719800b000a38e400680d71c7a039406688fd1b7a004403d80311c762b5c51e4031a352080c4d74003800a38e400687731c6202e407288fd1b7a018c7f38003007e1c2c71b831d02810036008807b19fa02340448e471c660e5c2a286e0800b002c3b98e3111fa36f4008800d04ba38dc002871f0ebe38fc05e839f075238d40de9351103e064c0448030817b23f46de807b04ba38dc10880b901ca0334005800d000a1c647ef8257063a085471e8ad71c7609643b98e31017a26bc48581c31c650976006800b0ee638c405c80e511fa36f410a8e3d04ba0e7c002871f0e420a2c3af87811c6a0ba40de837126a1001600680b901ca23f46de8075049a0004002428b875238fa12ec2151c7a003400587731c6202e406688fd1b7a01ec05e8005039606f47258e352326093438c87231fbe1f0412e8e4511e6393437a839884bb02e43b98e31037a38d48c981cb1c96070c719800d019e032406388fd1b7a004467e854904ba0a2c721867b06790a2e02f83c7006e083c7b882590a22177485b425d81721dcc71881bd1c6a464c0e58e4b11fa36f422192571c85093605c87731c6206f471a91930396392c07288fd1b7a4e5403e8e4312aa495c7224005842a38f400687731c6202e407280cf11fa36f403187f11ff63f9c70687190ed20014277807d04b210cc20885dd085e391205ec7731c6202e407288fd1b7a022c04480bd1c7638cc765876c842b003400587731c6202e407288fd1b7a041471a81bd0eda38fc18e83a701ae022c04488fe81af1dcc71880b9020a38d40de8e4901ca033c47e8dbd00c61fc47f387190006010403e8c091c8610f427790e31c89003605c80cf019a031c2fc400b8ee638c405c80e511fa36f472081c90016035c71c400b8ee638c447e8dbd0172003471e81051c6a002c3ff8e371896084e47e8dbd0ffe053e13f8e36801b002c47e8dbd001a09ec13a814f1c6e086471c400d8172039447e8dbd0ee638c472081c9001a491c71c400d801623f46de800d007e38dc0a0c219017204fe0668264801b1dcc7188e41039223f46de8063017203947f3800b1c821dcc71880b9019a022c000800d1c7604fc71b821b029e050438c8fdf0426490c71c42138642095a0a7c0b9019a23f46de827504ca38e20a0c0b901ca23f403a8dbc827f002c3b98e311c8223f46de827b027e38e41908852827f3124005ce41027e38e40a782131c863924008808b1c7608840468e470172032438a8e3700160c743b98e310392039447e8dbd0282085471e42258b66089210ac1451f9a22fa109c14f0016000418e87731c62072405c80e511fa36f47248443237e01da0a7c7731c62072405c80e511fa36f403187f10e3239240a0814f1c7a44f4721414f8ee638c40e488fd1b7a02e407280c9018e004467e81411c7a38fc1958335028638dc01f827b088e1a220a1c2191349050647e80bb1b7904fe3b98e311c82072405c80e511fa36f406bc279248d02e60a08e450172035c25281431c95035e0a08e4511fa36f406b813f1c7209d405c814f1c620724720807b038638cc04880710396392c8788e4d1c9219e48c18e3b042a0adc1d6824d0e321c847ef87811ff20bac4a585dd052a38dc7da8430829f085472482130282391406b813f1c720adc47e8dbd04ea004403d815b063a093438c8fdf04ae097400285dd109242dc723814f1c85093610a8e490282391447e8dbd01ae04fc71c8275075a0a5c03e8e4308660f1c2144215842a390405c81411c8a01c403d824d1c62070c0e58e331c96024487884f8849b05042858e44842b02e40a08e450392073412640b99c92084c0a08e4501ae04fc71c82b711fa36f413a83ad0172390c02084430d12216c04685dd1c8e101c29088488173085471d80931c92084c0a08e4500e2035c09f8e39056e23f46de8275075a018c03d83c701723fec0468e47093e460c0718e4105aa393414585dd084a216c2198f6e851704fc71c85e3116902e610a8e3b012639240a08e4500e2035c03d80b9051610ac8c180e30852390416a8424851723f46de806301ae0eb409f8e39056e0504722849f1c8e09d42528e4b235e1dec72484a71c9a19e4177839f042a38ec03d828b1c820b2437191648593035c09f8e39056e0eb447e8dbd00c6084c0a08e45093e391c04687390f3239242538e4d0cf2193a145c0d7027e38e415b83ad11fa36f403181411c8a127c7238275094a392c8d7877b1c92129c7268679102e304c71f42159c92084c0a08e4501ae04fc71c82b711fa36f413a83ad00c601ec0458215121246ec7fd85dd0ef21f9438e82971c860f1c05c920908563934070867910ce0a2c327839f06ee42cc72040b991fa36f406b813f1c7210cc05c42978082110c4b04247837a38d2109ce490426392c06b813f1c72) (ReplayFast.packedGroup 6 0x1d962b8856f18b904fe09f80828ec70dbc1b690088eab04dc0d74753892225ba3a5c5c5069d1cde39b81ae8e9306bc0db855d11b11cde90881908e6b022c15a8ffa8e071c0c9ba90908e67128c901465b8d960f1c32d842a8e5f0fc487c470f820240fa385c4a308d11c0e2ea9075047a176a37fcf8112451bce07390cc8d1b1a3457846d5a56a4d1235ecf231e2a19e479346afa3860592346c35f160d0b0e5fe835f18650afe16182bf1de51a2e0ec829a8cbf267c1b0836f1371196e2cb91948ca70484197464f86fe403a31ccb3b06c22f82302c51b0a5a3dbc971869f0c7517f635986ad171103a60dd80e88bf706ec30245f98d6e4a2222fc45f10e917d60458ada8bd703c447745e989221b522a2c0dd0a89171e249922c8b2311b450e4445888e1112109c6910425163624688e28acb0a9497a41438d9e050a260c29509810fae2b283ea8b0b17142fe42918b920a422c0c0e7113115de17c82aa8a2b00ec4a844cb832a132a0ebc6d70a2906460eb819083cf03d40f345498c3a29c229fc13b0a7d15161c7931c8a2b1ab435745118c424982287cc5518c615d462f4509929e4d52241cf6f090513f607e8eb081af152c06b44fb80b63e82074c0e91bd513e628d917c8937070c46a402b855200aa24bc29911ad111601f827f12c1109e0e686e71d01107e32f841f2589109683f8f3084271a5c34f821288470b5c135441d8aea48aa20cc5671f350c3e35e830e87a70bf434343c59f0a49421d6c59322210e762b8922a87371b0c947921b24920b649214399898a1ac436c9011101a202c40987c50f9e1fbc8c38f8309f6085c2d5804b037a04cc07b873f213d0e4e04080a1020d0e1e4bc861313950e062c990fe869b163423280e30b2208da19fc66522750cf62df81f7066b0fc42ea43338b7a4b4a144c34906960b5c144425584aa1bea18dc36115710bb63c4831a85b7123425d42d5848240f412242d38a460d62162c44f07f90af625482db0dea0b140f081b305a60b5415e809126720d441ce42bd8dea12a415e82ed0a6202e2176c2ed0d2a0b5416d81e10dea0b140d982d3036e02442548333126e43bc8068fdd074e4e4c7ab8bc6857b434417686910d1e1a5416a82bd058a0b4c0db82db0dea06cc04884a9066a0ccc49b90ef201a3f740f083a727263d5c80e9378866b434404886f503c20b6c25493170a9643bc1ce8351076e4e4c7ab8f8b006a4b92199c1190b090cc61b08a3286530d8451742ed858a1b82174d2ad16c50b8e5e18361163d0b5616281b305a61bd40f082e305aa402a171c6f503c212a416a851f0b490b56038806f004e1bd40f082db0a960e741a883b7274e4de486882f91ea10b4e16d86f526f50b462469012859306f40f642c58aba158c89942bd8dea078416d90f101220e640d98eb90aba402a145c69f062a0c4c987425d87e2176a12ac3b30762336437c424d849a095452c425b87a610a212ccb1b04af2c441f08b1284ab1a2c12683db14950936522868a848f0d448e94239892a463a110c1190319085602a80b084270f4c216421189464812003c00721a60844310861519a108468698cd50b9e434c9a141dd8b9a02da0c0c59b03c21e420b7c6570df1053e32d90e882972fc45a541438b8e4cda0a0c421243504a604a84a12341048e65585751975035e0ed932c81871a6435083488183399c31e40bd80de050a05dc36315dd02e60f085a2816f1184320407b891e07343f8407585b64692015c0ff00ae02cc7ac8ffe802303d40b7400d83b23c5a005c0f7220d001e49991971ed631ea002c05926b9000e002831d001a38e43b98e31000602e400387ff1c6e305c4b3400791fa21040604005801a38e43b98e3111fa36f4420800301720394008807b000e38f415a82b9000a38ec7208e45044210fc47780310efe1c62003c00d1c72000c3b98e310172001c720800b1c76305c71b82190055002e0038e41001a38e400587731c6223f46de884101720394008807b044200c4719904d007200fc71b82a3047d001e05c8e49001a38e400587731c6223f46de8003018602fc07282c7000e393403a871904aa48da018d1a91f160e5c2ae850c801b38fc47e8dbd108238d405c80e5001a38dc825871b0ec6000c15b8e3d058639041d3803106020a54108800b007e08e41628e4d1c92111c32980b715c60d6472585350a6616a452440b78ee638c447e8dbd017203940068e3720961c647ef874100060b0c72080c3017e033c67e831d06620ca40a5825b10c20f3427785dd08623912018c8fd1b7a210471a80b901ca003471b904b0e461f0400182bd1c760b0c72082c51c9a392415b8e3d0186033c03d8cfd0ce618d42238819097e392c2d38ae30dea44cc2d1832923c1003600182b70aed002e05c80cf019a031c346800311fa36f40068e41057238f472480bb0425001600182b91c820ad471d82bb1c9a0adc71c892d1ea5000e3b980b901ca23f46de80030062001406b9193091e12440058e4b1c9a38e405b8e3f1dc23902002c0bd1c7a23f46de8275000a38e206bc8fd017a030608380b8800b02f471e800311fa36f400287d0817b00c400180c10ee638c405c80e5019e033406388fd1b7a23747248e4d091e002c7258e391c7e2b8c72085f9248d00c600180c10ee638c405c80e5019e033406388fd1b7a)) (q (ReplayFast.packedGroup 6 0x2236446902f16ad223631486d7145e0d844c54875871a21d2443c38b01c522162ba86029107331c3148a7290b7135442d40b389663112038c071173e21dc44180b306fe385c321836306c2455c54840b381662efa441c0071645220628785710af6315a43fc0ad0ad206ca36ac84d256101c603883610daa2c6a333c6670cd2038a43ec667240e127c89d487b8c2e31b243bcad306c22daa43ac6cd06a20952437c59701c521a6083882a90cf0d84511486590ca219c237846d1cd1219e79584731cd921967378f3708e23cb2431c8811055218637d92ef0df1217646c83b48cc70e3c33142af85560abc374c0ff0609005e00b86e88ee7005c3b94337802e0cda26dc01709b5136600b84d889f7005c27d4703802e1c0a1a6c0170699095600b82548517005c1454129802e04a242dc0171d89053e00b814e800b005c0024715802e1c5203ac01700e9215600b9238909f005c83a43a1802e0e82423c0171d15211600b894c906b005c9c9482b802e4e32408c01719b1080600b8200900f005c9ae4801802e39c2331c01723d1189600b93388b6f005c84845ad802e476a2acc01720ed146600b91a289bb005c8d344d1802e198a233c017229d104e00b90f0875b005c7c643a7802e3db2071c01701c500de00b8036864b005c26842518b964c6a06dc56f0789032606d89bf06de2bea035cb1d06de272a003c00704a201aa003cb9f0192001c00b855d0cae3a14370868f075a05bc9c682fd0d0503260649313033103260cc806b000e1a941af8365244626fa035c06b177e2f14059c623144501c60388bc4800f09bc00380c9064a0944059439985f2471a059c007019202cc192cf590092471a137c26f06c60d84548426f95520db457240c983321a940038f59019209461b0899081931a947ac80b393560dbc5724071977e186c5e1406f815a0aba003ce77000d01b631186091499001e003806ba6262e7a003c0071c52167c19f4061977e0d8458d4029802e13642338036804f0e348e940258cca478a00bc01704a214d44d6401987760f8a00bc017187a213a00bc8010a6202cc00b855910224eac00c889306a2157491e86250db220343e280c9004a0f647c18844804b01c40358450802f14c400c889306a23bdc1cf852d002e22e444e8887114e3d2c40688130f8a1fbc7cb8521114645542b7882b032a0e6200bc901112602cc298801906a2005c36f8029004a009c29084dd062e1a8c2db836111ca230499a88ea8033148405985310826224c0309217002e3bdc037806b0c4a1b6440987ef0a5a00640f285ad079615b41d586fa8033224c03092170c4a1b6440687c500da01ac00c81770aba04ac4038834816714b4059425d84de33a200cc06d00d6009400c92208193211c1b788a2816702cc42a83248167224c0ff885d02da06dc28c8861112606dc42d80c900de01ac00c80b304ba0e9c0b2425d90b60974370887f1ae5146644981b710b6064c219839f00d621848af86e10a3221fc0df8d1d19ce00f43c6486180e201ac0148019015a1b843538df290bb01bc035885b0d6920d6442889c864b0c9441a485b8032009c89f86e090ab0d941b7888c90a715ac37048079f2e201a428c5570dc1210e2ac91728a3301bc0358518905b044c4164841891a105241fc53908d120b629c817c903f02b415848118a420182404c1c103d9201e8c38942900309444d646258d621acc466460b8c162004669862518ed200630c860d18e1182e5288a7d0c162a0a3efc69f0d361a8430093270fbd1ea63d48bb509662f0a3d4c4af096a2f2a3ccc5c30432175a374d0f1025218ea369c46f0ff117c64fa8ec88bdf276c4ea857b13c10cee88c8f2e866f024493c425984b22cc41ed8b2886570cac73780f91cc50cae07580ed1e3506660cc9341203631bc3168a7a8333066463d88f9150d0666801901b0c3e29420abc1b70aba28ea09fc06b00a2086410687cf010604fc06380cd019e41e40ab85f10f520f1c73886d30851055e3e78051043204fc5b0806b00a2086410687cf027e020c06380cd20f206642f78f61048a1ea419d86d10e1e055c374911306560cdc1d78b9e8dd301ac0288219041a1f3c09f8083018e033483c81990bde3d8412287a9067608fc8f683ed1ce21b4c29b8f690c6e0ab20abc17502ad0cee1f7921c82af08643e791ed00a2020c0669079033208fc3d4806b041a04fc06386d10bde055c387833b0dd20a5418e8edd1d5a451c73746e98e1e1ba421d8eda8dd3014411f8295063a47b421d8eab228e39aa19dc6e902d60cea374c16b1d250cee21d8e9082af0cec0ab84db176d066610c80510f9e04fc04180cd0f3241e2007c6e9001e06621eac54709420f52328c491057619e432841e78922079a3d5c6170f551fee52d8c8f0c3e32222fec6b10bf91f46245846f0972406404f46d38da635223e7c219089e014487c82448f670d8450947ab980a0d845ae44db8d46136626d84d9006d1ea602882450b7a21523d3c3a31fd91e6610c90b104891e5e2488679097d047608e8b3f048919f6259867d0c864b1c2b692528f2711f4758479180ae09123c4c36506c226823bfc449080d1df62e6828f0c791dee03c8515007a000a3bcc0f908822eca3b9c09324b11dbe04490548edb311463f83df190d1dae0788281115a44f23b4d2d71991) (ReplayFast.packedGroup 6 0xa266108375179d08161448af106c62a6a0fdc20509824dc4547418b83f6062a1a2c49d084d0cc61b88365151905063678140865b0d845e040c981922a7c1b18af4810b021474b4325a1da386421f8f30862b40845a3418989b206248a540718dae01c2144c36106da2aca131ca1106de25ea0ebc3ed0ba9054e19190d90cd611a20a8c15102a502f601180bd10ea075c131828906be28043148af48513280c3148b0a84c70d9c372426180ae016c0db4201840206da0ebce770179054e978832482a30d9c14486290c2e30e208ec36d1311036e26c854c81930db443c40bd819214a405e40c9817a032406d85310185036e08e80db10e216f42ea83d90c5203240a8862d18a2316c9d18c7c82a3147c05e40db8192036c08e80c281b7036c08ec5310179036e06480db06a2098206dc1d710e216f42ea805f01924bcc368815326ea04741ff83c7243604fc06492f3017a21c4353815101b6082c94283b282a3264c37f411d8046017c43883ed10021b4401b8151062a04fc05e80c9023a05dc10580da823b017c08e41538b7a175402f86d11f6a4c940a94261a5e6036e1b382630c4e290205ec0c9017a036c13043259426183c50a42898512290217ac3f50bb50a2e06583028513183c51f4261819202f40a1860f1249050e1988a14824f036c456860f11f9036e31487aa8187030c36b907b149e185c63a40c38c5a189c30a8a80817b21c405e80c307ea43e2061c871017a050c36880c30892486a061c871017a1b442de86a702860fdc01183e91002098426d812707b21124858864310aa130c0618351069e1e0a061c6d110e216f435380bd02860fdc1f48023006e1bac42a929b1002136c0a880c9024e49c406181e506e60a2470b80db06ce28643148b6481b7309461580db18610a26370828383fe15aa0ebd24910e1050e8e88870824f16f436880230842486c1308127065a16da093c7cf0bb102f643885bd0046049c9ba85d5017a4dfc0eb40bd8dae14dc43885bd024e175c011823d0baa03249ba86a7192602f401b86a1078e050c8b886430ada180c47186290c5a31f2131ca390c52306a0ebc5bd07f60c920a9c23f0f322f1c97240c9819214c4064852902a5062e2c385b482a721c4064812726ea1c5c8ac868705f60d2c11e828311de3e0440390d8824f2394316826e8183470c06040c983160d2c0a9812710e2075c06442478cb2480a0ebc02303ae1c0c99d919d20720a3464c86850cb20e4a0ebc8e5040a2a720c5c15310e203241e9834b024e1cbc011828b06a2091c0ff888d22b2098c1b981d7229a29541ec83f50cfe1d24321812b1c2e458c3e284e50f0d054e064852d11de21c41a585d302a6049c064802305ea1c0c19681d707b20d140c582890f0e221432193190c790d1636c880d0f8a3e0c4d48b0106be2baa196c6a70b7e324a17ac15313090a26650861714bd062e64b861714b9054e09380c910e20d4413183f510e20324397812706a2098c1fb82890bae23e48ac914d02a6062c01183d30d4e0bd434c832d0cfe0e9c251855510a50cb6438812701920d4413183f70512175c47c815307a6008c9b980e282a70d441c5815306890bd609380c910e20d4413183f70512175c47c9159047e0f64011828b111a075c353834706e63dc433f86430986385c6178ca70c2e2992144c023069205444274263a2b20f4c011828b0d4e17542ed869d0d2e170c1a4891b05ea0e24882867f094e11420f1d36b1601049e0648871273a148492491d107ee107c2de86d100460a2c3538449243642c413082630c8616dc26d823f02a2166c8ac8b3f0dd6130c0938289072608040f1832d24e10a261ec834f05120d9c59c871316850d3e7d18603101a45d45d8428993820dbc58740c9869e0a24064887086931a7c479428990e20d3c1a8915911d21b5c3538537051205440af834911d6139c2e990df076523ae36b8871069e0d448ac88e90a6e0a240a88349264a057447581f70baa210c34b85c305ea0dcc47f8881103923fe316861511fb28c41b2897c8693008c2ed85d707f6213a144c3510d4e0a2499283490d2e37242ea42898d4e176c2eb84e70d3e1a5c14448e986a2223434f88e885eb0d1c13382f5076123e63cc8e6722ae08fa479c697069123a699285d6869723ec4384349869623a41a448efa1f221c2446d16f0f322f1a064c1f7019218b430a888d12f923ae5428bd291d31e6493f434f8dae21c48e89249069e017c2de86d1004623a429b434f8a3621c491f802323a2492402f83ed100202f62de86d10d4e008c649834f017a486a474d37f25ca098419248d586be0d9c578487b947e0d9c50944d189a21a1a438c87b0587235447488710c2e0b0a474c6090c462492446c36b147d21ee46a888d22b214423b4c7691971144647286230c2e2b1c5aa406d8a2201b4288887b14952396472836106da27b2472ca0106c627a2471ca3706c2286246ec9f31419235e0659320864b1aa4192885491ab223432a867f11191f3e3e78450919b45dc41043938402038c2688392918f0d9c50548c1878e4b8a2a9c5a303b6154a45fc2ab0f220ab245cc0491fa51ab635685711f0d22be0f080e2915b25fc1b28a32914f12a416780e2911b223436b898b0c46186c198402786a2009a451cb5b113b0d846014315862a4e12449c26126f1))) (q (q (ReplayFast.packedGroup 6 0x24bc56543538b7a1b0c972924301c20b64214928e84ab0d4c12a4991962a0d845dc498d887a000a22fc0cf01be117a4c4c23d047600da4c0c10b1b85000e001807692fb1a8c7b881250e2925de077807c8ed3093c43b470781ee1c1a22dc069011a124c7fd4347868e116c583822f15790e4e3b48393196925c6120821b264643e24b7c4731ebe05224b6c0eb0e691b16245846d10350b6e21a82da89331d043d084f509321b143b34969808201dc62980ef1da9259e29a93008ed30e4c3b4496583a60754937496381ba032c182496181c241924aac1050609254e1668f9292a3108c4198f92929f018c0348e14929b459481182ac9297167437b493f8ae224fa4a3c5711f3a3e5a4a1c3d921f123762b888dc925315d446e421384264d1c2ea48dd8b562d3c94840c1843203023e3d22f11420f6422987c6814b029408348cd91ba27cc1188a96903f0f7c592476d96c6181c5af43638f122bdc1b789ba86370c6c550836315ed0c6e1b6831a8dff12d420e46d5919a17e232dc4c50d7622aa32ccc3b06ce2d8a1f0c4af22d10d162e7876d07c20d122e1c6ff199e196c63d43478b9e170a0d9c28f005102a60d983471236173c32c80ad103e02a416a465980923d62201c5c50da90e2e2018659154502a62b480a924f50dc61b8838a8f6705cc0b68994805315740c380288c1324a40d943478c46186c0a141b38c4618242e781b304561ecc1a341b38c46186c36b85cf267a262a09bc5690e7606cc09b88d8890b129425386fc81e303e40788e1888bf053c33f445d806a4a021f9c2410a2102de434845c815739544268584812317142ad80ab08c2117c89d80b7051e00dc04891e70ccd02ae05583f30909246e2e7891a927f15d44e949378aea494a48dc91b06ce49a448dc93706de188c50186230c12172c36b898b1236090249bc5cb0c12186c311897506c225fc93289b70caa455c1204933970e454c5c8492d8c5228ba2e5c51124c90d762c9846506b9118e4ef836f16990d161ee8c4e81772ac405d4091803a02421a1c5cb08c5080688e820083130b1c1a240d181ee0d0a048c0d1031100a60488028883b1adc20e402b9d7600aa0dbc1b3036e046446c492b8d322caa43cc6d7017a39dc48388790cca1714426863c87db0fb44cd44278ec6109a480c36512e91d8e1b787628a23144448089298c36188c8ac8142920323ec288890122b20ca4493c629205d24961b08bc8923b19548ab49019202144447d86d70c12188c4c5891ba2ae1954509490b95e60d944ce4909a57e2ada480c51111f61b5c508898b0c2e455c32a8b5491ff393c198451191f6144447f86d704560db44c548ff845623f647e861b13f123f64fb8629159123e615d93488a2323ec28843b182ea0eda16bc26b05ae0ec22a8d02d23ed024604880950aa1201e74e84cd10a9036e40380da8fa303b43e842478b7e190412383228acf159c9684255871a1b3412a48f39f062f92477c4b50d5923ae1b08aae862b0c5459a48e9952e0d8c57640bb81762a623b1c36112ed0cc63b1833091ab07e4104888c8de7401c37948ad88a6190c8b5450983961422042c08508a2001a446d02710d1220606592ec90f31614494486f9092306431f48698cda19ac071430780ae0c1a337c38f0cdd139e364866509ce0cfa42dc6c90cca0cfc01286f909420e442ce4853946a302c30f8c0089cf139c370478b8f160c3a427c869076915162a2919a8fbf054c1e490d88f9f1d3c37b47ab91b20e5c0ed86fc8f3318f431f85cb08d108de2ca823688c7118c3cbc66b0c75097e01f825e8f0711a4467878289ff0f6c1ef89ce89cf150c37b4375a1ae139a139c37509fe09ca1bbc37706fe0dec5d0437796da0ddc5b8478781c2498a1bacbfb18620dd45cb46ff990a1bfa3c1c66b0df91da68128cc08ea7128437b43219d5a3c8c1908f008e934a1c42d80368e5f101c904916a8e071d241da46ff98f6311c2598c688dab19544fd86d512811b963728dfa8ddb1bb42f185e51e691bb677e85e11e091b9677e86d1887a3c0232cc05d0805143e2878f251d5e0c84781450f9102143c3b28c6a800700f401d8002887303bc0f84425884a196421c8e188d3b2a4c8cf92c68cb712bc6474659924e10d470943fb8af61bb2145c3b707662aac166828a827b0fec09e88428ca70d7c567460ba3da37ea301cafd06c22e822eccba71605170e4f7845b04622a3a2e0c59910dd155e05080e28317155c0c5406d80da182a2dbc0f90f2d133e32d9346892f039c24b404d843201320f7c0f703dd0b4607782d0831f07640c7445f8ab6117a0ebc5c103ad0ce619c865287d7133c1f545b580c63f9a2c3c0631f5d00c60ec8030864f12a4193455585761d4a293c1c50a4d0d36269834c81eb03d44e3400b8382002a026c01f009907be0e081ee8193239431480c88a5344ac2cb882a89cf30143048bfe89b728cc3118bfe89b313645d78b0a89b30d7c8f544c391aa2eac1b08b06898305049839304860f0aa41834331866226041b1898c884f25d420fc36514010fd605e8b990c46287a1f6c36f06c226d21e9c6b10d662e1a1d3c42126ea16f495d8140872732a43b4438ba55e2c221b8c36106ce2eb21a7c36106ce2eaa1a5c6950fbd0d269b7859c8247048c2b88cae868f0d1c517860914610d1e311861717f9) (ReplayFast.packedGroup 6 0x3bfc24584b90b4e199446b40bf8a8e0f547b188808133005492b8efb1e0211cc04b8d83019e140c28082dd0cf602642268dfb020e0f2c05f85b31ece045c2488eff1e0a21242a3911e81332a4c12d82e30be61a1200acf01019e032c0668f03091e00542d48ed10202119c0828dfb1cc23bd404c80bf8a023c0407289210cf6462204cc01501323bf406580cd019e3c0478185a91da2119c7308d8308de11cc77f8efb21c61d2c3bf4099819603340678f011e0616a476884671cc204046fd803b020a3bd428080bf1dfe064423584b308e60a1c77d8f0524060aec04c82811061026678084731df63bd414f829901323b94779805f043600a41e5868512fd064605f8eff019603340678f010b523b442338e61010e04046fd8063020a3bd4247850103220a6477986371e0a0aec33c85551fd215e485c87be8323032c06680cf1e0216a476884671cc204046fd81051dea14043fc82390e5102fe78085a91da2041477a80cb019a033c2338e61020237ec2478501078611bc05f86d30e521c943d2879b09e215bc22a40bf9e0211bc28080e508ae1ec43cd871d0f6e145417284ba802b3c0c05f8efd002a39840c88ed10202041414e87d11dfd0a760808dfb020a3bd42258f01091e1404072828709721ee439389b90ff10a1e0828ef5020237ec780848f0a0211cc31b8efb1de60a1c4078774850f0a6415a8069050e2b9c1078ee50e2a08e44b681c703963b0408f8ea284731c744904191810e01a4780848f0a0203940e0819101a23fec4118dfb020619ec77a419188963c042478501053a37ec0818ef5056a3bcc39c87bb0f721e943d786371dfe0f0c23784f10472115427a8ec10a720644751429d88963c04247850101ca00ec41187290f7612e42378eff0c6e3bcc14e81a10135112e780848f0a020394782844b1dea040c6fd86491dfe11bc3f084b88c933c142258ef5020637ec0828ed100d2140478087e30c9220643f0c8230f7519262258ef5020a3b440e081031bf63c04247850101ca033c323864912de3bec41187bb0fc212e42bf846b0a72480a411c501101f1c742c047e39bf63b440438f010a02002c38c85808897021c0348f010a020aec33c85b701a21eec768871d0202228200ac0bf1dfa3c0c2258eff01f637ec7808f030d8a005477d46c58d8a1ee4121c7af0b21005677f808d01fa3b4407f8ef500d23c0428080151de60ad433d80d0802b016477f80fd1da203fc77a80fb1e02005412f82a71e32090a12fcdfb137a097c7724015838201a4780848f0a02039438c871f0e4600543af87c1137e12fa2f6c6371e09112e07f8ef51e02123c280895f01fa3b4407d8dfb1e02140407285ed000102fe781882308963bfc05f8e610bdb03fc2f640bf9e06208c2258eff017e37ec08185ed9dea0aec15a89711e0902fe2258eff017e3c04247850101ca033c2f687190e461f743e084b908d611cc2cf87e31df517b6280858088973c04247850110aa1eec3dc871d0f5e1c9c2258ef501fe040c4508e60889714047808d8305720aec15a8ef91e0a3bcc44c8e6108de3734772821b0bda3bec02f89211bf60404225880f1da117b64c390cf0a7214ec0c9818f1d81112e06780c7078e112c01b842b1ef217b437549218502145244cc50101f617ac6fd48558a023c0407284b908de398407f895f1de9208e7808f03091e14040048e6101f603fc07e8ef512be37ec7688f010a020394000c0630f761edc38e800b000201da39cc50112be3c02004cf011e06123c28080e5019e021c0048ea300ca072c3f887390f6e1f9c25c846b08e611bc77d8eff0b3e1f8e29c857d09de438a004cf011e06123c28080e5019e033406380091da204045eb8dfb1dea00ec3f180790e461f044af47e3904637ea3e8cdfb00763bd4780848f0a02033423787d1241e0a5414c89bb137900260438f011e06123c3f184ef10aa1e6c005800911323bfc23784569133018c6fd80811edd21562808f0101ca1c643db84b908e611bc77d8eff1ede112c44c8dfa8fc73c0c0e080871e02123c28080e510aa1fc43f187b70a7212e4235846f13d1215628080631bf6020428589208e1b3a2408c8efe8a0310cc78080cf018e360c4ed8447088237ec77d810301f6040402983c721c6495c77a8e611da210ac277850b0a023c0c33d85a903823a8c032870d05763c142f6885513c11c36780848f010e039438687e308d611bc29c89e98b3e3bfa4f0c2b91df219947dc49db9e0210ec77e49d58e6206f44e9c1611d45271e4ad89c182d63a224dfc2e103e126ee8cd8ef28233064c0cb8ec102323c724dcc29912e318dc7794941a10a3be2450c5811bf51cde39b912e90470a0477a480f92b63a22155c461114106ce15882ab014e06ca19ec0a70561091e19e824721f10d561aa8f9e8fd325c44a0426384c629ec5398a6910461fac3f687e90fb2203c7a785f92622190c53c913b08a63d1c537855d2182494453e482394f629cc53485751372494c52c88230bf24c443218a792276114c2308a6f099219d48b3482394fa29a4411880f24a126e653d8a7314d215d4951925314b126d60778fd4935f15d482185f88e9f152c3a7476d8eda2d624d6c08b21e926ae077903112ed26a679f82bc934b19d425d499f8a72166a49ec9710bad24be49e899f125e4b6c550499f94fa)) (q (ReplayFast.packedGroup 6 0x497c110407380623bec28080c7013637ec4b487190f36011c76880151e02032c0cb80731d823bfc092818d014714e44c3409b818e3b4407d8e61013606744e0409b80623bec78080fb1cc211cc0818ef5008e005400780c71da2046428090cf0e4a1cb43a687c10bd23c1404d83390d160534751882d1d81026e0818047018e1404040817e808f00c477d80c71da21404780819301363b04051810301f63bd4730804708e6433c7d5872d0f8217a478289a91df20ebc1d182b9121e30447f5848d089a3bf2051c09b1d82064c0188efb002a003c0638ed10232140478080e51bf625a402091030e321c7c3c68e610e9a1d7c07f81ed1dea169c1d188811df214e419c817d02263a8a04dc19300623bec00a800f018e3b4408c869b0d42140478080e5019a360c04d8dfb00c625a4881871d1cc203fc05a80a101463bd411491f51de63bfc24587348137064c0188efb002a003c0638ed10232140478080e5020603ec77a8e6108e6433c395872d0ebe1f042f48f0513522502018c015001e031c76881190a023c0407280311bf6040c07d80531dea39840439257089e3bf4034848d0242097c0b58e89008607f404d8725017e1fc477c82bb057a3c1212fc0c71da200c46fd805301f63984090844f24ae005434f869b0a0218044bc83871396185c171802f139905fe77a8ed11df20ebc83541218326065c0ce8ec11d1213ac9364119837e06f477c80f586723a8a039c19d023100c60638ed102423a8c0de807300c6005478080e524ae3bf4246817f01fe3bd412f871d0e6a3bcc1138031011a022477f8ec1024a0012018c01500e6031c76892571dfa05fc07f8ef500c6048475181bd1e021234072825f0e3a1cd47798227001e1a8406580f51df200447828327024a45fc018425f80e6072207ac073018e3b4492b8efd02fe03fc77a8f01091a018c07a8719039104860398063018e3b4400780150a023c0407280cb067204840ad8ef906260574744803d24ae01dc77e8719091a05fc07f80051dea3bfc04680f4818f097c77d80c7019e033428c8ef50196119c73081011bf6005434d86a10a023c046c185810e321dc4150846b08de3bfc1e4874f1d8207f4402819b1d12046c02e803709f6089c7728ae71de5087614a829f05323b94779821d0525097e06580cd019e119c7308f0108e6031c28c8ef502020a846fd42218a720a720fec0150d361a840668d8303f9003e78084ef001e3bec1108dfb18a61c643d0858d04bd0a764c38efe8443088412fc5031df908860078efb01f639840238f0108e613bc2c687a30f5e1c9c110400f9e02003c24692571df907f614a829904523bca0e4cdfb0a0216044bb8e6101fe0f2a007c4ef002a3c040e485030a0e3bf4751800f1bf60a1c8398ed11eea126c76081fd0d15003e77e80150d36140407280cf0196033408181011dea3b440de800f05760ad47828ef30dea089c149916522b225220e4c4ef002a1a7c34d86a10a023c0406780cd018e360c77c829d1cc20b9476881010a3237ec77a82b9078a07140e48ec11d46144c77e85810e321e8442084f107723bfc3a7897d08d6097a1e2cdfb00763bd4043850101ca0a0434442e59df213bc28080e5037e0b946fd81031dea0ae428185071dfa003c75142e5850e3c0214ecf0101f603f46fd8ed1050f140c1438efc84b7122c77f42399b061b8208cc1191d11088607d8e6102023b444ad8e8901ca032c04e829d0326065c29c809984423b0200ac0151e02039404c8efd00d2123412d8e610472040c0808ef51da20b9477d8473008e0f1477c867b05b61eec3dc87a50f5e1c9c2c68149053a13bc376853902990f160808ed102063bd404380f50e4a271a172c239089e040c77a85011e0219ec34382e28473096c73080991dfa00546fd817f0472031c06780cd1da2146477a82a18a02160438d872705421fe212fcef51dca097c8158dcc8473031c0678015019a026477e825b02fe3b4428c8ef51bf63984280823908d6005412d8e611e0211bc77f84731df60f243a78ec107aa031c06780cd01323bf40bf8ed10a323bd424680690ada1eec17284b3089646e48e383cb243229ac1e28a868897360c28285070d463a8c31981c323fe3c12172cf0101323bf4246850112bd05fe7308dfb00763c04246850101ca208c14387290ea21d743d887bb03423bec0bf84b901d211ac23781eb9d82234c77f417f9e0203942d388810a720a742378eff0a963b040cb81bb03d60d7c0bf429d81ca032c4ad809d0b8e1c320d0c1a12205096e28080fb01fe37ec77a85eb1e02005404c8efd01f637ec07e8ed1050e03fc77a848d0a02039406787190e421c8c3d687810f82096c25f85a70796205c77c80b90dc61bd478286ed0ca10a1e277850705a23a8a12dc0ff1dea045e33d8f00817f0dcc1d180f5075e243205ac0fb07b203f476880ff1dea3c0428080cf0196031c22883cb0cf60b8c31280b4813300542b685011e02495c2818efb0132398407d80ff01fa37ec1e58ef51da244f433d8721022e1e043f98eff102e21242ee862f0c62174440e891b1dca161454480a10fd102666c180cf002a495c77d85030a023c04072847301323bd40818dfb0fc2064478280bf10924ca477f86ef0faa19cc7ad41918922269205fcefb1e0211cc04b80150a0203946c1911f017e) (q (ReplayFast.packedGroup 6 0x37ec751806300323bf42248efb18a6008c38c87210e3a1e6c3c0809b1e060104760808900163bd41e5867b008e205c7308ef900aa079c2098f048137314c39187c10e3e1d7c07b85a9091e0b2440d8193017d010625280d703b63bfc051859c8017314c38d879d0e321d0401180411dfa06f403180f70012360c044811309363f8435f809b00161fc4781849109163c1477f841322420f3c77c831f013e1c14107803700b604e477280bf12b1027e1df83c12129026e62987190e823f8438f875f008206f400482b301363be438385a91e061294457409b80120de415f88cb0326065c73082a525bd00660b38ed102ba3a8c0de816b1bf6018c78080f701321484219848d05a213d478180c700ba008c0728ec1011202d47fd80111dea0064730803b032e20141b4878c8023002400882b91e0a104c77c401982d637ec0b38ed102ba3a8c0de8f0101ee026429082d109ea3c0c063805d01ca3b040448433016a1d4408983d909e613dc29a8019013e25dc38c87a10e823f8404d8ee5007e03d477f8479079223ec8f840f5878622cc2c385df062222ac384880314c5026e21981bd1ffe064c04d89aa816b37ec38e80b481cb37ec03180990866035c0ed8eff01ca1c742c0807d1cc20f2c35a81a71ffd0396011848d00121eec22d82b301c612a47828191135a0aec235846f1de63bd48d58e60818f05ac2048451013102fe004846b08e6085473040b58b0201f473083cb013f00ac35a4099817e02d404f800902d637ec04c8efb1e02314c38c80c7042a034477f847b218103463cd8590818f3bec78081a11cc102d60b58dfb013e026477d81931e0202d48818e60816b06b4860409f81323bec00c853702ce05ac7688dfb016a19cc04f804101de01dc39187c11e020a1c40c8f02816b026477d801902d637ec02081671da203bc0ae8ea30a6e13bc095809f00ee1c6438d87410f3a19843fe8013022a06642e78fa707ce11ac27187cb1e02204c7a585c2813f026477d809f1e0102660b58dfb003202d40b38ed102ba3a8c29b80991dfa3c0437282d109ea3c0c01782e3243219ec33a8ef51e0a0b3c2548ae10d86252205ac0991dfa13bc0b58dfb02ce057476880b51d4502fe0b38ed0816b0b44780409980ba00646c190630132248c08d80b50b7a4a1c37586c30a6d02d61e3872e8133006402e83c707fe360c7ac40198a5a0064235851b0131006678084eb1df6027c26f851b02d637ec0208c530e361e7400c83e31dfa0ef47b78efe813f110c0b58dfa81370d7c8c5409989d63bec78084df01363bf40b58f6f1bf63bfc221804118a611b41de8098813713ac77d8f0109be002421a83bb027605ac10a8dfb1cc201046298473013321ac38d408b9dfa13c420d8eff04221bb2039c0ed11ee0272023c4730e521ec43dd87f90bd20a647828ef30c6e287477f401582be3a8a007c491091e3c144088f028013026473080fb1bf6018c07f8ef5001e3c0c0238ed103823c042d48009091e005428080e50196022c7798073054e26f44bb87190e3e1c8c3af87c11fde07c440c8ec105c21dba045c063038216a4247808b056a17d439a80d10ebe1c740f882e712ed01ce00a80cd00e502660078f03008e3b440e08f010b52123c28080e5013e12e43de875f03da026c74480471da200240658193032e026204fcf0108e6027c77d409b9e02003c78180471da216a4247850101ca010c0ce809b1df6027c999809c813f002478080cf08d611bc9018efe808f005406780cb019a119c0828e611dea08740234073844e0a4a023c0470e52032c06680cf08ce39840808dfb0076002478080e522461b4c04f8efb1dfe11ac90140478196033406784671cc204044118dfa806340ac8914009801e00543508f010a7200240188ec10a9e156c0238e61032e066c7688e890202041477a807300b601744de8ee505623bec14f847313e101ce00a8539001200c476080471cc2066c744811b001e092c85d4047801e005429c803104963b04004819301fa3b440ca8e8902362572018c00903260054065829a801300c473080091da2041477a81011bf614040fe8804801300c47308f01001e3c0c24780150a0203942d481c100123be40398ea301363bec023800f1e06033c27784f521c63bf204dc4732666433a004c00f1e06070478085a90062398407281ed001e3c0c0e08f010b52021c247850101ca1d643b087dd0f8215fc25c86e708de3c1477f8637057e00243f880691df900c6780800f1e06123c00a850101ca03ec07f80fd1bf63bd476880630b5200c40398ef9075e0e8c15c81ef0eb202fc03d8531122501ce0e0833909de011e2be87e70ec207b2018cf01001e3c0c07e8ed10b5203ec0728ea305921d7438e81c8801f00542808f0101ca003c0638ed1023200c477d809b1bf625a402087190e361c7c3a687270ebe04847608047219e1e340f68e610b4e03fc4408ef50a720e8c0be8ef9022603d2023c0311df61404063809b1bf625a439187c10e3e1d7c00a800f1da2046478080e500e6398407f8ef5008e22042d385b703e23c141d1814d1df1011e0398e61018e3b440908ec1032a3a2400a811b00623bec04d80b50a0237ec4b487190f36011c7808539130e3bfc1e7860512b904860188efb0a02031c04d8dfb12d21c643cd8047002a3c040658125031a) (ReplayFast.packedGroup 6 0x25c0af873680833c040058e890086011c6fd80411dfe11bc22380548083011c6fd80411e0203b40058e890086025c00980751dfa1b944c680fb1009011e0208f0101da002c7448053089e05c476881611d4601cc77e848d00f63bfc1e480870026011a043c1bd008612ac552846b104d011e04a80471e0203b42d385a91e06128406b8ec1010e12bc25982e2810f01940058e890086002404e8feb0a4e0acc4578ef880f71234076804308de0f0c04e817b0e4901ce02081711da2058475181bd1e02002c7449257010e3c0c03a85a91dfe11bc25540419e023bec2208f011df6433c392879b220637ec239800b1d12010c04b80731dfa1134043805d1ede264477f848102e2261c62189c30ade06bc0208f0280e7433c394879f0f4a11cc03983bb0292181c1f240478ce63c04076800b1d12010c023807b09de021c77e80731df605c40098ed102c23bfc751846f272e451404e4073891a01ca043c0ed00163a24021844d0a06142c7818ea30076042c3a187271f8e433c04e81351df611ac26f8053218901ee02386731e0203b40058e89008601ec77e844d1ede3bfc237848b013a1c94396879b0f8212f4043817124ae3b442d48f02810f169c2268f6f1dfe3c0477d89870a72021c78185a9011705c47684087956a12940c0859c80f719cc780800b1d12010c246807b1df601ce239843500e501ee0238009089e225a023c6731e0203b40058e89008637ec8818efb008e160402a87190e4611ac237874d0f823bfc04a801300ea3bf424684bf0b4e01ec78180d7119e3b0429c84cb01363b4203dc81909320054768407588923dba023cf01088e37ea01dc00b1d1213bc2858f0f1d45006604a800908f23ac402c80190892101c717859f00520a441a6401989f23bf402c847900123ac452a83c909de002c7448433089e145c6fd8f01080a00f4079848d26ea01dc05a80050e321eec08487a101fa022c7518507030d004e1e484ef012a00240438019086611242278efd1bf6253c78080f30b02123405a87190f761e8420a841b00261bb407e84a31d46141c781803b1da201d48464019879213bc0058e89008e0064717850b1e063a8c0e593550e863dd4393871f0b0237ec02981711da2146c705895a808f3c0403d8dfb0a36011a03dc0ed01323bf4246800b1d12010c1e484ef00ee1c6439187a10f82105400980fd1d46141c781803b00f63b4201dc00b1d1206742d4803a80f713bc1e48efd013203b40058e89008601dc39187c1091a1c643d08415002603f400a407580ea0acc03d8ef881fb41cc7ba848d012a002c744800905a2126c74f87671da23b0477c8f0302521d3c20982cd08d63c148438ef4808f45f4730809907923bf424684ef00a60ffc235800b1d1205c40b08ed11d46256c0de80470e4902661e484ef00163a2421986e500a613e40b8851b07fe3984768816108d6256c75187291fe24e5a00cc0fd086600247818099112e006204cc433093e3dbc04c859f0a723c04277800b1d120024247850b1d46142425b85a9095e04047688e61034a3ac204cc4331ede13bc24f800908d611e47808e6101da123c0808ea3112e0262080c08700163a24004810b039630249aa82b30e860cdc393895b1da100666fd80fd08663dbc277800b1d1200f4760810108d611e478080991cc203b4751819b00320272080c4070b8a167c125886c81fb10cc717409b80163a240cd810d0e321c6c3a6872702fa002c744819b0012071c0e28f031df212842d684dd013503ee38d8fc7221103d6751810b0ecd03a68af8524817f13d44e9405d8012017448c805d078e169c780800b1d1237ec01e80f3089210a406f8489088e1fd405f40c788d611bc1ff80591cc102fe0118009097e257c33a8ef502aa3c12051c00b1d12077c0ea81db1d463b447608195059101762d38f0100163a2477d80a3037202fc6fd8c5301e61c7c3af805d091e3c0c2d981db1da23b040ca81ec80bb3c046fd8c530e461f042d386c51dfe03cc221881b097e257c23586731dea01742cf40bf83723bec2d38f0100163a242268f6f1dfe11b40b88ed102c203dc25580bf1d45028e77d85a71e02031c2d98f03091e028c072c1711bf5028e004844318a603cc36287231dfe1f0404a8849014612fa063cefb0b4e3c0476880c71bf61b1477f85311edd031e2268f6f13a63bec7808eff08da03dc2d3800b1d1206f425580bf9cc20cec0c982c904861d6a051c6750cce3c1202ec18b12c5002e051800b1b06039407480c7017e3bec02e84eb078e248c83193910236158424190490b7a4a1a05fcf01018e03940b58dfb017e123c2458f031c5e3bfa074c00b0012028c10a856104710396005816b1bf6169c77e80c71e021b9424680f3017e3bec27580e508d612e405a87ba81cb02fc77d80f30146002c2d380091d624e4473083c90b023bfc391846f03a1031e298800a817f028c00585a7017e314c827881a8147002c6c18992813f11ac23c825b097100ee073858100761c7c781875f1011026e77984971de9026628586e480ab16040739100808f1e843a084150026051a01dc0f70076160438d871f0e4e1d7c04e919101d211ac0f54001838203dc3dd87bd00021c743af858100fa237c21c8e6105be3b947ff8ef48033451424d400b9e02026421980090a42059c0b5815d1da2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c2ee8f050dc6192a023c00b1d12042c00c8efb0022000c78085a901ee000477f84950382023447c8f05022e12f43dd8ff100834e5c3b384ef11823bf200cc01100aa39840018f010b52000477f86c50c1500460018f010b52000477f80191dfa004477d86c5089a37ea00cc4330032004477d401980023bfc1e180031e0216a407b849508da1b1425c8dfb0f76004c3d28840802310cc02a8e6100063c042d480f70382002422780b50eba1eec00881ec802702fc00140118326027c758400f88e224d2001cf030006003c00880550dca47b4730401180163a2478180471bf600f407780770e461f0438c874d0e821c7402080011dfe000c77e849300d2023478080551cc201640098ea3021606f40a287f10022076c0f08ec11df20df484d40139e06010402a8e6100b2023c780800f002626440018efd00023bfc24983c300163a240238dfb007a03bc03b87190f42105c35d87230f821c74034808d0012360c0ef8011037604640df8ec11df2047c55d841306823c141e685e7006e083c380810f0222422410b4011811e000477f849307861e8420b8069011a00243f882b30022038c77a84a91e0a26b43238ef3003212ea023c041001e002444b404180023bfc0018efd09260f0c00780131df6013c02087b90e36011c20b806903ca0234780896901ee11b43ea8dfb13aa19cc2ee800b1d12012c0008eff0566191c78284a90ce2001c2e78a8a809f3bec0008eff00063bf4249800b1d12169c78080f708da1b1425c8dfb0f721ef4393875f12b6398419d819302c20b2475140478026003c0008eff00063bf41e184930f461e943dd80410b4e3c0407b846d097101060058e890096000477f8f01002b1e743d7846d130e0f9429c85cf000e166a009c0031dfa000477f800b002a3a22007c0031dfa000477f800b1d1210cc0098531001e0056277850709e2011c75140138866000477f80031dfa0f0c249806900163a24004844f1e0237ec07b803d00ee008c05a87190ea21e8420b86ed08263be40df89c51de61dcc0ed81df1d823a8c0ca909b06be232a007c0031df6000477f8f0108da03dc2198efd001e3b040ed801305b61eec3dc87a50f5e05244c386ed0a724c7a009c023001219ec33a8ef5114e3c12007c0011dfe3c0423680f700163a240258493032a01047308013001e3b942e88a8a802706540dd810d00961eec3de873f0ebe04cc1b38fc2801f000477f846d00120b6c3bc81910ce63bd478282cf05520c0a001c1e500023bfc92b8efb077a3c04245846d000611346fd822318a5000e281805d156a394c00140058aa6166a001c0030a06129421483d10042002400592570a6e210c2768f7b0b3a02c40bb81db1cc212b403940038a061294214800b24ae000424083eb00ba14dc23f855b1ef6259a000c00b1d12003c768800100a63982000c07b001e3b440018efb00163a240048f0101ee004c06f8489093e12842518efd1e0600147828435038216a40f68193032a3cbc0588ec11bf6007462988d10002063438c88190a721f74322857e80273c040078ed100063bec0058e89002a004c27785030a0e3bf4751848d086a43ac023cf77272d004e00a8f01001e3b440058e890026011c77e859f1ede47d429c844d1d8217ec6fd4047802a360c02385b10dc1011e0238dfb12d60a547978193009e3c042468069002a003c76880f700163a2406b8ec10362022408681bb0aba16740f08ef91fb63bcc31b91ab1e0a3bd416386790f4d011e780848d00063bec1dd8069002600542b6800f1da203dc0058e890096114c62988d10e321e843a6858d0d76011c2d380d71d82022408681bb032a1cf40be909b0e023d14264830d0b763e3a023cf0100063bec629871f0ebe12340348015001e3b4407b809500163a2400480a301c60acc0238ec10a961d3c2d2803310d21eaa023c089037606544da4015801e3b4478080f700163a2478181c10b52423c002c0031df61d743ac871d000a314c6fd80151dfa11347b7401580063bec3ae871d18a637ec3d28f03017e1632009c0031df610cc21a8f6f1df9003e0018efb012a002478081711bf6018c0798c530e32004c77e849f001e038c094833703a63c0c7608ef9091e1dbc16385ed057d003e04a8f0102e2004c77e849f02be3a8c0018efb1bf6314c39087810e3a03cc03182b3001e3bd41e5867b05de0da43b5400f81ba002400782cd0ab23be45f58ef28027004c00a401988d646aa009c48d002600640018efb02e237ec62987190e821c74079806300121d9c78185b301ae04a476082b30112070c7fd401980163a2408580148027000c77d80050e32314c072400589de000c77d87a10e82163477e850300763c0a001c00b1d120014730801300ea3bf4780804101da06740cd8ed11d8205c46fd86e500061c640af8ea3093208947814005879211e402c809b000a14b4202400580b2002423c80b114aa4dd40028019240a157411c4019813a026c2198f01008e006403a8efd1bf603cc05a87f7091a01640048479016212842518f03030e3c1437685ff0cea048c325409d80b2002423c80b10792158c074409b80b2002423c80b10792393c1ff404780b2011a04ccc531e01021e0d5823880f711ec11c405580163a24029c19d0081011e004844f010501060058e890082042c751810d1d82) (ReplayFast.packedGroup 6 0xd8447840fd8a5e14d41ab852301fa0d840ae40fd81fa1f6c3e988a51136051c44f415d81fa1f6c3e988e711da23840a3c56f1dd2394c45a40fd811202342a08f47127102a605480d591760d8448140a98d4a02a4911883681531a94911883c8127224404940718c4202a42e78070815303f40ae814701521824301860901aa2bfa0aece4f1235051e304852103c603f6296852101fa0d7c0548623144903f631188c701fa03563588fb12579034e2ae81b304c200a204ac389110d024e049809501a603542c1402d95b20be40a3401b803600b20aacccb049e2e4a0a6d03d0561051e94f885c828b00d40a2402d805a409c0a341458b9a05120a4c245043e05161478144828f091473a41458c7a1c2c320413b924a2c9a09ccfad24c903d61fb83e910021a9c21085bd01ea1d22004c10d0d962114004866d0b8104d60fa83b4826708643c8411389de17bc2ba8112824708cc1178abe816712d4059411786c22f8a009c11700262cea08bc233022d048626a84d713120cf401b411f8562014416a411b84c629fa08cc36f06c226da08bc22f158504561b083671749044e2b789dc82230b3c4a9410fa49e386207cc24f16f503ae73280f901d63712086c0cf01aa19ac00441098d861b6c1098324820312d449440fd86ce282207dc56903621cec4b38523157503de1ed83e081eb172444940ef809e2d8a068c6a9100d02fe4338a04802b03448e880bf07de005203dc07b11f503b653b8b9481d302ec073c361009902ee58280db16a2456405d40e589d20ff206dc0db16a618a450740db941e14d43158b1881a349240eb8352807b1b0c43e803c816b1a9c2df893d2446091a058d02d04a102be094833e809b039c02680db17ed013605a80d101622fe40578bf3009a4e74597404d81a202c45fc80af17e647441ec865d17f616f405a929b01d2137c9d18bdf0982013498140d1945a2fd457780e501a103a605e80e6816b2ef40588bf9016a189c5fb40db8c5228b205ac0b117f22ef405a861517e902d606d865d03ee02d206dc0db01cf02c45fc40e586ce028c5d440db815e2fca068c61717f102be5778609015d031e32a87770b421a02058c0a3016102fe1a99248816b26cc57740b195de02be1b38ba881470d5c0d186dc813f48ec16b409d81ce46143bd409ba6c20cc204cd3630bad022e4c99264810f1a9c7aa86870b7e1a9c42f867f0baa2144399407ba6320c8a03bd367111501d6353833280e724ec4ff89eb046a286a034c9fd14fe2b341178b5a80bb24bc6b84059922201562f881e9068d013e02a898300b2013c40687c512860c5202cc0590aba197a02cd15f13050156727865e80a70fe487c404f9e9602f456e4047a06e0c8a020c24f000100f62de85d521c60e6a01dc05f080214ac49840199f921db200ad1d124920e6c02f90c48027282c1188a948023158c2e5400b835e15aa004c529214d000e78685e51e85000600180131bf600240008eff08923c040088efa80070054781800b00063bec0098dfb001200ec7ba871f0131005600585030011002e78080011dfe000c77d83bd00163a240098dfb007a03cc2218c530d8a11b47d387190e36169c2e7879b002a001c4c387651e05000e00483c7003213bc21492e3268e000c768815f0012129478180131bf63c040798f05091217740058e89007a000477f808d1d46072c02380411dea0aec1e585b4808f072c0098dfb01e63c1403180011dfe02340058e891de626b4160871d23f21cc477387e50f5e20ec326857b09621162020c009094a3c0c75181cb002637ec0798f0501be038403180031da2000477f808d00163a2402087190e3a1d040e789811df20c748cc4041801212947818ea30396004c6fd80f30bba002c744803d00c6000c76880011dfe023477380411df20b1c0c4867309624bac2b282950e8a3982020c0df01c20eac8878955054a47944a640199e02004c6fd8009088e264400c850b1d4500660098dfb088e002c744803d01e601dc38c874100124d540e592571e05002600480138006022a004cdfb00123bf4368800b1d1200f40008eff1dfa0f0c2498f0101e6088c03b401198a6034438c40099e0211ac0008eff00063b44237846d1cc23bec04384fc8007002c744800900060704780805501ee16a473080191df601042358eb1032607b43ae8ff100223bf400980f480233c0402a8e6100323bec004804108d63ac400880011dfe0f1c72780c68083015473080110082018c305404180063c042d480f700023bfc24a81c1011a002c7448041033e3f52020c0191df600440208ea3008e004c0278f050576014c77a40139dfa004c0b086e48027000477f83c30e3a1e9478080f700163a2442080131dce37ea027c3c70a164b8a023c0551cc2006477d8059011e000c78085a901ee07042b680011dfe002c74480090eba1eec0f681f11eca064c0ca82e1015e1e4c7608ef5054a0aa408f929901b6484c2a640418566000c78085a901ee070400480471dea013c33980531e0a01047f8875d1f9e07c2020c00b1d12042c00c8efb00220104001405380aa398400c8efb00b2360c1608ef3246a46aa027c00b1d12042c00c8efb0022000c78085a901ee000477f8495038212f43dd87bf0f7a3fc43f2875f272e05143b381f109de0c7477e839f06f2438c9a38ef9094e)) (q (ReplayFast.packedGroup 6 0x8c262860f022d00be366801700e200bc005804f030e1a32017c0170d9a01c41b3800b069e002c0c38bae8047250c27040178d82005c01180ef01fa1b0436686c9180e06ec72d800107320d62011c6c10d92301c00b8613142d006e97d925306b61fb43c7830e802f005c360935f0d821b243098c06802f005c36082e8802f061c00b86c11b95005e00b86c10d92183460340178d824d7a001c0030412009433780ae8007000c00b8e77120d005e48b801712ca21cc1048868802f3e4c1d4921880071a9c00186c111aa48048b592c725f2051c0bd40038416005c0c385bf0022301c2e188fb0baa030426788d50005005e1048011002e22344b281f506c5005e105801722d6409c8af911502521bf4415846503fe14b42b5401784161a9c00b835d10c6057200bc3230d4e1b842a282f50505004600d80370016005c046915f0e2e157c008838d22da1a9c2df90f922f61f7c0d8802e802300dc04d800b22be004438b9159011a0ed417b82850fbe43e200dc20b0015005e298800b802e1484005803711f63d8438783b0802f00dc47d800b010a034c01b809b22b21a9c046813f004643e42c288590226174c06180b7024e054c01e82a703720204415400b81364564005801705ee014c142801a80a723ec01b4017806e23ec04d80371cfa002c1c8808522be023400b80a10b7e014c2b580a500fd014e01b85bf01a6026c00b8e7d010a1a9c0468053007a05ec86c82a7109d028601b809b1f5a005c0058e7d010a02342df803d10560284427403d8cd60d0c3e78796802f0214005809b1cfa00dc2df838f0412235400b86f68017021401b86f9007a021437d80a7006e457c04686d7023a21842ce83b303b605b409a84e902120fc447d8307001504d687c8036823b026c17b82f1010a1bec01185c082271a9c2e986eb1311021601b86970baa00dc04d91590d2e175c04282f7050a023408983e907e2054a089c0370d96457c36b8108810b00dc04d869722be023404282ad0baa11f43ef410989d214da042c03701361a5c2eb808d010a18ec153823b22be175438a84770212044c274856a822707fc3aa4109806e026c34b86c90bae0234042863b252a17548af84770f060dcc11d871507b2114c36586ab01a605e40c78e4f1f0210cc0be80e922aa045c36c87d710162e0452e878b17a1034e01b902710e9026e01b809b1f5a0cc204dc0d3013600da069c08d006e23ec2a28fb502a502de19a80c2810b1bc401e803782ce182401b839103ea0214102887f1eb2076c34786fa810b059c01b81f50722309c09a80cb01a602341f9915d02261444142845d0ace24c422e885b029221bc0288084806f182401b820480ff002443480b7129500de0b381ff006e059c0468839076a0ecc41a8485014e1a3c7ac81130a22041c22e807f0a7e24c2053d2e90df501fe1cb81af02d2021201bc16703fe059c08480a7015a20e403f808d020e051401b411385521442084c167011a06dc2b48109035e144422e805b029100de1a180368213023446c8107a452144203fc167106a20ac050810700fe0b5428840d382ce023475c820707e6034c8ef8589106a198c1da40d3840e158c2c5408d811a18241f680d30b2a164c04686090212081441c88348213034c04680270c1207fc2ae8593076a0edc0da882b040a14340508169020d034e0468109022604741f98203019639ec41a80a1029a034a08ec1131cf620ac42286fd0d3208dc434411388ca24ac1c041098c120fb4046ce77017a1a9c91180ab024d00f646a83b4805f0e148b5402b8a6a00bc0e1810902be245c2918abb0a5e070429a83570dba1a5c2eb914d0baa02640e283ff2546248c343802b030e064401e842d1cb6021c00084ad0226023408e899c8213070c29781c10a6a0d5c36e86970bae45342ea8099038a0ffc9518923030e064448b8523007a396c34381b3010e05dc88781090a1e21da089c1130bde24fc4ec41c580423ed49bf81d71bc5070e0fd81c18b7e06fc2eb8c1f267506fe8ac92648007000c2f185e11e1106ee56f824f142d045e08b8b3c83731bec430834883673d8446285da81eb03d48e841b19f02490418b40898112431a0c4c089031106ae0448fd8834b022478941a3811246da0d0c0890e01031604480c4833f4bf49a9419782e211420cac25707ba207a0c8c6dd22b21a5c2eb85d501323ed411f903703ba0ffa0b7c16f262607ea0b7c1910d82065c0ca865702de0784963419b83b2076c93741978b9e20e20cac191261213440c8411fa3da047a0c8c54902fb05f40c5817f22b206360c088e883172d1c1b08bec830f195c03d417fa5524a9a020cb8d197e0104537417d82fa05fc3148a2a82fb05f45f7817f86c205fa0c0c36d11d505fe0be8b490c5228320bec53507ad05ee2a8846880370e4417b801b105621a431e863f0d2e1d4a0b3c60907d9057637e8147a2d6150c37040fd8d820c6a06ac6c106c502a66628a73049e2e42046c5e51e6502260468147011102361b380898152057404486b311120d84461408981521b6406a808901fa18240544089901a4ae43ec8089011a393c70d816706c2239c2a088f082cf0224046889f0a8222a20aec0bd015302a49228895028f0d7c44740fd91ea0d8445840d591b60d8444a40a9815214cc06a40a9815203a406a80fd1152) (ReplayFast.packedGroup 6 0x560028023002a3602018c0050d4e00dc120821b20720a5489f805f0062367c6768d0b00aa3662018c031006e086c89f805f0d4e090414a90390046014c13a8d871a0e361402ac473088620ba029c031004600f600a8ce8806300dc81c821b227e017c02d80390d4e090414a8023000a050c01880eb00921b7c24386a70d5219ec6c38d171b660adc126843300f202743908781105100c60028d9f19da342c6cc8031052d00de0178023000a1a9c348868f0d4a00f40a1803f1b3e33b46b78d810c0200dc14a8199200603642e884491b3100fe011803d028600fc024c67b19ed00fe011803d028600fc33d8d86807f00bc3528023007a050c024803f0bba1a9c7538fdf0e32400c09640498cf635ea01ec03d0092339c13a8d6a809309ec12e403d800a33b46b782711b0100de01785dd0046001435386a502ca050c80180370cf633dc6c38d7b1dae07cc75340378d4a1a9c0fd80051ade0fcc49740238d4e1a9448380050dbe1a9c01b8d9f007a08640298133048236642438d0b004622fa01ec03d000a00dc6768d6f04fe050a01ec005006e33b46cf8447000e177433a8da10bee366c228803d01e600140298d6f04fe111438d87270092342c01f91490eae3672024c71f0ebe00140b6817302c6348c6ad8d3b12b6067425982c8807b00146cb80378bba00dc01e86770cf636ec2fb8db5087e001c228804900a7017c10640498502001476b86a70d4a35ec01f91491b6e1d5c68b82b1053e23f4497403d806e0a040a1403799ee19ec00286df0d4e050c13e8ce704320834099824100be121c66e88bf19e6008e4268473017a01ba00ac00504f209dc6764005800a1a9c3528199045601b2002cf0b0866001401180530206041407f8451007a015418e8015009201ca00ac6a70d4a0904497803719ce35540b681630029015635386910d1e1a94030826d00921804483403d81fe040c06780cb0d4e1a4434786a505fa0bdc01e8081125e339c68289071316180480a891508d60db441740538046001435386910d1e1a94029936900aa0904181892f08be35dc04085a10c02015a02ac0230092015202bc6a5180e396c4a24023817a008a029c0570d224da4071845f0609008e03580050a621a9c0388023017629cc1b68ac5009218a46634023804601741ec801700461b7c3488451032e05d46ae8dab0b524da46d6805301720e841d9805680bb005c2fe80710db220343e2805d010a1a9c03887130c71021635480170bfa1a9c03886d910163d3c64a8ca51706193c5ea406b8d4e1aa400b80050046033406580cf020614c422883d9017a17f403886d9101a1f1402e806b192a329453088850c2e190c9658ca280d7008c353871309ca2cec095812f108e275a02ec6a90d4e2cbc7c18cac800b001402e806b010a02f435286a700e20d3c4c5408580461a443478695009208ac33f8061109210c40d48641006a3e2c97b406b800a01aa039c6a50d4e262c32c8367266230d2002c53100461b7c353868f0d4a1a4c03980850092117c1d68241125e02040fc8d550b421d1c6b5884901da39dc6bd80050b5235f2042c07300a902061a8803705ee20d404a928a80ff02f4038888280e701cc01186a7017a01c400b86a51316249c08d40738d4e01241f940558d4a1a9c02a898a80df1a9c35287fa80d71a9440a405d923e2582029c6911da500f63538ebd106a0902011c023007a0d44029405586c2214a029c0230d4e1a9405e80370092014a01bc6a70d4a090402e40238a4200dc0118521080500f602a8061009200f2030c0570d4a0d6435382411ae224bc1a38073002e4cfc034837b1b45015602a80579172258a02ac69500aa0b34165895680ab00f40248f91269a4d944e4851f0a42015481986df02da08044c24055800e1a9c12086a91aba36ac6778d71088610f402a8da51b4e24441fe83c70715014e2908198807b148401bc6a50d4e0662017c6a70d4a241a011c5210d4e1a9403640159a6a15cc68e4007807a008c5b08023000e4a4c5cf4007805e10dc00a8061005e2de40038037005e01ac0178c6718f2008c352922318c2313c997837325460d141aa40378a5e008a00ac02f16f2001c011802b002a00bc63c86b900d6008c171802f18ce31e43529223265e31841b9839d254602ca00ac02f086d001e0178037000e0cb458e40078046005400340378a46008a017c037005e2c8a01bc03705c6008c352805300ae40ec91192a3162e067c46e4057a076008c02980370d4a488c951836105c62eec3d488dc80a700dc01e82e301ce036a01ec533004500de137802f00461a940158037173e024c17c922908ba40ec9118f590292015c02d870303ea080c0a78682806f02fc13785dd173e008c01582f90aee047c357402f973e008c003802f004602fc2ee895106ae1da4000402fa04e0952011cb9f04de308c8ac82e30c5202fa00bc017017a01c400884c31c3621e405e80231f5a051401782650b0a004473b8150805f004433681fb01c21df414691150f3248bc941806e802f0044932400b8d1e002c00b80110115008e00881fa802f002c347899301a9002e00b800b00462bfc1b380170d82008c36680710d922cc459981870c1e03ba011c0170d9200bc33980231f92005c011802f06c219cc36483748047005c35586c9005e1b6440687c50d96))) (q (q (ReplayFast.packedGroup 6 0x2cb203cc011161901de0088af680e3004456f405780222cda029c011181d013e0088bcc80830044605403f80222f6a017c011120900b60088b668053004451a40178022268200aca17002302f400b8011005245640498015009d00a6014802d005e18a426c402d8052004400b88710b7e00b447d80c10dae0d6499d82a300f6175200bc071040a00b400b80b5019100b619881bf0022049a00ac3611ef900460388053040a014c05e80710022148404c805300e202f404a891d0082202c7a780150126335c04d8fa8802b014c0388095017a004400a803f116e0e4c1558090802b014c04a8099123a005403c802d00ae01c4451807900ee15d4074407780e218e202bc07100a602f41e9802900ae01dc043807e81372ffc1bf8b98810f00a431483f506fe021a03fc07122a6026a03bc05300fd015e0388cd7191633242598f86805b00540298071017a00442e286cf09a610841a58056802b014c03880bd002217140a280772606014c04a80710132247401480150c52335a00ac05301322474016808700a617741b28014813718a4659402d813200c404d8053017a025448e808706fe00b204dc07100a602f404c891d005218a45cc40778b8a213413286690c7900b6038802301360e4c0168041099201da04dc07112662e6a04cc05305850256029887880ef204c3f7880b1e9e20343ec807100460e4c29e845313f644ec32192311992322c9298cd680a702f401480530c5a001a029c07724924e7402991d107b2005c2fe86d9101a1f14049804f06c223cc5ec40938c5200a203dc44f0795014e2608219028100de08c890a805301c4014832900521d8c00b8037000e07dc0294037a6ee02540a180170052024c05e807b0caa2e7436c880b1e9e0d8401b8a36812b02f430790f907b2005c0148361144e28dc51888e527460e9c514402980e2284420f8017012628644ba8fa310261fbc04a88fb140e02640a184b324a62394356856d047608f401480228133005c50c80931f46202c7a7841f12ea00de614803711c9025620f8fad12e9024e04980bb140200c4480409386c21d8c018804c811b14b40034071817a01c2035c06b0045022e18e83770511021e26d861b125902161ed80068103231c0f14005800a02c203ec005246901e6002885080e70014273406b800a488a030c00520bd017e00292b680af00143514055800a1b82029c62d0c4e050a023c55b004500be36b804722b2100c01740478806014c02b8055008e190c00b8b9d21f20f6404391610db2008c406880b0f8a3d3c02f40478b7e026402388fa80bf005c8108b2f156e2b0202bc05300aa005c47d805700be0ffc7da81f7037d015e87c805280ab23fc029915926ee4992029c0710023004426140419f460c62016ccb513462f82008c3f30082001c02b802d00a6004430489e70c120a541cf836f1f46204c3f7880d0f6a1e142e5822d134e277c4e792a5095e4b642d785790aea275c28d89d109fe04c402a4053800e010402b802d0c12118c008860913ce3e8c40987ef10163d3c1b789a700a6008c8bc8f9f11de07941b9915d13c9014e0028f94805b01043048053020e1b5c03081ff083200b40cc4061800a001c02b8fa310163d3c40687c500ba182403080372446320459790410045018636b819880bb00147ac4057800a264c0b3405380222272020c609000e18b45084037800a0be44849223004500c60028992805f001c01786150c32290a017c007180e18b4614402382fe01ac029805700c2008c003802f0a5e148c9978b2f19220dcc01884af083a05bc0a5402f806e010402b852314ce008c02b932f06ae148c0298061000e0f6c26f806b08d6017498687c50fd600bc33984b10c2201cc7c08e53065e32ec9a38ead24a601b627a8f30805f01ac0298061000e00bc07b8a6c805f015c0a5818b02de00ba01bc06b00a6015c011805d00c2001c5c5852303fe0d5c5c283b7261a03dc16e87c90f8a052c38887eb02de19f401b404180a6018400383db09be11ac02b802300ba07fc1ab83b700da0ff403982f91ca6090404f8041119a3bb2039c06b00a601840038f2d095e12c465e406d80ae017403080070056394c04f8001049e18ac6614053804601b409d8fad00a6015c011805d02de07fc1ab932f01f604dc14581a710fd01be212800680db015c01181ff06ae37d49518181164d01ae299805680c314d402b405d96c2015a02dc611000d015e02d80570bb1016e1af836715d9015e0c6805726b618a450683611455015e8ac818a80ab39cc23a405397d20d845a240498962001a01fc0051ea900f61ef8006806f2e340158b8e806314d4003852f165e148c1ab852f193632440158e53193e32749898101029500be0158a6e8047008c1b08996804726c41b78aec802b246c4f1897b0c5208ac4f24005802a05d400a80051b2e008c22686871b5619ec0028d97002a1a9c348868f0d4a241c0a1860104fa04fc6b84023800e008c6d3843b1b55008e00380231b4a11046d54023802a1a9c3548e98802b00540028686802b008c00286a70d4a00bc2ee8031002a050c01b8ced1b12360476b80491ff100de3528015028600c401785dd00460014353803f048222fc10780371dae00f46c38ea500933f7c38c900300f900f633d8142806f00540248142802b008c00a82810079) (ReplayFast.packedGroup 6 0x1400380cf207e0232003c0030a4600442178f31011a000c2918013003200442178f3100560004033816102d647b40b880231d5a3a4c737832b1dba3c6c0858043037a0adc007802701a6001c0d2400f8006058475681711dba06f40b58e9323da39bc021819d000a0144009852300220004107823f052a451c89482530492003c08b40278356035402b40198006004c0008067000a148c2978ec308ba09047968429052a3cc403783bb02c205ac8f6817100a23ab47498e6f1dba0914085804b2286083c06d4013800600a4002813f1c32004c00a87ff1e3603c42ee8063043214cc2918265217a037407082b305b23c8c7c985a31e763ce46ed849d039a062447180c505ce1e546e88382802b2d84001401380062d849124005800600140158013002a3c6c011810f00320002011c02906020a548f680411cdd00660018029000a394c01580151e360c0416591c3055d0056009827d1ddd004e00180290a46020400180050056394c0a18533001e016c53a400f800600a4015814310f6000c291809700323cc434e88e2800b0014472800300523bbc002800f1c3214cc2f88523021e004c13d80011e360b2c18082ff1cee235c01f8068801f000c01485330a4614bc0b0816b23da05c47568e931dba042c02c80230e760b140138013001e035c7b7806d1e71003e7968e6f1e6e219400781231f7900167778295000a3c6c00a8e6f008a38640b0816b02e23ab47498edd037a0e9474a404584f6013200ac29523da386413d80150286000c2998523243201d200ac0031c320564390878104f603c43398e5303060bac78882b723860002002c0290006148c0228e6f23da03fc002810f00020b2c02a83051ca6011c13380e5006a0052002c029000647b429985230a5e009c02386e90222001416682cf1bb6238a023c003015a14cc2918e771ca6430403e804708f601bc4cf842f085a036406f80331191011600182951dde148c022804f1ca60bec179805302c205ac0b888c501063ab47498edd1e5a007c010810b2286099c216872500023cc41dd81a280a7000c291852f1c320134087800104ce00d43638014809f0a5477780411c3209fc026c0030a5e009c23586f2808300a40b0816b02e241144258ead1d263b741668321228d00fe2ba8f38805f148c001402d95d200a60518002804f0ff41268f2c804b10ac0374023a3da2f7200dc19504b100660528928802f02940248a568013023470a808d00110056216806e8023394c001400b9c223bac13d8f14801303247984003816e000a002c0dd1f49000e04d8005002e000c02a85690131001604c800500ba000a002c36100160014095809d013600c4032804d00a600fc04380a703fe2654027800924a624a43f580a10f8a3e0c95e83d923a202ba005c0650ce60d8404a806506c2026c017800b016100160588065013600c41b08011009a014c00a80a7010e461c55687c50c8619143f580a10b5644ec0028008802b026c032867306c2014c0088015012a00bc018804d00ca3eb402780090032184c0504019818602144a384e500e61f3418482ec802b026c0328361005e027c005c6130142030c0604009809a12cc02740058f8e008a001c0290126000c277809d0112169c0138055005a01dc05080410112000c2b780650b4e00a473b807b0172005400d80708007019404d802900fe00a41b0809d0156002c04880990032429c8ee86fb07220e3c001810d00120094002934f24fa20d404780a10c6a0a3c30380af1312048402f81250ea900662cc8091013a165c41a8e7700060ed41c686f5000a163c8b5913b003101fe1b0807e8157393c0498028811302fc020c361005302f405a809d016e01540448e770082009c01486130156028205ac05500ee0262046c0b50196386203ac0c1011a046a039c07300e902e605d80b901dd023e047855681b3036479b40db83421c9206ccf390a763b1a04fc0af0466005c04f4007881a001a06ac40f000d034e205800681a310d400340cb8876001a064c447000d02d621f8006814b12d400340978822001a046c61d000d022629c856a804711840114079830a008a03bc55d004501ce269802280cb02d4052405780ca0222016c07310b5005e00b80b501dd005e339898b00f200b400b80b50132027407780570142184c00a405781de00c405d80770b7a025c02b84cd0a3604f403f9255011a0fbc1bf80d100e1025e077807b006202ec259809101921ed43e280cb0186001c1ed847509ca025c09581ff2421032e42b807e8193005405d80910fd60304061893700fd030e07a83a6818318ac003408d8dfe023200bc0b5004600b40778017017f02ec05ec031013101e638b807901de00b405d801722c2008a03cd15900f20d7c03b40b9896601ea00bc017017a01c47d6807b096602e402b851b00fe26bc45692e6817b1ae400b8fad00ee01ec1bf84b3073902e666680070ae202e4263845322d6190c05e930b104902f604892910bf2028407a807e81731f643f59252816f393c04c40b5813a456404d40b3895e001a00bc01706ca01da058c361005100460088c0c815f004470740a7802247f2052c01105d102860088c06813f0044497409d8022205204dc011063502660088362812b0044429409380221e22048c0111179021e0088be680ff00445a0407b8022)) (q (ReplayFast.packedGroup 5 0x640008a09002602ec73b88e30006284401e806b0f8e15c498a80b3140d0006009801d0006005400392c101760064007801d1cee2d6c598800b000a2cec1b4899b0daa2a6c0008010801f007473b801b002a0064960800b002608ac00792a110421f143068b33007a0064599800b20420dac035899c804b15c498a400b803e002c0278021802a01cc00e401f8006007602f8063004e184c03a801d004200ac00f4021804e018c30f8064803f006411e801523a2016c1e3801307fd007603180270c3e23ec032401b95f2011a00bc8e3196e0132008c0190035003e3298044801b0d9c020400b809618340264009807a16e432d40018f660002002c059000301b4017800100260044002800902c20002002c42d085e00cc06f815a80030044009800d006e001c0078001000a23940018193052a393c02a83fd049a384c00581ad12e639a2005ce13032625cc0bb80611cd10016003800d001e0004001800508ba000c01d800b00dd0016003800d001e000400180050d69002e017842c800b09ac13480e1006a36fc0124001800a005c0008071084648ec4199225003a050c005806700d1003e02e8036801b00640038037002600bc0b58171001a000c8f6873b07fa001473b800f003e033c7dc842f00d201f200fc019000e00dc009802f02d605c400691ed00061cec1fe800f165e064c81f8083003e00e4134800101524b547548ed91cd23bb40de898f2251003e0028e77016601240418021085a003c0144049800a02cc0678fb9085e00a2006d1ed001a0334135800500021cec00b401d800a029403486bc802f00740248017014a03e46414049828632341278b7c803b02cc0248155028500368f681af112e020c010842d003a037c03b800d00f21cec002883f10ca00a200ec083003a47b40ab4029805201f201bc0370006197c0038005002602944cc40378022109c01b860d07d901f678f80d11e41005e00b800480cf02cc014c02900ce2dfa03dc02d007a0214029404186c20102014c029011500ae0148138800700ac00140778336000a03ac02906e101ce0638002807700ec001407192a2000a036d181000501a6014827280cf00a41bb40658052130a031c02909b1017e01481fa80b70e6c001405980520b4a02bc51d0005014e0148c1c80a300a4616404f80522c22026c0291405012e0148b06808f00a4587404580522b42021c029186d01060148b68807f00a45d64027805230a2011c029022900662978002802714d4001400f80520e52003c53300050016001853500062d840018029002600040028007019e40fc70c800f1e62129425392c70f0e376c13c88e2801f) (q (ReplayFast.packedGroup 2 0x7473b806b008600c402e805100a601ec0598024800f007c00183ec800b0d9c0004003803200b40008003002a0032001c0130002000c017802280070004185800880030074000800500ae282c2138019000228240098003142200f47c187c31e9e39dc47186b700d6005c1fd400580022394000801d084e) (ReplayFast.packedGroup 0 0x83670042000c0008361007d000e00380050006007c0098019005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31934 : (runProg 6 (evenMask 217) (s31934,get4 s31934 0) p31934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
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
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h104 h108 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31934 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z797 76),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1761,(R Z5575 u93 93),Z1761,Z1761⟩,⟨(R Z2663 u116 116),Z6811,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4192 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u52 Z989 52),(R Z5184 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5732,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7070,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4414 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1230 u84 84),(R Z5343 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u108 Z2217 108),Z6038,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3317,(R (R Z7592 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z625,(R Z4921 u90 90),Z625,Z625⟩,⟨Z1574,Z5464,Z1574,Z1574⟩,⟨Z2426,Z6406,Z2426,Z2426⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R Z5102 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,Z5607,Z1799,Z1799⟩,⟨(R u52 Z2680 52),Z6856,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z287,(R Z4276 u90 90),Z287,Z287⟩,⟨(R u30 Z1090 30),(R Z5206 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2018 71),Z5769,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z7185,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4477,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5361 u90 90),Z1358,Z1358⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6122,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3357,(R Z7734 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u30 Z666 30),(R Z4950 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u30 Z1609 30),(R Z5510 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2451,Z6530,Z2451,Z2451⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5124 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u52 Z1830 52),Z5655,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6892,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4314 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5276,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2056,Z5827,Z2056,Z2056⟩,⟨(R u121 Z3045 121),(R Z7322 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z506,Z4586,Z506,Z506⟩,⟨Z1386,(R Z5388 u90 90),Z1386,Z1386⟩,⟨(R (R Z2320 u46 46) u61 61),Z6202,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,Z7800,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z714 7),Z4990,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1669 1),(R Z5527 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2541 121),Z6718,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩⟩,⟨⟨⟨Z88,(R Z4146 u84 84),Z88,Z88⟩,⟨Z958,(R Z5151 u84 84),Z958,Z958⟩,⟨(R u117 Z1905 117),Z5682,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2859,(R Z6961 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z332 71),(R Z4375 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1191,(R Z5326 u90 90),Z1191,Z1191⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5962,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z7471,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4688,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5411 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2388 126),Z6318,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3475⟩,⟨⟨(R u71 Z751 71),Z5041,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z5553 u93 93),Z1729,Z1729⟩,⟨(R u52 Z2619 52),Z6780,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z801 76),(R (R Z5078 u84 84) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1765,(R Z5580 u93 93),Z1765,Z1765⟩,⟨(R u52 Z2668 52),Z6817,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4255 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1047 u53 53),(R Z5191 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z7097 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,(R Z4420 u93 93),Z387,Z387⟩,⟨Z1235,(R Z5347 u90 90),Z1235,Z1235⟩,⟨(R u108 Z2223 108),Z6054,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3323,(R Z7613 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z638,Z4932,Z638,Z638⟩,⟨Z1584,Z5480,Z1584,Z1584⟩,⟨Z2435,Z6450,Z2435,Z2435⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3903 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R (R Z5106 u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1813,Z5630,Z1813,Z1813⟩,⟨(R u52 Z2684 52),Z6866,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨Z291,(R Z4283 u90 90),Z291,Z291⟩,⟨Z1114,(R Z5223 u93 93),Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z5790,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7249 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z436,Z4490,Z436,Z436⟩,⟨Z1368,(R Z5367 u90 90),Z1368,Z1368⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6138,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3375,(R Z7741 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z689,(R Z4966 u93 93),Z689,Z689⟩,⟨Z1638,(R Z5514 u93 93),Z1638,Z1638⟩,⟨Z2463,(R Z6546 u28 28),Z2463,Z2463⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4102,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z919,(R Z5131 u84 84),Z919,Z919⟩,⟨(R u108 Z1846 108),Z5662,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2834,(R Z6896 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z319 71),Z4322,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5300,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z5842,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3055 121),Z7367,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4602,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1390,(R Z5395 u90 90),Z1390,Z1390⟩,⟨Z2334,Z6234,Z2334,Z2334⟩,Z3428⟩,⟨⟨(R u7 Z722 7),Z4996,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R Z5534 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6740,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u84 84),(R Z5159 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,Z5691,Z1919,Z1919⟩,⟨(R u117 Z2864 117),(R Z6993 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4384 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,(R (R Z5330 u90 90) u93 93),Z1203,Z1203⟩,⟨(R u108 Z2173 108),Z5978,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7517 u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),Z4704,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5418 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2394 126),Z6346,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3501⟩,⟨⟨Z774,(R (R Z5057 u84 84) u90 90),Z774,Z774⟩,⟨Z1741,(R Z5560 u93 93),Z1741,Z1741⟩,⟨Z2629,Z6793,Z2629,Z2629⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R Z5082 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z5587,Z1773,Z1773⟩,⟨(R u52 Z2672 52),(R Z6839 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4260 u90 90) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5196 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1987 7),Z5753,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z7130 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4442,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1250 57),(R Z5352 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2232,Z6070,Z2232,Z2232⟩,⟨Z3335,(R (R Z7647 u28 28) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z651 u93 93),(R Z4940 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1589,Z5488,Z1589,Z1589⟩,⟨Z2440,(R Z6474 u104 104),Z2440,Z2440⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z877,(R (R Z5110 u84 84) u93 93),Z877,Z877⟩,⟨Z1817,Z5637,Z1817,Z1817⟩,⟨(R u52 Z2691 52),Z6884,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨Z295,(R Z4291 u90 90),Z295,Z295⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5228 u93 93),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2042,Z5802,Z2042,Z2042⟩,⟨(R u57 Z3021 57),Z7262,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z460,Z4510,Z460,Z460⟩,⟨Z1374,(R Z5376 u90 90),Z1374,Z1374⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6170,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3384,(R (R Z7749 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z701 u94 94),(R Z4971 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5519 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u108 Z2481 108),(R Z6582 u104 104),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4128 u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,(R Z5136 u84 84),Z928,Z928⟩,⟨(R (R Z1867 u104 104) u116 116),Z5669,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2850,Z6919,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z324 71),Z4342,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5314 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z5854,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R Z7413 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4630,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1426 76),(R Z5400 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2345 u125 125),Z6262,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3445⟩,⟨⟨(R u71 Z736 71),Z5015,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),(R Z5542 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2576 52),(R Z6754 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,(R Z5169 u84 84),Z973,Z973⟩,⟨Z1931,Z5696,Z1931,Z1931⟩,⟨Z2876,(R Z6998 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z340 7),(R Z4391 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,(R (R Z5334 u90 90) u93 93),Z1210,Z1210⟩,⟨Z2200,Z5994,Z2200,Z2200⟩,⟨Z3255,(R Z7547 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4730,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5432,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2404,(R Z6362 u28 28),Z2404,Z2404⟩,Z3517⟩,⟨⟨(R Z783 u12 12),(R Z5062 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1750,(R Z5565 u93 93),Z1750,Z1750⟩,⟨Z2655,Z6797,Z2655,Z2655⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R (R Z5087 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z5593,Z1789,Z1789⟩,⟨(R u52 Z2676 52),(R (R Z6843 u28 28) u104 104),(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨Z267,(R Z4266 u90 90),Z267,Z267⟩,⟨Z1079,(R Z5201 u90 90),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z5761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7155,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4452,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1305 30),(R Z5356 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u108 Z2271 108),Z6090,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3351,(R Z7691 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u30 Z655 30),(R Z4945 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1603 u93 93),Z5496,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2446,Z6502,Z2446,Z2446⟩,Z3613⟩⟩,⟨⟨⟨Z35,(R Z4060 u90 90),Z35,Z35⟩,⟨Z887,(R Z5115 u84 84),Z887,Z887⟩,⟨Z1822,Z5644,Z1822,Z1822⟩,⟨(R u117 Z2764 117),Z6888,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4306 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R Z5233 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,Z5817,Z2052,Z2052⟩,⟨(R u57 Z3031 57),Z7295,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4555,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1379,(R Z5381 u90 90),Z1379,Z1379⟩,⟨Z2295,Z6186,Z2295,Z2295⟩,⟨Z3390,(R (R Z7760 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z705,(R Z4976 u93 93),Z705,Z705⟩,⟨Z1659,(R Z5523 u93 93),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z6678 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4138 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z940,(R Z5142 u84 84),Z940,Z940⟩,⟨(R Z1895 u53 53),Z5675,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2854 117),Z6934,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4370 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5321 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z5866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7445 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z531,Z4662,Z531,Z531⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5406 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z6302,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3469⟩,⟨⟨(R u71 Z745 71),Z5028,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z5548 u93 93),Z1712,Z1712⟩,⟨(R Z2611 u118 118),Z6766,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3735⟩⟩,⟨⟨⟨Z164,(R Z4186 u84 84),Z164,Z164⟩,⟨(R u52 Z980 52),(R Z5178 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1957,Z5701,Z1957,Z1957⟩,⟨Z2888,Z7056,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z344 7),(R Z4402 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,(R (R Z5339 u90 90) u93 93),Z1223,Z1223⟩,⟨(R Z2210 u44 44),Z6018,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7588 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z599,(R Z4909 u84 84),Z599,Z599⟩,⟨Z1558,Z5449,Z1558,Z1558⟩,⟨Z2411,Z6378,Z2411,Z2411⟩,Z3524⟩,⟨⟨(R u76 Z790 76),(R Z5070 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1755,(R Z5570 u93 93),Z1755,Z1755⟩,⟨Z2659,Z6807,Z2659,Z2659⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,(R (R Z5075 u84 84) u90 90),Z798,Z798⟩,⟨Z1762,(R Z5576 u93 93),Z1762,Z1762⟩,⟨(R Z2664 u116 116),Z6812,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4200 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1023,(R Z5185 u84 84),Z1023,Z1023⟩,⟨(R (R Z1974 u104 104) u118 118),Z5733,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7072 u28 28),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4415 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),(R Z5344 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2220 108),Z6042,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3318,(R Z7594 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z626,(R Z4923 u93 93),Z626,Z626⟩,⟨Z1577,Z5467,Z1577,Z1577⟩,⟨Z2427,(R Z6410 u28 28),Z2427,Z2427⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R (R Z5103 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,Z5614,Z1803,Z1803⟩,⟨(R u52 Z2681 52),(R Z6858 u104 104),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z288,(R Z4278 u90 90),Z288,Z288⟩,⟨Z1103,(R Z5207 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z5774,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7217 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4478,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R Z5362 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6126,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3359,(R (R Z7736 u28 28) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z679,(R Z4951 u90 90),Z679,Z679⟩,⟨Z1614,(R Z5511 u93 93),Z1614,Z1614⟩,⟨Z2452,(R Z6534 u28 28),Z2452,Z2452⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4074,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R Z5125 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1831,Z5656,Z1831,Z1831⟩,⟨Z2825,Z6893,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R Z4315 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5279,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5829,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7329,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z512,Z4590,Z512,Z512⟩,⟨Z1387,(R Z5389 u90 90),Z1387,Z1387⟩,⟨Z2323,Z6210,Z2323,Z2323⟩,⟨Z3424,(R Z7826 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z716 7),Z4991,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5529 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6724,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,(R Z5155 u84 84),Z961,Z961⟩,⟨(R u117 Z1909 117),Z5686,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2860,(R Z6982 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z333 71),(R Z4376 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R (R Z5327 u90 90) u93 93),Z1193,Z1193⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5966,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3211,Z7490,Z3211,Z3211⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4692,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5415 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2390 126),Z6326,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3489⟩,⟨⟨Z754,Z5042,Z754,Z754⟩,⟨Z1734,(R Z5554 u93 93),Z1734,Z1734⟩,⟨(R u52 Z2620 52),(R Z6783 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z803 76),(R (R Z5079 u84 84) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1766,(R Z5584 u93 93),Z1766,Z1766⟩,⟨(R u52 Z2669 52),Z6822,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4256 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5193 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),Z5742,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z7100,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4422,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5349 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2224 108),Z6058,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3324,Z7615,Z3324,Z3324⟩⟩,⟨⟨(R Z646 u93 93),(R Z4937 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1585,Z5481,Z1585,Z1585⟩,⟨Z2437,(R Z6454 u28 28),Z2437,Z2437⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3911 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,(R (R Z5107 u84 84) u93 93),Z859,Z859⟩,⟨Z1814,Z5631,Z1814,Z1814⟩,⟨(R u52 Z2685 52),Z6868,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨Z292,(R Z4284 u90 90),Z292,Z292⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5225 u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2035,Z5791,Z2035,Z2035⟩,⟨Z3018,(R Z7250 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨Z1369,(R Z5370 u90 90),Z1369,Z1369⟩,⟨(R u108 Z2282 108),Z6146,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3376,(R Z7742 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z693,(R Z4967 u93 93),Z693,Z693⟩,⟨Z1640,(R Z5515 u93 93),Z1640,Z1640⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6550 u28 28) u104 104),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,(R Z5132 u84 84),Z922,Z922⟩,⟨Z1848,Z5665,Z1848,Z1848⟩,⟨(R Z2846 u53 53),Z6898,(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨(R u71 Z320 71),Z4330,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5301,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z5844,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3056 121),(R Z7378 u104 104),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4614,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,(R Z5396 u90 90),Z1391,Z1391⟩,⟨Z2336,Z6238,Z2336,Z2336⟩,Z3430⟩,⟨⟨(R u7 Z723 7),Z4997,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z5539 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6741,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4166 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u84 84),(R Z5162 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,Z5692,Z1924,Z1924⟩,⟨(R u117 Z2865 117),(R Z6994 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4386 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1205,(R (R Z5331 u90 90) u93 93),Z1205,Z1205⟩,⟨(R u108 Z2177 108),Z5982,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7522 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4706,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5419 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2396,Z6350,Z2396,Z2396⟩,Z3503⟩,⟨⟨(R Z779 u12 12),(R Z5058 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1743,(R Z5561 u93 93),Z1743,Z1743⟩,⟨Z2632,Z6794,Z2632,Z2632⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z5083 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,Z5588,Z1779,Z1779⟩,⟨(R u52 Z2673 52),(R Z6840 u28 28),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4262 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1070 u93 93),(R Z5198 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z5754,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4443,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5353 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,Z6074,Z2233,Z2233⟩,⟨Z3337,(R Z7668 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z652,(R Z4942 u90 90),Z652,Z652⟩,⟨(R Z1600 u93 93),Z5491,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2441,Z6482,Z2441,Z2441⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4050 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z879,(R (R Z5112 u84 84) u93 93),Z879,Z879⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨(R u117 Z2757 117),Z6885,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z296,(R Z4294 u90 90),Z296,Z296⟩,⟨Z1129,(R Z5229 u93 93),Z1129,Z1129⟩,⟨Z2044,Z5804,Z2044,Z2044⟩,⟨(R u57 Z3022 57),(R Z7273 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4530,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1375,(R Z5377 u90 90),Z1375,Z1375⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6174,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3385,(R Z7751 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z702 u94 94),(R Z4972 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5520 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u108 Z2487 108),(R Z6610 u104 104),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4131 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,(R Z5137 u84 84),Z932,Z932⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨(R Z2851 u53 53),Z6920,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z325 71),Z4350,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5315 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),Z5855,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),Z7416,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4646,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1427,(R Z5401 u90 90),Z1427,Z1427⟩,⟨(R Z2346 u125 125),(R Z6274 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3446⟩,⟨⟨(R u71 Z739 71),Z5021,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R Z5544 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,Z6757,Z2596,Z2596⟩,Z3719⟩⟩,⟨⟨⟨Z141,(R Z4180 u84 84),Z141,Z141⟩,⟨(R u52 Z974 52),(R Z5172 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1937,Z5697,Z1937,Z1937⟩,⟨Z2878,(R Z7017 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z341 7),(R Z4394 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1212,(R (R Z5335 u90 90) u93 93),Z1212,Z1212⟩,⟨Z2204,Z5998,Z2204,Z2204⟩,⟨Z3256,(R Z7568 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4904 u84 84),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨Z2406,Z6366,Z2406,Z2406⟩,Z3519⟩,⟨⟨(R u76 Z785 76),(R Z5065 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1751,(R Z5566 u93 93),Z1751,Z1751⟩,⟨Z2656,Z6799,Z2656,Z2656⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z5096 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,Z5595,Z1790,Z1790⟩,⟨(R u52 Z2677 52),(R Z6845 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z268,(R Z4267 u90 90),Z268,Z268⟩,⟨Z1082,(R Z5202 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5762,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z7158 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4466,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5357 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6110,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3352,(R (R Z7692 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z657,(R Z4946 u90 90),Z657,Z657⟩,⟨Z1604,Z5498,Z1604,Z1604⟩,⟨Z2448,Z6506,Z2448,Z2448⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4066 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R Z5120 u84 84),Z897,Z897⟩,⟨(R u52 Z1824 52),Z5650,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6889,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4307 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R Z5234 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,Z5818,Z2053,Z2053⟩,⟨(R u57 Z3032 57),(R Z7297 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4566,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1381,(R Z5384 u90 90),Z1381,Z1381⟩,⟨Z2310,Z6190,Z2310,Z2310⟩,⟨Z3412,(R (R Z7762 u28 28) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),(R Z4977 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5524 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),(R Z6686 u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4140 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,(R Z5146 u84 84),Z941,Z941⟩,⟨(R Z1897 u53 53),Z5677,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2855 117),(R Z6936 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4371 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5322 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z5868,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3107 108),(R Z7446 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z545,Z4666,Z545,Z545⟩,⟨(R u30 Z1450 30),(R Z5407 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2382 126),Z6306,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3470⟩,⟨⟨(R u71 Z746 71),Z5029,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,(R Z5549 u93 93),Z1723,Z1723⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6769 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3737⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4187 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z982,(R Z5180 u84 84),Z982,Z982⟩,⟨Z1959,Z5705,Z1959,Z1959⟩,⟨(R u52 Z2897 52),(R Z7058 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4403 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,(R Z5340 u90 90),Z1224,Z1224⟩,⟨(R Z2212 u44 44),Z6026,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7589 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z620,(R Z4915 u84 84),Z620,Z620⟩,⟨Z1560,Z5457,Z1560,Z1560⟩,⟨Z2413,(R Z6382 u104 104),Z2413,Z2413⟩,Z3545⟩,⟨⟨Z794,(R Z5071 u84 84),Z794,Z794⟩,⟨Z1758,(R Z5571 u93 93),Z1758,Z1758⟩,⟨(R Z2660 u116 116),(R Z6808 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,(R (R Z5076 u84 84) u90 90),Z799,Z799⟩,⟨Z1763,(R Z5578 u93 93),Z1763,Z1763⟩,⟨Z2665,(R Z6813 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z194,Z4230,Z194,Z194⟩,⟨Z1044,(R Z5186 u84 84),Z1044,Z1044⟩,⟨(R Z1975 u118 118),Z5736,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7073,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4416 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1233 u84 84),(R Z5345 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u108 Z2221 108),Z6046,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z629,Z4924,Z629,Z629⟩,⟨Z1578,Z5473,Z1578,Z1578⟩,⟨Z2428,Z6418,Z2428,Z2428⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R (R Z5104 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,Z5624,Z1805,Z1805⟩,⟨(R u52 Z2682 52),Z6863,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨Z289,(R Z4279 u90 90),Z289,Z289⟩,⟨Z1105,Z5216,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z5778,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7220,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4482,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R Z5363 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2279 108),(R Z6130 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3372,(R Z7738 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z680,(R Z4952 u93 93),Z680,Z680⟩,⟨(R u30 Z1620 30),(R Z5512 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2453,(R Z6538 u28 28),Z2453,Z2453⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4082,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5127 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1834 52),Z5658,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2830,Z6894,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z317 7),(R Z4316 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5292,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z5838,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z7355 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4594,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1388,(R Z5391 u90 90),Z1388,Z1388⟩,⟨Z2330,(R Z6214 u104 104),Z2330,Z2330⟩,Z3425⟩,⟨⟨(R u7 Z719 7),Z4992,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),(R Z5530 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6726 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4154 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u84 84),(R Z5156 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1911 117),Z5687,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2862 117),(R Z6987 u104 104),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z334,(R Z4382 u93 93),Z334,Z334⟩,⟨Z1195,(R (R Z5328 u90 90) u93 93),Z1195,Z1195⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5970,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3230,(R Z7491 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u76 Z584 76),Z4700,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5416 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2391 126),(R Z6330 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3495⟩,⟨⟨Z758,Z5044,Z758,Z758⟩,⟨Z1735,(R Z5556 u93 93),Z1735,Z1735⟩,⟨(R u52 Z2623 52),Z6786,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z808,(R (R Z5080 u84 84) u90 90),Z808,Z808⟩,⟨Z1767,(R Z5585 u93 93),Z1767,Z1767⟩,⟨(R u52 Z2670 52),(R Z6829 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4258 u90 90) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5194 u90 90) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1984 7),Z5744,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7104,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4423,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5350 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,(R Z6062 u28 28),Z2226,Z2226⟩,⟨Z3326,(R Z7626 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z647,(R (R Z4938 u90 90) u93 93),Z647,Z647⟩,⟨Z1586,Z5482,Z1586,Z1586⟩,⟨Z2438,Z6462,Z2438,Z2438⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3931,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R (R Z5108 u84 84) u93 93),Z864,Z864⟩,⟨Z1815,Z5632,Z1815,Z1815⟩,⟨(R u52 Z2686 52),(R Z6869 u104 104),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z293,(R Z4286 u90 90),Z293,Z293⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5226 u93 93),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2036,Z5796,Z2036,Z2036⟩,⟨(R u57 Z3019 57),(R (R Z7252 u28 28) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z450,Z4496,Z450,Z450⟩,⟨Z1372,(R Z5371 u90 90),Z1372,Z1372⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6150 u104 104),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3380,(R (R Z7743 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z696,(R Z4969 u93 93),Z696,Z696⟩,⟨Z1649,(R Z5516 u93 93),Z1649,Z1649⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6558 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,(R Z5133 u84 84),Z924,Z924⟩,⟨(R u108 Z1853 108),Z5666,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2848 u53 53),Z6900,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z321 71),Z4334,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5302,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z5845,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3057 121),Z7398,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z519,Z4618,Z519,Z519⟩,⟨Z1392,(R Z5397 u90 90),Z1392,Z1392⟩,⟨(R Z2342 u125 125),Z6242,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3441⟩,⟨⟨(R u7 Z725 7),Z5000,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R Z5540 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6743 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4168 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R Z5165 u84 84),Z969,Z969⟩,⟨Z1925,Z5693,Z1925,Z1925⟩,⟨(R u117 Z2866 117),(R Z6995 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4387 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1206,(R (R Z5332 u90 90) u93 93),Z1206,Z1206⟩,⟨Z2187,Z5986,Z2187,Z2187⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7523 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4708,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5420 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2401,Z6354,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R Z780 u12 12),(R (R Z5059 u84 84) u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1744,(R Z5563 u93 93),Z1744,Z1744⟩,⟨Z2651,Z6795,Z2651,Z2651⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z5085 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z5589,Z1787,Z1787⟩,⟨(R u52 Z2674 52),(R Z6841 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R Z5199 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5755,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7145,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4448,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R Z5354 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,Z6078,Z2241,Z2241⟩,⟨Z3339,(R Z7688 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z653,(R Z4943 u90 90),Z653,Z653⟩,⟨(R Z1601 u93 93),Z5492,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2443,Z6490,Z2443,Z2443⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4058 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R (R Z5113 u84 84) u93 93),Z882,Z882⟩,⟨Z1819,Z5641,Z1819,Z1819⟩,⟨(R u117 Z2758 117),Z6886,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4295 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R Z5230 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,Z5806,Z2047,Z2047⟩,⟨(R u57 Z3029 57),Z7275,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4534,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1376,(R Z5379 u90 90),Z1376,Z1376⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6178,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3386,(R Z7753 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z703 u94 94),(R Z4973 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5521 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6634 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4134 u84 84) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,(R Z5138 u84 84),Z935,Z935⟩,⟨Z1893,Z5672,Z1893,Z1893⟩,⟨(R u117 Z2852 117),(R Z6922 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4362,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5317 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z5860,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3069,(R Z7418 u104 104),Z3069,Z3069⟩⟩,⟨⟨(R u76 Z526 76),Z4650,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u76 Z1430 76),(R Z5403 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2347 u125 125),Z6294,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3447⟩,⟨⟨(R u71 Z740 71),Z5022,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R Z5545 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6759 u104 104),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3722⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4182 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z976,(R Z5173 u84 84),Z976,Z976⟩,⟨(R (R Z1950 u46 46) u54 54),Z5699,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u52 Z2884 52),Z7037,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4399 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1217,(R (R Z5337 u90 90) u93 93),Z1217,Z1217⟩,⟨Z2207,Z6002,Z2207,Z2207⟩,⟨Z3257,(R Z7578 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z4905 u84 84) u90 90),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1554,Z5438,Z1554,Z1554⟩,⟨Z2407,Z6370,Z2407,Z2407⟩,Z3521⟩,⟨⟨Z787,(R Z5066 u84 84),Z787,Z787⟩,⟨Z1752,(R Z5567 u93 93),Z1752,Z1752⟩,⟨Z2657,(R Z6801 u104 104),Z2657,Z2657⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z5097 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z5602,Z1791,Z1791⟩,⟨(R u52 Z2678 52),Z6849,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z269,(R Z4274 u90 90),Z269,Z269⟩,⟨(R u30 Z1084 30),(R Z5203 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1997 7),Z5763,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7173,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4470,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5358 u90 90),Z1341,Z1341⟩,⟨(R u108 Z2274 108),Z6114,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3353,(R Z7713 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z663,(R Z4947 u90 90),Z663,Z663⟩,⟨(R Z1605 u93 93),Z5502,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2449,Z6510,Z2449,Z2449⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4067 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R Z5121 u84 84),Z909,Z909⟩,⟨Z1825,Z5651,Z1825,Z1825⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6890,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4308 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z5241,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,Z5820,Z2054,Z2054⟩,⟨(R u57 Z3033 57),Z7298,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z484,Z4570,Z484,Z484⟩,⟨Z1384,(R Z5385 u90 90),Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6194 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3413,(R Z7777 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),(R Z4978 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5525 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6713,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4142 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z942,(R Z5148 u84 84),Z942,Z942⟩,⟨(R u117 Z1900 117),Z5679,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2856,Z6937,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z330 71),(R Z4372 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5324 u90 90),Z1182,Z1182⟩,⟨Z2131,Z5954,Z2131,Z2131⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7448 u28 28) u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4676,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1461,(R Z5409 u90 90),Z1461,Z1461⟩,⟨(R u126 Z2384 126),(R Z6310 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3471⟩,⟨⟨(R u71 Z748 71),Z5035,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,(R Z5550 u93 93),Z1724,Z1724⟩,⟨Z2613,Z6772,Z2613,Z2613⟩,Z3750⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4188 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u52 Z983 52),(R Z5181 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1968,Z5706,Z1968,Z1968⟩,⟨(R (R Z2902 u54 54) u64 64),Z7059,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4404 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,(R Z5341 u90 90),Z1228,Z1228⟩,⟨(R Z2213 u44 44),Z6030,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7590 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z621,(R Z4916 u84 84),Z621,Z621⟩,⟨Z1564,Z5461,Z1564,Z1564⟩,⟨Z2423,Z6390,Z2423,Z2423⟩,Z3546⟩,⟨⟨(R u76 Z795 76),(R Z5072 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1759,(R Z5572 u93 93),Z1759,Z1759⟩,⟨(R Z2661 u116 116),Z6809,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z800,(R (R Z5077 u84 84) u90 90),Z800,Z800⟩,⟨Z1764,(R Z5579 u93 93),Z1764,Z1764⟩,⟨(R u52 Z2667 52),Z6815,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4254 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5190 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5738,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z7095,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4418 u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1234 u84 84),(R Z5346 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u108 Z2222 108),Z6050,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3321,Z7609,Z3321,Z3321⟩⟩,⟨⟨Z632,Z4931,Z632,Z632⟩,⟨Z1579,Z5475,Z1579,Z1579⟩,⟨Z2431,(R Z6430 u104 104),Z2431,Z2431⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R (R Z5105 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,Z5629,Z1808,Z1808⟩,⟨(R u52 Z2683 52),(R Z6864 u104 104),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z290,(R Z4282 u90 90),Z290,Z290⟩,⟨Z1108,(R Z5222 u93 93),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z5782,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7224,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4486,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R Z5365 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2280 108),Z6134,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3373,(R Z7740 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z683,Z4960,Z683,Z683⟩,⟨Z1637,(R Z5513 u93 93),Z1637,Z1637⟩,⟨Z2454,(R Z6542 u28 28),Z2454,Z2454⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4086,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5128 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u52 Z1837 52),Z5661,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2832,Z6895,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z318 71),Z4318,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5298,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z5840,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R (R Z7357 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4600,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1389,(R Z5394 u90 90),Z1389,Z1389⟩,⟨Z2332,Z6222,Z2332,Z2332⟩,Z3427⟩,⟨⟨(R u7 Z720 7),Z4993,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z5531 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z6738 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4158 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R Z5157 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1914 117),Z5688,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2863 117),(R Z6992 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4383 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1200,(R (R Z5329 u90 90) u93 93),Z1200,Z1200⟩,⟨(R u108 Z2164 108),Z5974,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3231,(R Z7512 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4702,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5417 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2393 126),Z6338,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3498⟩,⟨⟨Z768,Z5046,Z768,Z768⟩,⟨Z1736,(R Z5557 u93 93),Z1736,Z1736⟩,⟨Z2625,(R Z6788 u104 104),Z2625,Z2625⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R Z5081 u84 84) u90 90),Z811,Z811⟩,⟨Z1770,(R Z5586 u93 93),Z1770,Z1770⟩,⟨(R u52 Z2671 52),Z6832,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4259 u90 90) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5195 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),Z5750,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z7106,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4425,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1248 57),(R Z5351 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z6066,Z2230,Z2230⟩,⟨Z3328,Z7631,Z3328,Z3328⟩⟩,⟨⟨(R Z649 u93 93),(R Z4939 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1588,Z5485,Z1588,Z1588⟩,⟨Z2439,Z6466,Z2439,Z2439⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3947,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z875,(R (R Z5109 u84 84) u93 93),Z875,Z875⟩,⟨Z1816,Z5633,Z1816,Z1816⟩,⟨(R u52 Z2689 52),Z6882,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨Z294,(R Z4290 u90 90),Z294,Z294⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5227 u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2041,Z5797,Z2041,Z2041⟩,⟨(R u57 Z3020 57),(R Z7254 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,Z4506,Z459,Z459⟩,⟨Z1373,(R Z5375 u90 90),Z1373,Z1373⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6158,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3382,(R Z7748 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z699 u94 94),(R Z4970 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1653 u94 94),(R Z5518 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6566 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4126 u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R Z5135 u84 84),Z926,Z926⟩,⟨(R u108 Z1859 108),Z5667,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2849 u53 53),Z6901,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u71 Z322 71),Z4338,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R Z5313 u90 90) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z5850,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z7411,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4622,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1393,(R Z5398 u90 90),Z1393,Z1393⟩,⟨(R Z2344 u125 125),(R Z6254 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3443⟩,⟨⟨(R u71 Z733 71),Z5006,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R Z5541 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6751,Z2560,Z2560⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R Z5166 u84 84),Z971,Z971⟩,⟨Z1928,Z5695,Z1928,Z1928⟩,⟨Z2869,(R (R Z6996 u28 28) u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z339 7),(R Z4390 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1207,(R (R Z5333 u90 90) u93 93),Z1207,Z1207⟩,⟨Z2189,(R Z5990 u28 28),Z2189,Z2189⟩,⟨Z3254,(R (R Z7526 u28 28) u104 104),Z3254,Z3254⟩⟩,⟨⟨(R u76 Z589 76),Z4724,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5424 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2402,Z6358,Z2402,Z2402⟩,Z3506⟩,⟨⟨Z782,(R Z5060 u84 84),Z782,Z782⟩,⟨Z1746,(R Z5564 u93 93),Z1746,Z1746⟩,⟨Z2652,(R Z6796 u28 28),Z2652,Z2652⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R (R Z5086 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,Z5592,Z1788,Z1788⟩,⟨(R u52 Z2675 52),(R Z6842 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z247,(R Z4264 u90 90),Z247,Z247⟩,⟨Z1077,(R Z5200 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5756,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z7153 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4450,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5355 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 Z2270 108),(R Z6082 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3341,(R Z7690 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z654,(R Z4944 u90 90),Z654,Z654⟩,⟨(R Z1602 u93 93),Z5493,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2444,(R Z6494 u28 28),Z2444,Z2444⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4059 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z885,(R (R Z5114 u84 84) u93 93),Z885,Z885⟩,⟨(R u52 Z1821 52),Z5642,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u117 Z2761 117),Z6887,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4304 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5232 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,Z5810,Z2048,Z2048⟩,⟨(R u57 Z3030 57),Z7294,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4542,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1378,(R Z5380 u90 90),Z1378,Z1378⟩,⟨(R u108 Z2289 108),Z6182,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3388,(R (R Z7754 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z704 u94 94),(R Z4974 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5522 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2507,(R Z6654 u104 104),Z2507,Z2507⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4136 u84 84) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z938,(R Z5141 u84 84),Z938,Z938⟩,⟨(R Z1894 u53 53),Z5673,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2853 117),Z6923,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4366,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5318 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z5861,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z7420,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z529 76),Z4654,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u76 Z1439 76),(R Z5405 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2377 126),Z6298,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3449⟩,⟨⟨(R u71 Z742 71),Z5023,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5546 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6765,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3733⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4184 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u52 Z977 52),(R Z5176 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1955,Z5700,Z1955,Z1955⟩,⟨(R u52 Z2885 52),Z7055,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4400 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,(R (R Z5338 u90 90) u93 93),Z1222,Z1222⟩,⟨Z2209,(R Z6010 u104 104),Z2209,Z2209⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7583 u104 104),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4907 u84 84) u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1557,Z5443,Z1557,Z1557⟩,⟨Z2408,Z6374,Z2408,Z2408⟩,Z3522⟩,⟨⟨Z788,(R Z5067 u84 84),Z788,Z788⟩,⟨Z1754,(R Z5569 u93 93),Z1754,Z1754⟩,⟨Z2658,Z6806,Z2658,Z2658⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z5099 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,Z5605,Z1797,Z1797⟩,⟨(R u52 Z2679 52),(R Z6851 u104 104),(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z270,(R Z4275 u90 90),Z270,Z270⟩,⟨Z1088,(R Z5205 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z5765,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z7179,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4474,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1353,(R Z5360 u90 90),Z1353,Z1353⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6118,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3355,(R Z7733 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u30 Z664 30),(R Z4949 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1606,(R Z5509 u93 93),Z1606,Z1606⟩,⟨Z2450,(R Z6514 u104 104),Z2450,Z2450⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4068 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5122 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1828 52),Z5654,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6891 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4310 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z5262,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,Z5823,Z2055,Z2055⟩,⟨(R u57 Z3034 57),Z7320,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4582,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1385,(R Z5387 u90 90),Z1385,Z1385⟩,⟨(R (R Z2318 u46 46) u61 61),Z6198,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3415,(R Z7798 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),Z4979,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1668 1),(R Z5526 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6716,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4144 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,(R Z5150 u84 84),Z943,Z943⟩,⟨Z1902,Z5680,Z1902,Z1902⟩,⟨Z2857,Z6959,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z331 71),(R Z4374 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1187,(R Z5325 u90 90),Z1187,Z1187⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨(R u126 Z3205 126),(R Z7469 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4684,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5410 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2386 126),Z6314,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3472⟩,⟨⟨(R u71 Z749 71),Z5036,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z5552 u93 93),Z1726,Z1726⟩,⟨(R u52 Z2616 52),Z6779,(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3752⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4190 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u52 Z986 52),(R Z5182 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5712,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z7069,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4412 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R Z5342 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2216 108),Z6034,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R Z3263 u125 125),(R Z7591 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z623,(R Z4918 u84 84),Z623,Z623⟩,⟨Z1566,Z5463,Z1566,Z1566⟩,⟨Z2425,Z6398,Z2425,Z2425⟩,Z3547⟩,⟨⟨(R u76 Z796 76),(R (R Z5073 u84 84) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1760,(R Z5574 u93 93),Z1760,Z1760⟩,⟨(R Z2662 u116 116),Z6810,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31934 ok31934)
