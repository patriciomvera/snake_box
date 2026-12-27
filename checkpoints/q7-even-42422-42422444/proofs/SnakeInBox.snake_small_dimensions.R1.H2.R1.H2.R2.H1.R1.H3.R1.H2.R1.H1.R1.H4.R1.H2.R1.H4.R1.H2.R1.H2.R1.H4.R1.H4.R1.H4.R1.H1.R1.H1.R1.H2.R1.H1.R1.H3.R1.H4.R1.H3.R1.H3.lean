import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s17274 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026943867054456904) (lf 155653) (lf 155653)) (lf 100617327796375) (lf 62129454243881) (lf 1080949679992307723)) (node (node (lf 10403094675) (lf 9150621013826612281444) (lf 10403094675) (lf 10403094675)) (lf 55530236715013) (lf 2023603) (lf 119857237147676)) (node (node (lf 119859250954395) (lf 828753601236353050) (lf 119859250954395) (lf 119859250954395)) (lf 102762974726248130400632900) (lf 3260681) (lf 1026915279751938092)) (node (lf 57727112241161) (lf 14832853149) (lf 3211591) (lf 112162668904506))) (node (node (node (lf 4630618117) (lf 8412670172889455689804) (lf 4630618117) (lf 4630618117)) (lf 16711688377) (lf 136905372803303) (lf 13690830859)) (node (node (lf 1286293) (lf 101166881873968) (lf 1286293) (lf 1286293)) (lf 12027664485213765386246) (lf 16712130775) (lf 1008911876090232872)) (node (node (lf 121506840682645) (lf 828755801064947750) (lf 121506840682645) (lf 121506840682645)) (lf 1108004270019068054) (lf 3211543) (lf 8486511174787770613804)) (node (lf 11068532865974057410572) (lf 15101304993) (lf 3408215) (lf 12885491776))) (node (node (node (lf 1122313) (lf 136353133035596) (lf 1122313) (lf 1122313)) (lf 1564735) (lf 7315693645) (lf 774704902646890524)) (node (node (lf 10134659209) (lf 8560081958509419560968) (lf 10134659209) (lf 10134659209)) (lf 1679437) (lf 1153058410315186360) (lf 1117009263874179112)) (node (node (lf 12953329821) (lf 101166881685552) (lf 12953329821) (lf 12953329821)) (lf 136903762043093) (lf 3277089) (lf 105565330604086)) (node (lf 1450033) (lf 1876069) (lf 3424613) (lf 8486511185782886891584))) (node (node (node (lf 94568470126724) (lf 119861129461846) (lf 94568470126724) (lf 94568470126724)) (lf 106115691323553) (lf 16175177961) (lf 7822284264148849655836)) (node (node (lf 14564139145) (lf 828753600296828940) (lf 14564139145) (lf 14564139145)) (lf 16107962572) (lf 17181802716) (lf 16643981352)) (node (node (lf 1417349) (lf 12348932166) (lf 1417349) (lf 1417349)) (lf 120960977617050) (lf 3424567) (lf 8486511180285328752694)) (node (lf 1466531) (lf 61029808136231) (lf 3424633) (lf 13690830920)))) (node (node (node (node (lf 548883) (lf 1035953265466703944) (lf 548883) (lf 548883)) (lf 9076653869361651925158) (lf 66528037642341) (lf 918828887084204043)) (node (node (lf 12013723795) (lf 136354743648356) (lf 12013723795) (lf 12013723795)) (lf 125907840311491) (lf 135255098540210) (lf 131951865233436)) (node (node (lf 18143888236565) (lf 882790194326568986) (lf 18143888236565) (lf 18143888236565)) (lf 990910679573217428) (lf 3195149) (lf 7822338316140471222316)) (node (lf 10994466657705893576714) (lf 14832804045) (lf 3162443) (lf 119859250413626))) (node (node (node (lf 1122437) (lf 116561923440716) (lf 1122437) (lf 1122437)) (lf 94905178115550791936065562) (lf 136355080093924) (lf 1080987063388209163)) (node (node (lf 1745045) (lf 972874284790382640) (lf 1745045) (lf 1745045)) (lf 57729259987013) (lf 16577650871) (lf 12885426216)) (node (node (lf 990879889489084556) (lf 101166210400294) (lf 990879889489084556) (lf 990879889489084556)) (lf 1777753) (lf 3326231) (lf 9150611975841031946284)) (node (lf 15906218155) (lf 1153045214430691488) (lf 3359067) (lf 8855355995265201438784))) (node (node (node (lf 106507) (lf 8265123246295321624660) (lf 106507) (lf 106507)) (lf 105565935583414) (lf 1941733) (lf 94568469331996)) (node (node (lf 12416458903) (lf 972878683709308936) (lf 12416458903) (lf 12416458903)) (lf 100344827939107644646129676) (lf 1007707) (lf 1035951066443415592)) (node (node (lf 123158188531868) (lf 882809992917844030) (lf 123158188531868) (lf 123158188531868)) (lf 16711885015) (lf 3424553) (lf 1026920777310076982)) (node (lf 62126769446957) (lf 13134604255219359170628) (lf 3408231) (lf 8486529200181396406336))) (node (node (node (lf 139275) (lf 9150593986731289870426) (lf 139275) (lf 139275)) (lf 1153027620231119024) (lf 17248952497) (lf 9150449837458353291292)) (node (node (lf 972878684649324680) (lf 693635711441780756) (lf 972878684649324680) (lf 972878684649324680)) (lf 14430150867) (lf 17248952545) (lf 9150422824656682041388)) (node (node (lf 1368103) (lf 127555697754216) (lf 1368103) (lf 1368103)) (lf 6241869909) (lf 3440955) (lf 131953610063926)) (node (lf 12282388627) (lf 1108013067185963174) (lf 3539321) (lf 1026937269984591944)))) (node (node (node (node (lf 1335443) (lf 1080990361923141704) (lf 1335443) (lf 1335443)) (lf 12953526455) (lf 66527500738601) (lf 1008906378532012043)) (node (node (lf 1220629) (lf 136355548954736) (lf 1220629) (lf 1220629)) (lf 125907840311429) (lf 2023543) (lf 1116987273641295912)) (node (node (lf 85837127663781805736280084) (lf 101165807747104) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 52232775721031) (lf 3211535) (lf 9150503889449974857772)) (node (lf 12550774955) (lf 53332690034775) (lf 3457357) (lf 131953878499386))) (node (node (node (lf 13221601413) (lf 9150593979034708475980) (lf 13221601413) (lf 13221601413)) (lf 104466155389082) (lf 15839543466) (lf 16107044875)) (node (node (lf 1237015) (lf 828744803935240200) (lf 1237015) (lf 1237015)) (lf 57729259986953) (lf 1693419988264583256) (lf 131948912115752)) (node (node (lf 2214846487) (lf 1044936279760633894) (lf 2214846487) (lf 2214846487)) (lf 53332287348809) (lf 3375389) (lf 131952938975276)) (node (lf 1062946280693907596) (lf 1876195) (lf 3539291) (lf 8265096213702441074752))) (node (node (node (lf 1155085) (lf 9150593983432754987092) (lf 1155085) (lf 1155085)) (lf 12819316918) (lf 16175177933) (lf 8486322014807327686684)) (node (node (lf 14564139159) (lf 882780298453483528) (lf 14564139159) (lf 14564139159)) (lf 13758931085) (lf 1007677) (lf 1080989262411497512)) (node (node (lf 1400995) (lf 1044939579503476798) (lf 1400995) (lf 1400995)) (lf 1117015867454570708) (lf 3260715) (lf 7822338321638029361206)) (node (lf 132504104607917) (lf 15906709733) (lf 3408241) (lf 131954281152576))) (node (node (node (lf 2214731789) (lf 131956025983066) (lf 2214731789) (lf 2214731789)) (lf 5033746499) (lf 974931) (lf 981870486714122268)) (node (node (lf 50031738724379) (lf 828753600967917590) (lf 50031738724379) (lf 50031738724379)) (lf 14698602707) (lf 3449251) (lf 7822284272944942678060)) (node (node (lf 88859811120685952352403462) (lf 972885277557702724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6510321741) (lf 3408193) (lf 9150449853951027707962)) (node (lf 12349489300) (lf 135255434215590) (lf 3391869) (lf 981902372551442504)))) (node (node (node (node (lf 872488965) (lf 16107044936) (lf 872488965) (lf 872488965)) (lf 16711622839) (lf 62129453998121) (lf 12214255627)) (node (node (lf 14295408787) (lf 792714906532446228) (lf 14295408787) (lf 14295408787)) (lf 1026937276495052932) (lf 7986798679) (lf 1116992771199516712)) (node (node (lf 88521223397517) (lf 8560172043696106668064) (lf 88521223397517) (lf 88521223397517)) (lf 103367511432038939215151174) (lf 3326223) (lf 9150539918246993887276)) (node (lf 11068316686594672508940) (lf 53332690018337) (lf 3473749) (lf 1008911876090298432))) (node (node (node (lf 73735) (lf 125358016593996) (lf 73735) (lf 73735)) (lf 4094124061) (lf 1941613) (lf 864776894657396764)) (node (node (lf 14429905047) (lf 720650711867850760) (lf 14429905047) (lf 14429905047)) (lf 57730333745161) (lf 136905775456473) (lf 1008918473160097832)) (node (node (lf 1318945) (lf 882806693846089776) (lf 1318945) (lf 1318945)) (lf 66526963769429) (lf 3522845) (lf 102266795671606)) (node (lf 3154468903) (lf 15504007363) (lf 3490145) (lf 116561118134336))) (node (node (node (lf 81000834017446539126980612) (lf 126458065109076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1441187619047702576) (lf 62129856897071) (lf 9150422815860589019164)) (node (node (lf 14563844233) (lf 1044909887320539144) (lf 14563844233) (lf 14563844233)) (lf 1843405) (lf 14020074998952721350716) (lf 1117019159478976552)) (node (node (lf 12013854883) (lf 107764488323140) (lf 12013854883) (lf 12013854883)) (lf 104576584816600607743361050) (lf 3506477) (lf 116560447045686)) (node (lf 131954281685164) (lf 1892455) (lf 3391859) (lf 1008918473160097864))) (node (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 1613893) (lf 679987) (lf 10469572636)) (node (node (lf 120409073885339) (lf 101165136855062) (lf 120409073885339) (lf 120409073885339)) (lf 14698569875) (lf 3383707) (lf 9150449846254446313516)) (node (node (lf 126456052375714) (lf 1044953867785846872) (lf 126456052375714) (lf 126456052375714)) (lf 6241755165) (lf 3522881) (lf 1116994970222919738)) (node (lf 11437512784544503578646) (lf 57731273498697) (lf 3506557) (lf 1026940568519524424))))) (node (node (node (node (node (lf 286725) (lf 1035951066443415624) (lf 286725) (lf 286725)) (lf 135802505322663) (lf 66527500755017) (lf 10469212171)) (node (node (lf 12013707411) (lf 126459138850916) (lf 12013707411) (lf 12013707411)) (lf 55531042086981) (lf 1859795) (lf 123155772080156)) (node (node (lf 981886983818403986) (lf 828759098794573850) (lf 981886983818403986) (lf 981886983818403986)) (lf 102762974726248130400632852) (lf 3293449) (lf 1080958476085690412)) (node (lf 57727649128457) (lf 15101305045) (lf 3227975) (lf 8265096210403906191418))) (node (node (node (lf 4630683653) (lf 8486457149184428113996) (lf 4630683653) (lf 4630683653)) (lf 1531963) (lf 136905372803301) (lf 14227767307)) (node (node (lf 14295474325) (lf 101166881923120) (lf 14295474325) (lf 14295474325)) (lf 12027736542807803314182) (lf 16712130743) (lf 1026926274868150312)) (node (node (lf 121506840682637) (lf 828759099599880230) (lf 121506840682637) (lf 121506840682637)) (lf 1108004270019068054) (lf 3227927) (lf 8855446056262632734764)) (node (lf 11879686315) (lf 17248821465) (lf 3424599) (lf 7822338327135587500096))) (node (node (node (lf 9740061023700435124228) (lf 8265105231896812109908) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35738356244535) (lf 7315693613) (lf 7527046286976412385308)) (node (node (lf 12416376981) (lf 855785093397463048) (lf 12416376981) (lf 12416376981)) (lf 42336231399437) (lf 1153058410315055288) (lf 14227767336)) (node (node (lf 15100813469) (lf 1044936280431722544) (lf 15100813469) (lf 15100813469)) (lf 14564384981) (lf 3211559) (lf 954863182198407222)) (node (lf 35737416622121) (lf 59930162520133) (lf 3457381) (lf 8855446067257749012544))) (node (node (node (lf 112160656171140) (lf 9150593984532266614870) (lf 112160656171140) (lf 112160656171140)) (lf 141300197744817) (lf 16175177905) (lf 8043645193033766928412)) (node (node (lf 828750302433935496) (lf 972878683977744396) (lf 828750302433935496) (lf 828750302433935496)) (lf 5839167571) (lf 17249018097) (lf 7084369473998944649260)) (node (node (lf 1876141) (lf 118759604600920) (lf 1876141) (lf 1876141)) (lf 14698561690) (lf 3522871) (lf 123157516910646)) (node (lf 1466515) (lf 108203214755541699262988326) (lf 3449251) (lf 963886874261880904)))) (node (node (node (node (lf 1204357) (lf 1080989262411497544) (lf 1204357) (lf 1204357)) (lf 9076653869361651925142) (lf 62129454227529) (lf 1008900880973791243)) (node (node (lf 14161207443) (lf 9150666050922397696102) (lf 14161207443) (lf 14161207443)) (lf 125908377182403) (lf 991349) (lf 136349911810076)) (node (node (lf 51129505521691) (lf 972862187813552154) (lf 51129505521691) (lf 51129505521691)) (lf 990909030104334484) (lf 3244301) (lf 8265060173910305767468)) (node (lf 10994520702000933650442) (lf 14832803997) (lf 3195211) (lf 123157785346106))) (node (node (node (lf 13221568645) (lf 8265123241897275113548) (lf 13221568645) (lf 13221568645)) (lf 105015911211163) (lf 136355549880550) (lf 15033171979)) (node (node (lf 10537312389) (lf 96765278404656) (lf 10537312389) (lf 10537312389)) (lf 40136939708425) (lf 2039929) (lf 112155286896680)) (node (node (lf 990878240020267148) (lf 101166210433062) (lf 990878240020267148) (lf 990878240020267148)) (lf 53332287348821) (lf 3162395) (lf 125355869110316)) (node (lf 11879686285) (lf 1859683) (lf 3391835) (lf 9150503900445091135552))) (node (node (node (lf 221195) (lf 9150566961834990714964) (lf 221195) (lf 221195)) (lf 105565935583414) (lf 1941709) (lf 6863008536317934354460)) (node (node (lf 14563942551) (lf 101164197330952) (lf 14563942551) (lf 14563942551)) (lf 12249124504285601103884) (lf 1007675) (lf 1117015860944044072)) (node (node (lf 1335331) (lf 104465953243198) (lf 1335331) (lf 1335331)) (lf 15101272277) (lf 3457321) (lf 1080963973643829302)) (node (lf 35737416572945) (lf 13134604257418382426180) (lf 3457383) (lf 125357211287616))) (node (node (node (lf 385041) (lf 123159932829786) (lf 385041) (lf 385041)) (lf 1153027620231119008) (lf 1153054011597586608) (lf 105563585773596)) (node (node (lf 972878685320429704) (lf 828753600833699860) (lf 972878685320429704) (lf 972878685320429704)) (lf 14698586323) (lf 17248952513) (lf 102266124582956)) (node (node (lf 56628540153895) (lf 8560172060188781084734) (lf 56628540153895) (lf 56628540153895)) (lf 6241869901) (lf 3506491) (lf 136351656640566)) (node (lf 12550824083) (lf 127558852821158) (lf 3187075) (lf 1035944469373550664)))) (node (node (node (node (lf 1597587) (lf 1117019159478976584) (lf 1597587) (lf 1597587)) (lf 1515703) (lf 57731139051561) (lf 1026920777309929483)) (node (node (lf 1243008891726479364) (lf 792710508083281932) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1026937276964839618) (lf 8121147495) (lf 11543085096)) (node (node (lf 85837127663781805736280076) (lf 101165807943712) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 52232775720983) (lf 3244303) (lf 112161729380396)) (node (lf 12550758563) (lf 53332690034719) (lf 3375445) (lf 136351925076026))) (node (node (node (lf 1220741) (lf 123158993305676) (lf 1220741) (lf 1220741)) (lf 102816283967642) (lf 1933482) (lf 16643981323)) (node (node (lf 10256632915856606773254) (lf 693629114372014088) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 57730333745221) (lf 1693419988130267224) (lf 136347495497768)) (node (node (lf 6375612447) (lf 101166210727974) (lf 6375612447) (lf 6375612447)) (lf 66526963769431) (lf 3391773) (lf 136350985551916)) (node (lf 3288719403) (lf 15369789635) (lf 3318163) (lf 8486457142587358347328))) (node (node (node (lf 42334217805837) (lf 123159530176596) (lf 42334217805837) (lf 42334217805837)) (lf 1581121) (lf 16175177901) (lf 100066027552796)) (node (node (lf 10805747849) (lf 7969876220142187741192) (lf 10805747849) (lf 10805747849)) (lf 15906480269) (lf 893021) (lf 1117018059967332392)) (node (node (lf 1466531) (lf 104465953570878) (lf 1466531) (lf 1466531)) (lf 1794139) (lf 3391789) (lf 8265060179407863906358)) (node (lf 12886352044) (lf 15638241477) (lf 3441009) (lf 136352327729216))) (node (node (node (lf 2214731785) (lf 136354072559706) (lf 2214731785) (lf 2214731785)) (lf 14161584323) (lf 1007715) (lf 1026906483658915868)) (node (node (lf 85232590831888008332066826) (lf 828759098526138390) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14430134467) (lf 3482023) (lf 8043645201829859950636)) (node (node (lf 127005875298467) (lf 1044942872669372484) (lf 127005875298467) (lf 127005875298467)) (lf 6510321693) (lf 3440961) (lf 105565599039546)) (node (lf 1499191) (lf 1908841) (lf 3416479) (lf 1008923970718318664)))) (node (node (node (node (lf 1409359877) (lf 16643981384) (lf 1409359877) (lf 1409359877)) (lf 1581241) (lf 66527500509225) (lf 12482723851)) (node (node (lf 10537312403) (lf 792716006044074006) (lf 10537312403) (lf 10537312403)) (lf 8412670172895966150788) (lf 7986798647) (lf 12214255656)) (node (node (lf 86322065875085) (lf 972865486348402720) (lf 86322065875085) (lf 86322065875085)) (lf 103367511405016791359471638) (lf 3178773) (lf 116559775957036)) (node (lf 11068532865974057410602) (lf 12986944728738600517664) (lf 3490133) (lf 1026926274868215872))) (node (node (node (lf 188423) (lf 126457528238156) (lf 188423) (lf 188423)) (lf 4362575917) (lf 7584194661) (lf 981870486713860124)) (node (node (lf 118209782145171) (lf 8560009900915381501960) (lf 118209782145171) (lf 118209782145171)) (lf 12175256454401242972170) (lf 141303956185305) (lf 1117004865827602472)) (node (node (lf 53330676293661) (lf 101166881488944) (lf 53330676293661) (lf 53330676293661)) (lf 66526426865737) (lf 3178785) (lf 864791188845625398)) (node (lf 7449468971) (lf 15504007331) (lf 3514795) (lf 117660629778496))) (node (node (node (lf 95118293049477) (lf 9150666041026793046100) (lf 95118293049477) (lf 95118293049477)) (lf 1441187619047702560) (lf 1648379043718676526) (lf 102265050841116)) (node (node (lf 14564139157) (lf 8560262102494514708488) (lf 14564139157) (lf 14564139157)) (lf 1974477) (lf 2105581) (lf 15435874344)) (node (node (lf 15235080355) (lf 1044942878038360132) (lf 15235080355) (lf 15235080355)) (lf 14765744338) (lf 3522861) (lf 8265105215404137693238)) (node (lf 3959873587) (lf 61029942616135) (lf 3252619) (lf 1026932871938015304))) (node (node (node (lf 1812111379) (lf 131956428636256) (lf 1812111379) (lf 1812111379)) (lf 46734412161093) (lf 111830139851395718072385586) (lf 112160655638556)) (node (node (lf 120409073868947) (lf 1044936278686892054) (lf 120409073868947) (lf 120409073868947)) (lf 8043744303020015894674) (lf 3178761) (lf 105564659515436)) (node (lf 15436529831) (lf 15101305051) (lf 3547567) (lf 12482838586)) (node (lf 101717107957927) (lf 57731273498665) (lf 3539325) (lf 1080983764853276744))))) (node (node (node (node (node (lf 155659) (lf 1117015860944044104) (lf 155659) (lf 155659)) (lf 135802505322647) (lf 66527500754985) (lf 125351036780555)) (node (node (lf 14161191059) (lf 9150666049822886068324) (lf 14161191059) (lf 14161191059)) (lf 97926090784102505085681668) (lf 1859763) (lf 125354795368476)) (node (node (lf 119859250946194) (lf 101165405290522) (lf 119859250946194) (lf 119859250946194)) (lf 117112149942421) (lf 3326217) (lf 1116987273641525292)) (node (lf 1333122667527872550) (lf 15101305037) (lf 3260743) (lf 116560715481146))) (node (node (node (lf 9463472261) (lf 8855392030659290234956) (lf 9463472261) (lf 9463472261)) (lf 94905178124558541550665770) (lf 1117024664621465828) (lf 14362001419)) (node (node (lf 1220741) (lf 855780694075883568) (lf 1220741) (lf 1220741)) (lf 12027736550504384708614) (lf 16577781975) (lf 1035933474257109032)) (node (node (lf 720662262378037388) (lf 855785095410728998) (lf 720662262378037388) (lf 720662262378037388)) (lf 135254427492502) (lf 3277079) (lf 123156845821996)) (node (lf 97318390292621) (lf 15101272225) (lf 3277145) (lf 8265060184905422045248))) (node (node (node (lf 9740205138888510980100) (lf 9150548947436481200212) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 35738356244527) (lf 7315497005) (lf 8486276978811053899804)) (node (node (lf 14563860629) (lf 882806691161735176) (lf 14563860629) (lf 14563860629)) (lf 59928551661581) (lf 1121531562716496056) (lf 1008926169741606952)) (node (node (lf 123708011454621) (lf 8560172052492199690288) (lf 123708011454621) (lf 123708011454621)) (lf 136904298930391) (lf 3309863) (lf 963870381587365942)) (node (lf 35737416605737) (lf 107598678076773038304280644) (lf 3506533) (lf 9150593972437638709312))) (node (node (node (lf 112161729912964) (lf 126458199326806) (lf 112161729912964) (lf 112161729912964)) (lf 141300197630113) (lf 17248952553) (lf 8265006121918684200988)) (node (node (lf 972865490509791368) (lf 8560145011103226118156) (lf 972865490509791368) (lf 972865490509791368)) (lf 6107603027) (lf 17249018081) (lf 8264961094718503436332)) (node (node (lf 1876101) (lf 1044953873154637912) (lf 1876101) (lf 1876101)) (lf 1810525) (lf 3359035) (lf 125356540198966)) (node (lf 12550856883) (lf 128108608643239) (lf 3473785) (lf 981901273039798344)))) (node (node (node (node (lf 1335429) (lf 1117018059967332424) (lf 1335429) (lf 1335429)) (lf 9076626847213796245654) (lf 62129454227497) (lf 1080958476085461003)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 125908377247941) (lf 958565) (lf 864785690750451752)) (node (node (lf 18143888187405) (lf 828753601639006240) (lf 18143888187405) (lf 18143888187405)) (lf 990910679573102740) (lf 3260685) (lf 8412634126500250615852)) (node (lf 102815948431523) (lf 14832738461) (lf 3375437) (lf 125356808634426))) (node (node (node (lf 10000375941) (lf 119860458373196) (lf 10000375941) (lf 10000375941)) (lf 104466155454634) (lf 136355549880548) (lf 15301640203)) (node (node (lf 117108525670533) (lf 1044931878828441648) (lf 117108525670533) (lf 117108525670533)) (lf 57730333745223) (lf 13872496543863466164312) (lf 125351037042728)) (node (node (lf 990879889489035404) (lf 972878685722574886) (lf 990879889489035404) (lf 990879889489035404)) (lf 48934106603593) (lf 3195163) (lf 126455380754476)) (node (lf 15906250925) (lf 6913040483) (lf 3440987) (lf 112163071557696))) (node (node (node (lf 352267) (lf 119860995244116) (lf 352267) (lf 352267)) (lf 12886466746) (lf 1941677) (lf 7084369465202851627036)) (node (node (lf 12416376969) (lf 1044936277747367944) (lf 12416376969) (lf 12416376969)) (lf 14832738501) (lf 1007725) (lf 15033172008)) (node (node (lf 2886000675) (lf 972881985465417790) (lf 2886000675) (lf 2886000675)) (lf 16711885013) (lf 3522857) (lf 1116992771199664182)) (node (lf 62126769446953) (lf 13134604257418583777348) (lf 3285391) (lf 126456722931776))) (node (node (node (lf 9961448981879765155846) (lf 125358956118106) (lf 9961448981879765155846) (lf 9961448981879765155846)) (lf 1153027619828400288) (lf 1007735) (lf 954848888547246108)) (node (node (lf 972878685320413320) (lf 8560145015501272629268) (lf 972878685320413320) (lf 972878685320413320)) (lf 14295916739) (lf 17248821441) (lf 864785691287486508)) (node (node (lf 88858040197222780681601030) (lf 104459913445438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6241869853) (lf 3350935) (lf 864793387868880954)) (node (lf 1466517) (lf 1108013067185963174) (lf 3219847) (lf 1117009263874179144)))) (node (node (node (node (lf 1597603) (lf 15435874376) (lf 1597603) (lf 1597603)) (lf 16711622839) (lf 66528037642313) (lf 1080963973643681803)) (node (node (lf 10182981046450943836164) (lf 792710508485935116) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 954875284410613892) (lf 8121147479) (lf 864791188308672552)) (node (node (lf 85837127663780156267462668) (lf 8560145022098342395936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 48934106488855) (lf 3260687) (lf 8265096202707324796972)) (node (lf 102266125508770) (lf 1576312102422495262) (lf 3391829) (lf 954868679756546112))) (node (node (node (lf 13221666949) (lf 8855464088253328293964) (lf 13221666949) (lf 13221666949)) (lf 4362575931) (lf 15839543466) (lf 774704900767809564)) (node (node (lf 10256777031044682629126) (lf 828750301493461000) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 48933166948361) (lf 141303956300009) (lf 589864)) (node (node (lf 2080595991) (lf 828759099868315690) (lf 2080595991) (lf 2080595991)) (lf 66526426882121) (lf 3440925) (lf 7084387493895012302902)) (node (lf 3288719399) (lf 15369789603) (lf 3342687) (lf 8855392024062220468288))) (node (node (node (lf 80999653353768227677749252) (lf 9150611997831264501844) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 35738356162593) (lf 15906676941) (lf 837755297430192156)) (node (node (lf 14563942549) (lf 8560172030501967134728) (lf 14563942549) (lf 14563942549)) (lf 130305886822541) (lf 892989) (lf 15301640232)) (node (node (lf 1859747) (lf 107764488126532) (lf 1859747) (lf 1859747)) (lf 52232909840411) (lf 3440941) (lf 112162400469046)) (node (lf 16107577516) (lf 15906676933) (lf 3457393) (lf 954875276826345544))) (node (node (node (lf 3288473609) (lf 9150612004428334268512) (lf 3288473609) (lf 3288473609)) (lf 15235326147) (lf 1007699) (lf 1080949679992668188)) (node (node (lf 102814874558611) (lf 882806692101259286) (lf 102814874558611) (lf 102814874558611)) (lf 14430134419) (lf 3514795) (lf 8265006130714777223212)) (node (node (lf 12215181474) (lf 8560262135479863541828) (lf 12215181474) (lf 12215181474)) (lf 6241820749) (lf 3473729) (lf 1026922976333332538)) (node (lf 34638307581975) (lf 62129454243941) (lf 3441021) (lf 1117010363385823304)))) (node (node (node (node (lf 4630585349) (lf 8043735291414593568844) (lf 4630585349) (lf 4630585349)) (lf 16711688377) (lf 132506789404901) (lf 12885426187)) (node (node (lf 117108525670547) (lf 882793496149786656) (lf 117108525670547) (lf 117108525670547)) (lf 1026937276964839556) (lf 7986667575) (lf 1116994970222805032)) (node (node (lf 121506572230797) (lf 1044923081460072480) (lf 121506572230797) (lf 121506572230797)) (lf 135254427492562) (lf 3195157) (lf 117659287601196)) (node (lf 90673421238059478307651596) (lf 1585320401323098144) (lf 3539285) (lf 1035933474257174592))) (node (node (node (lf 319495) (lf 9150666036628746534988) (lf 319495) (lf 319495)) (lf 4362575901) (lf 7584194637) (lf 1008892084880736284)) (node (node (lf 117659959222418) (lf 828753600028393480) (lf 117659959222418) (lf 117659959222418)) (lf 1486229663507824650) (lf 136904835801273) (lf 13690830888)) (node (node (lf 10625612834976808796176) (lf 101166881521712) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 66526963769417) (lf 3211553) (lf 7822284278442500816950)) (node (lf 4228243495) (lf 1859779) (lf 3539297) (lf 8265123235300205346880))) (node (node (node (lf 112710479093893) (lf 131955623329876) (lf 112710479093893) (lf 112710479093893)) (lf 11806208975238779502624) (lf 1974385) (lf 864776895194464284)) (node (node (lf 14563942537) (lf 693631313395269644) (lf 14563942537) (lf 14563942537)) (lf 1974497) (lf 2105565) (lf 1117024657037197352)) (node (node (lf 1417379) (lf 118759604551750) (lf 1417379) (lf 1417379)) (lf 120960977617050) (lf 3211569) (lf 117659958689846)) (node (lf 1499315) (lf 61029942616103) (lf 3375481) (lf 1080976068271767624))) (node (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (lf 55530505183301) (lf 2023651) (lf 9150539909450900865052)) (node (node (lf 102265051635858) (lf 8560145016600784257046) (lf 102265051635858) (lf 102265051635858)) (lf 1744981) (lf 3211529) (lf 954857684640268332)) (node (lf 26940786663433) (lf 14832853205) (lf 3195205) (lf 7822338323837052616762)) (node (lf 105015642841255) (lf 66528037642343) (lf 3383707) (lf 1117012562409111624))))) (node (node (node (node (node (lf 286739) (lf 15033172040) (lf 286739) (lf 286739)) (lf 7010591510958326464662) (lf 57731273269289) (lf 327691)) (node (node (lf 10403111059) (lf 131956697071716) (lf 10403111059) (lf 10403111059)) (lf 117111747289283) (lf 1728691) (lf 126454307012636)) (node (node (lf 1286173) (lf 8560145018799807512602) (lf 1286173) (lf 1286173)) (lf 119311307415701) (lf 3178765) (lf 11543314476)) (node (lf 1400875) (lf 15101304989) (lf 3342663) (lf 117660227125306))) (node (node (node (lf 10000343173) (lf 9150539935839179931724) (lf 10000343173) (lf 10000343173)) (lf 94905178124558541550665754) (lf 131957033582820) (lf 14630469643)) (node (node (lf 14295408773) (lf 855780694478536752) (lf 14295408773) (lf 14295408773)) (lf 48933166964805) (lf 16577781943) (lf 1116998268757737512)) (node (node (lf 990879889489084564) (lf 882806693175001126) (lf 990879889489084564) (lf 990879889489084564)) (lf 135254360342678) (lf 3293463) (lf 8855464070661142249516)) (node (lf 11611234445) (lf 17248821409) (lf 3342681) (lf 8486421113790339317824))) (node (node (node (lf 1122436) (lf 117661971955796) (lf 1122436) (lf 1122436)) (lf 106115691405495) (lf 1974509) (lf 9150359765465805717532)) (node (node (lf 10805764233) (lf 101164197134344) (lf 10805764233) (lf 10805764233)) (lf 12249124504285601153036) (lf 1153058409375531192) (lf 14630469672)) (node (node (lf 15101075617) (lf 8560262124484747264048) (lf 15101075617) (lf 15101075617)) (lf 15101272279) (lf 3408169) (lf 981884780365283382)) (node (lf 62125695672361) (lf 13134604257418583777378) (lf 3539301) (lf 123158187999296))) (node (node (node (lf 112161730035853) (lf 136353804124246) (lf 112161730035853) (lf 112161730035853)) (lf 869299194036617376) (lf 16175145137) (lf 8486367050803601473564)) (node (node (lf 972878685320429716) (lf 76972122783756) (lf 972878685320429716) (lf 972878685320429716)) (lf 6107619411) (lf 17249018049) (lf 100067101294636)) (node (node (lf 125355869618308) (lf 127555697705054) (lf 125355869618308) (lf 125355869618308)) (lf 6510321755) (lf 3391803) (lf 126456051843126)) (node (lf 12282388643) (lf 135255501365474) (lf 3506553) (lf 1008922871206674504)))) (node (node (node (node (lf 1597573) (lf 15301640264) (lf 1597573) (lf 1597573)) (lf 9076653869361651826838) (lf 66527500738633) (lf 11543085067)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 117111747289221) (lf 958549) (lf 1008900880973791272)) (node (node (lf 51129505521677) (lf 882806692772347936) (lf 51129505521677) (lf 51129505521677)) (lf 1761367) (lf 3162383) (lf 8855355984270085161004)) (node (lf 11611234467) (lf 8265136760400524181660) (lf 3391821) (lf 126456320278586))) (node (node (node (lf 1155205) (lf 8412724216084984234060) (lf 1155205) (lf 1155205)) (lf 104466155454618) (lf 1933538) (lf 15435874315)) (node (node (lf 14295474325) (lf 972885279906660420) (lf 14295474325) (lf 14295474325)) (lf 48933166964745) (lf 1693419988264583272) (lf 126450682888232)) (node (node (lf 2214846491) (lf 101166210596902) (lf 2214846491) (lf 2214846491)) (lf 66526426882133) (lf 3277083) (lf 9150666019036560490540)) (node (lf 130304007577741) (lf 15504023779) (lf 3473755) (lf 7896161332227578953792))) (node (node (node (lf 614411) (lf 8412724220483030745172) (lf 614411) (lf 614411)) (lf 12886466742) (lf 16175177957) (lf 819740898920677404)) (node (node (lf 14563860617) (lf 8560145008904202862600) (lf 14563860617) (lf 14563860617)) (lf 15906480325) (lf 1007709) (lf 1035953265466703912)) (node (node (lf 1368227) (lf 104465953439806) (lf 1368227) (lf 1368227)) (lf 16711950553) (lf 3195179) (lf 12214403126)) (node (lf 91882494582086001678942224) (lf 15638241507) (lf 3309935) (lf 9150666030031676768320))) (node (node (node (lf 1140957193) (lf 126458467762266) (lf 1140957193) (lf 1140957193)) (lf 4765294659) (lf 974947) (lf 963856087936204828)) (node (node (lf 1269787) (lf 8560262109091584475156) (lf 1269787) (lf 1269787)) (lf 14295916691) (lf 1157561459784024256) (lf 7527136367765052981292)) (node (node (lf 88859811084653856798556166) (lf 8560262132181328658494) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6510321749) (lf 3375425) (lf 7822284280641524072506)) (node (lf 1515669) (lf 135255501365414) (lf 3375485) (lf 14227767368)))) (node (node (node (node (lf 106663500726404) (lf 1117024657037197384) (lf 106663500726404) (lf 106663500726404)) (lf 136902151184567) (lf 66528037642281) (lf 12214255623)) (node (node (lf 1220755) (lf 882782501033508876) (lf 1220755) (lf 1220755)) (lf 1026932878448541828) (lf 8121147447) (lf 1008906378532012072)) (node (node (lf 88521223397525) (lf 882793492593016864) (lf 88521223397525) (lf 88521223397525)) (lf 52232641372183) (lf 3293455) (lf 8855392013067104190508)) (node (lf 1417261) (lf 1843297) (lf 3424597) (lf 963875879145504832))) (node (node (node (lf 1613957) (lf 9150611993433217990732) (lf 1613957) (lf 1613957)) (lf 4094124077) (lf 1851562) (lf 819740897712603164)) (node (node (lf 10256777044239291965446) (lf 7231844327605877866504) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 57729259970569) (lf 141303956299993) (lf 954875276826345512)) (node (node (lf 6375596055) (lf 855785096081817648) (lf 6375596055) (lf 6375596055)) (lf 53332287332425) (lf 3490077) (lf 837769591081353270)) (node (lf 7449485359) (lf 1892579) (lf 3408225) (lf 9150539929242110165056))) (node (node (node (lf 81000833945388945089052676) (lf 125358553464916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 35738221944865) (lf 15906480301) (lf 7822257242551085383708)) (node (node (lf 12416360585) (lf 972852292208869384) (lf 12416360585) (lf 12416360585)) (lf 1062970472097415308) (lf 761917) (lf 1080990361923141672)) (node (node (lf 11476983971) (lf 972885284000301124) (lf 11476983971) (lf 11476983971)) (lf 104576584825608357357961242) (lf 3457325) (lf 8265096208204882935862)) (node (lf 16107700401) (lf 1062977070778040516) (lf 3482023) (lf 981896874993221704))) (node (node (node (lf 3288604689) (lf 125359358771296) (lf 3288604689) (lf 3288604689)) (lf 124258908405955) (lf 811091) (lf 1116978477548503068)) (node (node (lf 120407060603027) (lf 101165136658454) (lf 120407060603027) (lf 120407060603027)) (lf 14698569923) (lf 3547567) (lf 8486367059599694495788)) (node (node (lf 15436406946) (lf 1044953867785797702) (lf 15436406946) (lf 15436406946)) (lf 6241820701) (lf 3506497) (lf 1080966172667084858)) (node (lf 11437512784544503578662) (lf 66527500755045) (lf 3473789) (lf 14362001480)))) (node (node (node (node (lf 1409392645) (lf 8265096220299510841420) (lf 1409392645) (lf 1409392645)) (lf 2039993) (lf 136904835916005) (lf 589835)) (node (node (lf 14295408787) (lf 792724802137096230) (lf 14295408787) (lf 14295408787)) (lf 56630687899719) (lf 16712130791) (lf 12482723880)) (node (node (lf 88521223348365) (lf 8560262115688654241824) (lf 88521223348365) (lf 88521223348365)) (lf 118761685926038) (lf 3162391) (lf 119858310889516)) (node (lf 11068532865973856059404) (lf 15101305049) (lf 3359063) (lf 1116998268757803072))) (node (node (node (lf 581639) (lf 131955086458956) (lf 581639) (lf 581639)) (lf 4094009373) (lf 7584194605) (lf 10469310492)) (node (node (lf 10805764245) (lf 828759097586614280) (lf 10805764245) (lf 10805764245)) (lf 1486237360089219082) (lf 1153058410315186392) (lf 1008922871206674472)) (node (node (lf 10625756950164884652048) (lf 972878686393663536) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12691900407449987498056) (lf 3244321) (lf 8486367065097252634678)) (node (lf 7449600047) (lf 1859747) (lf 3391845) (lf 119859653066816))) (node (node (node (lf 112711552966797) (lf 136353669906516) (lf 112711552966797) (lf 112711552966797)) (lf 1441187618913386528) (lf 1657386792527921200) (lf 7527136358968959959068)) (node (node (lf 14564139169) (lf 828750301761896460) (lf 14564139169) (lf 14564139169)) (lf 16175079629) (lf 1941725) (lf 16107044904)) (node (node (lf 1876131) (lf 127555697705030) (lf 1876131) (lf 1876131)) (lf 14765744282) (lf 3359031) (lf 119858981978166)) (node (lf 1532083) (lf 57731273252903) (lf 3408249) (lf 1117004865827602504))) (node (node (node (lf 10134659219) (lf 8855473108646722584676) (lf 10134659219) (lf 10134659219)) (lf 55531042054213) (lf 2023635) (lf 116558702215196)) (node (node (lf 119857237680274) (lf 8560262110191096102934) (lf 119857237680274) (lf 119857237680274)) (lf 48933972254741) (lf 3227913) (lf 1008900880974020652)) (node (lf 57727649128487) (lf 14832853197) (lf 3162439) (lf 8265060181606887161914)) (node (lf 105015642841239) (lf 62129454243913) (lf 774704900767711243) (lf 14630469704))))))
set_option maxRecDepth 524288 in
private def p17274 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc139829494a70ba41844a51832208ca527c3b1085d29361bf835a94970e0407c835c9493165c1814a4789d61382163c43d058d2916056830a876b0ed41d98016946b0dcc51a4a4385d60d6a516c369145927fe4ff825a833b07240ce4a41832210c251fc9fb095928f62c885ae9477064451cc1df045928de0278049058d28d60258049047a28ce09d81128b5b0d5c2d68a318bc212c2517c4ed09c128b6172835894570dfc1b04a298062018a513c3b7085d28961c3812c8547007415582a30b160112511c02500c52886178835a943f021c07e4a1d88ae0b5a046c08d03be03f2504c2f106f60d6a4f7c16703c207c2080c44913dd023e07e8101011e0d6a2f5c3bf141111a61c584e085a7047c2f5426582460b4c13284e085a7048c270846903ad06be0d782d28a17142c02b4435889610d250dc9d104b128661d883d6942f11a423184e0942b093c0f28232942711444cc4a1184de0a82507c07f01792836107829894170dd426c49ef876210d24f6c447086917ee1e78488812717ec049446580f6024a230c46508c213824cfc54f0bdd25f64d481668bf7147c28d45f388f627ba2f8c2ff012917b60ef82328bd7018c4f6814885a70b4c03241cf8366073c0c445e3889613822ebc9ab0795173e16880648b9b136413ac57904b5083e13a82730911081e1038481041d016602480588b9702944cf45038262140a001c13100051466024851882df06e40b740438072010a022c03900890f2624683c8879712341e54189809a0622079c04b01e50a8e01f82a280ab012402a42bd809e0af2150c03f05410a9601f82a482e300f40b840b5807602d205bc03b016d0aee02782ba80af012402b4303891e0c0a0c5c04d03150afe02782be895f122c2574225899608921acc4c906b108a62658228844f132c11344b3891612ca180c48f0601170611d897c879b12341e643c5891a0f121e3c48d078d168e2f185a28ac3178c2b045498bc615222ddc5e30b81163e2f985f08b1317cc2c745538be6154a299c5f30a6511ee2f5847a8af717ac2c445798af615e22adc57b0ab515362bd854c8a7315ec29c45b98b7616e22cdc5bb0b3514de2dd85368b87175c2e545918bae16422dac5d70b8515b62b685b48b4f15b42d345b38b66173a2d2c5cd0b4915062e685408afb17b42be44d98bf613622fcc5f909b117c62f884d88bdf17bc26c45f78bee13622fac5f509b10d5e264835693870e2c4e1415b8942056a25fc49f097d28261de80168aaf175c2ab49ed85a60e9a2ecc2f106c1154622681b08a5f1544297452b818207c228ac5eb0a55141e0a7816680db145403640598a0e01622c5c57f09f515162c085278bda162a291c06d0a4602d228cc01900b1143e28c806c8a0700e405a447b8a1e01b20b6c0af061502ce2f985d908f5000e039817d036a000a003c2130415000e01c80b30b6615140b68007000627b2059c0390a06149c0594a0788ce0752502c46703ad161e2b685868a0f141c03645118a2201b2285c4ff0a150d5e1b382e707220d5a501c54b0bc9280611d81c504bd13c627885488acf17cc2b345518b9a15424ffc5e10ae527f625789fb89b2177c2f985f08a97175c2a545fd864e032c18e44f589ea166a2d5c5f30b5515be0e682588acb15942fe856e8bc3178c2f045178a2e01b22cac5f30b2927e605081f089f3096427c85648bb70fdc4cb451d8a3a17b427e455d8a7e13fe2ed84fe8a9f17f42b241cf8a9e15740e745098bda14220b7c04d007a05340b781890a8627de2f6854e8a0f143c2f585068a27144c03645838bb6160a0b7c14d02dd02ce0218001016527d601480468abb17b42ae49f380da148e29185db0a25147e2f5851e93e31734297452d8bda14b22bfc5eb0afd27be29d813e93db02cc02189eb8a3e17ac27d453d8a7a27a62f6851c93cf021c08245d5829e05d22b1c14f02ed13ce27985d4805700ac02344f789ee158a0adc341098505660ac815b091113d627a85e68adf15bc12d49e5817208324f1c0f1022126ce4d9856493c307740f849df8946277610a84c293b7128c2738217098512fe27184be93b326a400b44f989f215ba4ebc151005e059a4e1c2e90682270a4eac0a1139d274e17489c493a315bc2afc5fd0abd273e0ef89cd843e07c24e5c13b04b527260518126938f0ba41a189c58716270e051830889e313c42b949c185e20d0c1be80a9061126f610d89bc937f077c4dec0a903e112c624584b093770dfc27049b989420d2427389b7843a130a2cbc5e30b2d16a62d485fd0a6126d62fe85a8936717f42ee44bf884212fa2cfc5fd0b3d26c6247832d05c60c020a9c153135f054411944c789ca131a4d6c4e509d210b2292c5cd0a4926ae26c85c10bc617d24d4c15302aa12224d3c47d09060c824d2c4e7098d268e139827503da12224d0c45709c1267e04b832582ba005a18fc32508fe0c7a1d3c3a7074213824cec4d904b217c42f98570933705940af801693330e342704997891612bc1e389958bbe16fe2f985be9327066c4c8c4d90aae175c2fb498f88ae26361c284e09317139410c8989869e130a4c3c08f01fd2616241847f07cd1ed6245849709611c5e3da823b0e2d260e17682ef002d260621f81c908bd25fe26581db048608d4112497d839210fc0cd497b82d60612256c48b0959) (ReplayFast.packedGroup 6 0x27ae20b81c713d529ee10a89e0844308844d24869806204aa431c2190989212e127822e8d4307240e386a0905703bc5ba481d90562072424c0650255207e00680150529207640f837106ce207240fc81f06d62122422c3af14f52016429833d0fdd1fd61b7836910d11f9e3f387b08fe7071412c47e7867a1e523f1c7e70fea1f8c42247e78fce1fcc402484386ce212a3f3c84310a20cd43f347f3865e0cec3f94805900a0cb44314845908a0cc43f64a31892e124c3b3475b891628c229ec495092e1d6a04ac0950a7a04fa5bbc5c10aae15d412c4b758272049a2fcc4c90bf12dce2c7857104bd2dc6016806096df129c1dd84888ccb19941b3837110591996419836b10d518ee1b3863a8cc7198c1b38664947f122c51f4b6d84f20c2a5b5c44f075e10741eb4b69894a12225b3cb6710660de43414b6786e20dcc33d4b6586fa0bac01b803306152d8e0e2899c96c321341b5882896bf110c2c74aa7954e17125aec33704fe0c025adc36906ea20b22b9c5bb0ae517e617285f896b30a0c52d482b86d20dd41b7882a942b0da41b7886a846303fc50a82308bef0dd42fb45db875a124c2ed4b57894e08322fcc48f0bf12d5621084c0969b124c5a64b53828e0ea25a8c02f00c52d3e09d85cc84bb14e42bc813b047a08cc11680ef048228cc12e8051038206c25a6c3f7095d2d2e2208acc942b03fc50a49ab93560f1a5a4c0bf063d2d1e24f83f0968b106c20186ce968703c43394a4587120a3c5224b4184862c9a59ac43b16692cfe1798016967b129418e4b3b8b36171202cc01f00b12ce6241847d06392cde04380fe966b1024599c58f0bbe12ca598c41f075e127c1f347e386660cf43f14b2f802e07ac17ac2f509112cb652d85de965726d451646618cc203aa4d8c27f13612ca609d8b2793fe1ed2592c43b09b12c8e2ef84ac8feb0cdc19c832b0fe92b361fb8acc93c701cc09f432186860c8218dc4950635236611c89e28573236415c4b2186fe0b5a51bc43d146d2c761c08b1c96070df45814057803e015a56fc4eb15bd2ad61108ab495130fd4544451980de1462527c449149d0d162728344963f02845634b1d81f20d7a581c0f916052c6e0f2820896330fec2218a7282f3053c0bc4b1788760f124f5c45f0b4e12ca281c0790036140c4f58044962b077c1174661941e03b20b8c14d02e1195e32b82350472198218dc32f05c60c6a589c3830611126624c8495111d2c2e2058b0a9623129c1d783e6961f2c3c1fe84170d5d2c3e359840110252c36585880d082e1ab2585c419082a1b4a584c81504fa20ea583c025008d2c160a8816696070bac1ae49e386da278a580c3bb002d2bfe119825095fb138c10f84c095f7112c1de842e95f30e1c57bc4e915c52bd622083c4959b124c1d68acd095d2bce220899695e30e340964aef87120c2a576c11900c52bae1b482e506012ba61cf83a313412b9e09b831701692b960e4823b04bd015e086807100ad25de1c482e9061525ce1d1839f09c125c60fa8002857b149c15e48d181be04b227ac4f5096511ee23d88c7056a255223dc2af054e2312159c495096106d609d839c800301d40be81b508f6148c27d800100850ab615682b311a10ae64bb8971057225ca4bbc2b5056e25da46cc2ab05620abc4ba432189520c8246ac8d9054e2352571c45309c12a861b48aa087df0eb41e243eb87de11f41f541bd8712294a05bc1f5037a02da0b6c38b02d90aee13882ba95c3110c1e64adf83a209b210bc4a3042e2ada56ec2e306012b6e0e6825e854709bc1514ad9859a138256bc1a303a52b561d783ec95a70e040964ad184de0a9c1504171837205c2510c37f14412b3e4ff84b2959b177c2df83c48b5316a40894acb89521222562c44115892b261768296958f084c4f04ac584fa103c1e24ac384fe296a560c45700be06c255fc443047607140d04abd8696297255dc8bd124e0aac4944ab98b8e15340c245d38b76174a55bc4e709812ad6273834d098523ce479892303ea24da559c48b067a0dcc5184ab1870a178e27685e2955f127c2604aad890e07c21a2c34515312aae0a3826c9553051c1354aa78b360c02552c44f09c128c651885f49547122c4fd8417095d2a861728302953f17dc2da83c4953b07e425784f789ee17a24cfc0f1133e089a54dc14104d52a6625084c2949329242fa45f98bf20c0254bc48b095a177c54ac5bf0b1e11cc1e34a938bd212ba548c15702ed2a3e2b1814f02ea129c0e9826103ba07c405f820a864302e4174832081fb08ac07e4a8d83462a2e0a88194951310ec5394a8788120f344cac995095d2a1601b8a0c9507125c2564a81847607244ce45a789e61792282c33f0b4e14122f8c0230be1147615a82ff008a147404a45238076148a53fc037002d29f61dc8a7b894e12224f9c087017902de09889f3016d0926115824894f308ac0ca4a778482061c1164a75848e0794116476f871a017c09644c7869e131a32bc657047a1dba539c3ad078d29c610f826a94df0e0c2704a6d8946108c535c4e3098129a604080fc94cf12044e64a65888e138214ec4e309c10a4e149800f0539298e2fb84f308bd17e62cd85f894c313942704a5f86ce0e6a52ec37d05d60c222f6c0f90bd9296e2ca85bf078a11dc1804a5986ea0a0c1644a5785d60c2a52ac48307ae)) (q (ReplayFast.packedGroup 6 0x2e0a108c1dd042209a41358a8f041119c61bb867098b707441344c598686294a62bc2e305060dd41804851881e0f32421c23b16bd0a1e00b8983050e307a3fac7f51086214262ac4dd09b6018603082d698a7112c51349f7829e29fa2a1c3d3052505660ac81768317150c4fb818a98a301cc0224c4f8346281a43fc23510fd022e1008489041e022c4c182fa94ff083c53f4c4d8356173a625c309138a29a23c7c44308821c4a3b3c7cd0f1e090c3b34c498eca1f2c121878c8dd71bec37382430dd50a6e01b829a93cb0024150417f82fe2792623c7590f0a090c3dc47878f0e1d7412187ba833f11140cf4c4585ce0c6232ac7a1047a08d432a4c4389961dea087c10f157d190611d823d0c81236609d88d893671ed44d9897e94df13a453741bd868602a40de4c4186f6138261fc45713310f9e240848507cd2a0621f8a8096e70dcc11c84cb02762dca535c4a314d530f61788362987711541eb4c3988a60a7261bc2f706b51ef6340837310d5198e331837306da1ef261acbc9006630ba619c23f06e6163a5bfc44303422dfc1e54a8788762a1a2c5c58b17f105160a283a880af142402b4c3185a228a246bc49711ad09be011826e985f06440c9816694db085453648fb926223ec0fa8950985b090c615c4cb046a26720feca5b164505d624483f102b207f40ba4c2984760962613c16303b125c64b880168ba7174c1e64bf582d62fd20d9c03900ea06cc0364c2586960c3204ac07902620252611c02500c930861db89ec983f0e2c185488b893605ac5f6487f92fe090c27c46cf84fa2bd21fec48f06ee163a1fac3fd11161b4c36e83f50db1169e2d3845e87fb21fc60f86d107fa1b3a60fc3f708121b5a43fc4050822105c43f488b91162214200888091170fec206888a983b104c4424c1b80fa02d260cc07d01e5023e115808e982f0d4c07f40198032011260ac43f08761c023a2c497092a1d12608c00b1821304e0ed82269823004c14b4c0f925207d44a54c0d889a23420abc15702e9302e2838c0983ba084401981f0980f02e40754a5f8722297a5e1c94f002e025c0f84a6b842a29aa53ec21303ba29f45e14c05881210ec54bc48d152e11bc23689aa98070e0414e4c01815e29721f4c3b707d12ffe120816904112ff610889e097f708e42c74a3383b60dcc11c8a33048614c42a782269787084c5e143e187c20f744af4bf984e20a8203dc07b025e03ca28ec3990266278a142c01b0a3909be13782a705fe0a125fbc3b71481254e4a983e112952fd60ed81f697e7157402245a78b4e12ba5f8c929062e24ba5f7c377147d2fb60ed824303ed2f3e22984eb03a211aa520c44d14812ec61c08bce9643017c5d84a3788962c824c5c371146d17661bd85d8816f128c4c5403d807a02da5e3c131178d2d7e2468b5e952b123454a49c981de27225f5c36b0be92fa62df83cc97cf07344ce49ff817a078c0f848db86962c4a46bc9ff095d0e6e09d83730735234e15c88d311ae236a4b8c1e912e12f961d9828b07ad2f8e433881b065a217a2fcc3690bf113f629684fc97c3129c1f64bdf85d60bbc0824bc197821f4a5bac4a916e92ede0b28bb694fb053c3e247af83ba29f23cbc7af065e0cec3cb4bdd81462af25edc29f10cd2f6626484cb0f112f5e14582ed06150bd625282f497ab2f544288371104d2f561b78375106123e647c885306ea20ca04dc0f5013604aa5e9c36f0d850e761b7839c97a30dbc1b887a2979f026c07b812a979b106c20186da95970bc45654bcb846a1baa5e4c1df03e12f1e03c80b4977b0bbc4cd4b8397062ef25c6c23b17192e0e4b88b828fe708ec3f94bc5919224fc0be892c978705dc3e24bc18f26090c3b54bbf86520c7c3f14b3389162cca5dec1dd1595235e15488d6977708dc11d8772976f266c4a78bb69773129c0f48488976f026c0f84bb5888a06825d9c815080a1ad234fc69b0d3e090c3544b8d838a066250acb8d142925c625482f4929f07840f1801683d3079c0f445cf8062173a0f4c1e9002d000601e800092270dc41ce48f986de0dc441448cb91f224bc4a088cb129e25c44894b27848608d459349e5919a250c0be8930900b041409547e7976a2ecc40247c5895227923dbc7e70f3e1edc19b87c48fcf1f9c19d83390f312ed640d885f066e21f25d9c33b0672201a468c38714c1020e0418085091106061c588d1061105fe0bf8923030222fa5d8c38d14392ebe58786b11022101440b4bad87020d6a0c1c495092621920bfc17f030622f25b0c387145d2d6e5ad8b60975700bc03247af8f2a0cd43d74ba9881e104420486b0974b0a0c5d24ba796fe06822e3c4e9070e138213ac2750b8d2e9613f87de974709f42098ae097430e2c1844b9f84761caa53bca7704b12e76252848916030ee45804b9b96de005a5ccc0f9045d2e5e143830a972b00dc14b8b93802a059a26cc33309b12e462a98570971f0bcc1dc8b6895e30bcc53e47d9850609fc3ec4a15942a214a055c0ab00ba2bc25c6c36f06ce21325c5c27f10512d5627184a3042a2d525c4c0330a0d2e1e0cf8b7f8ab6171a2e9c5d308bd16b6057812c86070244194830289b312542d6419b838a13644ce855b04822dfc0cd4b85838a25ea5c1c2f313352e061208b7f830e28e25bec1cd0dd92dee0ef8b79843627e25bac2f30911) (ReplayFast.packedGroup 6 0x203c1ae844709921ffc26784cd0fc20a4c141832b10260d8c17887f716de20541e2829d1035204e3f0828309921ffc62183810cf228ec4e043638fde1f841418c4306ba111c52387a109921ffc525867906c6201c09d814911390d8e639835c86571fbc40787e105060a4c1ae84c90ffe310c1b1848705e21fdc4f68a510e0e2c741bd83811026201c33c832b00a622bc44b8351005a273a58ecc4306ba2c744f6c483045627b258ec4c906be1ffa4cac053112d0d8e1ae844709921ffc6218363045610ca1aec4c90ffe26541be835d188628e45b28ccc932b265417084c911021ffa504c48318e127064e08706932b20644ca84c90ffe0dec26487ff18ea13241ad87fe932b203c16c87ef14121f842368473103632244ca8c6486bb0d7462184c90ffe0b84047ca4d163a120c04748af901e1fbc3f08293050622ba1aec4c90ffe21a41ae8a098fde310c26487ff09ca2c7433c837b14c217b4224844d0fc2203c1498707050627060298067112d134643487fe86bb0d7426487ff09a21f9c4e08c8a89a313243ff84d119421fba268c4c90ffe0d7440d832f14121fda1aecc4309921ffc58e835d10362064268880f0762023c170435d89921ffc1bd8819188613243ff881b09a2203c080822b18ea0d72268c4cf09a23012047c37f086a023c1af4b85880a2e12666c1930d4e0d6a665c5eb091106360b0818c99930a0c3ca4c2f830e04022f6c44b137506362f68a4b031a1a9a524c2e314912aa610d84ed15513076226843097f7114452343ef87f60fba52bc37d14ad2fce05786dc97d711342704b9989922faa0fec44103f92c3611a8cac957b2fcc09f4ab583be2e62556c0af155a307a4decc2f147126be1b68bfa910331c42418a4c90d302a455e4813890e26bc35346d9806a21a20bac175137a078c2438b0d0152086c36c830b006e005c5eb89ee8db330744de46d389be10ba1fcc3f90da6220420988128da7101c1fd880c87f31acc36983f90db105d610d89bd090e12042428ab50152058c0ba8bcf03c62c340b08017172e236c1704175885a10a40ba8c5a998f00dc4f74c1d89be2fd6242842e961b07844de4b0b875a104c65b49dd8946277236ec38b061913de1218bf509ee2d72013c027008d0bee1bd838305f51b4636e8ba9161a202c20d86d08dbb2c2c40b8c1d0db92c2e5858b0d081a1aca662ca19185d080610080b91976022a46ec049009e2372661c1c50fa10c8e2548323134e121c4b84cc1838a07343974cbf891a123c42a449d892a12725bac1cd039218d24b8cb7512e1001e25381dd000d32f60608ac699771224353c2f90d4d32e60a18387024d1a9e17b80168d231b7434881c90d4d32de2da83c889fb132c3c94189829a06e40c4404380f613f4021418f889a0efc0c784308aa306442a849fd891627f2654c31318352b4e654865a92d30e443fb43e192d20f84498412595a6049265ac125025a0e040824043803601cc0214ad395a6279a042c48903e2021453f4545857615145fc4ba78476110c0e28ba68e231c4441b84450e511c4622184410e2132ce1fc83ad0d9d07de0fb825a9963123421d8bfa9437090c50d888a8acb090c2b28cac96bb124c20284ae89eb103c27a8b5c995332a43354b4f86e62d3a657c8910dc207343e94cad8486304a655c67f06e6214a654c2430ca51d7642e836f10f5022604480bc893b125c3ae40a7893a1daa04cc099014e005a5acc44116b12d761b78b5c836701340d94ca7888e10ba4dbc4e7136d05162768144994b115c4dd41a5834a07524ebc1a713ad2e5e1c48b96803301bc00c4ca386222b4203dc10900f532861be8a4298b3047c0314a19889228625b7c447144d0606051818093d710fc4f542c786e20b1a0f3c1e716dd2d162078b4493b300cc4ec4c1b826a306a596c26309c10f161d683f7065e0f120fec37105060ce40fe4ac581523162529c5bf09160dc4562844108e6163a1a0cb2d0965056e1a08a5302b511a6229846893bb0d344ee43e38826127414f83ad02d60f8a64fc5ef0a9e304a24dc49b17e90f161e28adc993b2c642b98a009493123c5244be7816e02f24e2c34b13892d661ba8b58828b0e1c0a249b7893e26da4cfc1db133d2cee11e8be6878b2cec1e2497d85d62d944be4c5b89d6316a64dc2131786264605289e0834308fc02983791322068264cc48d091e1fa25b4c3af16d105660ac820c82af055c64bc24f1471325625d84e0970703c46094a5385d2294c061832293a307745c141f793a207da649c44b133132461208c12991f028407640b38996076c0594c8d886a120c515421984320cce1a48a9885670ccc1594c8b9036201c19987f69913102c204881a990f13ac5324c85826204fa538c4e714e1320e01a8a0c97f7132c5fd4c818b020a8263fc2430f4131f6019802f025531ee2fa847307892cfe0428b3e973707743d7c7af173531e604080fe80c700b40314c778d6a10444074c7585f20bdc4cd4c7389d22992638c44b085d31be00a819498db0efc21a4c6b8022002c0b34ba7974e0f1a634c4cb04721d6a633c45109d22632632c28315e9318e1478aee932f11cc4cb4c6190d6124c43784970ebe1254430849118bf02e41a387c502e6317c179832298bf084c62e8033005203a262ec017012e2b1a3e2c1dd04261f12547c1dd075e))) (q (q (ReplayFast.packedGroup 6 0x394194832f0fee04a411381db182615a42b081f901620c7a072c0e50253090455440e58fde19e424b80e50bbe041425640e58ace165460982270fee315c072410b81c2034439d810b0e9e1954245829d0ef6203c33c87a1050e04a44038c8b169e04ec17484410aca1f8407780f114561ffa143c679092e0a7416f87e108820de408289fc82171d3c24b810b01c219543bd880f0fde19e43d087e7065e1fdc1138cad0ad217842b08745169a2fb41f9881502d212941f4422781de03c42ec87fe8217038432a873b01a21d3c08581298cf21e84594880682171d3c24b877b101e1fbc33c837718d21104072c2df0fc10386070817501c9041620886b481cb034407080e50e9e125c14e877b101e1fbc3f3880706de12c42ef81050e0e13ac35a841103fa30fc3f04105846e2d7a072c0e101a20e1c64340e18e7603443a780e50ef61e840708105138e322a082c23507161ed45a085df0272159c4e48c1281cb1d3c39d80d1092e0a743bd880f0fde1e8411a80e50fce201c3da8b4106de177c09c875b0ace2d7c2208c130e0e1f84077805f071a04a2072c38718e50386274889681a3206c36880d102ea1d3c082877b044e1cec070832901ca042c2ef874481cb1cec12580d10ce62274054842d01c9038639d874f092e04143bd822701a212b42ef856718260384085c5671826206433c87a11962042c46b40e18fb621a407041058da203440ba874f01a2089c3bd80af0e76193c1948c010dba041414382d5157a197627789988c9f125c1c584ad0bbe159c60980ef024e04e45a087a088e3041402f8286844f03443bd823502ea1e82112c4ed1555034640d86d1044a089c068865d06521dec3f3837b08e2193a32ec29d101e1d3c40c87ef0cf2125c21d8bee844b1b440688381044a0ca432e81410142086c0968b0701d91976112877b044e0344327c74f0fde1e843f3832f0e8a1fdc2ef85d90ace22ba112c0d1044e0894407881908760a743a787ef092e1c0451f87e106de201c27685ec844b1dec113873b101e20643a787ef0f42125c0ed87b50e02177c2f487e10ace15e41128259030e07040e48ac10e0d089e113829688e313b45a94227844e1de436882370e0a08d43cf880d0fda11c40a080a10ede10b41498ba512b511c611a821b0f3d089e068877b046a089c19487a1028a1f9a113c80f10321fbc23888810fc1034640d86d10c9e089c068865d0ef6140c64c829d101e1d3c40c87ff0fce19e421d80f10bde153c6488aa88cbb1d3c24b8c990cba203a327c227052f1dec11c8678844f1b4440d822701a20a5c10d864e8cbb0a7440c87ef0ffe12b421d836913f50a5e32e8497095a0a5c3f78c99053a206435787fe852f177c2ca829d0fd21fe41b48aeb16660a5c13c8b210e05197664c829d0e961d243a18b348c9f0ca40a080a1078727d40764227903603443a285df101e089c26b84d50ef608dc3f7870714b62d6413c8b210fc1089e19487e7043602843a340d18da20342070cb430ff10346068873b0caa038428186550e76326414e87450bbe0a5c2b3858f044e10ec1e187770ff62e0c33a45038ce21db433643c38e961cdc327865d1961089e39d8c990fd2202c3cd87750e921fe41e181db044d038664c829d0fda203440b874d0ef21ff433b86710876267a068c0d10652028455e87e681a31cec12586d1085a19bc187896f12a2037c06880e101b6245447e88cf11da01cc28147d7901e322440c4747870e050c09389e701cd1d1625784970e9d1d0e3a183690e8d0a5e2f085df19320a7414b858f0fae1f945cc87d48cdf1cec125842d0da22a9c3a2866f1036254419486550e76092c3cb849d095e17a42bc825b03de039609c88ed021a04244728907160e287c0724745885a1b4455386550e76092c64c867912de1db41a88745052e2ba43814aa78e76092c553896f0fc6028455e4aa781422a9a381c703182a202a337c66f0cd91db61bb836d0fc91d1614e858f0bbe1d1440d473b94ca1db439d4abd870e050c5128127160e279c0724aa7820e092c1a88397070e050c5128127160e279c3a7876d119e23b447e891500e6006c0988abc8edb299463f876c94cb1dec121874e948f0e2c5324809842620022d4c40510110d662d48358900302a44f047db8caa1dd43cd867310021d24121813b11391976327836d0e8d0c2e185832585de0bb40b0832486bb07c40b0815d090e2e5c5e1429786ba19743ed42878716297418482ef100904161c58a5d06120c3417782ed020a0a5a095c38b00be04ac07a816102ba0a1a4f6c0af0dba2c4c01b8ac8938302bc5e442978db20a5a3a2c745095922be0778cac913b20343cd88d70e91225e1c5834b02860ea2409cc6b01fd19be33b832f0cdd1f762f58a408cbb110421d87dc8c83190432e823f0dd91c0e221843b0e051f5e1b483750fad11c620484d705061c042378471154e2c5a3f8c0a10edd07f61ba828303fa11bc2388aa715e91c065ac8b2283ef05ac0fb467186d219c21e1c29d0ff21e6c380874906d2090c540430393be0c0c53d40b381660f0c57546af86d22cd2267c49713f9089e11a85df0bd2159c2bc8227044a0964078818703822b0433943c588220fdc357436386aa1fc21aec43d0882202a195c3b118e10a7652784c90ffe328414e8a0909921ffc526829d8fde) (ReplayFast.packedGroup 6 0x874076821b1792077c61a8a39046629d43308c790fd20d44131837b09c211343eb421d843603b43ba8bc901fe30d43bc84e703be08cc63c85ed05c103fe0b181d48107020c1e883cf085d020e07681df085a109c10e83b7093e2f2461a8083147208cc07f808f0ef20b821fec7c912c503b652780ed086e1db4102c6d10fc903b610d881f086e1db407684d101d607b41fe826d0fd2099c11284db040a1f8c3ed81630e6e295440647db8da21f6a1fec81f151a10cc22583fd05c120862268432903f10dc3b6835109da1f5c1a8844d12e51db610e89a5156e085c24081f101aa09445384437843610dc216816502c6057c5e18c6f020110de3b68437043a139c134881f13b6094240fc76d086e139c10e826901aa2ff41284437951a0404216843701aa26dc0808426886f273424284368eeb0874273826c8edb086c3b6826d09ce10b40af8163032a04023b6ca8d0eda0404216476d951a086c27387750eda0edc60e4817806a0a62408cbc904a11fee10d84eb03e2120457e8089028e0d443fd40898436022413547fb93c21fea406c033135212244ec83b302cd202e037807311bd1fe61e987f88ffb094413347fb93fe03a23fccb9305311fc610d8bfd03ba302c062820c8fd3086c11283510cc11f960a383510fc61f6e10d89648faf07541d2826c8f931ffc4b48806811307c404480e28eeb1dd421347bd857223523bbc77712ad1de605b834f13ea1de23cdc5d507e11de610d81470cc11dde46482ab12b91dd60b18a068edb075413647358cfe0db442646c581461cd231ec63d06da1b123adc7a505061ec2326c75906ee194a1fcc3f90c991ac60b5889e851b02a4146439d82760e722f0c4af0bbe17842df86b08eaf2fa42ef4753847a08d432d474d960e22f2337c08d0cdd1d2e13e8cc88e93050c3f846bf848615ba095c0ef161a1e3204cc0a90d7e02644fc812b0ede037c238474782c2260a385c3750e151d161b8877c851b0a3435f8bbd15dd1d0e63c82328e6f0a244cd473582860e1c096805b0ede27141a58ac90db91bee1bd8af68c530a2c37d46018c5228d4300428b955a0a2c5db470382fa24da37dc0af198e2ab2325c2ab11990fe611e82350c9502662438098813712ac04d412b815e04aa059c4ab016507f619c81fc878b0f141fc44f7892613da053c495014d1abe23686ae8ddf0dfc61b428987660a2236bc04b11b907fe2458cbe811307fc04446bf85da2e5a35cc4a518bd1ac62468c7a84bb0dcc12e415b8942056a357c4cd132d1ab61bf8a428cbf2f7c625464d8e6a08e432646438c86197c11f86ee8c8708ec11e864289bf137c335823f0df51a962298a6e8d0b1a1411e87ca8d471d541bc86528d0719ac1bc87ac865f1a0c3fb832f0fdd1a261788b9c8d070cd419d88468ceb07bc5b683cc8ce7196c1b687888ce3215c1b7887683c31ef41b3836d0d0502660f0809918c6253a21cc4390d7e0dc435b41ab8356019231cc83f06f21a2231ac0ef02251346076807f01d50a5e14b84d1105d15862b083f708221a921f6c3ed0c7208ec31a46458ce2191411d86668ce308f411f86f68cdf29a40f8466d8eaa0dd43ac464f8c9e1d4c1ba87568c9f0dc41b787508c931f1c1b787b88bc72eec5e586fa8bb316a433f83750cf516a61bb83791051137e11e823b0c91105609d8a00880b0e0c5624403871602bc5eb8bbd06110fb611f823d0d190fa61bb836f0d050f5e06a80db04d50a261448c3a848f00bc019812c8117091c133408581160fb41f4844907d20fcc1d783d7094e057c0ee821301090ff626f84db16a50fb61f684ab161e1ac4202881087db106c20a84030dad022e16e808a82e72a44218408b811605ca14ac17506a108060af8c9a83f7158c1064173979a2eca045c4ab07d2113c5b585a9011600dc1d784a707e60ff401b83af094e0fcc40f829514aa0d4456a89f5108a268c10081fb01d1022e1f48b6b006e0a2425383f3075e16a41f68173002e07a4255828d06a227d40418cbb0116084c07445a9951e0fa21fecbe507da05cc1fe45618f921014351400f802a003c0b344d186ea213a256c4110db50f165a283c5168a16a435640e781ce009c075443986de0dd435c43fd93062ee2186cb8903e10a3e1c482ed13060264147830c87d331dc20d840f0da90c2e2418be083f32ea40fc41a1888a068216ac091158d027604e8016852f0dc41b78820850f2c0465d42278d4e2e6a0fcc887082e1b52094c5cb158d042e11e83fc81cb0bcc5ce409b81ca19e4407881908761d3c24b87d701360a7408589fd06ca0dcc1bc88070bc61f82085c0e50cf208fc38387d70e8a177c2df80d10136042c10d8bc90b960ee4520410b9032203c544881481cb03440ef8b790137026c3a7829d101e206433c87d70f4210ec11e84cf06e60ddc1b6880709a21fba070ca5101ea1f7204dc74f092e034440788190fae1d142ef809b07161e8440c829d015e2c0c543827906161b74383823b16be0d2c33284ef1925026e24b87ef0e8a177c3d081df01361ffc07c884a813716fc21d829d06d227f411d870702c2038402f838d01361f72070c7e105060f32068c81b01671d3c068810b01c21dec14b81750cf2203c24b84eb09161fbc1bb80e50fce12c463485df087211042ca87e113761ffc17280b281cb1fbc33c880f092e)) (q (ReplayFast.packedGroup 6 0x12ac04180eb0882176c1bc85a707f212bc2ef85bf079a09f42d445d78f9a08f434345a981a22fdc58445a78882133e5b3827686f303ac041844116ce137c13b40eb86f203ac237c40f08221aaa075c0eb08de0de4226867d0bb6289c41d446f81d60de42268a6f0df61d544168829092e12bc2ef85950fc2098e13f85d681d71abc04183790c86098c07582770cf611bc1b688691059098e04183790c861abc3c787550cf6133c2d4836d0bb620b441d8b6504c511be3aa867b0d7a20fc2ec8713092e08fc551437986f20416207810486f30de4226846f0882026c13e83cd0b6a17942578a2714610de6041846f0882137c13b83790c721a8c341849716ea169a237c08309d2111c2378ae314de0d94220827707f22bcc32b84ae87f3125c5188bf707f1195e2ef83ab0b7e29041e682830cad11be2238a6f0106176426f846e8d23132436341cf979230d40ef8742829b05340e745e180a62afa2d3c4410b4d11be220827688db122c2f0846f08da2a7a33fc163137906ae5bd81aa8133058c04c435986da0d621aec0a906b9100e20189ec89eb0ce427a467d888210ec41f42778d5e09da275c4eb148d19ce141827d0fdd19be245866f0b1d05661758bb8817702ec0ac466f89921c7a334c38b001602b440246598f0e1cec14f876681d3129459740bd817a03a2323c7850f72216436184f70eb118fe2748c408bfb1ee438d867f082a214a2ebc33b15d509de13b89fc8bab18fc1b686c687e30fc434845cb841a031456343b5876a32ea2b2c377060114be11e8b4e87e333043e78cc107e1134604b80a5002d11fe0ef8813046509b663e884883c70dc41b7870883572de405081410436078c1368cb5005f00bc0d54463846a159221bc49703b62a721f8c1c70df10fa60c389b28647090c59d40f381e6201211cc3230cd208e43b843db83221d0a1ebcbdb10350e9e24685d6871f1c6441380530cf90c8e11e82350cb108462f58211002d0c762f5842e84ef11bc0a2426787d232aa128c73506ee099a0c4cb0d04ee25fa079c03104a101f6097807d01e614bc0c4430b86ea1e0a16ec773047219aa13bc18701de32320f6c4c910e5068e0d186f9034607b2135c4af0bbe27f45af843b0e61099e1b4868084c3173c1d38a24846f2b4c1b687bf0ce6090c3af408981121cbc21d8728844b08dc112425180ca201211bc23704761dc2112c6e9046a1be20f3c47f08fa09da0a3c14703ce2212108cc6f086908163c587c704861d8a05cc0b910f107b611e864683cf10ec220883c83ab0d3418484dd0985068e11f823b0cd1051e21e843b106d051624689aa82431bbc00b40eb81d610fc21e843b0e1903ae0758727088a20d2075c44108861c3a05cc86f07222192044c43f08862212041c9f501062c7c04440838112020c05c8347028902e6044821b017203ac2758ae315be316c090881081d702e4044814101421dbc17040b981122de405c80890436077c0a087fc817302245bc81d50112086c27581df04a22a6a044c089028e02e4044821b01060d1c60340b981720b7404440b98112086c112821b011202e427681a3035a28bc1bd83a704d620440f6808909da086c1358083068e03ac59b8afe8173022410d81d50449022604189b9011202e40ae8083181229f40ee8af118b902e6041808914fa02240418c090172079c5fd8205059a2daa102c5070f89079e04481dd1812020c21b8c090a0e059c216830b03cd022605c82db011103b61e984288113086c044803302c22f240ea8204811302240764205810609441c7826681db086c0f880ed129d0226102842b0172022404b8736811305d4102842b0172086c04482110532172c1ed82ad01aa075462a826c8423020c23e821b001e084452082510eea099a108c00f08ae11f40e8c1a30861022610d817503da0814215809702f2020c64181d1002e27642e582f103aa05fc04482ad01aa099c4c3815304a1074617981d0840b020c10d821103e200cc2ea820500220c8a108c083094a12143cd420583da2cfc04b8b9c83a3074419340b981720b820e8c0c5063902e6275821b010602e40e882050952084413084a9180e29f454787f0871f1dd40f88487090217f2191c4a504d32c041f84205817213ac10d808309a208141308175071e30f43378bc907ae2d22102c0b908c60744275821b04d609441028bc8817313ac10d808304da09a45fe8c0903ba02e406a832284d313ac10d826904a213ac136808317921dd606a8b48864712a4106814f06451db6174816c89a3285c17042b9847e014c5da42ad91a60ae415687bc88f70edc072443782be0ebc072c2f501ca005a14ac0130531022604d86b2810727d4041829509ce022214ac43701060a542768088886f020c10d8141191d0f7e1c5838d05250f765278292811305040508088810705d404143db8136206a131cb051841088623d8776843b08741ee83df12c1087649483db126503b657d82e0810727d4041408b9842040421440838106022c3fd80a5088e2f3c076408b8106022c5b78429079e329a102c03301db10cc5278b048117086c2758447011603b406a84c308fa10ba076c44717ea2732045c423043613ac223808915be00cc58284328107293c041808b01da086c5e480d504420812045c0ed043a022c07f82628117086c04587e884c7) (ReplayFast.packedGroup 6 0xc54108c58b0031078e069890c839702fc47841b5819e23c20c4c47f018a23c206bc22b124101f610f893680bb23e4133805d036a285202ec8f9089601f40cb826706ca062450a84d30ce2017406b4189942a084447c808300fa0c2c5b781cb0c92078c0c485690b762c6411b430b83961d7410888f9010601f426b864903920a4612184f903110a1e2718aae842317cc18541e390f20dbc42c41cb8f160dbc3c2418d8ae62c620a0cab9163101f603e826711f2072c0b1814081af08440a88c6c80fb17cc1c9881d06a6035c0f18bd503960a1c133810709ae193c24b84af0bbe17742b3855f031a0a44121843712fe2c345f6807d11ad0e4e0f181cb04ce0a5e22b82db0cb90a1e14b8163050e21541b78874850f099c14b8bd500be1fd421c81dd17620e4c1fd888f094e05840ae828688730a5c3fa8267031a0a5c0b183930826034214bc5f70872058c14b44398bee104421c45f7810a058c04a867083c7078c0e545f3963e099a269c0f705f228aa0f1ca1503c6058c33884d30be60dbc36645f38d86134e26985f306de21722f9c87b09a7099c47c84d3081a19240e6805f146e09e42e9430b8eb20dbc3b140d797a2035c3d2429185220c2c3bf429186de1d120f1c4e303c60d9461c41e384ce284c0f1405d80ba0a4416b45ed8946085421384c08bb30e0c61245d7887e2a045c089928bab229461541ab956206aa2d2c0291841126e03985f2867f0c441538ca30b0a169419f42b78692126a0eac0a9056e07522e1c4e5131116a657d812889d3087c4e04487893e109a237c21f0689114610f8800883f127c20f4415893e0c9e2108afc856f121c4e642ad895e124c40a4247832208c201fc03f009e144a0cac23b16c503ce1c58a5d17421b7417780f28303021413b4029832a293c0148b6f085100a6014838709d22a945828143048d032663e8b04805300a41c68451149e2c144eb803705ad00a60a882b709ba06545278b0518fa29e4123802913ae2e5426d8a8b156a2dbc2178c35078a120c23e81810192037c1938bbf055a105215bc4470106074c23542a988de0aa415b88b8832b05444ea81948b4f123c2fb44ed876e10d2267c0a3099b050c51244c58146309224dc4a109890cbe1978be288ff147c2bf831713ca2b9a0d6c1ad03b111be48b82b1116d0a56272898e8017002c14a445588aa263205dc9e10066057c05d89d0883f107c26043b38fbe07a633b8705038a0682030c06105c102ee24183b3095207a405d8016882b1f244bc43ed89fa07b40f283b115950f361de8a4087471b841fd888e87271b2c1b786c085bb128c2718b55098603140fdc1dd03f50a3e16b82e0815b0e2c05686d9183d0a06420828310bd078e0f1870b0e2909ae3398b8a84c30f5c447425f90fa0dc4420424582120d5a11bcbd30d99072e392836f0e3506f602d866881eb113451340d786ea1ec2055cb6f0789025616d8059037a1d240de80950652112c02c84ab0782050c04d842d014202ac13080470559025602c80950e9206f204ac08301ae06f402c814303b20e5c225810709560f0404d842d175225944a3891f00ee0284130809481af06f402c844b07462662066c0f5046502561568975019a035c140827f11fe025447741bd8106112c02c84ab0cb906d65048a4a835713b40d541418142086c0a080ab0ede27ba0a6c983199503ae221814480b30f0402c81f901d6314c02c84ab01d6020c518814d09de06d42f683f909be0f320a6c083036a0fe4075808300b228c40da8881095e177c2df83c109be09ac23f8c350326053412884150cdd06d6075808300b228c425785e90af217742af85df05ba06d44408bd9037a072c21d89fd0baa08dc2b741cb8dbe22344458790837b1f44354866b0f7e10ec1b68aa2836b12343b486530e7210ec65889af0c9a1ab43af414d870a0d2c147867480b304145b78083146212bc2ef85bf00b2135453985d680b3169c04180eb07da319c0f08a31095e17a42bc85e50b86177c2ca819705820f041fc80b3037a01640a687670d0e272c43c414d81d6020c1fc85e90af217742af85df0ace319c0cb845d03960cf40da825904b601dc09d814d0cb506d62f385b9036a2b4a0e5c2050d9a126c3c5405983c217a42bc85e70b72177c29987630ebe1a6c30b86530e720cf409d88d901e20e6c567825f02260e4c12281cb00b106f63e686a90e821efc1f182630f7606f4323414d92fe2fb424d814c87db2dbc1f6441588862a521f6c5a7146212bc2ef85bf0b2a17942e185a907da17a42bc846f099a105439644cd83c2165404180eb099a1c1c38f869304c60f8c2ec85fc899b16fc4218b190d2111be51884af0bbe16fc2ca85e50b8613341f6ca31010603ac237863907da133a31cc6f30dda1bdc346826307c61bc42ecc1bd0e3916a616f80ea87db0fb458c86448b4f220407544158d0e1b6c20a8878899f110c3548b190d5e1e743338ab30f8113363738a31095e17a42bc85df0b7e1a6c58c8a010ca204ec3b0446f8e7e1b8c58c869487f3064464b43cd84d6078413b426b899a134c135408f811e28ea1bcc63d06e618ea075c3c106f211bc1e083cd02c20de4075808310661d5433d87ad027608f446b8241048619fc3c043cd87820de423783c106f203ac04186430f1e133a1bcc10506f10b763a982dc86f3)))) (q (q (q (ReplayFast.packedGroup 6 0x23844f4811900c5008e010801f121a0024495892904e2006447580c7117a032c4968267055e23846408c310afa249c13782c116a100864948021023624b2010c01f121a032c004c01911d600244788079125624a4138892f15ce0af42904009803223ac4788079125624a41608021124e0b0c47080091576047c4974009803223ac03c801f121a00945118aed01ba041c480892d026a0a9c18a85f10012146a010c8f1058224a401088e1008e24ac01182371259008e037801911d601e4495801f121a013c1d282e117e224bc10881370562148c0168930804323c41608929003e243400c88eb1862173c08c8123120204d40108923005622f400d8075004624b41d282e108c230e41f58931004f293c1e24023855e0c54022800909f500866188031035e099200fc027003223ac0108927004624ac4978133009e00d4470803b003e22f401c81170a2500ee039874c806b069c0138021124e24ac4978133009e00644758071058600ec02b401f834e2c1c47080cf003d009e01a803f117a24a4013892e807f01040108abb0042249c494806b054624cc10e8459126200b440c403580d600644758021124e008c49589f5117a24a455d8092805b119c01a402182720064010802b01c500860168021125624bc099804f005622f401c80730086240402a893100f624b4036892906a609c459b89e7010e126c01f83970722160c15283d901da12ec64982e108c2108c1ef4087926606fc0dd80d7124901ee03980b5125d01b6016802b117a01544988043120201cc01c8021125624bc0998139009e24a403d829f00da126c2888517072e149c2d982bb05820b8422e845b126501ee016802b117a01544988043120204e4036892b005622f40398039125e04cc027850f0ada0e52036c087003224cc0db81bf0376248c492892108ce08ac07e81a5024901561588928808722f4039801911d6006c01c8021125624bc099804f06aa010c03d89f10a2a1434036853b027a094c0e1892303a631340cb805511c100b6010810d125a00b4097892b125e04cc00c88eb003601cc02284fb0a0215fc2bd8541027e24a41388bf907220afa016c10d125a007c47082d1005a1fdc1a183dc821b00844978133003223ac1cc8047003631442ae89e2804300644758107021a008202bc0570a21069e09c8019078506262108286807700ec01c88f1025f033c45e411f95ce0c5c2948587142102d600c88eb003624ac49482af0622024e2c5804480c71194480401f803e23c2016cbf111e1007e5f8801911d601e4086801f01262f1a013c311062e06d4496401d8902170a00cc9290032009c00e806311c22dc416f8163052a00b2031c01d004e02d4028838508960b5a00ec01d125a006403188e1125604bc47880c1023d04be495801900c6238405a89270586007449682a7062a28442a2858506a6149460d8c79120102d600e892d003224a461888e1125602d408fc8bd04ce046e188892e816b02d4494801d125a03044788315063e1fda05ac929003a24b41578046804330c4470401d9252009c06c88bd125e00744938307018a0d1c1a788f1062e1fdc1c984d2803b009c1d2890d125e036445e807312520aac00e8045031213ea00cc021124e0064470811f121a046c480812f004e041c1cb80b5117a0074039813f0a7e045e27f8abb008902d606c892d0042249c00c88e102362404013838712520a9c49580c1125e0d7c18f831106c5008600c88e1023e243408d8901025e041c0138021008f00ac45e4021872e01cc09f85410b9e31340d389230366248200cc0b5121a011c45e8021124e009c00c892d060e25cc16780d387aa0a4a00cc10712520abc00c8501125e150428e40b5820e009c08b8901039604d41d2892f125a32a4290852d18320d5449540478042011c4934035926606dc4914021804201bc03881e3117900860138021125a00d447880d904f2041c1cb88bd074a2434642828f0a7d00d601a8021854223c40838929054e034c01080b506c90a86150831512510a86150858515a224a2150c107004e0e5c2928541183632144808117121902d600c806f0a1500d6062892c801315fc28f82a1001202d2013c027086e009c06c80351576009c06288f11252009c06c88bd006a249c00e8073008a13ec23f892e851f13fc55d801881a70b0c495402d885a1b4449840278152009c3f3892c804f12ac49780d31532136c26e84e309ce00b401388bc805b0c3c497892d006a249c00e82b506162434147802d05a50c2e1cc850518a1034e255892d006a249c069830b1219034e06980bf117a23c415a83130fed0c2e01a892707320cfc4944035806a24a41b78439125a24bc188830a887324a421c82cf059a02a41b780c511e2036445e8351125e0c5c3fb82b1192a24c221cc0d9117a02a41b780c511e20d44494829305c2108c4978931062e0ac43fb436f81520dbc06c843907b9134e1588543126110e61b7830f125202a41a48392886f03544864393917a0b44470892b04220ac4498827107260a941ec80ec872722f416080350b02142428c81970ff10dbe1878929125a011c45e836f05a22384133892a86df24a4157892b04ce2fe4470858518b228a42a0890d020e14744974047806a011a185c7f7055e0c2a1b2c0c111790c2e02388bc84cf0abc1084237855e) (ReplayFast.packedGroup 6 0x279c027804911ce10bc0688349134d0346312862b0722189a034c44d175a120c217405f80be01a4271845308d2300c02e804b009e012431386210c4628b42d7859101a20b2414180b881a3110405cc1630c5901a602f80690c62012c027862b0c4e188405c898b13861634595862280d301a41c0835e80d301a426d80d101ee016c18e40d180d2138c315805f0096013c02486210172270c31886270c460b1c51e8a2c8173012c02780490c62189c31282c7147a0d5a034c11d17d5001660688d108960d3c05088d1020e100c06980b9184601a400240b981421332034c38709ca04641d4400580d20014025804f121622cc4748285121101c60fd80c513c10146028888f042a29ec16e8051111e01c425181dd02ba29ec019821502ee083403f83cd002d01c60388051111e29ec0198167160a05542f684db086101c6028888f14f600cc2518215010607740b1815f017607640bb820d00fe030406283b514fe2f9c11080b9024a2502028cb1f010a01442578a7d0305014606880510bbe154c03886db0d0e1cb40e282b880e301c4255888310760804021842b051101c60688051010a122c36d86870e5a071435781a100e220ea068c3cd025101c663883bf077a326a028c0830f9900ae1e084ab00b201c41c58105088200ac071816d04f2043c068840f023e0dc419e80510965047e1e084ab005601c402c813f01c605b408780d1081e041422082790a7a05bc257402b820a1104015808302b21bd437286ff092e103c13e84af159a179439084f316de1c8c22f81cd023d0566082802b00b201c40ac89c70939056602c870706e211041c5840f04fa0cf425780518bbe179c2c485b90596244c02881390b59041601580950e260414087c1911041041602c8071020a2d940de410580b201c404a83c101c605b4608844d0639038e24182ef05d60bb40c78a41037a005a059cb6f09dd01c604a80711066025403888530fb2017401583c108822d2c06e80b30dfd037620780dc8167200c5fb80b280e301c4071810503f9038e04a87e100e20ce420784f504fe12cc23b85df0b7e0f22038c071012a020c01580e30faa1d440ac810f09ee1ada0acc33d012a1d443da85e90af217742af85df0ace125c3848823030220940ac8bf70ef906065fb8c2107d21df2071c0e3081e0602071c02b078202cc37e80e317ee1faa0c0c441067a09f4259816f8bbe16fc4284071812a020c01584ab0f6e05bc0c087a30de21cf43ca844d092e103c25880710bc9060604a80830f5a020c1e084410e9607f4566840f01661bb45fb879c82df020c25587b700ba02543d2875b10a61e64220840f0681056611a897f17da1afc0b7410f8e120fe43be40e38882176a015c0e300f200aa071c02b012a05640878443032e0f042ed8687094e05d426f818112fa0782015c159031a05640ce80e3034a20ec1b8802b034e177c27587cd0476210c529829c834f0acc4e38864834b2dbc015c15908860f040fc802b04f21d5c25984af0652274c58f849c80570f040fc8159015e038c1c58443032e2fcc3b68a57065209b4332802b152e03bc2ef823b010616ac3df83570f75038e0ce883310f22dbc43d86cd038e038c403419d8886176a0c6c80900b1056604184ab0fce056404284b3031a08ec3d085df00ba110c56187b8831b02140ce4159832e01640ac85a5031905660418159012a069411d87c701061eb420481fd0f710696204819d80ba110c13b418d810601742218095031a176c2568276831b110c11d85db07821f043d987a70ac207f20acc08300ba110c0cb86df0822025413b823b0e2e1f0c0fe87a8821f041c02c8085047e110c0cb83c104ee01740ba823f08860164042827706e60db402e85db001e043c257849112fa3182087c37300ba110c2ef85e90b7e15e41e383ab031a043c33181590f81043e0878a00831b01741bc86c902b32d940ac414197220ae209fc0a906860ba41848b390da503ae1d683fb01d5029e0538866827b0bc44c3413787a62a1209ac2cf05c1015e02b85988117022c216413380ca0b44267412f9142267206bc0d70d2d049635a8819038e2df2091c4f112f5047e350868e818723fc4b280c311dd046e26384870b85043e11d84430aa6043c54a4117848a297a086c085095d03f61fd81c5028103ee0c687f281c710ec205827d0ba5037619d834081af1a5409d863680ab0aa402a40bb951e02ea067c1dd045a2c545e48151152203ec0198226815708ec05540cb83e60252032c38b098900c60188064818f132c19140b5887a117a055c43f0339024e01b87f8810f0d3c1d4407d843e0a2a03dc0ab0da101e658f809480eb092c03e40718b6a1b3c1d5842e80df12bc2ef8553185e1702036cc5508a900e60bc803880d722fc25e88c080c7087c0ea405784fe2c2a02ac91d12320aac45d40478d660a743ef87050cee1e7c02981c5112607a2022c39f18e5010e1d88ca680831c0c461403f843a0f8201dc7d310fa04ec345403982d6002201ac4a310c500b61208a3b189100ae0fc84b2804b138c54c402395ae325a010c05b0361007e0e6840d08762a542a38571030a2ffc2b7401b82f2002200cc4d103e1002600f890d0012031c00f890d001224a445e8019055e032c4964019803223ac00d8023020e0084495892904e2007c48682111902)) (q (ReplayFast.packedGroup 6 0x442538213001a00540bb8206802b004425184a7042603b40288203007d003600a800c8023084c0ee820d041e053c64d400d8022003410989bf13360a62055c3ff080e0f1402186de813f03941d78166803312141dc8018810f05840ae8bc280f3008c1254069829e00cc65d406380c602a4533405f83be1d0c0a880e480af1ffc02f886d00ae020c3df8069109a01e4404875e80f3017c43686c700ae21cc20d80790966177c2df81f3092e032c0158059105a1c045d1884d0d8a1c7a02fc05710e6017c24b86c7083601e425985e50a96020c0b187bf0e3e2e14037886f16de21c202fc05f10de1d7c363805710e6106c03c84b30bd215e42ee859f0bca152c2ef85530106058c3df871f038a30a40c2824102d21f141098b1f10c2081c340829f01620ae418d882d051a213202fc75f00be107443886c700ae21cc03c816313d61c7a02fc21300ae21cc04187bf0d8e106c0b1871f038a250c02181d880af020c3df8087069a213402f886d1662015a043c6c701061efc02b84bf10e2073403c821f03ae24fa02bca4f00ae109c04f80870ebd027e43682170f7e017c228884c80af293c436886f0d8e138c043875f016e08644ee805d10c2213402b89b0810f1b1c437816b03e6006a03cc07910e60cec19e8335109a21ac202886080f31b1c19480830f7e01e43af808710da017c426809f10c202ac43884bf10de0f8c0b585c901fa16fc38f8cb3105a087c1ae40ab810e21b404f8861066221ac22e821f0235027e04187bf00be03dc4264087810e213419b832d10d611bc430408781ee2184198886b09ca0e0c22484e080f302dc435833706622134190886080d301a403c405f80d2017c03cc87300f220b4220828301ba1ffa02fc7ff00be1b1c034827f0826021c04f85990b6a0f241d6841510dd027e4d8834910c1021e27184bf13be21bc3af816b0037087c00d407980be025404280790d02021c633886a810f0ce425985e70b720e72034c05f05fa017416f8b5a80bf0bf402f887300d2094403c8b5a80d321c402f8873081210ec043882d00d21a0411e8276810f21c402f8873081210ec141846d159a08d411d886f0f122fdc38f406980be01e4439405f8782017c5ec806913aa1a02034cbd9020e01a202fc8710d8e103402f82fd0896021c34088d100ba027c11a89d50f11027e43886c7039a10ec2468a62810f21c436381cd087612341e0810706ee087c0e78789018e1d7c05b8b7310d501a610f81ce80bf21c4363840d039a20b4141843b0ba5012e21f813b1866012a027c8a3025d01360d48b04809715c45724049891e282a01cc23f01d500761b485d6800b001400e85df00720434249862f092a021425986251012188c19c86b90c5500e6303801d0bbe001430c8497095e106c30f401d80be013c025801d0aa614cc0698049009a00e403480d30c1628d42ff40399606271c01c405f809e00742a980d3009201341c18c7300be02ac307405f81a60124026860d171a1b7a027c04b003a05740ef8161130600140c8844d0b7e017c24483b70c5e02e41fb800502c205744c18489076e18bc24983ab009d017e23e84308097007430d856701a6012c58680e2809f0584002815d07922bcc4c1814d04f2188404f8aee803b188c00e805f0b56012c0278a2d0c42189c0ae81610d4e293202fc05f010e0cac30440878aa6034c024804d00d308ec034819880bf18b42a980d30092183c55f8606803b007405c85530c1e034c024804d0476067a00ec589003a188a01cc0050096189c31584d90c490076027804908822962002c0830c3a00743078607010e071411e8049009a06642ac8537146a001431980cf043e017c3188189007218ba02fc0490c22185402184c70312017c30940cf838a18cc10f801d010611740ec804f12790016043823d003a18cc00280830096012402684a3020a11740e480ab03b2155c2ba8259048208540ee89030416082450f80cf166d0416043823d0c660014024804d020a1b7c0e281990ab214dc05b8600820b18cc2518087047a0124026821503ba29b45aa8a6b0c5e0fcc0828443075a2e1c1e341058092013430281c5033215542ab85490aea06145ff8258810f0014301405f8c5e0fcc1d68ba6803b021c31980050106012c0278049020a189c301861d0c560db411e805f0c4628b42d88539022a024410f801d1399017e31981050c56139400286030106187411e80870c4e012c02780490706056c31282e706b204e402f4105800a180c0418105047a1872082c0870c66020c025804f0092189c30e813b06b20b9417386230c4a03de2508062810f18cc0028083010e180c30d861d047a04143158a35027603dc29b86190aee128c10a825b0482033c58d41058c6613941bd8bea81ef020c0f9808707f2186a043c0050c0618cc07b808706fa18ac2728bea810f03dc06982350c66012c024862b0c4613941bd8377020a15ac29b81130272021a082c63301a6012c58680b70c3103de06982350c66012c024804d06e628d409d8a330a6a14c429b85970a9e15dc114847901c6188c30c83030c0e138c56d863081c7202430c40d381061872068c48d1649017e1c1834b075100163198083000a275402f8b1f0c36183c30e85e3009618641218c130ace15c43f9860680d30714303405f80d2275402f844d0dae) (ReplayFast.packedGroup 6 0xbc2da89450bca095c257846d092e19b2016c26b001900a600c802b00b200a45ee800d0032020c3dc833b005a103c04a87010f5900b624b87408053003400c840f0106015c00f87b90676098c2cd85e715061d0200fc0190056016426780650d8a173a00cc01f010612ac03d805b00320fe4028838b015e271c238849d065212bc2ef85670eca00a409c8b270f1900a609581268033016c04184ab00f61d943958019092e12bc2f285e909e615e401689810482312444380291471016e04187ca803f020c3e58083095601ec0288765092e12bc2ef8553003e016c1208c4914721cac0c380290b82221a02dc497095e17a42bc802d8e561fcc36a401f803e020c255807b00a202843b2802d07f2235c12581390ede0a4c42b84ab001a0cec41c827b12d6022c1f4878c803f2e7c11a8083003d014600c8764809709f4006404584fe003200dc3bf032610d200cc1f300b21f2c00d81f300b2011439580190da901160f986d509ee007e1fc878c8037006c00f8b6f03f1007e0f980591105006e24b81f300b212bc2f485790bca13cc00d868511060964016872b16de2604443401b892e07cc02c84af0bbe159c36a8883039a0714443872b18422fdc0c3897f0f19003600d800d003e139410f834f0986127c40a401f800e020c00f403f83be2e3c4e784d1014a025c1dd868900bd00f610f82b6803f1e84028800d093e0c9c01f804b101e123435a874f04a620640e6843b007a30b400f403d8d6a012c4078819039a12340228253001a0a7438381d9047600f4274805d0bad012e0228253001a0a7400a807d02c6206402e87ef0e0e0494247823b1502175c5324045900e094c028800d053a19e4022880f002a058c07f88190e0e0494025821f1141011609d804506e61ad4006849f053a016c56d857901a100fe01f805c80b70c9c40c405180362052023c48d08860652022c23d0089006e1ec80070d6a1d3c0b5800700360032022c0830f4100f60068007007900fe031800c807b1cec03a403580b60794070401f87f21dea006c81b003e0034003809a801b007c40d8447000e003200fc0830f42206c00f80431031007e35a841702c6001c383874f092e01ba006c80f001a00aa00ccb8514062d7200ac083002a058c0e940158846113c271846a8023111c003800d8b8e0162002c005007900060028000800f084c4c88015001a001c0b4801107e61ad404180190852058c40d82ad0bca152c0c28707038a1e8200cc015000e00341f980190fee05a400886b5010603d4283841d024a061440d854d092a2a4a00cc015002200340ee801902c610a40ae816107ca25c200cc9e1002a0774019814f013e158a00ac7c5163e020c0ee800d002200640288b5707b20054003801f179220240528097018202fc04987af006a010c0ec812500da22fc49d893900ce202c1514035801a10b400789ad088e0bec270401f83ba00340088051094e0824041824c8033278458f800701060054320803301221fdc008800d07e60a740ee809701520d4404987e300ba0ff44ab801902be1a9c42284990242019c471801f058a1f8200fca3f14920e3a00ccb0501150056008800d03ba07c40b180330852129c5ab807f04d100460ee801103e200540ae8163001a0b742138019168d0056008815d01ea05da008c011140e0032008c0070022003404181f3002a088c5e48033160a059c283814b00120b74213812507b224d40b881b903150056041824d0022128c0ee830d0411004605d808314da07640038125001a128c00381dd02ca057c1e78cbb016e1f244a0400d8022003401a8b1f0426001c0ee808303e2025c00a80850da2058c39b81d900ce011a00ac21303ba07c404b80331012007c00380111032003401a86b50106259400a815d03ae250c0e6879f160225c43cb401f8022003401a8213000e1ad40ee8083175e27d400a816103e2025c2f5844d02e6075c0bf401583b204944a14011800e2dbc53e87f7001a084c008896512be0c444b34011842607740f880971012003401a8b1f000e1ad414e8083010a0f143cf87ed02c61cdc24783b2801b00545358213001a007c0a7801103ba07c44048033012e00644fb897116d60d44283845312e500560068015003f084c0ee85ca802b084c008814f001a2c7c0ee808303e220240198097003201a44fb8015198a08c200acb1f000e140c40c82130d6a077404186551432203c00f87a0802300341098070801b00fc10981dd03e2128c254847d0426001c35a808301b202a40bf8351008a07640d681d0800f084c0088b1f001a27d411081dd01062b1c01980a9012e0314003801506a2128c16e820d03f60b840a78227048e141c62a841e802b07743e28a7d029e00645c780e8800f0314041824d040e001c2b14011958e00344fa8221073e02dc0198973002a010c23084530022141c1f583c4802b02dc00689f5044225cc00a80ab07a22c42055c42d0da2004200ac9f5001a0054215801080a310a4021842a8023256c325895e801b0044109800d0162077401b8cbd158e024405480c5141a128c2538429078a0142008c00d04260774295800d042602c40ee80110402083c25181f101220314076801500a3257c46682af018500460ee84a7041e0802006c083001a09341098207002200fe2538562802b0214055888e801b))) (q (q (ReplayFast.packedGroup 6 0x96403e837500de047403840318446092c0658017013a00d401880a1006a00bc0b181fe805f08d4265811910561732015c2230496032c00b8035005e00ac018c0d303b21752017c05d0e92005c06980b9023e21fc07f818709d9009e06e80270129005e01d810f0136001c00b803b02c607fc0878035019600bc02880e9011e059c03f402f8076058c0ff8af90162017401a8057021e032c06e82350b9a17bc2a781390142049c0778b0d011d005e0458043091e00ec017805d021e037401a8007006217bc2a780b1013e00640478b0d02ba058400b4043807602b401d810f01ba00d414180b1046a169c2da804316de03fa021c3ef017100ee0218c6716de02e4036805d0162011c07f8a4f020a03ac64e80dd004200ea023c0e500420382021c04701ca02e4036807f0086027c02980b1038a022c01a810501ee17845bf855b08e60122023c0b9013e01b40458375149e0414058802101ba016c0234035806a031a079c441013d00d601a809f01931104056c163020900d606380830192088c00380cb006a02b408284d5016200ac01480cd807609d2064c0ad020a110c036810f013500d66338034818f02b4082844300d9003e087800e806b00d405540ad806a010c0554035887604140b1845d02d1005e0778035027604bc00b406780ce02b201cc14702861b52017c12515ed009e0108083001f003c055800f004e034c0ec8039091e031c0b4802e818f03fc05c8401115a109407981570d62023a01cc13f011500be06980ff01720144072840114c5009e0ef802f075e2da417a8121004e077c0b2819308f500be0078089027e07fc0ef84a5076e0bd424481210992009c0c38c350436034c036805101ca264a013c1df018d003e5b7808300da003c1d8802f13a203fc05c8027016200ec04781c502462802007c13f005e003c08280ff00da03246438019099200e2064c10501fe02e4058803b1939003e07f810500a2019c1e2800f05360334064807f00da027c07b8994819b020c07240c9819e04141d681ff135500be07f8051008600bc6398105024a0eb4264808301ca0f140a2403980a202e4036803900fd031e60b8232815b014c0ec80d3112a068204ec057015a110404e8104815b0e3404f405b963e032a02bc38d013e015c1c3812b0716022c3f3805b0bf10276222816300d9015e010809b006308d40584021949e004200ec1c90af2156c064401180ae13240088021003a2dec063810508861234058823b033602e2010cb7b0022324c16d84ee803b017401080bb013900465bd801d0896027c056836b099202e40638105091a008400880b0803b171c05580c716c202c40e4823b00ae1324082848d006200740454031804200c2064ca770b8102b61c3802101f2077c0648232813b03e403480ad071603e401a8153013a2122063c02100d9030e0e48233045e061c1208b76806b04cc09d402180422be40d58a3b049e00d40eb8550816b03dc082402197ee04340b181050186027c07f80ab07ea00842e885bf151100860c880cd089a02d40e080210fb9030e0c8844d071a324c16d8ac109de2cb451d407d8186031c0e6807c80af03e4095805682db0164524416980da10fc055416781e204620afc12900bd056e0498391012902ee1b3836b01750036155800c82b30abc0064155856200320a7c41300190536198800c82970cdc0064147883200320a1c40b0019040e1a9810280af0d7c02b413b86c2015a07cc0f900ad04ce17b8056825f0be402b412b8702015a094c37d00ad04961bd805682430bc402b411f846a286a08ec2350d7d007e139801e8233132c64f4115800e032a089c0a90bb1014608a811300fe0db4028411580fe0ddc045411381260dcc03f4111922212f448d405580aa0032066c1eb019904360c884530865041e04980b10a5e01fa028c86900ad00460088050805f0044017410580222222014c0110051029e00880a68077004401d40ff8022223a07ec01104c103de008828081eb004412f40f380220fb2076c01107ad03a6008823881cb00440d140e38022051a044c01101110386008822481bb004427e40d380220fc2068c011195d033e0088710819700445e040c780221eaa061c011107902ee00888308173004437040b180221f4a055c0111121027e0088840813700443c940958022219a049c01110f9023e008876a8117004442f408580221a7203fc0110d1501f600886ba80eb004434c407180221b02037c01110b501b6008873280d30bac02b406594ae015a02fc35b00ad00c603284cf026600c202dc27b00190166196800c80a308ec0cd802f8112319c388402d815e2e8419280f280571d2414b40298fa61b84345823d0052329404787930dde00ac01d84ef14422dbc433888f093204a43b58bc103b607da015c08f0f261f4c11e84570c7e32bc14881290ed500a63e9868b0dc2123402b81ed06da00a41c28c73112210ec59d8241147616a45e040298d16015c3e9887d007600a43c980f108c6001c3b540298d16015c1b6823d08ae077c0c88a3b07b629445fb825d048203bc44783a30b6216f412d8357075a0f242b8886704f214cc4bb811110be0bfc1ce401f860a205a008c007002100661bf80568023293c255800d00320164207802b0052004421680950cfa007c149802d02860284512891910a2) (ReplayFast.packedGroup 6 0x311c022801b0f0e0044102814d00ba2b742cc85b515c21bac2ca85b70b2626d4005895b12ae12ec00984571332000c5694013801e000400b8767031200441704003829a00444d080870032004c08180028017003c000869f1892053c623804500361e1c0088205029a017456e85990b6a2b8437581610b2a16dc2c989b5002e1d9c24f89f500160a4c14c8a0d08ae09cc1f3801d15a6023400f80190275007e0a680110007045c001401d801e02844cc84bb0179006e0078001002e1d9c6248011040a04fc623814b008a0d244ab803705320bcc59e4017801e0f6400b842709c60ccc007800118921a7c00880630f0e08140a683ad029e0174623804505c60c0465b8598802f003c000869f1892053c15b865912bd004600780170022020c00083450f0e018c1a785c3188e127c02c865912b9005e007808300220d3c00089f50496230c4a681591295004605b800e800b071c66140038002020c0038c4715a61e1c102814b15420e44482859501e216dc1cd8772800327d4007821f000a00040418003098e0522001c01f001e087c000801d000613040f3800f043e2f24019801100362f0a001c00f002e087c5e48011000a000c0008083000e055c27184e50dbe093c06b8a0f012e23ec39b8038803b003c00b821f1792077c0088083000e00741278a0f1472025c0738151096e29fa00fc00f043e2f2400880050002077c041800700aa0b3442580810e6e305c00f805e802f000400b401d859e2b6200bc03d001d00460078001043e131c007821f0106001c1708015186a325a002c9d5001d000e4fa800f000e087c000808302ae008c0bf4001801e00740ef84bd179212e400b80d901aa001c04180c502ae002419483f3000200440108a39189e232c00188b100d6231c461831700ee0012010c083000e093a000c083000e23d4462890f12b22554098831700e60004002893900f22522001c009001a23dc49d8c0f0005007600781df0106001c010821f13aa0072010c00f03be087c4e689d5014a025c010801502c6266c1e983d1004a018400784dd03ce130a012c00f043e009c5304021801e087c0108025004f0e840734025801e087c230811a8043003c0ef821f139a02940318083000e325c58289d70042130c09b84dd09c628741704021801e077c4e680070106325c0a884d1014a013403184b509c2079c1668542803b00742508025007e109c425813d0bf500765e480c1017e1982008c0111169005e18381368023003c0068110801f293c00b8011021e003c09f801d004e056c010800700690046007813f003a009c0ad80110176132400b8021020a123406780070052029c07285f5012a168c173803b0631009e013800f021e00445ca802c804f00ac06e801d004e0044082848d002e03cc083402b801e00740088007015e009c04d80f5001e04a40158011020a123404f808f088200ba00ec01d001e0e0c639402d8152019200ec00f003a043c0088b950225007600e8011001e00b4018401d804e037400880e3002e00ac082848d00520384069805113390046007813f05b200740ad8021002e001c008810f006b009c125896c8023003c09f800700220b6400b810501ca01b42218095006a00ee0a68092806b003c09f80a705b200740ad84c9002201440108105091a163c04a85a11889007600e800e802300d4008802d001d00d6007801d001e04fc0ad8011004e008400b896d000e092a016c38b01460d2c32f8cb8804300b40368021001e00d401d809916de0b8201dc021001e05743a389c4806b003c09f80fc805b003c09f80fd001e00840cb838b005231ac016898508c210b2016c197001e29145828b01086900a60078629015e00441c5802d01be2eac09640218042027c014803b001e1a9400b800f020a1234014810f01ba032401a8106807700a401080318056043c00b80e901c601440078031006b20240654031802e0374082848d01a22672015c017016100a6010802900da005c082848d00fe019c04f402980520084067801701ca0144082800f0162027c03f806d00a600c45b780ff075a0e9c1e58b7f0992171412a812900d200aa018c09f00960412014c02900da005c058810516de03fc07d80b8805714dc31a813a8053008400b80e50162027c03f80ab00da07240a0825880430084007813f16de03f2013c01702290086055802100f601b4044801701ca014408280b113022a542e84021804e008421680170162043c07481050052319c0664027802e043c08a4021804203fc00b800f07122684054898511b602ca010c00f027e03b200ec06902bd005e0ba800f8106005c055808b004201fc058848f0042014400b8035047a0074013810f001e0764069802b01722cec02781ef113100ae120823d002e043c58a80d303b20084028800702ae27cc04788f3012a00d4197816d1152036c44c4027847a00d406e810b0ae2001c065856f017100760108051006a0074247823d01ba042c2b882d5019615bc12d808500ea042408c401d812208f4247802100a2005c087800f03be2f240ec80d30426055c0158475004e227c45580b900da023c061801d02d627cc2ce80ff11360c4c0fa8565114e092408084ed016900ae2eb806c80432c7c0158021013500ae058808f005600c402e82350446032c00b80a1197203bc58685670ae2)) (q (ReplayFast.packedGroup 2 0x5544a88a0500821b6a002c00107b205ec004800312a5000604180010495000e0418007001e000c598800f00060054613800f002200041028063188e1a7c4fa814b000a05e40078009178a05f41a48659127500160018163001e000c00a80010d3e07643758005117d000e0078063001e000434f8c49029e) (q (ReplayFast.packedGroup 1 0xc4fa88c300220b8409a894b059a05640aa894d192a2542004c001000627d4461800d129500160008003129605ec0048001000627d44618083000a) (ReplayFast.packedGroup 0 0xf043e001c0028001000600244a4800f0312))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17274 : (runProg 6 (evenMask 217) (s17274,get4 s17274 0) p17274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h82 h84 h90 h94 h100 h103 h104 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17274 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5687 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1381,Z2673,Z4111⟩,⟨⟨(R u65 Z418 65),Z5855,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1728,(R u121 Z2957 121),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z7322 u28 28),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z2157,Z3355,(R Z5252 u100 100)⟩,⟨Z980,(R u126 Z2384 126),Z3644,(R (R Z5541 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5711,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u76 Z1439 76),Z2697,(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z6493 u28 28),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,(R Z1787 u39 39),(R u121 Z3047 121),(R Z5120 u84 84)⟩,⟨⟨Z691,(R Z7568 u28 28),Z691,Z691⟩,(R Z2238 u111 111),Z3424,Z5293⟩,⟨(R Z1102 u18 18),(R u104 Z2495 104),Z3718,(R (R (R Z5597 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5752 u63 63) u127 127),Z141,Z141⟩,Z1553,(R u62 Z2789 62),(R Z4925 u100 100)⟩,⟨⟨(R u76 Z574 76),Z6837,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1924,(R Z3119 u122 122),(R Z5155 u84 84)⟩,⟨⟨(R u76 Z796 76),(R (R Z7694 u28 28) u111 111),(R u76 Z796 76),(R u76 Z796 76)⟩,Z2271,Z3472,(R (R Z5442 u63 63) u127 127)⟩,⟨Z1182,Z2560,Z3778,Z5633⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5795 u63 63) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1640,(R u104 Z2916 104),Z4981⟩,⟨⟨(R u76 Z592 76),(R Z6961 u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R (R Z7753 u28 28) u99 99) u119 119),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,(R (R Z2346 u101 101) u125 125),Z3575,Z5489⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2632,Z3860,(R (R (R Z5662 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5693 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1389,Z2677,Z4211⟩,⟨⟨(R u65 Z427 65),(R (R Z5862 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1744,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨Z653,(R Z7371 u101 101),Z653,Z653⟩,(R Z2185 u122 122),Z3373,Z5258⟩,⟨(R Z1046 u53 53),(R u126 Z2391 126),Z3661,(R (R Z5565 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5716 u63 63) u127 127),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,Z1472,(R (R Z2716 u84 84) u100 100),Z4663⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z6519,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,Z1821,(R u121 Z3060 121),(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z702 u94 94),(R (R Z7590 u28 28) u99 99),(R Z702 u94 94),(R Z702 u94 94)⟩,Z2242,Z3430,Z5301⟩,⟨(R u82 Z1109 82),(R Z2503 u111 111),Z3733,Z5605⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5761,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1600 u79 79) u87 87),(R u126 (R u117 Z2803 117) 126),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u76 Z578 76),(R Z6844 u28 28),(R u76 Z578 76),(R u76 Z578 76)⟩,Z1949,(R u62 (R u57 Z3130 57) 62),(R Z5173 u84 84)⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z7733 u28 28),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,(R u76 Z2278 76),Z3510,(R Z5448 u100 100)⟩,⟨Z1197,(R Z2584 u18 18),Z3786,Z5638⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5821,(R u7 Z302 7),(R u7 Z302 7)⟩,(R Z1654 u94 94),(R u104 Z2924 104),Z4989⟩,⟨⟨(R u76 Z596 76),(R Z7062 u101 101),(R u76 Z596 76),(R u76 Z596 76)⟩,(R u121 Z2112 121),(R u126 Z3304 126),Z5233⟩,⟨⟨Z917,(R (R Z7768 u28 28) u119 119),Z917,Z917⟩,(R u62 Z2354 62),Z3593,(R (R Z5507 u63 63) u127 127)⟩,⟨(R u121 Z1277 121),(R Z2661 u119 119),Z3864,(R Z5666 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5699 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u90 Z1421 90),Z2681,Z4343⟩,⟨⟨Z440,(R (R Z5872 u63 63) u127 127),Z440,Z440⟩,Z1757,Z3018,(R Z5071 u84 84)⟩,⟨⟨Z675,(R (R Z7446 u28 28) u99 99),Z675,Z675⟩,Z2194,Z3384,Z5266⟩,⟨(R u117 Z1058 117),Z2402,Z3675,(R (R Z5585 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5736,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1497 u94 94) u125 125),(R (R (R u117 Z2767 117) u119 119) u125 125),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨Z493,(R Z6754 u28 28),Z493,Z493⟩,Z1828,(R (R Z3094 u28 28) u64 64),(R (R Z5135 u84 84) u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z7595 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2247,Z3451,(R (R Z5311 u63 63) u127 127)⟩,⟨(R Z1126 u94 94),(R u121 (R u117 Z2538 117) 121),Z3741,Z5610⟩⟩,⟨⟨⟨Z247,Z5772,Z247,Z247⟩,(R (R (R Z1605 u79 79) u87 87) u127 127),(R u126 Z2812 126),Z4961⟩,⟨⟨(R u76 Z582 76),(R Z6856 u99 99),(R u76 Z582 76),(R u76 Z582 76)⟩,(R u104 Z1963 104),(R u62 Z3183 62),(R Z5180 u84 84)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z7739 u28 28),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R Z2289 u100 100),Z3522,Z5454⟩,⟨Z1223,(R u82 Z2599 82),Z3827,(R (R Z5651 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5836 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u1 Z1672 1),(R u57 Z2940 57),(R Z4994 u100 100)⟩,⟨⟨Z609,(R Z7217 u28 28),Z609,Z609⟩,(R u121 Z2121 121),Z3333,Z5237⟩,⟨⟨Z943,(R Z7799 u99 99),Z943,Z943⟩,(R u62 Z2362 62),Z3615,Z5519⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z2665 u99 99) u119 119),Z3874,(R Z5672 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u76 Z1430 76),Z2685,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u76 Z470 76),Z6127,(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z1762 u100 100),(R u57 Z3032 57),(R Z5100 u84 84)⟩,⟨⟨Z680,Z7466,Z680,Z680⟩,Z2210,Z3390,Z5275⟩,⟨(R Z1097 u18 18),Z2461,Z3712,(R Z5591 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5742 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u62 Z1510 62),Z2772,(R Z4908 u84 84)⟩,⟨⟨(R u76 Z529 76),(R Z6786 u99 99),(R u76 Z529 76),(R u76 Z529 76)⟩,Z1838,Z3105,(R Z5141 u84 84)⟩,⟨⟨Z758,(R Z7689 u28 28),Z758,Z758⟩,Z2254,Z3458,(R (R Z5430 u63 63) u127 127)⟩,⟨(R u7 Z1141 7),(R u121 Z2547 121),Z3762,(R (R Z5616 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z5782 u63 63) u127 127),Z270,Z270⟩,(R (R Z1628 u28 28) u64 64),Z2832,Z4977⟩,⟨⟨(R u76 Z587 76),(R Z6867 u99 99),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u104 (R u103 Z2058 103) 104),(R (R u62 Z3194 62) u64 64),(R Z5185 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z7745 u28 28) u111 111),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2320,Z3533,(R (R Z5472 u63 63) u127 127)⟩,⟨(R (R Z1234 u72 72) u84 84),Z2613,Z3835,(R Z5656 u100 100)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5846 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1712,(R u57 Z2947 57),(R (R (R Z5001 u63 63) u100 100) u127 127)⟩,⟨⟨Z635,(R (R Z7254 u28 28) u111 111),Z635,Z635⟩,(R u121 Z2128 121),Z3341,Z5245⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7849 u111 111),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u62 Z2368 62),Z3619,(R Z5530 u100 100)⟩,⟨(R Z1364 u28 28),Z2669,Z3878,(R Z5681 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5688 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1385,Z2674,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u65 Z421 65),(R (R Z5856 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1729,(R u121 Z2961 121),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R Z650 u69 69),(R Z7343 u28 28),(R Z650 u69 69),(R Z650 u69 69)⟩,Z2159,Z3357,(R Z5255 u100 100)⟩,⟨Z989,(R u126 Z2386 126),Z3645,Z5544⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5712,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1447,Z2703,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u76 Z479 76),(R Z6495 u28 28),(R u76 Z479 76),(R u76 Z479 76)⟩,(R Z1788 u39 39),(R u121 Z3048 121),(R Z5121 u84 84)⟩,⟨⟨Z693,(R Z7578 u28 28),Z693,Z693⟩,(R Z2239 u99 99),Z3425,Z5295⟩,⟨(R u82 Z1103 82),(R u104 Z2497 104),Z3719,Z5598⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5754,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1554,(R u62 Z2790 62),Z4926⟩,⟨⟨(R u76 Z575 76),(R Z6839 u28 28),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1931,(R Z3120 u122 122),(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 Z797 76),(R Z7695 u28 28),(R u76 Z797 76),(R u76 Z797 76)⟩,(R u76 Z2272 76),Z3500,(R Z5444 u100 100)⟩,⟨Z1187,Z2566,Z3780,Z5635⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5800,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1641,(R u104 Z2920 104),Z4983⟩,⟨⟨(R u76 Z593 76),(R Z6997 u28 28),(R u76 Z593 76),(R u76 Z593 76)⟩,(R u57 Z2086 57),(R u126 Z3301 126),Z5209⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z7763 u28 28) u111 111),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,(R (R (R Z2347 u101 101) u111 111) u125 125),Z3579,(R (R Z5493 u63 63) u127 127)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2637,Z3861,(R Z5663 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5695 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1390,Z2678,Z4227⟩,⟨⟨(R u65 Z428 65),Z5866,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1746,(R u62 (R u57 Z2966 57) 62),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z656,(R Z7384 u101 101),Z656,Z656⟩,(R Z2187 u122 122),Z3375,Z5261⟩,⟨(R Z1049 u53 53),(R u126 Z2393 126),Z3663,(R (R Z5571 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5725,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1487,(R (R Z2717 u84 84) u100 100),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u90 Z483 90),(R Z6523 u111 111),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1822,Z3071,(R (R Z5127 u84 84) u100 100)⟩,⟨⟨(R Z703 u94 94),(R (R Z7591 u28 28) u101 101),(R Z703 u94 94),(R Z703 u94 94)⟩,Z2243,Z3441,(R (R Z5302 u63 63) u127 127)⟩,⟨(R u82 Z1114 82),Z2507,Z3735,Z5606⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5766,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1602 u79 79) u127 127),(R u126 (R u117 Z2806 117) 126),Z4952⟩,⟨⟨(R u76 Z579 76),(R (R Z6845 u28 28) u111 111),(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1950 u40 40),(R u62 (R u57 Z3131 57) 62),(R Z5176 u84 84)⟩,⟨⟨Z811,(R (R Z7734 u28 28) u99 99),Z811,Z811⟩,(R u76 Z2281 76),Z3512,(R Z5451 u100 100)⟩,⟨Z1199,(R Z2585 u18 18),Z3789,(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5822 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1655 u94 94),(R Z2926 u119 119),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u76 Z597 76),(R Z7097 u28 28),(R u76 Z597 76),(R u76 Z597 76)⟩,(R u121 Z2115 121),(R u126 Z3305 126),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨Z926,Z7774,Z926,Z926⟩,(R u62 Z2356 62),Z3595,(R (R Z5508 u63 63) u127 127)⟩,⟨(R u121 Z1280 121),(R (R Z2662 u99 99) u119 119),Z3866,(R Z5667 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5700 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u90 (R u76 Z1423 76) 90),Z2682,Z4347⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z6057,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,(R Z1759 u100 100),(R u57 Z3020 57),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨Z676,(R (R Z7450 u28 28) u111 111),Z676,Z676⟩,Z2196,Z3385,(R (R Z5267 u63 63) u127 127)⟩,⟨(R u117 Z1067 117),Z2405,Z3707,(R (R Z5586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5737 u63 63) u127 127),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R (R Z1498 u94 94) u125 125),(R (R (R u117 (R Z2769 u101 101) 117) u119 119) u125 125),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R Z514 u12 12),(R Z6773 u101 101),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1832,(R (R Z3097 u28 28) u64 64),(R (R Z5136 u84 84) u100 100)⟩,⟨⟨(R u7 Z714 7),(R (R Z7596 u28 28) u119 119),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2248,Z3452,(R (R Z5312 u63 63) u127 127)⟩,⟨(R u7 Z1132 7),(R u121 Z2541 121),Z3756,Z5612⟩⟩,⟨⟨⟨Z267,(R (R Z5773 u63 63) u127 127),Z267,Z267⟩,Z1606,(R u126 Z2813 126),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u76 Z583 76),Z6859,(R u76 Z583 76),(R u76 Z583 76)⟩,(R u104 Z1966 104),(R u62 Z3191 62),(R Z5181 u84 84)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z7740 u28 28) u119 119),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,Z2295,Z3528,Z5457⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R u82 Z2602 82),Z3828,(R (R Z5652 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5837 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1694 65),(R u57 Z2942 57),(R Z4996 u100 100)⟩,⟨⟨Z621,(R Z7238 u28 28),Z621,Z621⟩,(R u121 Z2123 121),Z3335,Z5239⟩,⟨⟨Z958,(R Z7801 u99 99),Z958,Z958⟩,(R u62 Z2364 62),Z3616,(R (R Z5520 u63 63) u127 127)⟩,⟨Z1341,Z2666,Z3875,(R Z5673 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u90 (R u76 Z1432 76) 90),Z2686,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u90 Z472 90),Z6191,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1763,(R u57 Z3033 57),(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨Z683,(R Z7470 u99 99),Z683,Z683⟩,Z2213,Z3412,(R (R Z5276 u63 63) u127 127)⟩,⟨(R Z1098 u18 18),(R Z2477 u64 64),Z3713,(R Z5592 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5746 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u62 Z1515 62),(R u62 Z2783 62),(R Z4913 u84 84)⟩,⟨⟨Z535,Z6791,Z535,Z535⟩,(R Z1893 u39 39),Z3114,(R Z5146 u84 84)⟩,⟨⟨Z774,(R (R Z7690 u28 28) u99 99),Z774,Z774⟩,Z2256,Z3469,(R Z5431 u100 100)⟩,⟨(R u7 Z1145 7),(R u121 Z2548 121),Z3763,(R (R Z5624 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,Z5786,Z290,Z290⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2850 u39 39) u63 63),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u76 Z588 76),Z6879,(R u76 Z588 76),(R u76 Z588 76)⟩,(R u104 (R u103 Z2059 103) 104),(R u126 Z3201 126),(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z7746 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R Z2342 u101 101) u111 111) u125 125),Z3534,Z5474⟩,⟨(R u57 Z1248 57),Z2619,Z3854,(R Z5657 u100 100)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5851 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1723,(R u57 Z2948 57),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z644,(R Z7255 u28 28),Z644,Z644⟩,Z2131,Z3351,(R (R Z5246 u63 63) u127 127)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R u126 Z2377 126),Z3620,(R (R (R Z5531 u63 63) u100 100) u127 127)⟩,⟨Z1369,Z2670,Z3879,(R Z5684 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5691 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1386,Z2675,(R Z4167 u84 84)⟩,⟨⟨(R u65 Z422 65),Z5860,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1734,(R u121 Z2962 121),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z7359 u28 28) u111 111),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,Z2171,Z3359,(R Z5256 u100 100)⟩,⟨(R (R Z992 u18 18) u28 28),(R u126 Z2388 126),Z3647,(R (R Z5550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5714,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1469,(R Z2714 u84 84),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z6497,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,(R Z1791 u39 39),(R u121 Z3058 121),(R Z5122 u84 84)⟩,⟨⟨(R Z699 u94 94),(R Z7588 u28 28),(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z2240 u99 99) u111 111),Z3427,(R (R Z5297 u63 63) u127 127)⟩,⟨Z1105,(R u104 Z2498 104),Z3729,Z5601⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5759,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1555,(R u62 Z2792 62),Z4932⟩,⟨⟨(R u76 Z576 76),(R Z6840 u28 28),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1943,(R Z3121 u122 122),(R Z5165 u84 84)⟩,⟨⟨Z800,Z7710,Z800,Z800⟩,Z2274,Z3505,(R Z5445 u100 100)⟩,⟨Z1193,Z2581,Z3782,Z5636⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5810 u63 63) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1652,(R u104 Z2921 104),Z4984⟩,⟨⟨(R u76 Z594 76),Z7007,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u57 Z2089 57),(R u126 Z3302 126),Z5215⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z7764 u28 28),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,Z2348,Z3589,(R (R Z5498 u63 63) u127 127)⟩,⟨(R u121 Z1274 121),Z2643,Z3862,(R Z5664 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5696 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1391,Z2679,Z4243⟩,⟨⟨(R u65 Z430 65),(R (R Z5867 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1755,(R u62 (R u57 Z2970 57) 62),(R Z5060 u84 84)⟩,⟨⟨Z663,(R Z7413 u28 28),Z663,Z663⟩,(R Z2188 u122 122),Z3376,Z5262⟩,⟨Z1054,(R u126 Z2394 126),Z3671,(R (R Z5576 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5731 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1495 u94 94) u125 125),(R (R Z2718 u84 84) u100 100),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z484,Z6527,Z484,Z484⟩,Z1826,(R Z3092 u64 64),(R (R Z5132 u84 84) u100 100)⟩,⟨⟨(R Z704 u94 94),(R Z7593 u28 28),(R Z704 u94 94),(R Z704 u94 94)⟩,Z2244,Z3443,(R (R Z5306 u63 63) u127 127)⟩,⟨(R u82 Z1115 82),(R u57 Z2509 57),Z3737,(R (R Z5607 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5767 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1603 u79 79) u87 87) u127 127),(R u126 (R u117 Z2807 117) 126),Z4953⟩,⟨⟨(R u76 Z580 76),(R Z6846 u28 28),(R u76 Z580 76),(R u76 Z580 76)⟩,(R u104 Z1961 104),(R u62 Z3181 62),(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z7737 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u76 Z2284 76),Z3515,(R Z5452 u100 100)⟩,⟨Z1200,(R Z2586 u18 18),Z3823,(R (R Z5646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z5827 u63 63) u127 127),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,(R Z1658 u94 94),(R u57 Z2938 57),(R Z4992 u100 100)⟩,⟨⟨(R u76 Z598 76),Z7143,(R u76 Z598 76),(R u76 Z598 76)⟩,(R u121 Z2117 121),(R u126 Z3306 126),(R Z5235 u100 100)⟩,⟨⟨Z938,(R (R Z7779 u99 99) u111 111),Z938,Z938⟩,(R u62 Z2358 62),Z3613,(R Z5509 u100 100)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z2663 u99 99),Z3868,(R Z5670 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u90 Z1424 90),Z2683,Z4359⟩,⟨⟨(R Z462 u12 12),Z6059,(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z1760 u100 100),(R u57 Z3021 57),(R Z5089 u84 84)⟩,⟨⟨Z677,Z7459,Z677,Z677⟩,Z2198,Z3386,Z5270⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z2427 u39 39) u63 63),Z3708,(R Z5588 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5740,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u62 Z1504 62),(R (R u117 (R Z2770 u101 101) 117) u125 125),(R Z4904 u84 84)⟩,⟨⟨(R Z515 u12 12),(R Z6783 u28 28),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1833,Z3102,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z7633 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2250,Z3454,Z5418⟩,⟨(R u7 Z1135 7),(R u121 Z2542 121),Z3757,Z5614⟩⟩,⟨⟨⟨Z268,Z5777,Z268,Z268⟩,Z1614,(R u126 Z2815 126),(R Z4967 u100 100)⟩,⟨⟨(R u76 Z585 76),Z6861,(R u76 Z585 76),(R u76 Z585 76)⟩,Z1969,(R u62 Z3192 62),(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z7741 u28 28) u99 99),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z2310,Z3530,(R (R Z5463 u63 63) u127 127)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R u82 Z2605 82),Z3829,(R Z5653 u100 100)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5841,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1695 65),(R u57 Z2943 57),(R Z4999 u100 100)⟩,⟨⟨Z631,(R Z7249 u28 28),Z631,Z631⟩,(R u121 Z2125 121),Z3337,Z5240⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z7813,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u62 Z2365 62),Z3617,(R Z5526 u100 100)⟩,⟨Z1358,Z2667,Z3876,(R Z5678 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5709,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u90 Z1433 90),Z2693,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z473,Z6319,Z473,Z473⟩,(R Z1764 u100 100),(R u57 Z3034 57),(R Z5113 u84 84)⟩,⟨⟨Z687,(R Z7472 u99 99),Z687,Z687⟩,(R (R Z2236 u99 99) u111 111),Z3413,(R (R Z5284 u63 63) u127 127)⟩,⟨Z1100,(R (R Z2480 u40 40) u64 64),Z3715,(R Z5593 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5750,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u62 Z1516 62),(R u62 Z2786 62),(R Z4914 u84 84)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z6808 u28 28),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R (R Z1894 u39 39) u53 53),Z3117,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z779 u12 12),(R (R Z7691 u28 28) u101 101),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2259,Z3470,Z5433⟩,⟨(R u7 Z1146 7),(R u121 (R u117 Z2550 117) 121),Z3764,Z5625⟩⟩,⟨⟨⟨Z291,(R (R Z5787 u63 63) u127 127),Z291,Z291⟩,(R Z1630 u64 64),Z2878,(R Z4979 u100 100)⟩,⟨⟨(R u76 Z590 76),(R Z6926 u101 101),(R u76 Z590 76),(R u76 Z590 76)⟩,(R u104 (R u103 Z2064 103) 104),(R u126 Z3202 126),(R Z5190 u84 84)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z7750 u28 28) u99 99),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,(R (R Z2344 u111 111) u125 125),Z3546,(R (R Z5480 u63 63) u127 127)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2620,Z3858,(R Z5660 u100 100)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5852 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1724,(R u121 Z2955 121),Z5019⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z7263,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,Z2136,Z3352,(R Z5248 u100 100)⟩,⟨Z976,(R u126 Z2380 126),Z3633,Z5532⟩,⟨Z1378,Z2671,Z3881,(R Z5685 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1388,Z2676,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z424 65),(R (R Z5861 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1743,(R u121 Z2963 121),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z652,Z7368,Z652,Z652⟩,Z2177,Z3372,(R (R (R Z5257 u63 63) u100 100) u127 127)⟩,⟨Z1023,(R u126 Z2390 126),Z3651,(R (R Z5558 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5715,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1470,(R (R Z2715 u84 84) u100 100),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u76 Z481 76),Z6499,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1820,(R u121 Z3059 121),(R Z5125 u84 84)⟩,⟨⟨(R Z701 u94 94),(R Z7589 u28 28),(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z2241 u99 99) u111 111),Z3428,Z5300⟩,⟨(R u82 Z1108 82),(R u104 Z2500 104),Z3732,Z5603⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R Z5760 u63 63) u127 127),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,Z1580,(R u126 (R u117 Z2800 117) 126),Z4935⟩,⟨⟨(R u76 Z577 76),(R (R Z6841 u28 28) u99 99),(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1948 u40 40),(R Z3123 u122 122),(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 Z803 76),Z7728,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u76 Z2275 76),Z3509,(R Z5446 u100 100)⟩,⟨Z1195,(R Z2582 u18 18),Z3783,(R (R Z5637 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5816 u63 63) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,(R Z1653 u94 94),(R u104 Z2923 104),Z4986⟩,⟨⟨(R u76 Z595 76),(R (R Z7024 u101 101) u111 111),(R u76 Z595 76),(R u76 Z595 76)⟩,(R u57 Z2095 57),(R u126 Z3303 126),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R Z7766 u28 28) u111 111),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,(R u62 Z2351 62),Z3591,(R (R Z5502 u63 63) u127 127)⟩,⟨(R u121 Z1276 121),(R (R Z2660 u99 99) u119 119),Z3863,(R Z5665 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1392,Z2680,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u65 Z431 65),(R (R Z5868 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1756,(R u62 (R u57 Z2971 57) 62),(R Z5066 u84 84)⟩,⟨⟨Z667,(R Z7445 u28 28),Z667,Z667⟩,Z2189,Z3382,Z5265⟩,⟨(R u117 Z1056 117),Z2396,Z3672,(R (R Z5580 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5732,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R (R Z1496 u94 94) u125 125),(R (R (R u117 (R Z2766 u101 101) 117) u119 119) u125 125),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u90 Z485 90),Z6615,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1827,(R (R Z3093 u28 28) u64 64),(R (R Z5133 u84 84) u100 100)⟩,⟨⟨(R u7 Z707 7),(R (R Z7594 u28 28) u111 111),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2245,Z3446,Z5310⟩,⟨Z1118,(R u121 Z2535 121),Z3738,Z5608⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5768,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1604 u79 79) u87 87) u127 127),(R u126 Z2809 126),(R Z4954 u100 100)⟩,⟨⟨(R u76 Z581 76),Z6854,(R u76 Z581 76),(R u76 Z581 76)⟩,(R u104 Z1962 104),(R u62 Z3182 62),(R Z5178 u84 84)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z7738 u28 28) u111 111),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u76 Z2287 76),Z3519,(R (R (R Z5453 u63 63) u100 100) u127 127)⟩,⟨Z1205,(R u82 Z2590 82),Z3824,Z5650⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5831 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u1 Z1663 1),(R u57 Z2939 57),(R Z4993 u100 100)⟩,⟨⟨Z599,Z7168,Z599,Z599⟩,(R u121 Z2119 121),(R Z3315 u127 127),Z5236⟩,⟨⟨Z940,Z7792,Z940,Z940⟩,(R u62 Z2360 62),Z3614,Z5511⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z2664 u99 99) u119 119),Z3873,(R (R (R Z5671 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5705 u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1427,Z2684,(R (R Z4365 u63 63) u127 127)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z6071,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,(R Z1761 u100 100),(R u57 Z3022 57),(R Z5095 u84 84)⟩,⟨⟨Z679,(R Z7461 u99 99),Z679,Z679⟩,Z2207,Z3388,Z5274⟩,⟨Z1076,Z2454,Z3710,(R Z5589 u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5741,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R u62 Z1509 62),(R (R (R u117 (R Z2771 u101 101) 117) u119 119) u125 125),(R Z4906 u84 84)⟩,⟨⟨(R Z518 u12 12),Z6785,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1834,Z3103,(R Z5138 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z7688 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2253,Z3456,(R Z5419 u100 100)⟩,⟨(R u7 Z1139 7),(R u121 (R u117 Z2544 117) 121),Z3759,Z5615⟩⟩,⟨⟨⟨Z269,(R (R Z5778 u63 63) u127 127),Z269,Z269⟩,Z1620,(R u126 Z2818 126),Z4969⟩,⟨⟨(R u76 Z586 76),(R Z6865 u99 99),(R u76 Z586 76),(R u76 Z586 76)⟩,(R Z1975 u101 101),(R u62 Z3193 62),(R Z5184 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z7744 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2318,Z3531,Z5466⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R Z2607 u122 122),Z3830,(R Z5655 u100 100)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5842 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1706 u99 99) u101 101),(R u57 Z2945 57),(R Z5000 u100 100)⟩,⟨⟨Z632,(R (R Z7250 u28 28) u99 99),Z632,Z632⟩,(R u121 Z2126 121),Z3339,Z5242⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z7828 u99 99),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u62 Z2367 62),Z3618,(R Z5529 u100 100)⟩,⟨(R Z1363 u28 28),Z2668,Z3877,(R (R (R Z5679 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5710,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u90 (R u76 Z1436 76) 90),Z2694,(R (R (R Z4511 u63 63) u100 100) u127 127)⟩,⟨⟨(R u90 Z476 90),Z6407,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1773,(R u121 Z3046 121),(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨Z689,Z7484,Z689,Z689⟩,(R (R Z2237 u99 99) u111 111),Z3422,(R (R Z5291 u63 63) u127 127)⟩,⟨(R Z1101 u18 18),(R u104 Z2491 104),Z3716,(R Z5596 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5751 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u62 Z1520 62),(R u62 Z2787 62),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 Z573 76),(R Z6829 u28 28),(R u76 Z573 76),(R u76 Z573 76)⟩,(R (R Z1897 u39 39) u53 53),(R Z3118 u122 122),(R Z5150 u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z7693 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z2267 u12 12),Z3471,Z5438⟩,⟨(R u7 Z1149 7),(R u121 (R u117 Z2551 117) 121),Z3776,(R (R Z5631 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,(R (R Z5788 u63 63) u127 127),Z293,Z293⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2904 u40 40) u64 64),Z4980⟩,⟨⟨(R u76 Z591 76),(R Z6936 u28 28),(R u76 Z591 76),(R u76 Z591 76)⟩,(R u104 Z2070 104),(R u126 Z3207 126),(R (R (R Z5191 u63 63) u84 84) u127 127)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z7752 u28 28) u99 99),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,(R (R (R Z2345 u101 101) u111 111) u125 125),Z3572,(R (R Z5487 u63 63) u127 127)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2623,Z3859,(R Z5661 u100 100)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5854,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1726,(R u121 Z2956 121),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z7288,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,Z2151,Z3353,(R Z5251 u100 100)⟩,⟨Z977,(R u126 Z2382 126),Z3642,Z5535⟩,⟨Z1379,Z2672,Z4055,(R (R (R Z5686 u63 63) u100 100) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17274 ok17274)
