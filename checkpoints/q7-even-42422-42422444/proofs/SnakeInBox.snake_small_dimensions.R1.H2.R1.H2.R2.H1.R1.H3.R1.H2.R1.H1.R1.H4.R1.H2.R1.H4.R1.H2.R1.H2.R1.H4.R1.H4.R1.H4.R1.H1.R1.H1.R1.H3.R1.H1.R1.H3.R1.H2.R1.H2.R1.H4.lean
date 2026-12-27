import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s36375 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 109955995090972) (lf 15369281699) (lf 15369281699)) (node (lf 99739700883462732043010058) (lf 9372062998708729348180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857655943338) (lf 7305658333195195957270) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 13490069641) (lf 1008906378532012039) (lf 13490069641) (lf 13490069641)) (node (lf 11879702695) (lf 8633977046484216512566) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 7305541231908302716936) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 909828290536620064) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 1035947770391609434) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814629418) (lf 1144037459110920250) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120967193) (lf 936849886690279432) (lf 8120967193) (lf 8120967193)) (node (lf 3326217) (lf 936849888971980842) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236557) (lf 109955995140120) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853765) (lf 8412697192288196706376) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442819) (lf 7453250294686092181516) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 8191291221909447508030) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 1035937872303685660) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921925) (lf 9150621011627589025888) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361574202983892762670) (lf 891795196571336726) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 918813498284261508) (lf 139647305891898) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 8412724203990356328502) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 7231799291609604079624) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130791) (lf 909815092638990368) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1117018060974129252) (lf 14161240211) (lf 14161240211)) (node (lf 140200551833775) (lf 1080973869248479296) (lf 140200551833775) (lf 140200551833775)) (node (lf 122060489179290) (lf 8781541966586139164680) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227927) (lf 909820590197129258) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 1080973869248479256) (lf 6375596055) (lf 6375596055)) (node (lf 12027628456416746422278) (lf 9371972920119112007752) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273482279) (lf 8191264172823892541452) (lf 57731273482279) (lf 57731273482279)) (lf 3195211))) (node (node (node (lf 2483134469) (lf 109960491499544) (lf 2483134469) (lf 2483134469)) (node (lf 101166211170440) (lf 1144037459110920220) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695823) (lf 9150666050922397696102) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 7453232287984164061210) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302673) (lf 918844280247222279) (lf 1302673) (lf 1302673)) (node (lf 1351829) (lf 9371999931821271629878) (lf 1351829) (lf 1351829)) (node (lf 14698569923) (lf 828750301493461000) (lf 14698569923) (lf 14698569923)) (node (lf 3113076) (lf 855774096133701668) (lf 3113076) (lf 3113076))) (node (node (lf 10256632915856673923078) (lf 1144050653854679160) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 5033746499) (lf 1035951066443415616) (lf 5033746499) (lf 5033746499)) (node (lf 15101321423) (lf 7305577262904345001996) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 8781560002974881234992) (lf 3195173) (lf 3195173))) (node (node (lf 35736342732825) (lf 1035947767908483096) (lf 35736342732825) (lf 35736342732825)) (node (lf 4899528773) (lf 8412724216084984234060) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 7010483405318030360596) (lf 131407143297191) (lf 131407143297191)) (lf 3490139))) (node (node (node (lf 73735) (lf 139647037456408) (lf 73735) (lf 73735)) (node (lf 3288637453) (lf 1026920777309962294) (lf 3288637453) (lf 3288637453)) (node (lf 14966972619) (lf 855780694075883568) (lf 14966972619) (lf 14966972619)) (node (lf 132507191877809) (lf 909811794104107034) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473613) (lf 1117002667811340360) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 1026930672914726970) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716375) (lf 8781397851398063046664) (lf 16577716375) (lf 16577716375)) (node (lf 3187075) (lf 7453340380972290916390) (lf 3187075) (lf 3187075))) (node (node (lf 2214797321) (lf 1026920777309929496) (lf 2214797321) (lf 2214797321)) (node (lf 55531042021443) (lf 8043699260418551283784) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101313184) (lf 7453178237092054122508) (lf 15101313184) (lf 15101313184)) (node (lf 3244337) (lf 999913478834339920) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 1080992560946429976) (lf 2886000675) (lf 2886000675)) (node (lf 5436416009) (lf 8855446078252865290324) (lf 5436416009) (lf 5436416009)) (node (lf 66527500738633) (lf 7674701299961603538964) (lf 66527500738633) (lf 66527500738633)) (lf 3342697)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 15369281669) (lf 139646432919580) (lf 15369281669) (lf 15369281669)) (node (lf 113813212455107) (lf 9150621008329054142554) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856929895) (lf 7010555464011580047382) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 221195) (lf 1116992772475125814) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 8486421108292781178934) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353743) (lf 5903624711100845686792) (lf 132506252353743) (lf 132506252353743)) (node (lf 135255098540210) (lf 7305766425083811184672) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1543675923) (lf 1026943869671735392) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 1080990361923141690) (lf 35738356244535) (lf 35738356244535)) (node (lf 1549304248956157976) (lf 7305766411889671651336) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3162383) (lf 7453340383171314171946) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635340) (lf 125351036977176) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840311429) (lf 9150566955237920948296) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 7453277316283856453644) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 7674737355146901635140) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 1117004865827602460) (lf 12416508069) (lf 12416508069)) (node (lf 1495239061920104516) (lf 9150666047623862812768) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090799) (lf 909809595080851478) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253969) (lf 119856096297024) (lf 253969) (lf 253969)) (node (lf 1466531) (lf 9150593966940080570422) (lf 1466531) (lf 1466531)) (node (lf 8855446076609772716176) (lf 675614717875765256) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2089207) (lf 828755800930730020) (lf 2089207) (lf 2089207))) (node (node (lf 10182728842672787832836) (lf 1053968765970890854) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 139650796011678) (lf 1117004865827602496) (lf 139650796011678) (lf 139650796011678)) (node (lf 53332690034767) (lf 8781559980984648679432) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 909828291610361904) (lf 3162395) (lf 3162395))) (node (node (lf 12819112095) (lf 1008918473160097816) (lf 12819112095) (lf 12819112095)) (node (lf 12027736546106338197510) (lf 9371981927318366765128) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65427989127239) (lf 5903633724897170210836) (lf 65427989127239) (lf 65427989127239)) (lf 3490125))) (node (node (node (lf 9463472261) (lf 123154362794008) (lf 9463472261) (lf 9463472261)) (node (lf 3959808043) (lf 1080990361923141660) (lf 3959808043) (lf 3959808043)) (node (lf 7449747535) (lf 9372063010803357253738) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762365821102) (lf 7010555466210603302938) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1433739) (lf 954873081494143048) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 109955995140154) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704818709) (lf 6493992579054663139336) (lf 5704818709) (lf 5704818709)) (node (lf 1720444884563640382) (lf 8191264186018032074788) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12282159251) (lf 116553869918232) (lf 12282159251) (lf 12282159251)) (node (lf 13624713411) (lf 1053967664244621376) (lf 13624713411) (lf 13624713411)) (node (lf 17114587355) (lf 666609717644263436) (lf 17114587355) (lf 17114587355)) (node (lf 3260711) (lf 936853188446388286) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293657) (lf 1053965465221333016) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874311) (lf 9150611993433217990732) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071983720075411622) (lf 7453223277486374420500) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3277151))) (node (node (node (lf 1122439) (lf 109960491499548) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 900819985864589366) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1071961172771455038) (lf 16040845519) (lf 16040845519)) (node (lf 132507124760752) (lf 7453223284083444187168) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5435957257) (lf 1053954472319729740) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 1117002666804314170) (lf 135801968320663) (lf 135801968320663)) (node (lf 135254830104726) (lf 7231889363602151653384) (lf 135254830104726) (lf 135254830104726)) (node (lf 3318163) (lf 891803992664358950) (lf 3318163) (lf 3318163))) (node (node (lf 32437673615379) (lf 1116992771199516696) (lf 32437673615379) (lf 32437673615379)) (node (lf 55531042086981) (lf 8633995070778330677320) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 7010483400919983849484) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 7453367415764194721854) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 1144050653250650136) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 8634103163766457532500) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860028488) (lf 7674755343157132083220) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3457387)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 128649974513692) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314784459) (lf 9150666044325327929434) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574799) (lf 936849887629803542) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269899) (lf 112159514787898) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 8265096208204882935862) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353741) (lf 7453151213295266594824) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023543) (lf 855771897110446112) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1117015861950873696) (lf 10134659219) (lf 10134659219)) (node (lf 35738356211759) (lf 1117024657037197370) (lf 35738356211759) (lf 35738356211759)) (node (lf 1558297154224275530) (lf 8781505937789120135176) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293455) (lf 7305793452179133595690) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 139646432968728) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 8634085142770878251080) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604255219358924836) (lf 909828289194442764) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3457347) (lf 999906876395864132) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 12416508041) (lf 1117009263874179100) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082829) (lf 9371981942711529554020) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735759) (lf 828750302701420570) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 385035) (lf 126453166161984) (lf 385035) (lf 385035)) (node (lf 1515699) (lf 8855464076158700388406) (lf 1515699) (lf 1515699)) (node (lf 6107586627) (lf 6272586614173472079880) (lf 6107586627) (lf 6107586627)) (node (lf 2023607) (lf 7010555471708161441828) (lf 2023607) (lf 2023607))) (node (node (lf 14295408773) (lf 1117019159478976523) (lf 14295408773) (lf 14295408773)) (node (lf 35738356162593) (lf 1035944469373550656) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451407) (lf 5903624713299868942348) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293467) (lf 855780693203468336) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 1008922871206674456) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 9150666034429723279432) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808136231) (lf 6125012668180596998164) (lf 61029808136231) (lf 61029808136231)) (lf 3293521))) (node (node (node (lf 10000375941) (lf 126452897726488) (lf 10000375941) (lf 10000375941)) (node (lf 129204361715875) (lf 1117021358502264860) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989319) (lf 720652914045222924) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913489) (lf 7305766421785276301338) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695879) (lf 1026930675263766600) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 126450682822714) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295908500) (lf 8781388844198808289288) (lf 14295908500) (lf 14295908500)) (node (lf 140204310388927) (lf 7231889380094826070054) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 13745439023113) (lf 131948911755288) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161600707) (lf 1080990361923141696) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161129118) (lf 7453160222693544607756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195179) (lf 936856486981271620) (lf 3195179) (lf 3195179))) (node (node (lf 10805821584) (lf 1035953265466703896) (lf 10805821584) (lf 10805821584)) (node (lf 57729259986953) (lf 9150639015030982262860) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243941) (lf 828759098391920660) (lf 62129454243941) (lf 62129454243941)) (lf 3375461))) (node (node (node (lf 1122313) (lf 126450682527755) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 1035927976698970166) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 5534653800828964536328) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 7010528447911373914144) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 1035944471588290644) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 1026937269984591930) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510256201) (lf 765686710423339016) (lf 6510256201) (lf 6510256201)) (node (lf 3482023) (lf 8781559997477323096102) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 116553870163992) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571876035) (lf 8265096218100487585864) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913024067) (lf 7010501415318493364236) (lf 6913024067) (lf 6913024067)) (node (lf 3359035) (lf 7453376422963449479230) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 954863182198259740) (lf 15235080355) (lf 15235080355)) (node (lf 936859236700815496) (lf 8634112170965712289876) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1630363545429098538) (lf 5903651740395191353366) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 12282290339) (lf 918844280247222300) (lf 12282290339) (lf 12282290339)) (node (lf 8634058124478226456714) (lf 8855464099248444571744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 110621361578709332567834670) (lf 7305793441184017317910) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5167620109) (lf 126453166161978) (lf 5167620109) (lf 5167620109)) (node (lf 16174686383) (lf 8855392018564662329398) (lf 16174686383) (lf 16174686383)) (node (lf 123709085524113) (lf 6124994647185017716744) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800679) (lf 7674737335355692335136) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 1035953267681312868) (lf 10403111059) (lf 10403111059)) (node (lf 96111964126363120197550110) (lf 981894675969933376) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066907) (lf 7453376393276635529224) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 891806191687614506) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 1008916274136809496) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 8486529204579442917448) (lf 1630279) (lf 1630279)) (node (lf 125909249589412) (lf 855760901994168332) (lf 125909249589412) (lf 125909249589412)) (node (lf 3227975) (lf 936857581124190278) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 100064886702104) (lf 1409359877) (lf 1409359877)) (node (lf 12416589961) (lf 1035951066443415580) (lf 12416589961) (lf 12416589961)) (node (lf 936861435992506508) (lf 9372026978707803340900) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411994799) (lf 7453205266386399789082) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 647215) (lf 136348502523968) (lf 647215) (lf 647215)) (node (lf 12013838485) (lf 8855473083357955145782) (lf 12013838485) (lf 12013838485)) (node (lf 14295916691) (lf 7305604282303086018568) (lf 14295916691) (lf 14295916691)) (node (lf 2040054) (lf 909828290805055524) (lf 2040054) (lf 2040054))) (node (node (lf 30238650343447) (lf 1080992562758418538) (lf 30238650343447) (lf 30238650343447)) (node (lf 175926222913568) (lf 1144030862041055296) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913288357932668928030) (lf 6493920523659648335884) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211553) (lf 891809490222497840) (lf 3211553) (lf 3211553))) (node (node (lf 8191210140627843104918) (lf 1080980466318344216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843527) (lf 8634031101774372962380) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526567) (lf 7231817312605183361044) (lf 131407143526567) (lf 131407143526567)) (lf 3342681))) (node (node (node (lf 13221666949) (lf 131950455947288) (lf 13221666949) (lf 13221666949)) (node (lf 128654337392778) (lf 1144050653250650140) (lf 128654337392778) (lf 128654337392778)) (node (lf 14027448519) (lf 87968782811168) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792662138960) (lf 882790196339834906) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7600842271574581133446) (lf 1053952273028038728) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 918844280247222330) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005335) (lf 7231871349203642138632) (lf 14967005335) (lf 14967005335)) (node (lf 140204243271870) (lf 855785095410728998) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1677910025) (lf 100059853537304) (lf 1677910025) (lf 1677910025)) (node (lf 8338874188302428700867) (lf 1144042956669141056) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 828747003226963980) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375405) (lf 936859785516154954) (lf 3375405) (lf 3375405))) (node (node (lf 123156108132496) (lf 1053968763756265496) (lf 123156108132496) (lf 123156108132496)) (node (lf 7047028805) (lf 8855419056655101018196) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243913) (lf 909828289731313684) (lf 62129454243913) (lf 62129454243913)) (lf 3506533))) (node (node (node (lf 9740205143286557491204) (lf 136348770959388) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228243495) (lf 7822320307239519846454) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 6124949611188743929864) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 7453277327278972731424) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 1080980468130512980) (lf 10805715081) (lf 10805715081)) (node (lf 2039993) (lf 1144030862041055290) (lf 2039993) (lf 2039993)) (node (lf 5704851481) (lf 8781442887394336833544) (lf 5704851481) (lf 5704851481)) (node (lf 3211529) (lf 792726999885283370) (lf 3211529) (lf 3211529))) (node (node (lf 119857371897994) (lf 128649974464536) (lf 119857371897994) (lf 119857371897994)) (node (lf 117111747322053) (lf 8855392028460266979400) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789603) (lf 7453232280287582666764) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 7674755366246876266558) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 1080963973643681820) (lf 1351717) (lf 1351717)) (node (lf 114362699776136) (lf 8855491114249139077204) (lf 114362699776136) (lf 114362699776136)) (node (lf 131407411765419) (lf 7305631311597431685142) (lf 131407411765419) (lf 131407411765419)) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 1351813) (lf 123151745237020) (lf 1351813) (lf 1351813)) (node (lf 99740291179273090748661770) (lf 9150593986731289870426) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207784521898) (lf 7453232285785140805654) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 900799099506311300) (lf 1008906381149601846) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243183) (lf 8855337975369133785142) (lf 12819243183) (lf 12819243183)) (node (lf 132505178595533) (lf 7453115184498247565320) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 936849888300892192) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 1053962168901124186) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814629402) (lf 1080989262411497530) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120770585) (lf 999900281473581064) (lf 8120770585) (lf 8120770585)) (node (lf 3178765) (lf 1071957877793341482) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 116553870213144) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571875973) (lf 8486484168583169130568) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442787) (lf 7674611223571009454092) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 936853183077679166) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 1080973869248479260) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 9371981940512506298464) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090855) (lf 8781541974282720559126) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112159850864778) (lf 109960223064128) (lf 112159850864778) (lf 112159850864778)) (node (lf 3959840803) (lf 8486511180285328752694) (lf 3959840803) (lf 3959840803)) (node (lf 8855378520966094717072) (lf 7305586267904576503816) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2040055) (lf 8781559994178788212768) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 1117018061242564708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551833759) (lf 1117002666804314176) (lf 140200551833759) (lf 140200551833759)) (node (lf 120410617757850) (lf 7674755336560062316552) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277079) (lf 8781559999676346351658) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 1117002666804314136) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 8634112164368642523208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391796839) (lf 909804097522712588) (lf 65428391796839) (lf 65428391796839)) (lf 3244363))) (node (node (node (lf 2483200005) (lf 112159514787864) (lf 2483200005) (lf 2483200005)) (node (lf 101166882275464) (lf 1035953265466703900) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465227) (lf 9372026979807314968678) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762366017742) (lf 6494019610548032061466) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1433745) (lf 918844280247222283) (lf 1433745) (lf 1433745)) (node (lf 101167016476820) (lf 9150666024534118629430) (lf 101167016476820) (lf 101167016476820)) (node (lf 14698569875) (lf 7453205256490795139080) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 7453367401470543560740) (lf 2089087) (lf 2089087))) (node (node (lf 10256632915856606773254) (lf 1144050654123114616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5570650179) (lf 1117015860944044096) (lf 5570650179) (lf 5570650179)) (node (lf 17114603743) (lf 7453151215494289850380) (lf 17114603743) (lf 17114603743)) (node (lf 3162407) (lf 882809992917844030) (lf 3162407) (lf 3162407))) (node (node (lf 53328528777241) (lf 1080983764853276696) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259987013) (lf 9150593979034708475980) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805189808295) (lf 7231844334202947633172) (lf 135805189808295) (lf 135805189808295)) (lf 3162463))) (node (node (node (lf 188423) (lf 139647305891864) (lf 188423) (lf 188423)) (node (lf 164929965735972) (lf 1035927976698921014) (lf 164929965735972) (lf 164929965735972)) (node (lf 16040714443) (lf 111063023394890) (lf 16040714443) (lf 16040714443)) (node (lf 16175186128) (lf 8781559990880253329434) (lf 16175186128) (lf 16175186128))) (node (node (lf 5435957261) (lf 1117002666804314123) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 1035937872303685690) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577519767) (lf 6494019600652427411464) (lf 16577519767) (lf 16577519767)) (node (lf 3195139) (lf 7453367402570055188518) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1035927976698888216) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 8265060189303468556360) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709957996704) (lf 693631315408535564) (lf 123709957996704) (lf 123709957996704)) (node (lf 3260721) (lf 114361558171728) (lf 3260721) (lf 3260721))) (node (node (lf 6644097059) (lf 1117021358502264856) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874249) (lf 9150593983432754987092) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 8781505944386189901844) (lf 66528037642313) (lf 66528037642313)) (lf 3359083)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 109955995140124) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 9371981937213971415130) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574827) (lf 7453277321781414592534) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 352267) (lf 1144014370239397942) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 8855355989767643299894) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 828743704423596040) (lf 123709085556937) (lf 123709085556937)) (node (lf 991349) (lf 7453340377673756033056) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 1035951068658057312) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244527) (lf 1117019159478976570) (lf 35738356244527) (lf 35738356244527)) (node (lf 1794139) (lf 7453340364479616499720) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 7674701312056231444522) (lf 3211535) (lf 3211535))) (node (node (lf 1279038238836817932) (lf 126450682822680) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182341) (lf 9371927884122838220872) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604255219359170628) (lf 792710507210866700) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3440961) (lf 891820485338775620) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 11208532105) (lf 1026937269984591900) (lf 11208532105) (lf 11208532105)) (node (lf 1495237412451287052) (lf 9372063005305799114848) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203907735783) (lf 8781559988681230073878) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 385041) (lf 123154362794048) (lf 385041) (lf 385041)) (node (lf 1466515) (lf 9371954895824997842998) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 5903651732698609958920) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 7010528450110397169700) (lf 17114783927) (lf 17114783927))) (node (node (lf 83418980732527781374738436) (lf 1080990363466727526) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 139650795946142) (lf 1144026463994478656) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825498701915) (lf 936823496263729160) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 936849889374634032) (lf 3195163) (lf 3195163))) (node (node (lf 14966595743) (lf 1026932871938015256) (lf 14966595743) (lf 14966595743)) (node (lf 13490512067) (lf 8855491107652069310536) (lf 13490512067) (lf 13490512067)) (node (lf 65427989127207) (lf 828744804740546580) (lf 65427989127207) (lf 65427989127207)) (lf 3178833))) (node (node (node (lf 10000343173) (lf 123154631229464) (lf 10000343173) (lf 10000343173)) (node (lf 3959775267) (lf 1117019159478976540) (lf 3959775267) (lf 3959775267)) (node (lf 5302214727) (lf 9372063014101892137072) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762097385646) (lf 7453277323980437848090) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695883) (lf 981894679258415176) (lf 1695883) (lf 1695883)) (node (lf 65425170161703) (lf 116553870213178) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308434414017740820) (lf 7305649318299359805448) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884563509310) (lf 909817291662245924) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12282224791) (lf 123151744991256) (lf 12282224791) (lf 12282224791)) (node (lf 14161584323) (lf 1080989262411497536) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 8781316788803793485836) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 104465953521726) (lf 3309863) (lf 3309863))) (node (node (lf 87045020344130017658339344) (lf 1080987063388209176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535120453641) (lf 8855473095452583051340) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108012517094375590) (lf 7010510426915794632724) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3318163))) (node (node (node (lf 1237127) (lf 112159514787868) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 954863182198341686) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 936859781019861066) (lf 1712209) (lf 1712209)) (node (lf 16174940336) (lf 7305658338692754096160) (lf 16174940336) (lf 16174940336))) (node (node (lf 3288604689) (lf 1117004867103031372) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 1144024264971190330) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254024700054) (lf 7305676339897124077576) (lf 135254024700054) (lf 135254024700054)) (node (lf 3326211) (lf 7674755353052736733222) (lf 3326211) (lf 3326211))) (node (node (lf 85231410240267290920763402) (lf 1144014369366392856) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681079912863791333380) (lf 8855355999663247949896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 7231844329804901122060) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 7674728344649111994430) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 100059450884124) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614601) (lf 8855464092651374805076) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 8191264177221939052564) (lf 1925227) (lf 1925227)) (lf 3162479)))) (node (node (node (node (lf 548899) (lf 3473785) (lf 548899) (lf 548899)) (node (lf 10847144912193109417990) (lf 131948912050204) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314768067) (lf 9372026973210245202010) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324327) (lf 999900282413105174) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1400971) (lf 119856096297018) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 8412670160794827784246) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 666607518621007880) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523817079) (lf 7305793446681575456800) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 1117015860944044043) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956087) (lf 1144046255204073530) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224275482) (lf 7305793433487435923464) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326223) (lf 7453367404769078444074) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 918844280247222296) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 8855446071655795523656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369781444) (lf 936849886958714892) (lf 15369781444) (lf 15369781444)) (node (lf 3227973) (lf 1071964470836527172) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 9059926040) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589989) (lf 1144030862041055260) (lf 12416589989) (lf 12416589989)) (node (lf 112713566560397) (lf 8855491123045232099428) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735727) (lf 7010483408616565243930) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 647179) (lf 128652189450304) (lf 647179) (lf 647179)) (node (lf 12416606357) (lf 9150611981338590085174) (lf 12416606357) (lf 12416606357)) (node (lf 1745107) (lf 6493947543058389352456) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 7453277329477995986980) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 1117019160754192486) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028272) (lf 1053958868151468096) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 6051198665889813790732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375389) (lf 7453367408067613327408) (lf 3375389) (lf 3375389))) (node (node (lf 12819095703) (lf 1026937269984591896) (lf 12819095703) (lf 12819095703)) (node (lf 15503794375) (lf 9372026963314640552008) (lf 15503794375) (lf 15503794375)) (node (lf 108203214782563847118798918) (lf 6272586620770541846548) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342673))) (node (node (node (lf 11074117765) (lf 126450682494987) (lf 11074117765) (lf 11074117765)) (node (lf 95668988559498) (lf 1144042956669141020) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 909804098395127820) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913457) (lf 7453340374375221149722) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433759) (lf 1026930672914726923) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503480342) (lf 128649974513722) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 117112082825364) (lf 6272640657369000624136) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204310257855) (lf 7453250308979743342630) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1677910037) (lf 136347495137304) (lf 1677910037) (lf 1677910037)) (node (lf 15235342531) (lf 1117019159478976576) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 5903651734897633214476) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 909835988728627270) (lf 3244331) (lf 3244331))) (node (node (lf 123156108132496) (lf 1080989262411497496) (lf 123156108132496) (lf 123156108132496)) (node (lf 5436416069) (lf 9150666036628746534988) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 7010555462912068419604) (lf 66527500755045) (lf 66527500755045)) (lf 3391845))) (node (node (node (lf 9739988966106397196292) (lf 126453166161948) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 1116992771199598646) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 5682227753418909384712) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 7305676353091263610912) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 1035944469373550603) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1035944469373550650) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967253) (lf 8781415865796572561416) (lf 8120967253) (lf 8120967253)) (node (lf 3547567) (lf 828759099868315690) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 123151745237016) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111747289283) (lf 8412670170690432434248) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 7453223273088327909388) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 7674737351848366751806) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 1008906378532012060) (lf 12013887651) (lf 12013887651)) (node (lf 936859236700815496) (lf 8855473099850629562452) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1630361895557480490) (lf 7305604289999667413014) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 954873077803057180) (lf 15503515811) (lf 15503515811)) (node (lf 8634058123378647646346) (lf 9150612004428334268512) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110620845065368920025317422) (lf 882787997316579350) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000833945388945089052676) (lf 128652189450298) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686353) (lf 9150539923744552026166) (lf 16174686353) (lf 16174686353)) (node (lf 132505178546321) (lf 6272568599774962565128) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523800631) (lf 891800694129475616) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1035953267949748324) (lf 12013723795) (lf 12013723795)) (node (lf 96114251527134608856825886) (lf 1008916274136809536) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245001371) (lf 7674737322161552801800) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277077) (lf 8781541985277836836906) (lf 3277077) (lf 3277077))) (node (node (lf 4228112411) (lf 1026930672914726936) (lf 4228112411) (lf 4228112411)) (node (lf 56629748359235) (lf 8634103157169387765832) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369535652) (lf 7453367388276404027404) (lf 15369535652) (lf 15369535652)) (node (lf 3260743) (lf 999907975907491910) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 9328607256) (lf 2483101701) (lf 2483101701)) (node (lf 828759099600830600) (lf 1053965465221333020) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362968260748) (lf 9372063007504822370404) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203773485263) (lf 8191075029336124031002) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81605370723245044590002182) (lf 136348770959424) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1515685) (lf 9150620988537844842550) (lf 1515685) (lf 1515685)) (node (lf 1794259) (lf 7453178234893030866952) (lf 1794259) (lf 1794259)) (node (lf 16712122552) (lf 936849888569327652) (lf 16712122552) (lf 16712122552))) (node (node (lf 84022336846697872777953286) (lf 1117021359777448042) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 1026940568519524416) (lf 1597507) (lf 1597507)) (node (lf 12913288357382577569822) (lf 828743704692031500) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244321) (lf 7674755358550294872112) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 1117009263874179096) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 8855392030659290234956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 7453178241490100633620) (lf 127008828350631) (lf 127008828350631)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 131950724382744) (lf 13221798021) (lf 13221798021)) (node (lf 3288686629) (lf 900819985864540214) (lf 3288686629) (lf 3288686629)) (node (lf 14966989007) (lf 909818392046288934) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792662138928) (lf 7453376403172240179226) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1187857) (lf 1053952273296474184) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 954873077803057210) (lf 105015777091735) (lf 105015777091735)) (node (lf 14161600663) (lf 7305658325498614562824) (lf 14161600663) (lf 14161600663)) (node (lf 140204243140798) (lf 909828290939273254) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 18143619751945) (lf 900819985864507416) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613893) (lf 1117024657037197376) (lf 1613893) (lf 1613893)) (node (lf 6510223393) (lf 7010456379322219577356) (lf 6510223393) (lf 6510223393)) (node (lf 3457325) (lf 999910180299456586) (lf 3457325) (lf 3457325))) (node (node (lf 15033704592) (lf 1080990361923141656) (lf 15033704592) (lf 15033704592)) (node (lf 4899512329) (lf 8412724220483030745172) (lf 4899512329) (lf 4899512329)) (node (lf 66527500755017) (lf 936849887495585812) (lf 66527500755017) (lf 66527500755017)) (lf 3539301))) (node (node (node (lf 9740205143287027277830) (lf 100064886734902) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449468967) (lf 8265042165009354391606) (lf 7449468967) (lf 7449468967)) (node (lf 101553901283135817486237712) (lf 6272523563778688778248) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13651122103079349665842) (lf 8781442900588476366880) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879456905) (lf 1117009264881107028) (lf 11879456905) (lf 11879456905)) (node (lf 34638576115739) (lf 1026943867054456890) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120868889) (lf 855785093397463048) (lf 8120868889) (lf 8120868889)) (node (lf 3227913) (lf 8781442906086034505770) (lf 3227913) (lf 3227913))) (node (node (lf 119857170497674) (lf 131948912001048) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907840344261) (lf 9150539933640156676168) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772475619) (lf 828755799320117260) (lf 15772475619) (lf 15772475619)) (node (lf 3522875) (lf 8191264200311683235902) (lf 3522875) (lf 3522875))) (node (node (lf 1315106069256880132) (lf 1116992771199516700) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663051) (lf 9150639019429028773972) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 7453205264187376533526) (lf 129207851638955) (lf 129207851638955)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3473779) (lf 286725) (lf 286725)) (node (lf 1876133) (lf 128649974464540) (lf 1876133) (lf 1876133)) (node (lf 99740291233317385855918090) (lf 9150612001129799385178) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071985919098699946) (lf 7305676347593705472022) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1138699) (lf 1035927979182309430) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 9150485880549023481910) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 8190984947447971807240) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 999900283084193824) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252833928) (lf 1080983766665396314) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1414164371814563866) (lf 1117018059967332410) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1549304248956256328) (lf 1071957875511640072) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3195149) (lf 7231979454286396899370) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 119852807749656) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 8634058121173113978952) (lf 125908377247941) (lf 125908377247941)) (node (lf 8634112179769926238370) (lf 765688909446594572) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 8781587032269226901566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1117002666804314140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 9150639026026098540640) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735787) (lf 7674755344256643710998) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112159649513604) (lf 112159514787904) (lf 112159649513604) (lf 112159649513604)) (node (lf 3959840787) (lf 8634085132875273601078) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609906966672) (lf 7453160220494521352200) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712130743) (lf 7010510435711887654948) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 1144039659006836836) (lf 1220629) (lf 1220629)) (node (lf 105015575691422) (lf 1144024264971190336) (lf 105015575691422) (lf 105015575691422)) (node (lf 999919527894007962) (lf 8191264170624869285896) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 1071950177185366058) (lf 3293463) (lf 3293463))) (node (node (lf 10805829787) (lf 1144024264971190296) (lf 10805829787) (lf 10805829787)) (node (lf 12027736542807803314182) (lf 8855473093253559795784) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029942616135) (lf 8781559983183671934988) (lf 61029942616135) (lf 61029942616135)) (lf 3342667))) (node (node (node (lf 4630683653) (lf 116557292929048) (lf 4630683653) (lf 4630683653)) (node (lf 101166882259080) (lf 1080989262411497500) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465223) (lf 9372063008604333998182) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762366017710) (lf 7453250302382673575962) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1695889) (lf 918844284475113544) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 9372026953419035902006) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 6125057697579801018376) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 7453376408669798318116) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100615985488019) (lf 4295196696) (lf 100615985488019) (lf 100615985488019)) (node (lf 97322144410151951708749891) (lf 1144037459110920256) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321375) (lf 7674512144379207122956) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 891817192172601406) (lf 3211559) (lf 3211559))) (node (node (lf 35736342732817) (lf 1026943867054456856) (lf 35736342732817) (lf 35736342732817)) (node (lf 40136939708425) (lf 8486529206778466173004) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846534) (lf 7305631310497920057364) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211615))) (node (node (node (lf 319495) (lf 9328607260) (lf 319495) (lf 319495)) (node (lf 164929965735948) (lf 1080963973643714614) (lf 164929965735948) (lf 164929965735948)) (node (lf 14966972615) (lf 114361558278224) (lf 14966972615) (lf 14966972615)) (node (lf 16175186096) (lf 936833391868379162) (lf 16175186096) (lf 16175186096))) (node (node (lf 2214731785) (lf 1117002668079775816) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 1053952271081603130) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830104774) (lf 828755799051681800) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227907) (lf 882796793409601574) (lf 3227907) (lf 3227907))) (node (node (lf 32437673631771) (lf 1053942375476805656) (lf 32437673631771) (lf 32437673631771)) (node (lf 55530505183301) (lf 8412634141893413404744) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709957996704) (lf 6272613637970259607564) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309873) (lf 1071971072872398928) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 1117024657037197336) (lf 11208532131) (lf 11208532131)) (node (lf 7047028745) (lf 9371954912317672259668) (lf 7047028745) (lf 7047028745)) (node (lf 13282160193960349040712) (lf 7453376399873705295892) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391851)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 125351036977180) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221763) (lf 8855491117547673960538) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574823) (lf 855785094336987158) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 614411) (lf 9328656442) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 9150503894947532996662) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579145) (lf 7010429355525432049672) (lf 132505178579145) (lf 132505178579145)) (node (lf 958565) (lf 7674701306558673305632) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 1080987064931844192) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244511) (lf 1144040757645852730) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 7674701293364533772296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 855777394668585002) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305586188) (lf 131948912050200) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8412670172896167502018) (lf 8412724213885960978504) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604255219359170596) (lf 855785093665898508) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3522881) (lf 909834883848290372) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 1035944469373550620) (lf 12416589991) (lf 12416589991)) (node (lf 1495239061920055308) (lf 8855473108646722584676) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192058063) (lf 6125039693076896153626) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647185) (lf 125353654517824) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 8486529194683838267446) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 6051225685288554807304) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 7453250307880231714852) (lf 2023655) (lf 2023655))) (node (node (lf 10182981044251920580612) (lf 1080990363735162982) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1144019320927797406) (lf 1008922871206674496) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701903) (lf 5534689831825006821388) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 7305766433879904206896) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 1080976068271767576) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 9150639012831959007304) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273252903) (lf 7453160227091591118868) (lf 57731273252903) (lf 57731273252903)) (lf 3211601))) (node (node (node (lf 11074084997) (lf 125353386082328) (lf 11074084997) (lf 11074084997)) (node (lf 7181131819) (lf 1144040757645852700) (lf 7181131819) (lf 7181131819)) (node (lf 6375989323) (lf 909801899371872264) (lf 6375989323) (lf 6375989323)) (node (lf 9372022478413690945710) (lf 909828290133966874) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302663) (lf 1008916276754251848) (lf 1302663) (lf 1302663)) (node (lf 11437260579116744491030) (lf 123151745286202) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 117112149942421) (lf 7453223270889304653832) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884026638398) (lf 828755801064947750) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 819742003734659206) (lf 125351036682264) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235326147) (lf 1117018059967332416) (lf 15235326147) (lf 15235326147)) (node (lf 17114587343) (lf 5682272791614206427148) (lf 17114587343) (lf 17114587343)) (node (lf 3326247) (lf 1071961177267748926) (lf 3326247) (lf 3326247))) (node (node (lf 87046200935750735069642768) (lf 1117015860944044056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047028807) (lf 9150621000632472748108) (lf 7047028807) (lf 7047028807)) (node (lf 1108016365720617126) (lf 7453232284685629177876) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342687))) (node (node (node (lf 1368199) (lf 119856096296988) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 1008906378532094006) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412365) (lf 111058526994506) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 7453232291282698944544) (lf 958563) (lf 958563))) (node (node (lf 5436088337) (lf 1008922873824018516) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 1117004865827602490) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830006422) (lf 7453250292487068925960) (lf 135254830006422) (lf 135254830006422)) (node (lf 3416479) (lf 8191264187117543702566) (lf 3416479) (lf 3416479))) (node (node (lf 85232590831888008332066826) (lf 4295442456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 112713432342723) (lf 9150503904843137646664) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 7305631306099873546252) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 882809987549134910) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 100059853537308) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 9150611997831264501844) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076604459) (lf 909808495569223700) (lf 61030076604459) (lf 61030076604459)) (lf 3244399)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 136347495432220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 8486529217773582450784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324303) (lf 7305766419586253045782) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1663115) (lf 123154631229498) (lf 1663115) (lf 1663115)) (node (lf 7583834161) (lf 8486457137089800208438) (lf 7583834161) (lf 7583834161)) (node (lf 132505178579089) (lf 5682272789415183171592) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147495) (lf 7453367399271520305184) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1117015862219309152) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956063) (lf 1144050653250650170) (lf 69823350956063) (lf 69823350956063)) (node (lf 1558295504352788506) (lf 7674728314962298044424) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178773) (lf 882798992432857130) (lf 3178773) (lf 3178773))) (node (node (lf 4228128799) (lf 954873077803057176) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 9150593976835685220424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369781412) (lf 7231979437793722482700) (lf 15369781412) (lf 15369781412)) (node (lf 3162439) (lf 909835983359918150) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 9328361496) (lf 1089541) (lf 1089541)) (node (lf 11879620745) (lf 1035947767908483100) (lf 11879620745) (lf 11879620745)) (node (lf 114912724033677) (lf 9150639028225121796196) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485287) (lf 7231844337501482516506) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 385055) (lf 131950455947328) (lf 385055) (lf 385055)) (node (lf 1466533) (lf 9371972910223507357750) (lf 1466533) (lf 1466533)) (node (lf 14698586323) (lf 828747002958528520) (lf 14698586323) (lf 14698586323)) (node (lf 8121147497) (lf 792723701350400036) (lf 8121147497) (lf 8121147497))) (node (node (lf 1237015) (lf 1144040758250029158) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 1080980466318344256) (lf 175926223028256) (lf 175926223028256)) (node (lf 12913288357932669026334) (lf 6124985642184786214924) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3490077) (lf 882802290967740464) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 1035944469373550616) (lf 14966579351) (lf 14966579351)) (node (lf 13893165251) (lf 9372062992111659581512) (lf 13893165251) (lf 13893165251)) (node (lf 108203214755541699262988326) (lf 828747003763834900) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 126453166161944) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981793255562) (lf 1117024657037197340) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449862223) (lf 909811794976522266) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 8781505947684724785178) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695903) (lf 1026930675532202056) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 136347495432250) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112082825364) (lf 828753600028393480) (lf 117112082825364) (lf 117112082825364)) (node (lf 140203773386943) (lf 8781415882289246978086) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143619768329) (lf 139646432673816) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161633475) (lf 1144040757645852736) (lf 14161633475) (lf 14161633475)) (node (lf 6510338129) (lf 6125012663782550487052) (lf 6510338129) (lf 6510338129)) (node (lf 3260715) (lf 936857586492899398) (lf 3260715) (lf 3260715))) (node (node (lf 15033704606) (lf 1117018059967332376) (lf 15033704606) (lf 15033704606)) (node (lf 57729796874309) (lf 9372062994310682837068) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 7453277320681902964756) (lf 57731273498697) (lf 57731273498697)) (lf 3424613))) (node (node (node (lf 79791760533807327459983364) (lf 128652189450268) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 1144014369366474806) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 5903588682303826657288) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 7453250305681208459296) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 1053958870366240852) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 1080980466318344250) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256153) (lf 7453277314084833198088) (lf 6510256153) (lf 6510256153)) (node (lf 3383707) (lf 7010555475006696325162) (lf 3383707) (lf 3383707))) (node (node (lf 86871821664394) (lf 125351036928024) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311491) (lf 8486457146985404858440) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772459235) (lf 738667311682322444) (lf 15772459235) (lf 15772459235)) (node (lf 3440955) (lf 891817186803892286) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 1026920777309929500) (lf 15235113123) (lf 15235113123)) (node (lf 110514207752328) (lf 9150621005030519259220) (lf 110514207752328) (lf 110514207752328)) (node (lf 131407411962059) (lf 7453178242589612261398) (lf 131407411962059) (lf 131407411962059)) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 12282355879) (lf 1008916274136809500) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 9371972933313251541088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361578709332567638062) (lf 7453376400973216923670) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 112709673787525) (lf 131950724382778) (lf 112709673787525) (lf 112709673787525)) (node (lf 131953275027600) (lf 9371900852629469298742) (lf 131953275027600) (lf 131953275027600)) (node (lf 132506252353681) (lf 6493929528659879837704) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986798647) (lf 7674755349754201849888) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 1053967666459263076) (lf 14161207443) (lf 14161207443)) (node (lf 96114251527134608588390430) (lf 1026930672914726976) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122060489244874) (lf 8191246156226359771144) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162391) (lf 7674755355251759988778) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 1035937872303685656) (lf 6375596059) (lf 6375596059)) (node (lf 56630151028807) (lf 8855464086054305038408) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 7453376395475658784780) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 1071965570348154950) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 9060220952) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275492) (lf 1080987063388209180) (lf 101166882275492) (lf 101166882275492)) (node (lf 112713499443340) (lf 9150639029324633423974) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773485231) (lf 7453223280784909303834) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187979) (lf 139647037456448) (lf 1187979) (lf 1187979)) (node (lf 1515669) (lf 9371981917422762115126) (lf 1515669) (lf 1515669)) (node (lf 1728707) (lf 6125039683181291503624) (lf 1728707) (lf 1728707)) (node (lf 16712122552) (lf 7231979450987862016036) (lf 16712122552) (lf 16712122552))) (node (node (lf 10256524826167014998022) (lf 1117024658043895920) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4765294659) (lf 1117012562409111616) (lf 4765294659) (lf 4765294659)) (node (lf 15101321435) (lf 7010429357724455305228) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 8191264192615101841456) (lf 3277089) (lf 3277089))) (node (node (lf 35736342749213) (lf 1144030862041055256) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646665) (lf 9150539935839179931724) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 6272613642368306118676) (lf 135805726941383) (lf 135805726941383)) (lf 3391835))) (node (node (node (lf 7231862348606289805445) (lf 136348502523928) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288686605) (lf 954863182198292534) (lf 3288686605) (lf 3288686605)) (node (lf 16040730831) (lf 855777395541000234) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792661942320) (lf 7674755346455666966554) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1140957193) (lf 1080973870792310856) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 981894675969933370) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716423) (lf 7453232278088559411208) (lf 16577716423) (lf 16577716423)) (node (lf 1148553160883421374) (lf 936849888703545382) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214797333) (lf 954863182198259736) (lf 2214797333) (lf 2214797333)) (node (lf 42336097181763) (lf 1144050653250650176) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025113761) (lf 7231817308207136849932) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178801) (lf 111063023288394) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 1117019159478976536) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 8486511196778003169364) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 7305766418486741418004) (lf 66528037642341) (lf 66528037642341)) (lf 3359079))) (node (node (node (lf 9731907717) (lf 100064886784054) (lf 9731907717) (lf 9731907717)) (node (lf 7449600047) (lf 8412616117599299239990) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298454544) (lf 6493884492663606050824) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 855785095008075808) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 1117009265149542484) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 1035951066443415610) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967241) (lf 891813890416492552) (lf 8120967241) (lf 8120967241)) (node (lf 3260681) (lf 891813892698193962) (lf 3260681) (lf 3260681))) (node (node (lf 981871590588432522) (lf 136347495383064) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112713432342661) (lf 9371900862525073948744) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007363) (lf 7010528436916257636364) (lf 15504007363) (lf 15504007363)) (node (lf 3211583) (lf 909831585313407038) (lf 3211583) (lf 3211583))) (node (node (lf 1351843) (lf 1144014369366392860) (lf 1351843) (lf 1351843)) (node (lf 50033081294923) (lf 9150666041026793046100) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857656139978) (lf 7453223278585886048278) (lf 130857656139978) (lf 130857656139978)) (lf 3539313))))) (node (node (node (node (node (lf 548869) (lf 3539315) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 136347495383068) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385788735498) (lf 8855473103149164445786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 7453250300183650320406) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 1080963975456096310) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 9371846809433940754486) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595529) (lf 8781280757807751200776) (lf 132505178595529) (lf 132505178595529)) (node (lf 1728691) (lf 101165808025632) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 1117012563684425818) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1144039658134208570) (lf 1564735) (lf 1564735)) (node (lf 1549291054011318296) (lf 7231979435594699227144) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3244301) (lf 7305766430581369323562) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305635348) (lf 123151745286168) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111747289221) (lf 8855419050058031251528) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 7010555458514021908492) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 1071961172301643838) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 1144024264971190300) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 9371999954911015813216) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090831) (lf 8191264178321450680342) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 139275) (lf 116557292929088) (lf 139275) (lf 139275)) (node (lf 1499315) (lf 8855446061760190873654) (lf 1499315) (lf 1499315)) (node (lf 8855446076609906933904) (lf 8191029983444245594120) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114783975) (lf 7453232293481722200100) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190542357) (lf 1053968765702455398) (lf 46731190542357) (lf 46731190542357)) (node (lf 139650796011694) (lf 1026932871938015296) (lf 139650796011694) (lf 139650796011694)) (node (lf 1826911) (lf 909801898499457032) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 855785096081817648) (lf 3326231) (lf 3326231))) (node (node (lf 10805829783) (lf 954875276826345496) (lf 10805829783) (lf 10805829783)) (node (lf 12027736546106405347334) (lf 9150620998433449492552) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616103) (lf 5682272796012252938260) (lf 61029942616103) (lf 61029942616103)) (lf 3457357))) (node (node (node (lf 4630814725) (lf 119856096296984) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1117018059967332380) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 9150666053121420951658) (lf 6376005711) (lf 6376005711)) (node (lf 8855513644349823500462) (lf 8781415875692177211418) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302667) (lf 954873081225707592) (lf 1302667) (lf 1302667)) (node (lf 34638307680295) (lf 9372062982216054931510) (lf 34638307680295) (lf 34638307680295)) (node (lf 5704933445) (lf 6272631650169745866760) (lf 5704933445) (lf 5704933445)) (node (lf 1720444884563640414) (lf 7674755351953225105444) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10671546515) (lf 109955994845208) (lf 10671546515) (lf 10671546515)) (node (lf 13356277955) (lf 1035953265466703936) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862815) (lf 8191020978444014092300) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 909831590682116158) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293661) (lf 1035951066443415576) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416071) (lf 8855464088253328293964) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365720846502) (lf 7453205263087864905748) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244383))) (node (node (node (lf 581639) (lf 9328656412) (lf 581639) (lf 581639)) (node (lf 164929563033612) (lf 1116992771199549494) (lf 164929563033612) (lf 164929563033612)) (node (lf 16040714439) (lf 909831586185822270) (lf 16040714439) (lf 16040714439)) (node (lf 132507124760752) (lf 7305649331493499338784) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288473609) (lf 981896878281670732) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322663) (lf 1080973869248479290) (lf 135802505322663) (lf 135802505322663)) (node (lf 122059885166742) (lf 7010528434717234380808) (lf 122059885166742) (lf 122059885166742)) (node (lf 3252619) (lf 7453376409769309945894) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 1080963973643681816) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 8486421118188385828936) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101198496) (lf 828750301761896460) (lf 15101198496) (lf 15101198496)) (node (lf 3326257) (lf 7305793463174249873470) (lf 3326257) (lf 3326257))) (node (node (lf 11476967587) (lf 1144046255204073496) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614661) (lf 8486529211176512684116) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196226605860044872) (lf 891794097059708948) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3441003)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 126450682822684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206375243971) (lf 9150639022727563657306) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856897103) (lf 909828289865531414) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1155211) (lf 109960491499578) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 8043735279319965663286) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 7305577260705321746440) (lf 114912724066449) (lf 114912724066449)) (node (lf 958549) (lf 8191210140623480274976) (lf 958549) (lf 958549))) (node (node (lf 5570256915) (lf 1080987065200279648) (lf 5570256915) (lf 5570256915)) (node (lf 69823350956091) (lf 1117021358502264890) (lf 69823350956091) (lf 69823350956091)) (node (lf 50033349713947) (lf 855758702970912776) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 8781505956480817807402) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 136347495432216) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 8486511190180933402696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604253569890156580) (lf 882806691430170636) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3547567) (lf 936856481612562500) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 11879637129) (lf 1080980466318344220) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082885) (lf 9150621013826612281444) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192058031) (lf 6272613645666841002010) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253963) (lf 126452897726528) (lf 253963) (lf 253963)) (node (lf 12282388627) (lf 8634103147273783115830) (lf 12282388627) (lf 12282388627)) (node (lf 5704933443) (lf 6125012661583527231496) (lf 5704933443) (lf 5704933443)) (node (lf 16577781943) (lf 765702103586127908) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 1117019160485757030) (lf 14295408787) (lf 14295408787)) (node (lf 1144019320927797406) (lf 1026937269984591936) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701855) (lf 5682263784414951669772) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277083) (lf 7453340386469849055280) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 1117004865827602456) (lf 12819095707) (lf 12819095707)) (node (lf 13893181639) (lf 9371999941716876279880) (lf 13893181639) (lf 13893181639)) (node (lf 65428391780423) (lf 5903651739295679725588) (lf 65428391780423) (lf 65428391780423)) (lf 3244369))) (node (node (node (lf 13221568645) (lf 125353654517784) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 1080992560946429980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 666609718516678668) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 936849887898239002) (lf 1974385) (lf 1974385))) (node (node (lf 1433735) (lf 1008916277022687304) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 125351036977210) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295908548) (lf 8191093033839028895752) (lf 14295908548) (lf 14295908548)) (node (lf 140204310388959) (lf 7010528451209908797478) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143619768341) (lf 126450682527768) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624729795) (lf 1144039658134208576) (lf 13624729795) (lf 13624729795)) (node (lf 17114587295) (lf 7305586270103599759372) (lf 17114587295) (lf 17114587295)) (node (lf 3162411) (lf 909834889216999492) (lf 3162411) (lf 3162411))) (node (node (lf 87046201075363972919787536) (lf 1144037459110920216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4899528713) (lf 9371981929517390020684) (lf 4899528713) (lf 4899528713)) (node (lf 9076870067985174806694) (lf 7453250299084138692628) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795))) (node (node (node (lf 1630343) (lf 125353654517788) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 1026920777310011446) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192783) (lf 5460866824533992112136) (lf 62128917192783) (lf 62128917192783)) (node (lf 958547) (lf 6494019613846566944800) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 1026937272601968724) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 1008922871206674490) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568218308758) (lf 8191120055436793167880) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3449251) (lf 909818391173873702) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897477251082) (lf 109955995090968) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111478853827) (lf 8043735289215570313288) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 7453205258689818394636) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 8781532989073698357310) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 900819985864507420) (lf 12013854883) (lf 12013854883)) (node (lf 114362699792580) (lf 9371972926716181774420) (lf 114362699792580) (lf 114362699792580)) (node (lf 1630363545429098570) (lf 8781559987581718446100) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3260783)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 139646432968732) (lf 11745419427) (lf 11745419427)) (node (lf 8634004080183119200394) (lf 8634103170363527299168) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324271) (lf 7453340372176197894166) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1155085) (lf 125353654517818) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678096) (lf 8634031089679745056822) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353737) (lf 5903633718300100444168) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147447) (lf 7453376406470775062560) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1144037459715145824) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705591) (lf 954873077803057216) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066955) (lf 882780300735184904) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 7453376411968333201450) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 981894675969933336) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167501956) (lf 9371954905720602493000) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909249589412) (lf 7453340366678639755276) (lf 125909249589412) (lf 125909249589412)) (node (lf 3211591) (lf 8781560015069509140550) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 100064618266648) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 1026943867054456860) (lf 12416491657) (lf 12416491657)) (node (lf 114362968260804) (lf 9150666049822886068324) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407411994831) (lf 7305631313796454940698) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647199) (lf 131950724382784) (lf 647199) (lf 647199)) (node (lf 1466517) (lf 8634112154473037873206) (lf 1466517) (lf 1466517)) (node (lf 14295916739) (lf 7010456377123196321800) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 855785095276511268) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 30238247673875) (lf 1144040758518464614) (lf 30238247673875) (lf 30238247673875)) (node (lf 1441187619047604256) (lf 1117009263874179136) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658228184424664121374) (lf 6272559594774731063308) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522845) (lf 7453376415266868084784) (lf 3522845) (lf 3522845))) (node (node (lf 14966841503) (lf 1053958868151468056) (lf 14966841503) (lf 14966841503)) (node (lf 15503777987) (lf 8486457149184428113996) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526599) (lf 7010456383720266088468) (lf 131407143526599) (lf 131407143526599)) (lf 3178841))) (node (node (node (lf 11074183301) (lf 128652189450264) (lf 11074183301) (lf 11074183301)) (node (lf 128654538793098) (lf 1144046255204073500) (lf 128654538793098) (lf 128654538793098)) (node (lf 14027448523) (lf 855771897982861344) (lf 14027448523) (lf 14027448523)) (node (lf 62129454063665) (lf 7453367395972985421850) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695919) (lf 1035937874518523976) (lf 1695919) (lf 1695919)) (node (lf 101717107957911) (lf 139646432968762) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967005383) (lf 7010510420318724866056) (lf 14967005383) (lf 14967005383)) (node (lf 140204243271902) (lf 7453277330577507614758) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214797335) (lf 100059450884120) (lf 2214797335) (lf 2214797335)) (node (lf 15235375299) (lf 1117021358502264896) (lf 15235375299) (lf 15235375299)) (node (lf 6510338081) (lf 6272586616372495335436) (lf 6510338081) (lf 6510338081)) (node (lf 3309867) (lf 108864000032838) (lf 3309867) (lf 3309867))) (node (node (lf 123156108132496) (lf 1144039658134208536) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535120437257) (lf 8486484175180238897236) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642343) (lf 855785094202769428) (lf 66528037642343) (lf 66528037642343)) (lf 3457381))) (node (node (node (lf 9740205138888510980100) (lf 131950724382748) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 7527172402059630149686) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 6051162634893771505672) (lf 62128917192777) (lf 62128917192777)) (node (lf 811059) (lf 7305703374689027883040) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 1080980467862077524) (lf 14026940557) (lf 14026940557)) (node (lf 1515703) (lf 1117009263874179130) (lf 1515703) (lf 1515703)) (node (lf 8120868937) (lf 8191147077034557440008) (lf 8120868937) (lf 8120868937)) (node (lf 3178761) (lf 7453277332776530870314) (lf 3178761) (lf 3178761))) (node (node (lf 981871590588432522) (lf 126450682773528) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 8634031099575349706824) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 7010510422517748121612) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 8781541996272953114686) (lf 3473723) (lf 3473723))) (node (node (lf 8338730055520019054755) (lf 1053942375476805660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362699792520) (lf 9371981933915436531796) (lf 114362699792520) (lf 114362699792520)) (node (lf 131407411962027) (lf 828750302432985110) (lf 131407411962027) (lf 131407411962027)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 1026930672914726940) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 8855473106447699329120) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332299202606) (lf 8191246163922941165590) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 79174300680324) (lf 136348770959418) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466419) (lf 9150566945342316298294) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 828744803935240200) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114800375) (lf 8191264183819008819232) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013756563) (lf 1080989263955099748) (lf 12013756563) (lf 12013756563)) (node (lf 96114251522628260181950494) (lf 1035937872303685696) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122060489244826) (lf 891787499989942280) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211543) (lf 8191264189316566958122) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 1053952271081603096) (lf 4228112407) (lf 4228112407)) (node (lf 56630151012419) (lf 9150611991234194735176) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273482311) (lf 7674755338759085572108) (lf 57731273482311) (lf 57731273482311)) (node (lf 3342663) (lf 936859780147445834) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 109960223064088) (lf 1409392645) (lf 1409392645)) (node (lf 96768164659336) (lf 1117015860944044060) (lf 96768164659336) (lf 96768164659336)) (node (lf 114362968211596) (lf 9371999958209550696550) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773452495) (lf 7010510430214329516058) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187975) (lf 139647305891904) (lf 1187975) (lf 1187975)) (node (lf 12416491669) (lf 9150639002936354357302) (lf 12416491669) (lf 12416491669)) (node (lf 1728659) (lf 6272613635771236352008) (lf 1728659) (lf 1728659)) (node (lf 2039992) (lf 7453340379872779288612) (lf 2039992) (lf 2039992))) (node (node (lf 10256632912558071889926) (lf 1117024658312331376) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5033730115) (lf 1026943867054456896) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862875) (lf 7231790286609372577804) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178789) (lf 909823888732012592) (lf 3178789) (lf 3178789))) (node (node (lf 18143888220177) (lf 1008926169741606936) (lf 18143888220177) (lf 18143888220177)) (node (lf 44535120453701) (lf 9150566957436944203852) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 828750302298767380) (lf 135805726941351) (lf 135805726941351)) (lf 3473755))) (node (node (node (lf 1105927) (lf 136348770959384) (lf 1105927) (lf 1105927)) (node (lf 2885984269) (lf 1008906378532044854) (lf 2885984269) (lf 2885984269)) (node (lf 13893198023) (lf 909820591069544490) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792259289136) (lf 8191264180520473935898) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2214731789) (lf 1117002666804314119) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 1008916274136809530) (lf 135802102669479) (lf 135802102669479)) (node (lf 14966907031) (lf 8191102041038283653128) (lf 14966907031) (lf 14966907031)) (node (lf 3162371) (lf 7305766428382346068006) (lf 3162371) (lf 3162371))) (node (node (lf 1677893641) (lf 1008906378532012056) (lf 1677893641) (lf 1677893641)) (node (lf 46734412128323) (lf 7822338331533634011208) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101313232) (lf 7305604284502109274124) (lf 15101313232) (lf 15101313232)) (node (lf 3211569) (lf 1071967774337515594) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 1144040757645852696) (lf 2885984291) (lf 2885984291)) (node (lf 7047094345) (lf 8634085149367948017748) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227529) (lf 7453340371076686266388) (lf 62129454227529) (lf 62129454227529)) (lf 3309929))) (node (node (node (lf 13490004101) (lf 954863185889493046) (lf 13490004101) (lf 13490004101)) (node (lf 11879702699) (lf 8486403093894271664182) (lf 11879702699) (lf 11879702699)) (node (lf 114912858317001) (lf 7010393326728413020168) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023635) (lf 891813892027105312) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 1026940571136852058) (lf 11879587985) (lf 11879587985)) (node (lf 32439015923739) (lf 1117015860944044090) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510157849) (lf 909828288926007304) (lf 6510157849) (lf 6510157849)) (node (lf 3293449) (lf 909828291207708714) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236565) (lf 139646432919576) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377215173) (lf 8265123239698251857992) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007331) (lf 7305676342096147333132) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 8781560010671462629438) (lf 3244351) (lf 3244351))) (node (node (lf 15369281699) (lf 4295442460) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 9372026969911710318676) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857656139946) (lf 7010510428015306260502) (lf 130857656139946) (lf 130857656139946)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p36375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20643d05117812609fc06c4419812a10623ccc06101761c2440b86f700ee001440f470d81761c24386881710121bdc3cc8075000e0e8288ac2e5065d107604a841ca22701b414080d8a22301ec85081cea21b066c044910ca21f0b2482a510d821a442e164909aa213093c007816aa1e7039c22590f2a20b110c03083412209441e030910587960e8a881c0e708a216b487951018f5611ea824d04901751c4e38980baa1ff1d4c404872121f143f6362853aa1f702ec38488170dee01da87cc06102aa04f287bc5ed080d43b606080c721d943d62ac8fd6a1e70f44844c061211143c617f87fea0831c2405d503ba0760a5a40fd0410421200640f88010cf51d2e3a587cb0e4a050a874c06121d143be37b88170e3a04f2876c435014143ae030807aa1d300ec03950e782aa03941369054a1cb018401e83dd00e9438e1988296a1c3156423e505580c241fc3e5874b041e003c0029054a0ff018437f872520fd41de83b8212a1bf01840aa81408f031fc43c050dd821a066404582fd059205ac866872da0f21cb282ec0150176417437150db8f961d5a86cc1b305d9435e142864c8f2720243c950d5822242a23cfc7850f3d434e38580ba9faf02ec23e8fd70e1143461428662a19f42840e550cd821a04ea865c1af21930a0c19550bb8d1642ea863c30f066543160d0819f1f8a0c0c861c82d0ee7207c3b950c1a0f21cea85fc7f10ea942f604780f5211d1e2e407878a903b1adc360880d103e207285dc6930d6d1ef640f87bca03341e43a94771a0321dc2407c811101d1c4638880ba8f0f0ccc3c38770a17306bc19750b78ba63ee285ac2a1062e0c0a859c0f320e120a641588291f8942c638b88190df142be22e80d8a15b11a42a850ab81e21ba281bc0c1018e40da854c06b03660b6c0a650a781f20742852c0bb20ba1d423a7c8170e9d428e4048746a1431cec84fc8090df53ef60328fbca137018c84d509d90561dc284dc0bb0e1a1b9e373872102853fd60258ff49f7b00e4039470590321c123ffc67b0d823ef43ff5099a03e1b2a84bc68b204542567d687d0a09719ec82587d0a12707ac2c6509181ee423e029809ea11b20643a85077a0ee1d1a839c06521051ba60478049013d1b863a1874b0dc21ba437b879d20e5422e38680baa11302ec384870d0dc21b9c37b879920e741cc03b508790121e62842c74b0f961e72841c1e1042142061a083a8a0ff01cc001813aa0fb025483dc45701b141d683a80baa0f32024390507790121c3283ac70f1fe204ea3b2c6e90ec941ce00383a2a0e3023c81b506f902e1c7282dc06320b541b6031803b01ca055481cc073017640e437b506b8fe21cba828d0510e8541a60cc813aa0cf0a341785065902e1d0a831c8190e551e5640b8794a0c302ec38686e70f320e8282fc0bb0e56417640c870aa09341243884179812205e282dc10d20b302ec38686e70e4204f282bc11102991c8e39187f10e91415609d807320a71c74828c8170ded413e0e581290e72413640c8716a09720ac3ff503f812640fa7f5c0951fd5412610790478dd21d2a822c56d0bde1bd637a87e2a08720b43f2c81f0fc941063a580bb0dd21c4281fc28904ad05f6048817ca07b0784107417d823205f281dc75d2073205c384503780a2027a81ac0c101860cba3fcc65b0de31bc43fc50338d3240c680f86c8a05f11ac21b502d812205f27d7c6931f5d0ca641686c8864f0ca40698326a05719ac22e864ca05318ac36c476f86f2133a379c6f30edd409e0f781f10d11409618186790a25408e80f8fc4a043059c0c34fc58d261b2a376c80d0dda20747e246a58d4a1ae280fc8290deb1bd440dc81b0d8140760f480328f0f1bd43c3501b8d361b2a80cc6f50f0e0cd280bc33505a240563c3876990561da2410c8210d81404e0e39011866a403e3c4900d8dda2074360500b82ae0b42401c8030cf5402634f86d8a00f048408f86888f7720ac3dd46ef8dde1db41685005805a00bc2c250038512094a800c28704a912a62088436893f127c06284a89fff006c017838e9ffb079c1294ffb89be135c0914fd5869e3f527fcc09508be0d3c20e4bc7978e2f2e5e585d10bba2f325e5cbd30ba62f2a5e3cbc9178e175c5e24d1b9ff234ac1e68d1a9ff30f7c1e38d1e9fef01bc35683ba9feb01a407c80829fe71e6c7f8c7f10e453fbe06580d100653fb6346859103d71b043ea8811104107a60f481eb0d11139e35684e700de117c1dd4feb88c210727f4c6a30d713f9e07c8fe5834e07427f1c6630cd60a147f0c46901b13f7e33e868309d13f760d381d28f87205c3e141db822204ca0eac1db018207527edc69f0d793f6607f829c9faf205c3d54fd5812a117c20a44ed89da19fc2734fd3840a166a7e8c4e909ce1ab47e74fc7812a0d247e34fcf88b201bc1f3834707753f360d5855d08b615427e5c06908b20fac1dd4fc980d203f41f680829f8f10bc22b841484131b04199881d103e1e22100c209040200ca7e2c68b0d813f0e1ff8fc18a223efe36087bb1f7b20ac40d4fbb83da094a7dcc68b0d6e16347dbc80d0fa7207c3e94fb587fe14527d9c5c11f493ec6242849901b13ebe35b86c910163eb6415882882ef04840bb4fab896e12e40194fa9852a197a7d3c2a106120c027d2c1ed050e08927d1c29504c53e8623984771785) (ReplayFast.packedGroup 6 0xbf40f080dd049e1d443ab88190f961c2c39c8731017645cc8ba8e79030205bc0a681b50e123cf2307c74722c6066c8b780650c1e33b46c08e7501ce00dc198818102c21bee86780728c1f0224137806b05fa0784307824f0ea6202437d909122ba4444073913d04ba05846b7513d80ca43a40398037057e35ca888c25d1a85424612e8c828e8f1d1c7228d8119da415c6e7815f03063b4c6768de581ce00e40858fbd0e2f1be440c871702511d1e87f9057034e01ac8b6814d04de022c17e81e1049e1d4440c870b0ea620243a386fb0dca01940cd802f020e447c84880e70176420c220859d1bca060c01c801500ee0e7c1de83bb1b3937962ce84411a8600dc00a8077073e0ef41dd8de4a12332440c18c82a0af069c776c06b20ad01ee108807b1c963b5c77b808903360bf413c81e1049e1d5c3e587311e5245e473c831b057a3752384c52902c2073218dc089021605fc0b5407b9e6e084418d8e451da633b4044819b00ca45e473a83310e1201ec6e7475b8ab60f84888470f8b0200ca03dc11100d605340b081b51e3e0354060833101ce01ec2ab81ce80f7039c137873b0e7a20243f886fb0e1e1d8c03d8073227a438c1de803d1e3a193c789843509451c26073815b02fe433c7de452d8ff61d6a18dcf37042245f4296831b197638e42378dbb057a3932237c331032a039c032808b04de023c0ad8fbd0dee1bec40b88090e121cec3b080bb039e438c12d846f1c7a424472e431b80d6183c18d81110ebf40dc0a6460f84de022c0f082fd049e1d4440c870b0ea620243a386fb0dca066c032810b223e05fc66180e7007202ec841801500ee11042ce833b07360ef41dd8e96863709bc04581e105fa093c3a888190efa1d7c385875310121d1c0cd806500d632446e380e7066202ec84190e3063611042ce864f0c1e1b0c6f7864b0186034c8af814c8a5b022c137806b19ba390473680e703360bf419881cb1b9a04440a680c1036a3bb429688190ea2423a296c0610e161ce43be80bb063614b40b081ce8397056c0bf872b039545f68bc8210a2f7039c7de5179834e01ac0a6801b22ef03cc04f515f8036027e047809e9e6f08448af8e4b1dae3bdc79b8d8904be3acc11b8f28a2eb01ac0d3814ca2e70224083811102d6060c6ea4f379dee09e404481e105fa093c3a888190e161d4c404874703361ba473c804901e20194035808321063cfc2d68f3707d63cec07680bb088e137c79e515fa2be42ac6c0916b9dfe458611b82611d59457e8559157a2ae457612e8d90a2b345640c0817f1a8545666b781831b8d455e12e912f84b608dc6b951239d0205fc6ec511f8116066c17e915f02d51d2e3a58edaa2131564776472b81161cf439c87f110321d5439591088e9708dc12d8ea68dd303e4374421184221d2c877cf2f1e123d1c11b825b1d7d1d2e3a58e4b1dae3bdc70586e78112066c17e810d00ca09e40f082c90dcd1d2e13790ab22de1d2c8ab90ef21ff09746b050ef85920784045806504de0bf48b5474b9c8a381c0cd82c91dfe0434032874b00ca08dc8978eaca19b066c03282c9219908468ac82111dc23cbc7298f091a16385c0ac810d033243bc6ef90b321fe3a2a38ec10d03321bdc40b871d21f143be086819901ce01948778fbca1ff05540738065011e096c75f8053013e03dc7bc813d0e3a0f8440b91228e4302248b04211a2b2084476b8ed319ba390470182fd033604343908e6d02aa43fc0738061011609bc127908f000a03dc77580731dde1bec32b88090ec2438a390c06104de03cc847875310121c848b9508f8116023c12781df211e3a9a308c1590336039c03082fd04de433438e88170dee0184045907f0f961d5c88f824e8a63426c0a185310e4a1e0c18f4211a2b2023c032827922ba0b246fa8e0b194a381c044819b01ce0bf40f0824f0ea61d4440488190df61d1c385875f0efa084405d859d088245d46fd833121c60c6c32786110d86096c7158dfd0c96014c061809ea2eb039c8598dad02be3ef28b8c2bf04b637f28aec27922ba32ec7258df501ce067c87390551c7205448b4d0b31b75459633e8602a2b345a48b2915922e145ce0ac813ca2cb45948b4915d22e33b5c8b7ced322db09746bc515d83360224032827922ba3bdc70582fd03c20434373c24f0dce1d4a8aec27900ca02248ae82fd03c245ae127875310121d1c81e515d84f2066c8ae8e06a2d33cbc784916784ba365a8b2ce4b22c7358412e8e44a2c305c48afc72f049d457667680e702b241528adc551217f12ec291472fa17e1cba8acc2c91c16381c8abc25d1aa1455683f87838f961e0a8a9c27903360bf481e831f0e8e20243bf51519db60b2470747a58f0a1e928a7c8170e514536084814f0275452e0178394a29302440d89132a28f00bc00d83ed072545160d380d8a2870ecc27550a5a14a093a7e4c04f1f9140ee05d86552075450628787fea27f0194108513d81de111c05d513b8e1e02ea86ec06521b944e603282c920ed44de081913588b20362899c1032263116c06c49eb93d60c4c4ff512f83ba083a896c29901b11c6e3f8871aa257125c335512986824182893c08b213544963ca86f68ffb1ff43c7878d0671448e37b807aa18343040e75121868243da88fc00500e541de83b80baa23b09cc81e511b8206445a88cc7970f43)) (q (ReplayFast.packedGroup 6 0xf948cb5195a1fe01ea8c9c69f0d71441e84891072326057c8ca8dc6a333057c8388dc6a327441c8c99195a32a3a028cbc2b921d5465612d82bf1cd11cbe0b5872f049d464e883909104b639a402980e70e960784032826b011601ec6e3810b22f600e437b86f920ca1d3c826820f049e0b140948165013e1f3c06180c101ee0cbc74e8449088e3a8c36a8e9ea323427c03b518f88ce455e1a383ba9bcb096c6f28dc8a123463c8ab9090a31f441c6618e81046e096c734518d85221b5a7a9cf5d0b5a3d4a8c5c61d1a51462635486d6a30f09746b751858332043409e4fb98ad63ee28c1c2912303119c06c517f891a19aa8becff1027945ce0cc813ca2df3cdc391875ea2db0a4406c511f8f76144262dc7bb0a5214423a5d11f1cda01ec3a58cdd22da316c76d515fa13e01ca62dcc5b1b9a4354701815500a203ac38e807321d600f4771915f1dd645ae07b9167886a02828afc3e31ddd454e0aa810d229b01cc89ec6f720de1fea62dc06101d6064462d826b011605fc0ad810b007201cc37b86f90dfa453c3e7904d0e7a05b409581cd095a44de2948fc0a24341e409e511fa20e45b288ec78d066944461a6834b0d11443603990530ebd441e03d910381e643fe0d481d0a1fb0c94193829121f31aa42a186d6a1ef01cc15cc6f7039741bc09e407b80f6072c15c8e4b1dee3cbc0f0827521db0bf4836c2c520d90bce0c19080857301ec0e582f31c8a0ae46c0916b19da3bfc01b80e121da411c37f90f6a1e710a4877c7a9100943b613682c5041e003c0ee8ead21de43cc87650f780ee0f9479050f3806e038487986f9209a057c09450f382be01ca877c18321db0afc6e750e3a0f2050a83bc20f1f4b1d247f8814285e7072c15c807b058a43fc0f0826d05e6093c17e91668573072c03d82c5057241da237c1550ebd0ae685581cb00f611bc7228f0919da438c73a83311f4a373c0b082c504da43b410781dd057143b607390470dfe43a415cc2b91d59438e16290e303ba3ab4873c05322ed438e8598dcf04da083c82386ff02be039c039803522ed433e35882f488df072c855807b219e11bc6858c671ca63a2c18d8ddf04b60ae475f446f83c209b41628f370e8a423412782fd04b632ec71c8e3d08de36ec15cc2b9057e438635882eca19f0b148678d0b1e6e411c37f90b31bbe057c8bd50cf858a03cc0f0826d1e6e1d14846824f05fa431612d8e3d2107014c04f508182163eea83bcf2f1c963bdc13a82fd03c241b612782f38ea6428c10742eb85d61a04179506984261df684283a283973b4c76b81cb22d91846086814283973904770819b1da609d417e8ed700f60b148348cdd01ce184473683310632072c3be8dcd211a093c0ef8ea7057e3b6a308ce410c22380c0d380f303a141a6769874b1dad14c60d18530839706440e55041833a416a3adc0610eb5207e032881ea07b019483b5003811a43ca800c26d22053ff60cc90c48dc3019c3704fbd832641b2273c4e709d13eee13a911e905701948a94827888e4382412c26f21c5208e04690f690330234890481788aa43f2408c279221920262269080900f064c8a6480380de44da3fdc19321f11fd60c990e68fe71114883407780c201da039c06100e501e6030807880eb018403a458f8d1a163a0b5c08902d5083e032820e82db02240b64171811205c21d2c06707490e8e03383a28807023420143a180ce0e821d4c06707510e9e03383a682df02240b7421580ca0852109c0650425050e0318142827b018c09e413f80c604fa0a0c063028104ee031813a880302342004405811a101204dc08701351fc623a842889971a3c265424f8116093a203c08d080d1ade34586b68b231a342c8458b8d1a162a2c6c68d0b191fae40888028edb20443b647d590221f52372c8090dc91c6640487188f9f205c82046df902e1b7a3c7c8170fd51e363c7878c8ef71e3c3bd47378f1e1cda3e0c7cf0f811ed63e787b48f531f3c3d447358f9e1cd21a2c7fb06891fa63fd87e88f4f1fec3d347d78ff61f5a3f1c82b0fc51f7641587dc8f0b1e143fa47e18f0a1f823e6c7850f991ee63c287b88f671e143d947cb8f961fca3efc7cb0fbd1f263f887c88e7b1fc439e46e390321b8a3a0c8190e811b0641386c0900b2094360479190461b0233dc8070cf51bae402867a868b1e441a240158dd60052372c6e500291b8e37180148dbf1b7c00a46fb81ca018437d4fb385fa066c13a83189f4b01840c880e702b600e40bf86fa9e6f019488e475f821a018c834475780aa43b23a8c1a9214d1d1e35186bc8e87024c80047398126400a398c0931ff9105604a8414814b023c052472980da3eca20bc095082d106e04a841a844b01b411242538126094a12ac09304a9095e04982568e17024c7dd4259812609621ddc06f07750536035814c810701a404140a1811e0282051c08f014505de048817682eb02440ba417b812205ea384c6a10d71183e0368fa484230a44857407b842201ec7708f2f1e12459c79787091d16394c7848c6721de342c18d8ddf022201ac3af431b81d606440f0808904da0194085815b02fe00e47de86f7102e1b7c3948743002a183c18d47099e123cbc8bc91668c1f05b4841903d0ae212c417f80bb8d3a1ffa03dc21100d63cdc03d860f1c9633d476b8ef71b1202240cd806104f2) (ReplayFast.packedGroup 6 0x14a469281b509be036468c828508a634a27aec07b2142379403d8ea7211e012413981e10116019417e90dd049e1d4c84690a321a6442411c808320e63d4c1f584df1eb9442611c8e0e9dc7367c6f28ee31a16437487bcfe5194936967a381e11f76042c6ec4d9f80f6367c6d290ab214308e46c8508f84723d1a7aec2391eb6111c7ac4d9f9b3e379413981e1011601947718d0b19060bf40cd808f049e1d4c846907921a643342208ca51dd701ac8a24ee39bca09cc0f090ab1b2e0bf4127875320f243347f38d509b43066c0cc8e169b3f379403d8da11b3e36967208c829b3f3a9c142827303c2022c0328d9f2156365c6d2915905fa012c127908d21a6114c6ce83eb0105367e142827303c201948558ee31b3d3a9e0cd81911d153906855809f198601440bf8c909b4301ec14280d304e60784045806503ae39042ae8da11a1634a469282fd033611548524da180f60a1406981d70aba3f9c8558d971b4a36846a884551021390603d82850116390477190ab1a163a9c6944ee38116365c6d28ea785fa066c22490a49c83348c8558d9e9bcb01ec7698de51af2097c75382331db5380e2ae81d69bcb01ec07a808f039633747208ed31dc639b40728f5d211e3b841418de5007642f47534de581ca0644030808900e61bdc37e909f20de1cf40e68eeb1bca380a775c06b03660364220908b04ee3bc41088c5322123baa848c061226e1f3a847cfe10dee01cc00180051f753f8617e8275229e1d3c0b5800f049d3d7607a817f20e23732777c2331d4d05ae17e819b02d53b8e03d8e411da6072c77191031dc13b8e66e90bd1d4e00ec07a827505fa423c3a9909f00e601e40748eeb01ea3bbc1ee8ee30eae07420e5c1cb1db53d0614181b722653cfe0db8c529e77192c3248f338af6180a3b7c4b30edd3ca619e83a09def189c06c41cb847201ee0e5807b1e51392e02d838e842306cc035821080f7072c03d8efe9c5344441c946fb806e060437d4e0ba27e004c1d1471788d21c5a6eac2c50425362613685a70ca6186a67ac3450dd5314e1488fe08e3b15d430145118af6172a18dc723042501ee12e81cb1c9a072c6c890910a22072c03d90ab19fe058418d871d01d609b470781b320e2030c07b8e291eb11d2e85081cc8e3b1c7407b8f59236e3d7238ec31b00a203ac050871d00e643ac01e83e11e9e10d47ac431b98c60c6c6ec47178daa46520e5c07b03961d2c7258d8918a633d406e80370e2e375486a8e0b0332056479f471782be1c5a6e4d1a902511c5e0c1810b006e037438b807298a73bdc6c4823704be3aca3a5c1cb00f614443a591631b92314c6c08f3302b605546e790d51c0d3cce01b818118be064407586fb00e61bdc37c914f209a1b043bd8ed71b9e4354703810d0fea3e9c0b54ed7821604a2629c25d18a60c6c6a190d501d635440aa91ab1b4537266e48d8122c233b26e4c25d225e320a3a5c1cb22c6072c03d90911b0239d48b08ced0e96056470390d502be373a3a5d16119da00dc07080730df241343a58e0705b643548ba8dcf020e31560c181288e9700dc03986f720de4612288ce410e963b4a0e5c07b2156315476b8e4b1dee33d48818e791b92072c79d80f71b9203940c8808904e60784032808f060e3ccc03986f70df2453c832874f0f9e413479b9073049e1104150869d1e7e382c168806b036643543b580d91baa1ef4148810b02fe04ac7a086df02da12bc22a85109e7f043487b4f3381ee00d401e91671e6537260ad81551baa435470541cb81ca064404781cb1c1606cc86a8dd5007203940c8808904e601cc37b8dc9018646820e5c10d03961bdc87583e31e7d3cf615c80789b9303a4139806500e61bdc8d087cf019e3cf262ad0ab00f631547698e4519da37246e790d51c0e066408690b31cea055479090d51c0e039c8cd5171857243a26e4ce45021600e48818e7502fe056c38b917a98ab315407b8dc898d703dc04f4c559b9203cc8ce90ab00f646c46358c55197639748b88dbb21aa37d40aa91b71cc145c60f0826b060e056c8bd86f720ca1d3c107824f0542420e1818ec7a13a206a635cdc901e646c48ce807b18d6420a714c3e1236931ae63590d51c5205548b84e2998d6435476391b7235e38a28dcc347071d3b1e12d82bf1d8d46b6018839098d731ac0b091ad236f036c06080c304d60f8c8dad0eb2367468437b51b1a12238e28d7c0eb23620f848d751b181d63e7c8d5c71d218b0f948754de5821a1fea635cc6b063637a26e4d0c52356467403d9083013e006c0288053215237240ad81551b59372612d8de502fe37228d7c71d21d546b6636831b1bd946ae03d909121fe38e28d4d06f0e29468e3a6879f074946763a58e409e7b111c8ce81b71e794676220844901b20a447a051018f9e44028cac2910c95420e03d874b2122420c85582bf047d1cb6294813d0e5a05b28b6c4411bd2111c2248deb1bde06dc8b65083a10603c4648815d0182030c8c38324a31b111c69486d51a49461e16282db22de32928aed18d0649420e12d90ab21063332883c6d5064d42468839187220e42443a5807b232a030c08091a322ba46a486a825d233946a612e91a782be350a8d2c073006e36428d1c1a901ce09ac8d086f700e643ac01b8d9f07c6368a8d0c1e120ca467e10782c5064946760ac8d50a337))) (q (q (ReplayFast.packedGroup 6 0x3bfc0878de5068a01ec7228f0908da360401b80730dfa1cf437c904d0e0a066c032808904f21bdc3e79065221e381c62f82331d5a0774257913f058a0b1c1658cf51b9e044482b814d1cea06d40c081cd0aae3c7a236cf0908da3912257c1dd21d24144107446d81ea023c13c819b221e381c035808900ca08cc7568f2103ba43a437b90650f9e44fc22085a71e460a1406c81b51e3e111c6268f1c873f19f435d4345821e01ec676816584723bfa087cde500f6043c0b28345095e0d1472680f5050609cc1198e3d21d20e7c37b818f23410e7e14182730116019487486f7053a1f3c8d08e63036e397a1a2c4b1073e0d140c7828304e611b2258c39f068a12c42b880f5011e06740c880b7031e0a0c139872f1d3e01ac36f8c531e8211947518e9d1d2e16c41e586e120e512c60c7828304e646cc874439f868a063c141827323421bdc874867b21d50d161cf84b1068a0c1c1498d911d021bec631820889630e7c1a2828304e606a4236d1a10dee46921a2c2831eb611b411982730ea2022c03284b10dee1bf43e791a10e7a06dc73483451bfa1cb476447518076097c6a891531add12c68748073006e35ca236cf5b050609cc0d491a1064a08cc37b82c521d245bc6fe439f88da0e7c74086f31bb2318c25846f381ea41c236fc06b036603621cfc6df0dee419479b82c504e641cc37c8741209a019404587cf01ea023c141829d064a08cc06690370de600e476b817f1cd21d4404f8055073d1d467508c6d09610e7e08581e1025205fc1cf8e948e5b0734086872c8de737b48b685a70cc237ba36fd0e921d619ec85e8eb88cf708cc1f28eca88db0a0c13981a9236643a42368571a1ce3ae2236d0e9035203d404782830e5643ac22080d900de08cc76283d11d950596087816500f6379423684af9ac2097c71e82331c9911b607a81e1217a38f487486f9013e1d0402a8e571cc20e7e01d858903f50e767f28df486bf1aa42a186da82cb043c6f2807b02ca03d407f835f1b2e097c75f82331e8d0d7e753827303c20bf41ce824e868b35cc0c08e6885e735441798dac82d306d40a64165821e379413981e10116019403d8751026a0e7c0cd8ea718ce11b46cb803700e61bdc37c90650e9e1c148268f3720e6093c162869d05fe05940b4905701361b7c6ef8571025612bc1af86eb068a16b47be446d8336319c753827303c2022c03290b31bbe042c01c80730dee1be4832874f0dbe413479b9073049e15c434e82ff02ca04ac257867b0de60b421cfc07b1bca043c3a8827303c2022c032839f073a093c17e82ff18ce365c01b80730dee1be437e90650f9e1c14826873d1e6e41cc22082c50d3a33d46ef90571d16060404d81cd083e154c2368f79094a19847bf85a71ef933d68a78cf4873b09cc04580650ea6423484f90a321a601cc8759073088200f401b83bd073a16746cd91571b390e7e03d8de5021e1d446d0839f1d16319c25890711bbd12c613981e101160194085803902fe01cc37b86fd229e1b7c39e816d039a12c4848439f811e01ac13981e1011601940d390b31bbe042c01c80730dee41943e786df20e611041cf80d91ee20a147bf84df08aa3dea6d0c27303c2022c03282fd049e1d4c84690bd213e428c86990e900e643ac8398441007a0ef41ce859d1d86455c7624cf58216060c36f816d013604ac2b8839f09620d7c67a475184e607846d08e1705fa093c3a9909f21d201cc6fe80370ea136861398da120aa0b247a3810d22e208cc75f4751a17a3542087cde500f6043c3a8816e9f7718ec36b4e6388aa111c73186611cb91d463a880c101f603fc0818cc31a4641040c8828304e6022c032832506560b143af8ff1227611248c647518ea23eec820cca51eb633fa7ddcfbb19fd3f86641825f046633327ddc28304e6022c14e9187064a06dc692904108aa111c69486611a45316e00b809e8ea343dc3a848078aea164a3a8c751100e316a7adc1b305060b6c19248078ea2201c8504e418c4a1802403c06903660a0c04780d9088209cc4038191033a3a7c6298f4108ca3a8c74e8e970b6241cc3a687850c361944750480780d206cc141808f100d316e8508239011e1cbc034828304e6022c0328e411eb637ec40381b71c4e316c84587112276428c3e5873d1e6e07341628559064e0a747ac86c30c9e198430e8e2a98b706dc713828308aa111c62d8e2a9eb708e4047872f00d20a0c139808b100e06dc7ad904108aa111c7af8c5b9eb23136330829c900f0364220872a8e5f06440cc8dfa8e5709cc0f0808b00ca422c851919e8e0706a41418325058a45ba087cde504e60784045806500f6043c07d80f501fe040c65d8d0b1986320c7538d2305fa0604395872f049e3f840e68003211a1c0c869846d0135043e03d810f02df05bc65d452980ca201c39290471e6d05be11c8e4c821f379413981e10116019403d85291eba3a9c86e90f7189a342c66182fd1f761cac127810f039a1d54846906b21a6206c62d816ea1ef097c11a82391d7143760c08cc3046a423e12f8e689ebb09cc771c1e11dc6342c17e824f0ea641e486690f69dc7423c13981e105fa093c3a990a31fce08e46cfd1511e6d14a66f2827303c2022c032807b1b3e3b8c7538f5d1a16320c66182fd21ba023c395824f194a07343aa908d00d641ac869816f0882) (ReplayFast.packedGroup 6 0x19413c819b2091043e021810f0a62036c0b780e501ba072c8cc8d6e8397072c1cd90b31b210e6e0e5815f1bb1072e0e58d612166057c6dd41cb84e607840e590b302b2354486a905721da365a0e5cc91234e09cc881846d02be377a0b7c07b02de072c298810f008601ec1cd84b119fe14c403d823521561cb463144b181b608e466180df20e2320a1cdc1e1096208e462f41cb8736072c65d439b8a621bec0d3839a8df714c405480db021e072c65290ff021a09cc0f08d0b05fa0b2412790e30ea514c602186fb0a621d440b08e388ea314c437d80430ea2313403d8043021e1bec298816104e6078474582fd049e3a043a9909f1d4208cc1f28e69007601da288c64b0a221922387c5830e1d313662690d502c23a02626c1611899319e2db85bd0d1131360ac8dfa8ea3057c0b08dc68a631bec021807b0a6231b40d381591be914c603d80ff21fe01ec021810f0df61d442984757850a31323a8c0ff18da034c0c781a703561d440ac8e168ea3078403280a70dce389c22a8c4d1c5514c603d8043021e1bec29880ff21fe03fc3a881d1031e069c0d587571e8d1d46636818f034e06ac3ab90b30ea11d5e13981e100ca0bf4053824f0ea6428c3ab8c668a6303fc87f85309923057c0ac8dac8a6303fc0e8818f034e06ac0af827303c201940458ddf1b5a14c46f54c6d81fe07423a8c2330ea1319e71284471c4d1d5e1648f368e43034c0e846fb821e0784021807b0e421d5c65d84b119fe1bec07a8fe08df71bec04f8fe08df7014402b8c8304be3332258ccc3192212c40a790410df5318e8478d6e98bf37640ae8e808eaf01ec11a823921561d5a390c10f00f603fc0e58cbb0e420742629c28305391c8613981e100ca022c0c781a9034e06ac6858ca51a4a14c617e810d059214c439041cb80f608d40e58e3d2156097c6b041cb80f6072c08747579b22097c75c47558a86157a0e5c239046a03fc85581cb21fe1d420e5c27303c20bf412787531fce428c6cf410f8086072c66e810f02c239b21a8c35306a21a22087c10f1db51c0e3cf83a0821f01ec02181cb19ba057c6e690b31af2097c77740a7811609d417e90a4808701ec6f2810f01b602ac02180a719da039407480dd1cea3c746c090b31c8a1c0c75682331dfd1c0e6e78039011e077438182830352200c78b8f2107a216b403c872fa0a244fa381c1dd1e120e74374cfe51c0d0e7616490cd0e46083a053c07b02ca010e08780a90156036c6f2807b0086039407480dd014e38e472e8d6122d2023c01c839d050606a440191a11cb61bdc03c83d11cc10e76729839d05e70b240848f370e4604ea053c10f0086037407280ab01b6379403d80a71ade0bcc3748d971b2243543818d508dd3078417e824f0ea641e485190cd0e5e3542179cd4305e6365c0d482830072468437b807907ca368a179c1e105fa093c3a99079219a3f9417940a7814e043c06d90708dcb45447a340a7821e010c6f2807b014e03a407280a901561d546e38e9d0072042c1418ea10dca01e479e86f71bf606cc8d046e5811e0f741e88e951d2e1d5c401439b81b607421a2d111071d029e087804301d203946f281e1014e02ac03283451d16371c74e82fd021600e41278753213e428c372833b00f241cc1de839b0b3a14a474b4345821e010c6f280db1fca0d12236c1e105fa41b48bc434581b602ac074846d014e0d1408580390dd2385c0548f7d18a601547b483dd1e79314e06d809e8dd3078403282fd049e1d4c84f907921461b9403c90cd20e60cec1de839b0b3a3874294c45907750d166ef83451b5911b60f08f7905fa093c3a99079219a3f94712404380f605bc0878de500f611b402185290dd2320c06f8cc319fe43543818ca48dd308e4374875581b643fa33dc4b3099d14a602190ab19fe036c86a8ca521fe330c0768d23021a0a0c05491870cf5010e02185291906037c6618703208114a611c85290dd11cb606f8d908dd3364406f8e808a5308e47f387031c1d010e0218c9119fe02a48818cc301da348c08582831eb6329429482c50cf70c9c3619121015a02ac06d87ed053a193c330918a8087036c3748239011e0a0c02186df1d0203b47ac804905060284241829c8087029c05680ab01b63a040768f59046a3ae47078283021a45bc6ec82c5008619ec3f68327053a1b0c32786610c3a3d7a33dc1e100ca428c3729073067616747e58f5288db043c6f2807b08da314c33d872d0eaa320c06f8cc28eab012c11c8c5e8cf7314c2368de5021e02b405480ab00f6318c66180ed1a46078468582fd049e1d543e48753214619ec0888f3720e60b140a680d301aa06d46928d270b3a169c69486610c961b0c2ab853898c7014411c8f4718bf078405582fd049e1d4c85180ab01b641cc2ce8e81010603b47a983ab1f963d62629c07b1bca043c05580db1dc51d466cb825f1d7d1cbe79b82c520ad1cb66cb80df1d1511b66f2807b021e036c2368da51bca078403d810f01b611b411c86fb9a164204648467b83c2342c65282fd219a4064127446d88da3d74891446d88da08e4258cc9102fe330a236cfe50472342c6528345859245ba087c07b021e0d1423684b11dfd15c631886d6896339142588dcf21aa381c0868199046645c475644b19c8a12c47ad8e06896300e403986f720de042c8b9446d821e)) (q (ReplayFast.packedGroup 6 0x9c4070908aa3bb14340b846118332184289bc4bd06ae1a22897c51b1fa9420e1398214981b067c0a146738d2e1a441af90f90a860a4433991a5113a299457a8323149e13dc5734a4f8abe3c847d846738d2a293c524835f0d2a293c8418c07060e19cc89b4a4f86be43e48ee9083060e19cc3458635181a44bc52751dd86be0c1c339868b21d9476e08085609d7f40340e08ebea1070d7c18385430ce61a2c6f581632105474e23185f506ae105a8d2c54321f20d7c7158db7234a157c82b82e1096613942678fcf0b6e1a223bcd1d30ef11efe3f487bea3b3058c18151d792c6174c4b051d5901a1f4c2c551d38f82144a8e8c62b239f1a9c36b51cd8966472e3588688a3930d9c8e3c56d0b15471625a855d0a3e043c73451c383523b2a8e0c411087946fe2b98592a37b17542b5858b08521ea43ec48f38b2a164c02d88f2a37702643c887a7085943be35884e4872f15b41cb85ee8fe343bc3f851b78c1215bc2f7437186e20e0c019514b8036452a8dac313066946ce02a80a49e6702540498f32a3630ecc2e5472f8e5e01da8b2c09501264592814c6a7205146be34782a1062e43b26bdc2611af546ae2b5868d0ffd46a634184eea34f02540488520a34b12cc2a1919f8d5213a28cec5dd1039466e2458566a30f0254049871d011e00ac00c9186a3330da42c551958a4e425a8c6c2050b29462e183835ea30f10f421d848b072535366d98e3305fa35328a1c6ad228545e6227861f0f961c428b9c68b0d813ebe34583171f5d45c66cc825f1d81353604780911a9a38ca8b7c6970d2a2212758c25f04b6361a6b8cd7104ba3ac28b6c095011e124421d51698ada16328b3c24d1b6536f604a80910a7e14826d9c0931b66459c0c081831b79459e6d9808f012634dc0bf8d649aab02540488d549c5b44844834df186d209341ff8f129b4f15b412683ff0be5355625a85229a9b35541648da71be206146a64db1818e009c0a64d55811e02447168db1030a35528b1c7910de219623bbc7e90eed1fe63fc8790a2c31e443eb858a9b67023c04980911aae38bc0c28db2917f1fa42f8488b849a38ba43ec8bf11160c3c43e48bf86120c5c45f4cf5889633d237ac6f50be1455e15090eca2a7025404884bb0a921492884c09501263902719c08f0122356e6ad8dc1a21237040c18d688ddf1bbc4174d5b9ab638ca8a8c167228b12b47dfcfbf0a2536d604780911c6235640c28db4a26f1a2c897c1672105448e253843aa243025404890bea02f1a5c1508309202d446632e900d0fed36de2a185609ab736dc0c28d5aa21305fc0c08d3ca207143c2b487fea1ef14ac44950338c2640ca876c24d1036427418050dd83e607d434450cd811609ac38850b988960d041d49119080d42c608184a4a14b113c1a085b1075142862d883a6a12337ac20e508f811a11343e7508184f2068c84550778aaa14e2838c1af02e941b634c86c8a0b303fc828c1a901b141261c38deb0829410607f81ab01b140de13f8730a03306a476b404d809a020a7f2c5e10bba2e927dbc5d70bb6174c5ce48299052202a2c8c5dd0b223edc35b4fe1875600ca790c06b1e413dee2b6858e9ef31a0c2e54f718846108469f4f5f852a08227aec65b1ea71bc440947518ea20e827a3c1591a593c8e09490b100e93c8603784ec9e3f119c36b4eef820203cc6a24e019c42388c2d38e009dc711141e582d399860e9a166c2cd0ce60b4a76dc5c104493b5e14183249d97024c14480d89d9317fc7fc4ec5821204346974ec38dc61be275fc78906693ae603190589d4f016c0194ea38afa1abc3444ea188a616941d14e9f8caa0a5a429c45f10a53a760d7828906493a5e126860b1e1d3a562b5858c9d03044c0ba4931896a133a429c34f07751ae642989310d46214c35c8930872f162c3ea87e6871b0e3400f83969cdb03dc05048f386920e3a438c67d0b29214e43888531c5623ca734c4b509a1398e2088164885743bc2154e5f861e0c1272ec38509a9396e35884ee9caf1ac41774e538966134a726c4970acd39163c887e90be538f634185950b26016c1a5838e9c5712cc268485389f6214a713c2a7058538961c2859890e3049434588050e6a0224043818b10e1385e2ba85fc9c1f104428e4dfd8af200ca6fdc289065537d61ad858a9bdf15e42bb80329bdb12d428e4deb8976147a6f2c5430ac5377e31980d89bb31e2c19a4dcd8522191a399d09d0e65371e39b86c09b5b15d42ca4da583ce09526d1c08d0116367a0c4c1c70311368622d849d01b1367e2b685f29b3b12b428a4d9b851242e26cbc6a90db935e6032879d210e411c845800b227d3546046844f0f9d34a602a80a0863f0bf418f4d27883210741a4843e9a4704047014cf586820f44666c3a31987449403b4c91835604048984c6380c620247f98142863309bc198831898bf00f407383dd00ed31362bd85fc8ea700f41e283a30ea3449403a472d8092028237dc2850cc2117432346e9823245d228cc1ad023205d20bbc51902ed14c62bd8648896319442d2861a88db1aa436c439b823e05d20e5c19f059204ea0b2c4bb0a7a1472087c11300f706940ba404380f6010c0878ed302ca33b40e581611ce9072e77f80ff0dd2391407f8199021a0e6c0e590ff1e11072e13c81ca873707741198eac83970b2483b416f8112) (q (ReplayFast.packedGroup 6 0x39de5cf8fb7173139ae39181409ccf077413c820e8e5b03c439641db8096076a711c4b50a3d38860d88e809c3f1a248888e1d8afe00ca70cc5f921211d0e0f6874286d7011c1ea858906d53816230851b0aa1380608c90a89bf3160420785fc9be71ab42e2464583ca0892321c64301ae19126e2c26f01de35b632b8fd69abf015404f4d4f811204340cc905c99531a542b591d50d6d173642484f30b9904ae2d891ee8047008c09583cf00d601a41e68ca898eb1d1489f4c5b824a38aa493c51b205920ce0c98c5a8dc70b1474e45cd9fd22172095c023079e008c90685cd00460494371812b1c5648c2371c15300de01ac27689270a7a48d4371921d00d231d44194d239ef213aa62dc0eb1d713156715838e8dc7005c8b540a1821204f202fc1a10279008e62a806f1eae008c62a85cd00de028402f83e51e71017e37180230b9a315462d815101ce04941de80cd00de01b402f8c8f1abe0f947748f9504da45ec37b8d231a9e3e6a6afc025002e10bc7e38e69071d353e0d0908e98b701bc03583e51c411b8e62a806f19250d7614a83388257157479040a180de04941de8025002e0284649838f0722134434182330b2902860378c8f019e02fc14e84912411008e62a85cd00de008c73f8c5b1cee04ac03780bf002e02847008e9a825701bc0358df9021201b473581251b8a00e41de805f004a005c6b6808701ba357c6a787070136107c1198e6721d2077437c86e3209a0d740958e93098a0e3a6a7c06f1ada03740928dc51a9d357e0378d6d01ba01ac6fc806d1cd604946e28d5f1be63a240cf922a9be700848384c5b8b9a01bc03580231bf204240368e6b024a31546e2802122f61bdc83781cb1d1237cc62d90711abd38061f183dd1d3210d47494df380de01ac6fc8109024a37140368e6b22f61be4826870501ce00e41de812b098a37cc74c8e011d260f7474d4e0180de009400b838f083e10d404d8d6c9be701bc1f18e9a994704240ad80e500724532011c0230ace31542e6815b124f4884424474b832603943a54023877a034406780cd017e01bc036806b0046328c0c98191032a065c6f98e151c3e487428d832b1c3a1b5429f8e23094e094c3008e050bda47fc70089269a9f00e48af4ca39c320ef406880bf24a6128420f8c550b9a056c072803900de01ac03986f70df241bc3828ca324a2353a70cc0d1017e0ef492984a118aa17340ad80e5007201bc067806b004610d421880730dee1be483782531e323864928c1090ff53c6601c806f00da01ac02f83dd1dd238847ca8f1902124942929cc550b9a056c072803924a6457c39d52538aa631542e6815b01ca03340378021039a316c0ba8d5e98ab31542e65251867e493a651c1851945493e04581e10dc5328e06f809a98ab01a4037806b1946054c034806f019a0084928924f00d201bc0358ca3021204f438f904d002e02fc62a809f19013156084803f18a94946034806f00d6328c06680210332493e0ba8cb898b702fc62d524d80de01b4925c6ad0b95492616487f48e9705543a58072a48f1f3439352458e261f34299524383ba083a920c24d1f4d17362e685271e4148fe073826d247b1f3c75c86f7000601ca91cc3cd07b2344a7aac3e11ea948361e7920c99270f6c1f28f8a8b9b17341e78c92a0e7078440f4c938b9a01bc6498c8e9f3b09cc8394c938b9a0f9464992390aba01bc74d8f9d247e48f47ba523f80d601bc710819302aa0394036922b1dd148f606780cd06493e76035806f1c42064c0aa80e500da3ba406780bf058a1fd479c829d00de01ac710806d1dd219847ce827b20a948ee49e8295117148e603783e51f3517362e6920d80de01a468d4829905242ea2e6cc931e4201bc03680690aba173467e8cd5241a0f342a186bf10c2217434990bb09ee202c4228fad1bce1b1c2d888509a3f347c1e08d16a46f421c1d4523580d20f041e68d168b9b0af42e6523382ae064c0e75231a4423fa448884f711d9324e9108fe91222140c4244c8f87c20f947cc45cd992601a403785cd191d324e1e78c92a27b44f48744c9380d20f34649522f8ae61652916c6830cfa13aa915c279221d379e35692128b9b0f946f345c98b9a19f42e44f5787ca0f3c7ab5229801a0ea26afcd5f1c6e060c6b64d5f830a05fc6af5227a0de04ea6e2c06f00d637e40a88dc49cbb12cc72e52258d261b1a911c5690b1548867f484fd09fe217290fc1dd23e947fe35391fea0b7066482d521d819a00848164cab8d52484a63ad21d18ea060c655521d830a05fc6394ccd80260014666521b8ad6162a90cd0e90dee08343e7521780de01a41fb4753867a1d4a90ac6a3242701bc0359211896613aa298c5cb0a621732906d20d00d601a464fc157193d483e0a78c9ea41b01a46604daba41a05540ad8daaa41b36fc0a88df69f4b3e9410a520b82aa3a12904c0cd017e0762903c3132036481619992038f1a20c2900c293047d47fe037806d0c5617328fec5730b9547ee37e879b07960e840038074a3f317e42fd85c48633065418c51f7a0a605028fac26d103d1b86370913ea3e70cf41e083a0a3e307748f7c27b227d47b623c9191a3221eba024c04901e2020a8f5cfef077547a623383baa3cf15ec30251e58c6e15ec2e25115851a44528f1c349082905b6085818302d9478635586d8a3bf) (ReplayFast.packedGroup 6 0x198a956c54d0dad196e346900d10364ab43fb87e30cb6096c9b453818536126c333537f839240429bec36906ce2daa88fd11f0fa14dee2b4858ea40b0a5490253798d1a3d7a9bbc52721314dd61d987bea6830a549a05373a01a1e241ae537186262aba9b7d36b10594db63469098a6d71a3480653698ada17c23fec7fd0cbd22fe3c8856d117d123e0f58f7a88ff11fc247518180de46029b3c5d51d294d96335823507e54d8e34692aca6c31a3c0f58f56a6bf13a427584650aa14d7627f8b7aa6b703542505359897a4aa2817c3fb205d10662308418a6af12f434453558d16498a3fcc2950ff1446614a9118a6a70dc42c946c78c161a6c363535188c2105a9a7c573268d4d3631884870cc54d2e1d983f6a693086c2e55347876637ca8d8c6af23614d16303852724494d0e2b991b0a683072419c4fb5895a3ed299fc01d00620e3a336c3ff0cd94cf6103859aa66f4cdc998533b89e613dc27d8998a6731a5c34a8a94a66f13d427c8b9496fb2f9427e8b7ca0af2aa42788a849fa3415c7e85335a66a2cb2819cc0117f640cc5fa533589fa2c5a999ca9109ee29ea998c9cd134613c44dd5123811e025405e80cb224520fe011883ea65f1a4c34b869515794cb62b786090be14cae2e585c5043e19227c0c7a908513a3e25992a89d1b3a347c0855b1d1d3a362ab85551d194a5e7fc8419252e13ba950d2a108794ca640d87bb1f694c9e1a48416a64b08a435d53238af215cc8f553218456172298fc5cb08c60a3c324531d8f120ce298dc3070411403e8078338986730cc2ee85e3173530ce61985e117552b06349869715814c662959098a62f15e42c953158d1a4bd286bd0d70cc54c4e2bf8688901f1f9c40792b4a623020c1224f8987be0f641e68f88a61f12d42678e69069201641c8530d81320622985c57903fe1652984c385099d2cae04c8b2a979f1a4c34a8bcea60f1ab43445305946e4c0e280894ca603014421f52ff83a2158a97ec0eb243d387e3578e1ea5f7184c963904320d94a3e303928ea5f32f7428089b4a5a31a5496852f78d1e403297ac1eb238d4bce3e5879ca5e30da41b38b68a5df184c34c86c6831b02640c652afa1a24aba976c6810d0a1712975c7df0f394ba63ee880aa16f15ac34a90b6a5cf0a6c3354dfd8b3616541c48dfca1a3434433550d7a1ae19aa972c6af05e14b8e27984f716354b8625d90eea57f15cc35792bea5bf12442b1512d853644b296ec6ad0766139296dc48d0cc54b662488662a5af071c0c4825d066d4b5634e92d38d1a4b462e9881ca56b1a5495a52cf80a60292966c2930ccd4b2e3c887e9258d4b2691785c9044e199a963c56f0c2617ba962c4970cc510ae04c842aa587181c1498664a5830c4c80852bf8442172a95ec293066d4aee1ab8584a57311ac2af51bd88e246f20c3cdc7030d4ade22b8416a56b174c35b52b3869e117c20b52b187de013c1fb52af88c6193288ed11d10614ab62b69092a5570a4433452a98d521a22953c1c703822712952c167143d4a8e2ee85e114454a8620e8457087d496692c8a0ca53f13f4280899aa53b17742ef8bac821f043c2b0529b80462382451c0231145236601188d8a533107494bc0d502994a560d7832a891f123c06c5293897a00ca948c4910abd4a3e356928d89ca1a0c6f9521d8d360c4c36447bf84421722337c357083919b690e866d0cde17cc3df8514a43b206c72287bb243949ee35385cea4cf175c93d9267105d4a2e27984f717214a2627984f717254a1e341867d09c94a160d6817ca50744dc20e52778ae649da940cdc7031949fe2b585d122c149f63fb8658a4f71a6430686c6a4f3089412052778d42171293ac60b0c262e92939c60b0c262fca938c4bf0d1149be25f81491cb549b6612852b181d44060779100a4d7403c19b5269861e2c1274dce9b1755499e40790baa4cb18348365263a01a203485d52618ee63e9a92fca250bba288a92ec4f109e62e7a92dc4f109e62eb292cc1c31311231e01188c6a4af177c8e452558186030412a802d02e9494e86186c8a3f71a342b68e44a3db0a2c324475b81d247b2053c19b014d04b6074875a808b01140964e1988c63862654c5d319513ac607491fa9ae33ac46b851df810e477a8dec36523793a7e0778e9ea10301948405077888e41da771c0e91dc5318e0d08c62863f09d418f44b188a612c2179c19f05e50e7613c839c9fbb03fc7ee524f80ca493a649c3cf192547760ce91dca143114c8504fe58ba63f9282cc28320b1209e0768826904b03ac4124823889e208a40cc44b1031205e0d188169013019c4044e0583623812493c1b1124d469635491a4a22b06cc88a52518ba23a5276dc28f1db548d6189901aa4630a243984177836205da385c2870e1548862d886e0a43b19d428a520d8ade3912096c4c902591c363868001001a1d428f7c6850b9547560aa922aa2d7039c370515f8d0e0bc28a6d05300e9420e19e83a4a0bb03dc0514ccd88c60a2c2fc86468dc333343704fd788d206dc36a85509f3707848414f958d5212ec2a484e49ef315246f54f5786d23dea79cc36923753c664a4894709ee254a2ecc5df0bb2178c6174ee99d362ea43048bae9d3718343058ba29a37268c2eb899c991f346c1e78c8e9d331ac426f82f09d272fd41b48bcc9cff17442ef85dd174d))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce2a49d30f0a4552461a0844b0745523e06080d509454c9e22b9326a91b06ec2b3548180365202181c2a10605522e0d88174a9131d94412503b84e240eaa43cd39290b34cca41c25b1a6d520601783908dcf34f46968d2f1a6a1b9c69b50c18326430409d547f829e34eaa3ec26b052d51ee51c894f0392283aa3cc5a723e21d343f085e4a8ef35e41d19475801a51ce009881ea49f493c5a289910386285a927d24f148207044e7524f8392071c4aa4c75a49e31d2a38c5d30b6951be2088522a8db14fc28f546b888611eaa34c4b306fe133aa33c49b01020fdaa32c1b524590e7e17c8205073e1652a31c21f01b1518609784d0a8bf15f41db85ca86af1a0c28f852306ae4d42a2ec46108293ebe30685d71f5d516e2bd85c6a8b33eac2675457894e102c21e54558c4e17faa29c4bf09d54256932909524a1514602d93ea9ae7091c12f8d72917f1a3445f516b84da45aa377c69b0dde406a83dc1a50122040483d544f83520caa87dc06121f50dae210836a8143068405051f3888a47ca898c0fd00d206dc89853bd81260a1c06c531b88960d041d041f584ae094c0fa85fca41706840a151ed8bf247b28ecc6250cc9384e31285fe922f039c03b49118dfa01d2486c51f05424762485ce132416340a476cca91099233642488fb09ea2172424cfe912222124486944f1216175c455c69511071bb435b48499156220c3588fe91222484c47684fb109122ae037806d00d2008c466891707ee22ac246823f040a0afc71593bc922f01b40348243115722ac7f4829300462334488868b00de01a479083f70a4e198490389170d524c6c36c544f80de01aca26d22d24993d4e7a986b69d873b0c03b544b85420c24167544986fe46faa23c28b288b437412a4e9f84e23a7a18fc19b063d48660329218a2f302348bc507580c641d2824c3492091468613991a09987330c1d0477d8b621df40954eb18e921bf40398005227d1d460aa8eb107963fc43fd801100061d4282dc08920b5510e2488623082d51060258082a87f4e0c814543d8b264c2c1b8543b820242ba945cdd90d6d0cde14a83369bbf18c46ef5041850a41028c6c57323192f7e29e928b16ee13f45ef54398a56406aa1bc0d301aa1922a1ac08f012a10f2a19c091012a148aa18c8530a5210daa17c149245950b60a484eb280213a217ac2ef04520bd2a15d3dd27c950a614c862f0ccd509e33f8681024550961c4933ca84715dc1bb8592a8430c3c19b541f8b3616542bb838e919f0e2c99e4841919e13f42808840919f212c28188cea83b1a1433e82eea83716fc3445419861e255aa0bc21d0c9946e6917857304424ccc10391b8a7ff06dc19553338d5e172a82bd33320ad4d5e9ff8b5ca41f1ac49ab4e5f849a397a131c24d04c536ae29e8dea991736ac660920f19154bee1ff92faa4e3096c1994ef38c4617fa759c6070a4e1b32756c6ad24e13aa638593b69ae735cc759825d1d5935ee7798d7b1d513aae6b88ef51afa098475553eb812a4faaa0ac30f0605504e9ee91caa8231a2c807540f84fe095a8e5c4bb2395503613f82850bfd4fee9fd8daca81709fc129535b81824d6aa04c1e704b1501e0d6811902994fee2ba88f327f550160d7902ca7d70d240194aefa7d62b7c27b8aeea7d713cc9f553f5827a00243e7435586aa1052999d33309fa4fd2a01c6cb20364f42a00c46507754ffe58a8309158d4ff61878334a7f715d470b860303ce4f8a9fcc2a721c14fde15391caa7eb29e453d84f315094fce01d8ee2a7971abc9ee8688a6bb4f2c9ae53f1861e296a9f7c7e30be14fb61a393e0a7d713f456d53e98186030419553e79892093458a53e58d6249c29f1c6030c52094a9f0c2a9055600ca9eec2ad27b94f7e06180c50c994f761578032932b4f744ca850116e14f7627d84f3133148fe032923ea7b70a3c112535d95aa0c5c53953379e92156c73e5331a66e4cc49ae8be2a7ab2c3c3098b0aa7a71ac425f82af0d112df69ea93d316f9433e7eb8551036a433a9ecc6cd20da30242958c20a7af494c1825057a0ae2a6a99ac4f314b94b8e9718b23166e13c45a152e3a5c64cd29eacbb5180213c461553d389ee13cc5cb53d18d322aea9e4d21d27921b229e7c30912fd1c36033870ca79b01641c782a722212b2e565831714d54f2e18993c9861e299a9e3c14b1cb54f1659e852b1685045608a81170d114f0e06280d503b1029e0f080a6a7830c3c93253bf8a8a052c27753bd802e0094034806f072a0fd2931c68d24c54eee346900e881310ec69384091fd5267e9dd84f709f6267a9ddcb770a0626da9dcc36725e94ede35685c6a76b13ac0b484e4958b1a4c34b8ac4a76715b42f753b18486013411e53af8baa31029d6c3b307e94eae1898332a7530d6c65453a78c0e43e29cdc369273549f62a191d08fa71f4c93e53a5a4061b2288ec313223a48729d1c3132743407c932539f86263d7a9ced01f24394e6e1b38b6ca7330da41b38b60a72f1744304865a8903124c24080d8a52f106494b5395876e17129c9c6ad0d1238762be8e1ca69315fc9a4539186e613529c7c60b27094e361839010a71707f41018032a7131abc110857d075a172a821c3b307dd3a8e25e8ea28d8f182c36390430be14db6295936ca70f1a5c8cec68d23394e162ee865aa70718ac8e886651e82) (ReplayFast.packedGroup 6 0x33741a0844b00560064286853b0f8e1f1484387a1074210041de83c3083e0e4466c47a3812a024c30145059b62032401482250196024c2f5864d0a0a1e8c3db85ad110a24dc18b88988f6f334c2f68ce08f47339c2f68d108a0b03240148225012a342c6528cdd1ad60b2444240e38192031c0718c730a0a1abc197453181960324298450598e214143d181352352172c63980e30192031c3db4c7181c631cc06480c7012a0244291867f0d06172c3dbc221065d1e8e3d191210a0b141407180cb018e15447f486ad2422248c6418c708a0b31cc07185210196031c015801909b244842a88fe90aa6248c6418c71098a133c715839121aa0ef404a85050f6e1e5498d8cfe990745b449f85df11ca122c1fb4c718a4200ac00c839507ea0f3447247a398e6038c04a809301221e8c6588ced193633bc2868c828f471e8c0718c730192031c638832f012a0b6c67f4c7181c631cc2908c7119070324063832f012a024435782db05ca4ccc34185250d76241a638c3410896167406480c701220ea43ce9047065e0b141728f9b195e143466f47a38a42329c04a8ca50682024464a84510a1a023c638859d0f46101c200841f084a1c24a798ca08f47114491b87a298e71c246394c7581263392639c0e30b3a148404a8093128631cc44f822111760c3c6858ce719ae112c1a08d291f3931ce63980e312861674290888911760c4c04a8d0b0682112c0498ce7011e0ea43ce90471f3a335c114822d1ae131ce071894318e61abc49c4c73911222ec32ec31319f5038e65c80e30cb924e611085cb0d0a0bb2020c27303c2010463a465da0523fa449d88bb12720bdc32e4939913e024c44487e586120934673465d819202f4110829d0485038e65c80e31fb624ec04a809319ca33fc32e85ed1a091976071809519fe024465a8fdb0daa469c681890681c7464c07145ef9272093444e40e3997216742908095011e02140498091124624ec2b68c870c0e1b54315893f0bbe31cc65d8c8319da17bc69287e5033a11443fb8c8519ba09cc0f0881f01c2038c32e4c85812a023c114822d1ae531ce65c893b190e1b548d389070b3a023c225834107461e748238cd11f3a31cc2868c8519be08a41168ccf04c233da639c08f012232bc6398229045a32b41308cb299a302540498091196233bc2868d1c990f023c04985c9045208b46898c870bda31ee63d8cc704c2338a643cc8719f209846684d13812a023c0498c831ae633b265cc6a70af652fa290cd131fd2024465c809319d61484a7586a71a321b5469054eb812232e40498ceb113e53a417e8d089a43348468454e98192031c1954d2185fa227a68cc09319d6025468c8d210b8a17b42bd893a9a2753a47f4808f1902025468c89230baa1744472893f29da53ac884893b29ea344c1f98425091a23aaa7ac095011e53cc246843aa9e700ac00c88eb072a53c61ff94ef9aaa241aa76c49707ed53ae06580c7012a02448ad8521812232e404a85209a3b241c25d85248a43148468e890699b734842d38cdaa9d33fa449952778e3a024c67580951a3234842f6893b24ee24a2a73c8530a5210ea989c6a72625539601784c12917148ca45851c941f284c50b9265141d1c7604980950e39538e2a49188a74b0c3c9d293fca993174c4ed44318352395a07bc43101ee115c251508583d64942825d04b0b1534a684283a8886b0fd41fb94c9086a34a2a70c2250475537e2b59160a5171a5c94554dd8a9a15c2a6dc4f70a0617844d954d993a2175c4e954d789e613ec4e354d589e613ec4e554d38c661992a68cbeb0ba62fcaa67c299043a090aa66d0410cc5532e24d866aa99303dc07883f6a07703bc81d54c78d360c5c81854c38af617faa5cc57b0c6a17fa4b9d19312e62732930d2610f1126fe30388be903b1a3440e4987861208224b9d4c31392261c4af89bf12e5454608a8032937f15ec35382a70d1218d4626918d138a1a3436b85270a2e26fc8e6894b22a226c24c3d4c3139218d42bd85ff231a2714a5c89cb0bba261c34b82470d6e20343b98fa712e5531634681eaa98746344e294b91396177434694c306b640343fb8973049a47ec1fd89871f5211ac21084371351530e8c689c52972272c3468db8a983148c710851ca97f18d42e251ad803a46b2a5ec0e721d152ee02880a4a9732124425943ea85750ac019504188d24102a5bc6a90a9e1b6aa5ac6a70c6a171aa59c4bb06a952c6073865728f952be2ee8a42a44b14ac912511f895a15b41b4858b07fe447aa52ce2b00b2133aa4cc31705420c02779c469293138c62bd8ef29ab352947188d58a95b124421b54ab8c463132a54c093051650eaa53c98309e6261aa52c1851ab1528e7a285ad1db1528684a89e8a93f09e41095083a10a420aa4ec5ad28ed41a62d6827920d14886356934928be00ca901cb5515a20c5c53851db8bf209527cbc45324413d4e06e80769de3190c32384690db51e1e7d383090f0d3b9e1b2858a9c6b480c8da4dc3a3b6157a6dcc5dd25e935ae6b58ee70b4a3bc26b5c5ad0b4e3e5a6aecd5d030605fc6b54d5d9aba061471a41819b7206046e14d599ace05fc6ac4e31830638c232fcf530cbd526e01d8074a9330a443244c9f82c2327a64ec16102ae3272a4bd0dd04a5340e2868d029a3b34742868d188e9700dc3a55495a1ba)) (q (ReplayFast.packedGroup 6 0x241c3ff84ab0a45092e06480c7064a09240208933110a0be4184824b049a24a48b286ba84931c24124424b811e024c12542498b3a0104038808f0126227c3f388890492200445d830910f624ec126824b849635f243dc0950126479a125c03701ba02540498f0919ea3c1a124c04100e21f9c6d88889113e018406480bd012a023c0498091100222ec184887b127e0a7414a8e491dea3cb46c38f2f1c12092c124844b0682037401b8d4e90f7181c0498e310c5624ec4a1824d2932430c90e47e7913e0bdc11085c92666090c12086070ad215ec14981f91276098c12693ef0eb117a601b85e91ea61f8438047e58ade023c04982651afe1d642d293ee8f6f05446eb465d861e0c4c43d450f9ca216b471f41df8b4e16b49d281551c2904360308095011e021404980911d9e38fc6bb8ee11bfe3b7c75281df01ba00dc08683d106823b0a021c1c7201d010602186a5008104de449824d1205038e126889307fe2242020c0410a1e038c38e8093127624cc3db889f049a1f9432e866b026e08dc7e4859a8f6f0104287871d1276227c12687e70f6e08a463a47e7811e024c11887e68cbb038c49980410e3a24ec06580c90126191c49f86091e3616b476a450f8a1e010402186a501c624cc38e893b0126089c11a87ed0fc9143e02080430d4a038c282871d127624cc2ca859b0d0650cc483865d11d60ffc28787ed849a227a32ed16d06f60e1448a88e509e223f2287c095012633b4117850e8a0b032405e829c826f3b342d68efc81c7010c95f804080870104021813701c608d491740e38192031c19280c9017a0a7491790290466038c44488bb0cba250a09bc04300821c74064808f012600a4112891b026e24b411985050fda1f9412f8ccb0b5a33123f2cceb0b5a334a282c8010126226444288b10fca24a209bc8010082010c48d871d0196032432681370a0a49da496c0410086246c0648029044a3f6c4998cd50b5a33f248dc0c90052089411c839f1112227c499880111760c24a5147ed990216b463c40439002010a3dbc08f012631ec350c6a118ee096c63e46a184ba097c664404380821c7404980430d42222449d88bb0fca227a350c04100861a8407188b1232604da350d1930082010c38e80cb0192038c32681370cca1a8209bc0c900821c74065864d0052089409b8cda8d430324065864d125a24dc44289290c160c4c688450580821c742828929026f16b43db40e38ae61a842e59325245d010e7f480c90052010c112822b245d010e4448137126615cc9254041819200a402180e31fd222240208933044a1fb44008137917604dc0478093294608dc75547ed9fd2010449980c9005208940638889047222ec09b8325294504de184889e8083031c013814d1fd2217c4448095011e167440087ed052608d411782390dca22ec44f83090f0e3d147068d8d1db23adc1a0813700811fb67f4892310021fb449f8889011e024c44f88bb06120a5477a8f27046e35c2400c0c9018e0c923f6c0931112023c81488bb12860c4c3f6822f04563aaa3f6c68d0b92181c9ce47c58d0247ba2d4c25b1a7114c669985891a7d038e352804301c6248c2d4893f0ba224cc35782210a6116a602180e31246025404985a91c62180449986071176227c4a1830f26de41b22d4c04301c6250c06580c9012624ec45d94e9113e0c3c17b824d27f20884499864d0b3f184c7874401a6c20ffca7788fc81c71a9407185a9127e40a449991091276227c200822f0b3d100635285a9127e248c071902912661754472917f11d6227c884893b0f8a023c049824d08021f9e1158d7a8f8b08c42cf45a981c61a9449186ab0ba224cc17b893881c71a9407189330442172499986d50d0643ba071c923113e174449f91091276038c2cfc24d0a43248c2e8893f0baa239420088eb091a26fc33144018a1e53c4200450f812a024c78b85ad1da5100620f89230056006404988fd072a0da478885ad1da1038e0478093046208bc115824d1af5010e3e2804301c6148404984010b5216b42d2859f0d4a248c44f85d1127e442449d87e70a1e093466986c3058a02540498ced19ce33cc22582e50daa326c677810d0332143429d924724151f9e0498091049a32c2287c68d012a024c17e82fb19da4da43f387eb0a1e454c48347c58086038c200804301c614842d485a50b3e1f143528943113e1a3406580c9018e025401580190126024419588bb061e339c6858cb71a2241b417f864d105a1e8c40086830a1e241c6aa946f11fa0e5447583691a0d1f16352892288031a94499404381c6148420087b70b5a010c3e289290192031c19785048f8b02540498600808724dc442869b019200a411280cb018e0254047808501260244303864d0bd6010c225832f1162226418993a518fe32dc673819101be09cc83947b7819200a411280c7012602446698caf065e335c17e888d10f60c4c4504401819200a4112809501261b0c20087c519a633743db8ce108960d042d282770c42246c49487ed1c82421c49685df0745100620087c58b5a464c4994401819200a411280c7004e10040a68c988803032401482250d86100466f86d50126334c0488caf19ae09d40cc809519ba112c0478c7900ce031c05e80850f8a0ef498d90872116037c0e88cbc8f8b0f348c988e4880302446578199012a) (q (ReplayFast.packedGroup 6 0x77c01b868b004e00640b381330802201439a818b026e026442141378802142c38e8037030e04da0efc0e3006e077c291830d0b3e177442d887702ce092409288b7030f1a2c0e081868493038c291830d03be00dc2cf85dd10ee059c42d824b0d16092480681c10f1236d419a82f70612221a2cfc86f0b3e316c01b868b01c6077c291830d100a1cd44279021038209222cfc505006d148e07181df049600dc6aa859f049217bc2ee886f0a46213a2f7c85b0a4621da2f4c8770bde36ca2cfc03711f217744774523838202146d980850192031c0478091024e36bc17e8d5b22a60caa071d12101c5143e4338137916622a445285211119038e2cf80e30a1e04dc01b868b0f221fa445988a9114a22b46d3888c826f092c2cf80e30a1e00dc34585e90f221fa432e81370a451976049809111ce2244421865d02ce07047174137811e024404c81370d9a215c44d81c102ce354a09bc08f0126211c09b81c11ac91b3604c8095011e369c1ff883b038235ba2f4c86d10ca21bc43588750ada0ffc1268e448a47025404888ff112e213c48e816703820ffc71c4521849a148a287c0370d1602540498e411c62180429086070d2640c401b850f0ba6225c18788ac8a1f226418788b081c7038c38e859f0496143c2f4886b10ea0ffc04980950e3a21d4432824d006e1a2c05e801928d2020c4348ced100a0f8c1ee8f808bd3092c04a808f0bd2197404c86cd1076226c1ff8d6f03822232366c24b011e02440b3824d1aa6215c0e088b28cbb224412688e88bd3024c04885231122210c0b38e2f03822292291c095011e024c04880991b02355c1ff81671135143e0478093108e21b44738099026e35940e088a881c71c741258027003204cc071886d026e36ca071c24b0b3e00640138133018e025404980e3106a2194435887507fe09346e78e75029e381c77f82f70299038e125808f012236cc287852301c623d4474889b024e02640b38d2e8b3f0254047843b006e45b424688408a4700dc049884710860ffc42b871d0a45143e04a808f012245642878e39030a3582291c84f1c62174c42a4521806e24dc2e989248a1f0254047809122b236ea282c84f09f623ba200c38528690c3601b89050bba23fa185c2952821092e06380bd03a1092601b88ad0bba22da0efc037112e177444e41d39b8e4082086ce35246900de7f480371c5902166aa8027003204ca01bcfe910f2142c7f4885f006e245406580c7017a02440e181d303be24ec04289430aa214ac0868e3a83bf3fa442f8037122a070c06380bd03a6024c048810d0fda38ba086c167113d02167f4871d2212248c49f85d1126618d443d4041849a22fa01bcfe9006e01048b688eb012638c449d889f049a021448383ff24fa227c45d80c9018e0254049894306560c3c7844085812236aa020c0c9018e0104042832a81bb1a3482240859b7a241c44f80371e6624ec45d893f019202f40498091053a0a541268e4302ce21e2020c0371e6622ec44f835f127624fc06580c9012a02444a186490c160c3c6348f7f1caa407c30580910d9a14346d58906806f032c0648933008200dc49f85d112461c7449d86470c1243e44a188890192031c45d832d06264874634901e806f0104444803700560064014802723d6025404980850e3a442430089231286181c346939d117502168b688eb092e22240488dab120e24cc06580c9018e025449d83ff11761d544a1832d0c9a0c4c3098f7e808324cc01b80cb00560064014802723d6032405e8093113e22ec020893f053a0a542e889230e3a24ec323824d0c123bea020c2a7113e02446d5890712660254049916d092e0104491868d010a442430089430c0e1a641879030810b23ac04a808f005600640498029127616141ff824d1b023c748e68427072a3c4a020c49701961c743aa90d6806f043435288bb021a0bdc124804100e20324063809501261a9444f8933006e0c1c1958085122a0374491868d0ba2175449f88e51c8224ec126852103be07e4113917f11d6100490641df848a0a4c43c81c724d503760208249021a1a940428915113e0bdc4998071018e02f404985870e3a081449d8245049a0a4c282887903ae1f9432781c70bd20f4473940858082092408686a5113e0bdc499807101ba1c74102893b048a0934149850510f21f948b6809911d500de08682490d4a24cc44f80cb0192024c01b808512860c3c06e871d12761934126859e81bb0924499804100e2248c2e885d5127e53b4472408586be00de08686a5122a031c05e885f03b20724020810d0d4a227c049809103be0c34187830b1286454c483824b0a1e00dc1e88e7305fa38da01bc03701ba02140488f5321f61be438283fd0896026c0b38e368a1f025404980911cea0bf471c424b811e024c0488d5305fa35920efc095011e3a2c7448d6907a24c6c01b91251ea5043612480c9018e00a41128325021a227c446889905f23f6c450865d294504360868fe91175043612480c9005208946d88041018e02f4048832504963fa444482a106121a74287852310be1b9408681df0b5a250c70a81551d120d7c0ec46e5808201c406380bd011e081415f89230ba2175449f88e529da07646e088788a47222434e80c9018e0c941248029044a36c40208071012a024412086e5040a248c346856b2282) (ReplayFast.packedGroup 6 0x42e264cc2d91a7532560459072990f34dc74e8d2e98e332046384c858b62114c84390a30746320e009812a990303bc13d83cb1f2d31fe69f8c7d885e4c9a63dc06901fa31e679f8acd806e35223f0c0a90b4e3e743a687850bce17ac2f68d43159a3fe22f3c3070ca6169c01b826d1b121864229844908aa1b0c6a08d451a8e01bc0db85e703c234dc1448c91226234c46378c7904260cb6162832c8bcf194c2d3826d189e44fc3a687e12046179a63cd0650dee31de0b090ea98eb194c2d3826d18b6022c0058d37227e0a243a682570f0a17ac30d4c5b84da207c90f81e11a661fb69188d368e5f169c39787ec959b063c05b8acd08d631cc7778d310322065c62d4c7388be01bc32985a704da3b2c69b8f9d0e9a419412d87850dee34cc30d85eb256610bc69f8c5f18e331bc601c2371a752b3605b8d45062a35046018c71159a34f2638c1a30336316e6a3851b1a5d300e1a7845f0ca63f5420e841f0bd611ec6c48bdb8f961ec2566cd45062a35045668d2f0332067459ccd2d15f3137c6a34acd8a36351c0d08d2d1c0234ea530cd31020a065479f8d3c8e5f0004005872e937f02342218798936f137c69647df9a5a3d1c8874315936e0c5474f44b1866234f218ac5a5079209c432a80ef088a019c62789bf07461e7484387df0f961ebc2f285e70962187c23e936b103620b43f18da321160c542978fc4937f195413880ef0b4a0f242228067001a0e9c3ce90870fbe1f2c3d7908b0bce187c23e83150a5e425a4dbc5a5079211143b09087074d255e4ab8995845234ea4abcd490b4a4fcc699494b879a352249cc6d5065d24b60c7892d1a6245d408c8d2f033634f449bd0ff01860c92496c191280e34ba494c12b1a811fbe13e84490776137c2ce8d470d8a068c30f90770f921fba492c0370ca2194c6a28d390506200a48ec5b1067a114c1d4457181b2377c2b8845b0cd1240e14d866b01fa0912452d3310707265499d850309fa26c2020c8a5070606dc0d48fe90082125c2b248a587061704147846710a60eec0188353044a180c191864c80830e0c06385c1051e119c03683ab00820c8c32688a50d0612ec25f86031faa240410c80329203123447cc37d00fe0fe2452c383036e21d402048578d921a4c9ec4041870606dc0d988f90d52010425984e880830eac2338383035e06dc47c8625212217041478edb03e207bc016801d0c8a4aa425d8041045a2292020c5c1051e3b6c0f8801d0c8a0e0c183917f0b2a215c2e086070732082c02089031201010602088ff12372fb427a8c1a91ff13ec2808bda8083010427d933911fe4be2020c041120b2bdc27a8afe808324140208bfa920b13d46128c031be22f0a481c68d1206278c4be915712d1240e346890312be4b544e3490389e626dc4b8915712b924064e289b309e6275247fd2b525d2224a47cc327070523d64a4894b09e6254a479d2691699239e47388e911de32a49ab48efa4062c341848abc91d32ad45a78309160d239e9ae88ad195222de45b8a6f062e2b3a45bc313061e2982456d20306260c3c531488589ae13748134867913617bc43284f509f630aa432c8b3279e2642350c64504890e0e14785c110ce0d3c4298467296e19342fa83831fd21a843b784b31faa4fdc4988e690a96147c1ad83e91f9e0af40d281ad0abe22b44428c9f249e22cc432831312d9221645888851d0a155474148b38e0a25aa458ccc102b237da456ce8d110a22a664f8e7c910b27144e68ca9138d1a8614785c10d42007411282f702960a9c72b46a1851e1704433834f08ce52dc32685f5018e01b49f088851db6191401686a1114b04cc161489da6ba4d5a44dd35d1133226418786e506264cd244ccacb09e629b444bc3171599224e2b5947091232ce45a284f316b91a862e0828f00da119c43394b70c9a17d41a788530706221432280c727c23b6c0168fe90c0e08c4116912b0cd645fc7e78fd5296639b42a586890d22138c09981d50372058c0ea86a1111a224444989e913be275c96a896a912721946b893d690cb0c5c38246a18d422192448c95712ea25dc96a897c911b05640af81611b5122161a780c727c2052c9fb941327ca135ca59929103aa05ec0dc4383818e01b42ca8593070619141148884910f138c3444885829621de9ee8e5690eb052c439c6b109d121be4378d591b7d21be1988d591ba121b64368de9084a3512436c4270842350a435c2fd049d210e07491911085219e2e0828f08ce52dc32686030d0a07c4112814b05ee395a432ccf1198e33a465f8ce71936338c2c4833102ae262242bc03103e216541ca48559d2630ba421c42128d51fb613d87988fcf06bc09147e586920e4a3c3c62328b51c16a0c89588dcb0c3c1898a5e8d9b03f4a20465d86264fc22f7ca9d15f20c2459c45e9838244722cfd40d0c521992186c0fb009e020a125c8f3071909260e3902083bf12cc98341378d160822071c78d218d0216150830921d900de09b81df01c600dc1248085061a24142eb922f120109260ef859f0e3a038c1258248826f04dc2cfc1df01c600dc44e85d7231a226209bc24b026e077c38e80e3049300dc2f485d7231a0922291c24d08030a543c3424990e6459c494413781c604dc43b813703be00dc01380190bc6175c1248132861b08140ef424990d251244394137824a)))) (q (q (ReplayFast.packedGroup 6 0x34b418c8d3082df354c637818f01aa034c6278ca71a62055c6968d3b035a08c411c82371a5e34d46a48d391a660224032827903ba03ac664881f02de096c869873f0eba16742d585a1058e34dc3d088250c9e195c2e888050c8e33343ff81fb0f5217ac6a18343008e10b42014d59834e34c469d816118de06b46978089036a351c0c784551a9208c411c82371a6a34e469985a725f9355e3e4879a9aa73d1c0d381611a6134a63738c6e9a17347469c43199a3a0c62639c46f1a5d0c666948d4b18de039469e818f01aa034c69c826f0662353c1628d0b20fe1b0c3c1876506320a5c327870b0c9634dc2e082fd1a82521c6978c730362351a6a7cc6f01ca2654699803b04b634dc0f687290c1e09546a0859d0bf233d46a14d2998de039469e8d1d1a72194c4128761132a427c690d0e91a6534761168d3a9a1703941989155063931ce072818f07a21144386826f044e34e24dfc653052d1f86037803701b23b2c134828d050634dc69a8d3901160784685913f01ce47d43a687e10f0a0f8c6c48d450bda31cc6a1452f84f61104232845908be187c6a38d451a860f8c07489bf0a5e11f2674c2771a9609ac69c8ced19d1330e1e880b9015609a41a08d1d0b3a1914699803b198534760558cf500763352689c26f04fa34e46a5810308ba444a188c475039e0c441044cf181fe3baa2f2cd3f067a1792652c22f194a34e2653c5a90dcf08c469d45a99a3a34d46a4803701f201a46908d3f07b21b9c6a2845d0b52350419e8ca71a6e470c1458d3d19223bac6a38d2d08a20b248344ca79a6a35242d48d410b5a348469f83d921063e722d4c6e71a8a0fac2d446e79a3a34d46a4803701f201a46538d4108ce344c69b827303c234a406c8eeb035206946968d3d1a5e1b9c1648cf1105617ac2ce86c30c9934a668e82851a7234966018cfe8b5334d468e8d131a6e03e40268d331a7608e42d44d1d9a3a34860278d4901f2020c7e483e91a8a329c6a04d1d9a9234d46a58d3f1a420f646018d1c9a4335243298cb09a3b34cc298947886370c6c0a04d19877a0f741dd83471a7d344e23380f900d2024c8e1828b1a7a03647758279034a34b469782c90c221c9482392430ef9342e01b85ad0b4e35048c18d4a99ef0bf40b847ef9a96195422480ef0b3a09a406b83b30fde34b4031819f1a0a34d414385bb1a6e43343e5861b0c3e17b43628d431a8e33dc7644d05833e018c1648d032116426c851800f0429340e004800b1f4931c614682891a6a34dc6388cff84b634ca3f7c3b70fdd33e604581e123e933de29e8e6919e71c244524cf1842a1c8c3084bdf8caa440230acd4b08a611542278d411a8e350ca6183b31ff238ac29e85490e122df430a8bdf175a30942788bfa99df34b41728d3c99db031406080c3017a33b46378ccb0b5133b62e08d411a92036c01d83d100ee1bdc2d481031a8a33b422284491a8217046a54ced8206351401d859d19da3b8c6a04ced81fe34c406d8061011617046a582771f7a1f3c696819715f133ae0818d45088a111c57c8d4099d303ec637803b01fe34c40818d4501b6030c0c9815519d234d46768ceb044a0b14039905321bd33b606d80fb18de040c6a280ff1a6233a469a8155032600ec0618cef1a8233b411282c523ee01ca677c0ff1a6203ec63781031a8a036c3a84ced81b603ec63781031a8a03fc6988ce91a6a00c40aa819300c203141dd83bd110a526c6a3855b0dee427c83787c3198e050429c8d3d058a1b0c81a4ceb888a111c6a088851a8d33a60458155032609cc2578fbd24560b1422384491a7a351c8838d4a99cf0554672c14d1a591ba60d0819d032e34b469786e91a61338e146802d023e338c34493e50d5a0892671c02d051a16e464c822499c31e5464c87290c1e35042ce83a707a2352266fc3e501ce1bdc3d590eb02c234c477784470aaa32b266ec44721e9336e1de80db1a8a3bbc07e8d3118ee31ba369c177036e0a2419786d3292d31560378c5499ab34ec1148d3298ab31540bb8465036e33547654cd98bd6095266ac09320e2495474e801b005e15ec9e54c55a80200bc838433b81fa0cec6a0845919aa315466bc5a71a91335603487491fe2050409e82c91d8a34ec69e8091046e06bc7658d3301b234dc14185a898ab47c43becc031a6500460088013027a1c8c89f433b8efa09ec2d8845319a6429448e83a91a8634fc19d842f009e3152669c79b0f3a3fc4823813d19a3003c89f477d877a0fac1f68d411a7e0cf4229891d0efa1e6c007917c999f1ebc3d5907927e9332e03480fb01b133260ca826f0f9d331e04582752115331613682731a72446c69b4cc1a2223a9a65fcd3b05ba34b265ec3c91a9132ee2d68d48996f03e47778c6f078e00ec6594cb58892352a659c0e900ed329e01b80f9078e01a42228067196600341a08d43196a329c2318cb70b5a34d414780d9031e06ac0d48d471a7a15546e28cb0996f0f1c22283a6996732cc65acd4b062a32c2659c3c7088a0e84653c03701f20f1c03484450f3a421c82387af196632bc69c8ca7195932ce84387af078e11142348d470aaa32b4658cd39195f08e469d4cad81de195c23e4ca78aaa351c0d580d904d20a2c1478d371a6a07842d6913e994b0c546a44ca185ba34ea2f2c5a51a7e14c41e18ea125d6179264dc5a50bda) (ReplayFast.packedGroup 6 0x329c6988d2d03260cea058c16f18de02c41de81fb1a8a0304041804f1a7e0f546a4416f816207ec6a280ed87c63522058c1fb1a8a03a405884471a8e03b46b28c6e81db0c6469a81fb1a8a02c42238d47036e34f40da8d2d059206ac69881b11d8a03a42ad8157067a4302058c1fb1a8a03a418c8d35031e08340768d31016205bc69e81b3035e06dc6968ec51a8e15640ab8eb9027a09ec39387b90f9a1424283907725ee1a4c194416f83f63514074820d049631bc05880ed1a620c6469a8065031e09e489d873d035a34b40da8d470ab20cf40b781ce867b0cc465841ad863234d40fd8d4501d202c40c78279227102c60fd8d4501d20c6469a8089016234bc0d681af1a5a341469e424b81da34c40fd8d4501d20c6469a824b011200040048d2f035a06bc6968d3d02aa45340e5424b81da34c40fd8d4501d2083418c8d35031e313c6b287991a8e09e413685591a7a35bc87586fd0e7a08240e740ed83f63514074820d063234d40c785a9034a06a46378d2f1a7a022413c879881d303a40768342841b16741258d4103f6351418c8d3501aa034c1068c6f194e34c429883e91a9234fc2d3855b1a960cf41258d4103f6351418c8d3500ca063c1b5853722761f3c3e487ab08f2107c7ea850b0a9614cc6a34537849635041a783191a6a09e41398d3d1a6e06bc0db8e1886d707ec6a283191a6a01940c780d31a8621b419f84790f5e1eb43d587930f421f3c1b5840304e634cc2f58da51a6d14c61258d4101aa03041dd801f0105083629883191a6a09e41068d3d1ade35c42d045319aa6352437d800119910cf6045808d011234dc6a18d2f0bf206bca5b864c84970c6469a824b1a5a06cc69e827903f635140d38d3101da0cf463783cb088a1b842d88d4b03f635141258d2d034e34c40768445035a34bc044818f063234d403281b31a7a09e43e787ab036a351c2ac833d18de0f2c23c841f19ba193c89d87c901aa034c2ce864b0d8614dc285850d1a8643ec8f1803d1a7d0cf618c8d3500ca07ec6a2824b1a5a069c69880ed088a06b46978089031e06cc69e82792116421c060833d0106013c69f83bf1e510cf60fd8d45088a092c69681ad1a5e02240c783191a6a01940d38d3101da06cc69e827922761f248459087036a351c06a80d3077a33743279077074e4284361859d0c96352a0b7c16f1ab2352a125c1fb1a8a092c69880ed088a0c6469a8065031e14c469e81af1a5e02242d5833d2116421c65e83a6867b0c6469a826d1a7207ec6a2824b1a6211140768751067916ae18c8cbb1a6914c60fd8d45049634c422280ed063234d413c8cbb1a09092e0fd8d45088a0c6469a85a9034a06a46378d2f1a7a03a440841fb83f634e4125833d995e31ba0fdcd49049631bc6538d31063234d40c7826d01d607ec1de83eb07da350469f85ad067a51dc8d1886a83f703040fd948f063234d46a4824b18de034c7e48083009a14c42cd801d003e34cc2d5825b1a6e095421e85f90bf6352c9db8653185916ae2ce85ad0e7d07ee1258c6f194e34c407583191a6a09b46a48065031e03043278c031a6607ec0ee8fc9010614c42cd801f11a6266c2d587610eba428c3e7913f10d6167439fcfcb1a8116ae69880eb063234d413682970382287a0fdc24b18de3f246a48531063234d469981dd049631bc1368d49018234fc02383c31a82020c00f8fcb0b3a44fc3a2874103f50e767f887fa8497352418c8d350496039469881a7034a06a46968d2f1a7a0b246a985ab073a1c947f88005208e1bf439f859d293d1d3e33084a684971d3c18c8d35031e092c6a085ad07a251dc13c8d3d1ade35846b8d05321d5092e6a9824a9adf06a40d98d3102aa34b2125c24b1a8602343a786fb863234d46b28d4707ca43ac37b909f20de42046b08d3c84970c6469a874f031e092c1de83e71a7e00f41ee8d4b199209cc1368d371a7217e41d986fa9993354c18c8d3500ca063c81c80891a5e06b40d78cc887bb09ec397424b869e0c6469a80d501a6214c7fb859d049634fc01e83dd00ee1bdc8328f9d1a6e35ac7fc84bb288935ae2bd85f90b8d092e429842f256638ac2bd824a8e9f035406080ad1ad6352c6b28d4708a211346a08d43069e1d3c1de83dd10a634fc217935b2886128a3a7cd6b1a9602b46b28d4708a235043a786f71aa643aa6b2c3191a6a063c0da81b7035634b46b28d3c9ad702b405c83191a6a063c22a8d47036a06dc664c7df1a7921ae05c83191a6a16b422882131a8e06d40db8d2d059234f23a7d06f0e9e02b418c8d35031e332469e886b1a8e06d40d58d2d1acb47546984cc9835206cc0d78d311a5a3b143fd486b815a02e418c8d35031e0354293844d1a860d3c3ef81ad1a5e424470c85eb1a6e078443543199a52354c685831918e703ac07383439a62329c63743199992063c0698d3b046208a46378d491a66018463983430dfe351c3b28d651a7a09bc8478d43063234b40d38d310662096c4df8d371a9607b48ed43199a7608c46b28d490686351c664906f063234c40d28ec500bd3596664906f1ac3063c0d981af1a5a3b1409e4cc98dee31cc69449bf84e226fa639cd491a16039c862473f80e601e407483dd07a2351469f8fcf1a8116ae0d381a51a5a1d7c69745a1835206cc0d78d3118e634b2216cc991a790d0e0da81b70356)) (q (ReplayFast.packedGroup 6 0x2c406c8763052e1e048358107005a313c05382550c9a34dc36186cf05fa0c7c344817105960b1c88140a780ca17ac27086890bee029a443c7990f5a0464697808904ea066c13e8d3500ca00bc08d811d004e008405880d90ec61c4c3d2829720d6041c0168d47110e350c28691dd05fa34dc12a85f70bd61a24203834109c63502443cd2f10d621b628f841c90d701942f585f9014f029c69b47638ec6351c228844d1a82350c2d4c5a9110d1d8e26f8d41088a35143b1844b1a851d8e469849523a6138434442978f321eb408c8d2f033609f469a80650112047408d8275005e008401380b10dfa44ec22080d910da351c14b84450c9f137c6a04297805e046c08e87990dfa0464697819b011209d413e8d3500ca1eb489d8027004202c422080d910da351c3b18749005a351477791331a6234e419882970c9e21ac6a0844b1a86234c2ce8f9d23b634da469c6470c9617d4367868890db111c2288d4110d7319c66d91e88f5b008401380b101b603a406c845d1a891e6608c8d2f04fa34d401080270162352c3cc80db01d203646a2845908b6115c6a08d471a8614343d648118bd6095469b47ada14a355c40b47999a960464697819b04fa34d4032808904ea1e643cb913b21161f2484387ad1a8216c43dcd47307511eb608c8d2f033600bc01080270162137c6a386c5102e41dc285850d1a8a350c294847f1fa91e66356859d1a960464697819b04fa34d408e811b04ea00b4344857b04aa34dc64a87978236046422a84531a8e3fec6a0427d994209f23a0c453194a31bc1e590890b7716946a4427d823a046c016822504fa3504174c5bb0b861a2213ec11d023600b411287511a96167408c8d2f04ea0ba43738c6f04fa114c01680e91a8a115c22d8d431a8e35241a0850d07a20e8c64d87971a6e1e84216ccd9080d09f6373827d18dd0ba608e811b005a08943a88d4b0042009c05880d905d231bc65280fd1a890ba601380210162036406d811d023600b411281191a5e09d413ec7511a96114c2ce80891a920f44496908884eb00b4134874104fa352c216822504ea34b408d811d0ea109d60138269004202c4174827d1a9600b43a0842d044a18dc06c8d490c46167413a8d41017202d408387990f5a31bc1e8813d02aa0e9c69d8d310f3e08a43808cb71a651eb66538231045e03f40408d311a723514a3f8657079226823ccc02704d2008405882e904fa352c0168741085a089431b80d91a92167413a8d41017202ac3938ff10f3e1bf43cc83c9074d1e666a28eef01fa34c4637815507a243aa216c7411a3a34e4137842c84eb0ba43a082751a861e4c13e8d4a8f2700b476d85f527a509f63c9874084eb1d043cc842d055e0ba413e82751a9634dc2fb93e48f57008401380fd22691e661fd82e90e8209a401682251db63132174c74105d2352c3c9c2711a151426284814285d31d041348107005a1e4c22e846708d2118c6a28d411a8e350c3cc8225058a32f41748d2d241614267f9931a85d300b43a082690f32089408e82e905ca34f4a2385088f331e4c31f859d08c6350c2348d4708ce35043a08269020e00b405882551a6e09d469e832f222a0b146318d2c8f271d041348021004e00b405880d904aa34dc1358d390efe33b466a477f8536191a3a8c5b928351d0669a82791a7a09cc69b802d0e711cfe13d8d4b0162117466246fb8da217dc34445ab8dae19f42fe45a988c617d484845a181623d1c0b08d3b1a620b6c49b4537834624b416d8d3c8a5f169c13d913f0e9a1ecc3c2852e8a631124229844f1a8a35046a1809510050c763618d3103260b1406d80bd1a7202c40388155020a34ec16c8d3d1a260cc418e877f213e08a4690450984ea34da283c19f00c603a437b80090f9e09e41378d0b1a6912c62ce85c10fe63502253c03b08f3089c69943cd889209f4845436b8f9a1e7c69f833b23e6350219dc3bd0ab603a40968d47088e065c23c841f06763f52096c3bd0ab635246568449025a352a1a1c0e908d6350c436844308f104b60dd846b00de0a4c6a480370686298409643439a9200dc03783431a7a020479f43438cae156c0748331104a1d8c39e9233136d04b60dd846b052631bc08281611e7e12c4096433d88ce02c41428acd19950cee285853286530a14857431b81ca058403a43198c0e0e642e4420d81fa116c0b78d41194e34c403480b11a9200dc1e680d9195e34e4075820d18f60a3c1458d3d1a6a34dc0ca83310b5a3e743a490a30e7a1d840e7947d0aa6193c253420d9a7201a407e80b1041a4ef4125c22b290908366a48d411a9616942e4899c82df35240b7834f068e34fc1068d45087221b41ea8992841b05bc00f81fb81fa020a0b7c465194e34c403480b12802137c696816f1a6a17046a58d49006e07ec0db8d4501fa518a0dbc449036d07ee058826904e208320dbc19300c603a42ad865107be333c23e416f9a9206dc0b78d4508ca329c69880b1006e07ec134826d041b332c69c41fba802167426f8d2d032606b469e80e9192a416c69b8c551a5d06de0b78d45194e34c426f8d2d032650042ce80b1017211246a581ad1a7a1b54148832d063506b61648e6b293d05be6538d3108ca137c69681932802167403480b101fa05bc6a58c7b1a9234f401b82c901b2050414587251a6e063e8238f9a82df) (q (ReplayFast.packedGroup 6 0x426c0448d031a5e34d408f82e88597029c1de82cb1fe21bf41968c6f063234d408e8d391e8e0f7663990ea86d70f9c7a38d4921ca34fa08ec027016205c41409113100614c408e8d4486330cb463782cb1fe21bf43929047077a09d418f83191a7202b40b8432d85961c9c3d983bd194e0fac1f48d311a8a34fc2ad834306d634e40b8833d19690c661de8275063201da18fc9170633001410742cb814e34b416581931a62329c637813f814e34b40838f47027d0b2e0538d2d020e050a163cca704fb055c6984171814e34b40318275020e00bc0b8828505020a0c13f8d4b1a6a34f469b819f0116438c84580e91a8a09f46a485a71f36411c1f5872518de3d1c0e5427d87761674606824b8e463e6a0b8c0a71a5a09d40838021004e02c406c88031996036c07f8d4518de34c40aa8193027641d47f880010dfa03b403a412b9a3a34d208ec4431a96350c2e087930efd046611282c50c21039e164820e814f09d4083802f0232046c08e8d2f0112029c073812b1a960a14148828b051e34e469e8d371a6a31cc17e806502e2350426f8d470b52350c8ee844d20bd05c6053812b1a960a3c69a828b1a6e078413a8171197644fa0b8c0a70256352c1478d3500ca046469782911a7a0a2c69b82fd03c20a1469c8c7301ce035c0448275020e00bc3a290a3211a418c845824f02e2112c2f5824a8257029c0958d3904fe0a0469b8d3504fa1d14163859d1f390b1e13e8745014e04ac69c82811a6a09fc69b81e11252029c0958d39050234d408c8d2f050634f413f8d3705fa046c3038ffb1b2e351c6a486c50b4e2c3213ec1191a5e029c0958d39050634f413f8d3705fa0a0469a81e101ce035c13a8107005e4234831824f02e217ac2f6824b8a1610746a1412b84fa35040958d35049631bc03081191a5e029c63980e701ae030c0448275005e02c410f87970776422c1de909f21d60584163427d825634d41258c6f00c2046469780a7051a34f463980e70186022413a80b108a61c443b2827d06620b1e0e88d3084fb31cc4df8d488497029c0958d35050e092a095cc7301ce046469780890256351c22a827d18de335c639921f0ef909f6073819d037f0f946a4419d87ba3522095c79700ca31cc07380a7023234bc04482750e221d94823812b1a7a06746378ca71a6220943298d48833b039c03281191a5e022413a908b09be35041e78c8482570a2469b81e10256193a073c0a70186046469782750042009c054819d0322066c6a38d311a7a3cfc653828d1a9631bc69a84df1a820f3c7cb40a7823234bc1638d41014e067457c40a7804e008405880e701b20b2c6988eef037e352c6788d390892036c0538d3d04fa34d408c8d2f01120c6462d42cb837e352c3cb81191a5e064418c81bf1a96009c01080b101ce036406d827d1a6a01940448275005a1c443e582cb192a20443104319837e352c13e8cd71a690b2e08c8d2f032209f469a81bf1a961b0c66b827d1a6a0464697808904ea009c01080b101ce036406d80a71a7a0cb481e42c7837e352c01380210162039c06c80db04fa34d408c8d2f011209d42d88453058e34c40c88d790f710b1e06d8ca71dde0a5e1e38f9718dd06fe05880a71a7a06fc0a4832e837f009c01080b101ce036406d80a71a7a09f469a8065023234bc044811d023609d401786c30da21b543448d47033a06fc6a1844d0a1a44ec3e4853a837f17d443640e784fa34d407382971a6e078422081191a5e022413a81bf1a8211942338d471a96067466b881e837f06fc6a2827d1a6a039c14b8d370882019408c8d2f011209d41638d4b08d2118c6a38d43033a32f489442c783c2110408c8d2f04ea006c09585b10e9a32543cf819d0596351c1a084611a8506fe07382971a6e110406280a71a7a09f469a81191a5e09d401384590422116c6a08d4b1a8e16c40ce8c9481cf09f469a81191a5e047407487ad1a8a352c22c845b08ae35046a385251a8616c428681bf18de039c0728d391a620f3c18c8b83090a3f720dfcd2f01d2351422b8d4308b6351c28684591a9617246538d311a6a03a46a284591a8216c451a81bf13810a5e0538d3d052e34ec16d892c852f110413e8d3500ca0464697808904ea006c388908b0e26411c84387a5052e352c163845f08ae35046a285b119060b2e22080c507461fcc1de808318dd0b1e08c8d2f011209d4220827d1a6a019438987a5052e029c69e802d04aa350c6a58441011209d403287130f4a422c84f90870e221f2c2f58e17058e14346a3846508b635046a285b10682186c1d1847308050b1e220802f0036101c2028341067e107c6a08d3f07220ef41f48c6f0b4243aa14bc441005a119c23484631a82351c6a1850d068210b2053c27d1a6a019408c8d2f011209d4083802d03361e643d6829720d6029c220846708d2118c3898d411a8e350c3d2850d23ba0d0417e8811080d029e14b906b0f321eb408c8d2f04fa34d408e811b005a029c2ce8c671a820b2c1638d368597066c13a8107005e078417e8c951f3a05c422587450a16350c846841d0bd6093a163c2550bee4c1a053c027004202c406c829720d61e643d681191a5e066c13e8d35023a046c083802f005a1d8c44380a71a8621ac12a8feb1a6e142c67b40a7805e1e6444387ad023234bc0cd827d1a6a046c08e80270042) (ReplayFast.packedGroup 6 0xa1413f81431a9634dc38f87a10459018e0db82871a6e022c13a82811a7231cc0538d2d00c60a3469e819f211641e408382151a623ae43fd947f046231ba116c11d1a5e00146a0850b0a3620646a14215994e31bc0db82811a7231cc0538d2d051a34f40cf82871a6e022c13a81071e8e3ae20dbc0751a8e04746978121023e029c6968275020e00b409f81b71a961d4418c8225058a426c0cf8ce31a7906de0db821518de00144ab8d40842b00146528d40836f01d46a3813f014e34b4010802701623514648845b1a6203640c980fd18de055403a8d47023a34bc0028d41014e34b413a81071d721c3404683c51a8634fc28d8fc6827f008401380b101b603a406c845b1a8901d60db8d3500ea31cc6854075823a34bc293813f00ea0b1401681b71a6a0a341128121023e1d441168d370116352c2ce80a71a5a06840028d4100c609d408380211d721c4c3a0879f1a8a0e9c40482151a8651fc83d8d30845b473c6cd4075836e34d409f828d014e34b40d080051a8204746978121023e09d4083802d24161c9c3cf80752136022c046800d1a6e350c1d4859d0e8608942fd82e70d1101d60028d410f5a01d209fc1b71a6a00146a08021004e02c409f822d01b603a46398d451a720ca414080759a9616ec03a422d9a7a08b40028d41020e029c696813f24161c9c3cf9079036e34d40d0811d1a5e047c0318275005a426c663800d1a6e0ea4143859d1cae0892116c13f000a350408380a71a5a482c393879f036e34d40d08275045a085469c83a118e6003484d413f836e34d40538d2d034200146a08275058a347469c8d3b18e608c4114821518de34cc01d80770e0204fc87d879f0b3a48a210ac2311a920f4463741b7842a34e40028d410676352c2d8824b014e34b405881b7065a01d2125c0a71a5a041c13f82831a6e34f4164824b24150cee10a8d39014e34b40d08275020e02c414287ad0632426c196c2c505920c9469e4319805a022c0468d3723b6350a163c5b102dd085663981b7814e34b40d080051a8209d40b8ccbb02df35e4a3a83a8823b029c0b19427000a514a03ac0051a82029c69681070042009c05880db01d203646a2845b08ae351c6318d42800b029c696806304ea001403a859d02de047469a85c11a9635240b88d2f0112066410a87110eca1f2c0db8d3d1a3a34e432989bf05730c4c30f41b7814e34b4031816f00ea047469a81711a5e066413a80891a9217046a5821f0b86167400282c50042009c0588925036d085603a811d1a6a087c01080270162036c07480d908b235120dbc32f0d861b5c30f84650f0a036406d871282e3047c09082e8823b05c463780750b3a001416280a71a5a0b240db8d3d0152066409c8d2f1d3a34dc7ce90650dee04720dbc07504ea05bc2ce80a71a5a00141648d3d036e0b140588324836f0a0c1448d391a6e31cc64a4171800a029c696821503f602c403a816f014e34b46538d31032605c43d58d4501d2167469d8239046e34e46998d49243e31d40448d4b1a5e16f42db900682e31674141821f051234e469a8d3718e633e20b7c17118de00140538d2d036e05bc10acd3d059207ee3738d3482df05c4637844100ea008401380b102de036476582910c2905be04080fd02de35142238d46836f05c46378ca71a62029c0ab8d2c82e3029c7a38171015a04720b8c0b7014e34b408382b8827b029c6968021004e02c40fd4075814e34b4083802f00ea0eec0db8d4507d631bc7a38171016e02b409e905306d505c60178075077606dc6a283eb18de0f9c69f803d014e3d1c1de8d2d020e05c46a381a11e7905c60db8d4500ea00140538d2d0042009c05881711a7207ee7a081031a7a444c1648d3482e300bc03a83bb036e35141f58c6f1a92029c6968021004e02c463981710326067c6988d3d1dde3cfc3f08d4a836f00bc03a83bb000a0b140538d2d0042009c0fd8d47036e31bc7a382150326067c0cc8d311a7a34bc82c8d390da60b1c69b42cb807a03a4421847b1a86107c89742c798de03a41de8c4f1a9243ac37f8765202252c210ac02f00ea029c0db8c6f1e8e03a41dd83bd1a5a041c8cb41b7805e01d41dd83bd014e34b413a8107194e0fa41638d311a9234fc0c9855b036e04f46a58727067a1ecc3e68d3906760d0a0fdc0e908d600bc03a83bb077a12fc0538d2d00c609d408385270342111c0b88c6f194e0b1c6988d4909d2159475c8ccf104e155c35186b90bae244a0b8c02f00ea0eec1de80a71a5a09d40838171027a3ae47f88001122105c60538f46827f09d43078d37011643ea03ac005058a029c6968275020e006c01680d7018a1104232845f08b2119c1128d471a8635146a58d350342023407482c91a7a3ae403a808321fe31bc0aa8d3080eb34b41de82c7033a31ba002c0a71a5a09d408380050882119422f84591a8e350c6a281a1011a03a484d400580360b2c0028d4500ea07ec637407580ea34e463980a71e8e04fc7f886fd023b43146a44075800a351401782cb0776008401380b102e2040c19491170c29001601782cb077616740538d2d04ea03a418c8d4704fa31bc196813f1e8e0f8469c87251fe2047482386fd1a6a01d4002821484fb329c13e816e865b029c09f8ff11e8e0f8437e83dc863303a401782cb0776167425f80a71a5a09d408381a1088e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35b2059cca71a62064c136806518e6352405983df02ae333c656418f994e156c69840679a96118c6a184691a8e32f41a0808d00ce03a422081ed1a6e09ac830813d0dd1046669c811903ca07b4a42411988be350c2328d4708ce352c6398005044a04f469483e3023104f60d081a319dd0466030808d04e211045ef90fb1ee200d41a38fee815b34741f0846500da01840588d3909be22146968f4707ba1bdc84f906f027a04646978091015a036209ec0e9051a0a1c1478d3d1a6e352c0cf808b079902b60568005016234e469d813d1e8e0b740a6413d845234cc0c78d2d05ba04f20c7c6f7031e34f41148d3320de067c09e8141858a05020c7c2291a660b6409ec60f290502b666a80ab8076036c03b40a983de0b8c112407984da31cc00280b1213e428c875831f027a3d1a038ccad1a91017e696819f0fbd00467a38d2d006e31cc69c80e91a8a02c4038817d100635041e880ad015202ac02f8d47226601b469a85ad0022334c1d1405f9e8e34b401b8c731a7203a46a280b100e205f44018d4107a202b402f813f074e01b42d68d3480bf0f443cd879f1fe21c0402f800300f105f66378c731a720a14140827f1a9634d469b85a71f3a1d343cf817d1a820f44850417d98de31cc69c82811a6a0a146a585a704fe34dc7ce87490f920a0c69e817d02df0014058814d09be0b146a386c5102e20ac285816e82fb34b47a38c731a720a0469a82831a7a0a146a585a7015206b209fc0b101b603a46a2803718e634e41948d4b100603646a08457027e0d046a1416fa05a34ba09fc3d11d41041e6a4803707ce34fc637806100de00140588d350e7e041c6a1813f1a96029c69c8c5f0dee41940b78d3d02fa34c4a548d371e6e0b1416491751a5905f66398061032a050c57c87de82df02c46a4803700de029c69c8c7308b20a44a1d80d91a62126c0a18d4707661c5a0a1c197211d04fe0838d4300de34d439f8c6f07ce34fc6a48037077a116423580b1089e04fc06c880301b63bbc121819d1a6206540c981911a7a34b47008d2e827f352469a85a7089e0cfc637803d0162030c3f08d3d027e34dc13f8d3918e6317c0ce86f7033e41946968213058a24b209fc0b103c23e742f6874520ca42343d086f7049e208c03c82fd0a163d1c0be8d2e820f01bc69a873f18de0f9c69f803d1a920ef405883fb020e352c2d3813f0186050c69c827f050634dc69e8f9d0e9241943e486f7063601dc69880a9015a380c0ec8d470aa61b1429c41439a9234d42d38c6f052631cc62f8653047e1bdc37f81f920ca1e3c3b28f9d227e084c4df8d3703c60a241338d3d0eb20c4c3f185f30c3104fe1f38d3f007a352401b83bd08b201bc23580b101b2200c23f80db1dde34e495980771a62194c2f586f70dfe1e3c3b285e7104a34f2083c34f00de352401b800501624e2c083413d858a053208ec0b11a9200dc03784551a96029c69c844d1a8602b41f38d3f007a0ef403b86fd0e7a1bdc05b943b08fe34c495981610aae17e40e78d370662468469e4107869e01bc05383e708b208fc02e828f0b8200cc06c847f03e207bc24d94b32552192a053c103065100866988c6f02aa02b405b80b9004201b469a80a71a7a441c1629054814f02b405b806d00eb48ac69a4021959a02c401082852265018e8838d3c804334c46378d390042055405680b7088202c406c80631a6a01d469e8331020e0b1418e80a70aa6368486081cf0c96000c39d85c1213e35041e7831a814f0b14698833118de008405b84410162154405386b1097634bc86f90270e4a1e0c7d98d3704aa17dc8e582d51a75041e63780211a9e3522053c441016215447028d43089635042e08885044a029c32540759a6231bc03180751a69029e734849b0d4a229203ac0b10daa008464c832e80c7008405887f524920b1449c8d3c80430a3c1488d35249234f2002c0b1004e008401780a71a5a00146a0811d1a5e047c09080630882114c228844b088a352c6a38d431a8a146c20e84150bea1a243678fcd1c0a34c4240848b051e0a1414881571a6a34e469e820d249231ba031c11d1a5e029c6968275020e008401380b100ea351c09e81431a960c6423480d900c63514777914901fa34c469c8c6f02aa20ca031c13d00ea351c09f80631a6a00146a080a71a5a09d40b78d31032605c20b7c0051a82018c69a83c7004e00840a18d4b00ea351c8208d39194e31bc65d916a828704f403a8d470042047469781431a7245246a280051a82018c69a85b1027e029c696827502de064c6988ca7052d050e0028d4100c634d42d880751a8e04f409f80a71a5a09d4010802702de064c6988ca7192231bc6408d44827b018c69a80051a82029c6968275036e04f410a8d4b0b62341469e8283051234e469b8c711f3a35143a6879f214a24746a18fc71a7d04f606b80631a6a01d46a380051a82029c6968107015203a46398d451a7204f4142827f0286352c69b87250b62063a10ac0631a6a029c6968275020e0a441458d3d1a6e067c1649126836f018c69a80751a8e047469780a71a5a09d4083851b1a8602340db82151a960a4469e819f221508560db811d1a5e01d46a3851b1a86142c0318d35000a35040538d2d04ea16c468290b91a7a17b41448d36836f035c03a8d47014e34b408380a901d231cc6a28d39027a) (ReplayFast.packedGroup 6 0x31bc030812b004a350422f8d43011a1c4c3e6813d1a8a119483b8d46835b00440338d3504da31cc0598c6f00c204ac0128d4108be350c04687130f9a11946a3908f0eba04f46a284671a96195436288250a7234c42a993c2834704f46a2812b004a350400880671a6a09b40598c6f18e60184058808b03c23254866908b0b3a436c3e5909f02fa34fc1a3818f10a647a41dd8d431a96035c2f686552076093c30e830f0e5634f20c7c0b318de00440338d35077a01e20bec03d07ae32ca09ec12b004a3504037801100ce34d413680b318de31cc03080b108b204f46a4803701b20a2c69b808b02fa422c64a909f0b3a317c7e78d3e82fb04f40128d4100de11640588d49006e0364148817c827b352409e8d43011a352c0128d4108b204ac00880671a6a09b40598c6f18e6018405886530b4e1f8469e817d22f2354481e83130eba26fa0becd3d02df067c0d18b38827b352c09580251a8200440338d3504da02cc6378c73027a34f40b78853077a352402f872f09be068c6a3416f8b3a019c0128d410022352c09e8d3d025634d413680b318de31cc6828d2d09be351c0d18d4907ca1cba09fc0050162053416b8d3a827b00946a08459025602cc63780b102731f846a4412b804a3504037801100ce34d413680b318de31cc05884410256017c7a38d3d1d9634dc09c8d45027a04fc6a58fcf1a7e00f403986f71a9241942d38f9c827304e46a3801100ce34d41368c73016631bc095805f1a7a00946a0806f0892110c6a58d43012a3cfa09fc0b1004a3504037813d088200440338d3504da31cc0598c6f0256017c69e8ecb0c2904f609c8d470022019c69a826d18e602cc637812b00be34f40128d4100de31e209cc01100ce34d41368c73016631bc095805f1a7a00946a0806f0162111c22a844d1a8a352c6a1829120f904ae0128d4100de02cc637801100ce34d400280b1029a0b1426d84df1a8e111c22a844d1a8a352c6a18d49159a0d3c83e83e5051634dc79b90650dee245c62f80351a7e4f7470f8fce804b04ac05b8024825b0b1400280b102723392095c0b318de004463980671a6a09b465d812d1a910096012806b027a112c0958d42827b00440338d3504da31cc0b8412b825635140598c6f016241f41e7801100ce34d413680b318de31cc7cb8d4b1a920a2c2d68d371f3a1d34832879f0dee0e940038916804b04ac6a2801100ce34d413680b318de31cc69680250b3a04f46a58d49006e0f4409684511a8e00842ae813f1a7a482479f413f8592527c3a490651fe21bdc6068003122d04f600880671a6a09b4639813c804b00440338d3504da31cc0128d4b027b114c16340259a5a04ac6a2801100ce34d413680b318de31cc14980b11a9216b41e886b922d6400c8008d431a8e00840128d371f3a419437b8f4721d50096a548ccd0bf2009446b917f26a104ae00880671a6a09b40598c6f18e60f2c2228cbb0dc1019e03382871a6e00444ca8cfe80cf01b405880671a8a41f46a1813d0256350209ec0671a8a01b40588459027904ae0338d4500da02c40958d4708b604f656680d88257019c6a2806d1a9200440598c6f016200dc06c845d1a9616941389003023304ac69d406780da004414980b318de02c46a4803707c6036409f81191a820c546a5806708d2118c1128d471a860b1409e8cbf0a124c6c001879f0e0203a209fcd49027e0ee46a0413f8b3a11040598c6f07c6004432b80b1062a352c23484631a8e350c88290870f5e32b4413855303b234c2095c537034234b2008c0111a7103a61e58cb2802300446a440a799ce34c2008c12b002200dc05885a70b5a352c6a08285230100460598c6f014e01ac036806f002234d46a083d11a7608cc69981dd007601dc37b879520ca44fc05c83a6814f029c6a58037016631bc058816f031e34d42e480e9222e036469b817d05063e7469e874920ca1f2437b813f01660f94637418f82de00dc0598c6f000a02c488983b91a8208841138d33031e0534008416f82de04aa0c7c0b318de0f4401d844105a505be0538d4b006e02cc63780b104f603a488b80d91a6e05f41418f9d1a7a1d2483287c90dee05bc6a08453025905be0598c6f1a3202cc637813fa1d605bc7a340e984f600dc0598c6f0162035c22080e9025a35044018d450ca214bc0f08d37206e0774699412d87a21b82074c0b318de00140588011027e1e748238dd50299029e01b80b318de02c405382851a8a0364074844108ce118c2348d411a86351c882808d0f3a421c8238cf5007634cc1138d3521023e743f68d3c816732c46018d49031e352c01b80690166351407e80b1025a116406c8d3303f635243298269194e34c42d381dd227e428c12d87611a6e20941448d3c831f352401b80690166351407e80b1031d06761648ce4825b02cc6a280fd1a9200dc03480b1025a352c0c7c45d01b20a2c6928d36825b35040598d451a92194c6018fc90bc902ce0fd8d490cae329c69880b31a5a063c0968d41033a1d9c3d983df104e2be20cecca71a6200144128d3d215234ea096c26d088a0f242d68cad0f5e421c8518e0a816709b46398d49194e34c40c980b31a8211141e4949c8167063c0598ca71a62064c13680651a92195c639803700d20f7c66e8d4704fa02040ce84491a963cfc0968d3d29121ec20cec26d00ca)) (q (ReplayFast.packedGroup 6 0x34d40038d2d016631bc0aa80210022041400980010016350406d80730012000c69f8fcf0b3a0e74758402599aa001c69680b318de05540108d390022036c87494830dfe1d9437b878f004234e4009800100163504008860f0e5216746a58d490ca6209469e90350e861b0c2f586188043004c00080b7000e34b400880db018602cc63780b1020603fc2988d451a62352c223800d02aa351c69a9107245634f2009c001058a004c69a80b7000e34b400880db016631bc7a3905480270b1405b80071a5a004406d80b318de2654699800d1dde34c40aa91f721d100360058d41016631bc22384491a8e352c2e080ac8017001c69680110166111422984511a8a3bbc002cd4b0042351a000c0130016001c69681991a5e00040029070801700040058d35004a003469c80071a5a004406d80b318de018481c8035000600f401d90751a7e34cc1628066804b022c69b800f83da1ce2005c0b318de01c469981dd0022036c00080750dee419410782c50016003c69c825b1a6e44fc0038d2d004a3a7490c81991a5d002e0388d3303ba01d437b9065041e000400880db016631bc030812d00161f3a03ac0711a6602cc637803b000e34b400880db00e601dc0aa8d3101da3bba038c007016631bc7a380708017022c044800b1a6e34bc371820e80e3003c69c8001000e34b400880c3016631bc058802500e206840c98d471a623bbc03a87010f6601e46a08c811a961b5419540798022001c69681931a623bbc0d08d47033234bc05f80bd016631bc00284d700f2023469f82cb0cae3522046c05b068e00cc26e81e880f300440038d2d032634c477780b307c231ba03ac011000e34b40c98d311dde036c0598c6f07c243aa038c00f1a72001c69680b3247e31ba012c0071a5a004406d80b318de022c04480af1a6e34bc3719054801f00040038d2d0022036c0598c6f01fe34c40c99055058a00340458089190d00360038d2d002203fc698819301b602cc6378061247900060038d2d0022036c0598c6f1a7a067c0008d3901fe34c40aa80751a16000600880db016631bc03080071a5a34f40cf80012116428c83c800d1a6a0b24073800f1819003601280071a5a34f40cf80b318de018400880db00021f3c37b80091a7e003401a803b1a66019e0f28011018602fc05e80b318de0014112859d00664fac1a38d431a82400c6a4400d804a001c6968d3d033e02cc63780610022036c00087cf0dee0014058903919ce34c403c8eee801302cc637803d001900060128d3d000e34b400880bf000a022c0468001001634dc6a180091a66079ca288d3f001a1bdc83280e7132a34d2006c01101b602cc6378005016205f40398eef014d002600480071a5a34f40068d350592399c3a48ff1181900360088d3d004a019c6988eef016631bc0458d37000e34b430781590b3a02cc637800d0012001c696819f0022036c87480710dee1bfc3ca878f0eca12c46a58d490ca60ae474f4067816631bc00480071a5a004406d81552279009669e802500ce34d203cc0b318de004406d80ed00ed01c609d905321d1019e03380891a5e0014058817480cf0b140038d2d033e004406d80b318de01843e7908b0dee41e4038806702fa34fa038c0071a5a00440598c6f000a02c47778d3108de05d46974067800e34b40cf80b318de004406d80bf017a001469d82d505be019c699803b01da43ea033c1e5198100960038d2d1a7a067c00880db016631bc9158013816631bc7a38007802202cc637800701fe34c40b080251a6a004c8328067058a3cdc69b87c30022001c07f8d310206351406d80b318de40dc69984af1cce33ac05a827b1a7a352c9f486d50d86351c2ac853880cf02c4002814c80271bdc008800701fe34c40818d4501b602cc63783e118ed001e00880b318de34e40038d4109be351c0098cdf1a91004e0598c6f037e001c6a084df1a8e02cc6378d39004a34d403c873b0f5e004c6a284470aaa01c2009c7c3000e350426f8d471a72009469a826d016631bc00880db018601840808d3102c2065c2ab8143039e350c69d83311a7a0b6c81a86c30a7214d422a811d0a16352c42986351ff1001e69c80251a6a09b400386f70f2a41944a58cbb227e004c1d24007800a02c40a680b318de34e40128d350022036c05f80bd000a0b1435880071a8e13641e780ab00ee34cc01e813f03d2330469f400784da02cc637801108a2019c0cb8d311dde0f1c074831f000e1c0c3a640678022036c0b84025800a02c4650814c802300946a0818f0022119408c8d46802305bc69e818f025600946a0806f016631bc05880111a5a06640d08d2f1a8e024479f81391a95004609e8d45025600946a080671a6a00440598c6f09be351c1f0855500f21ebc038416f831e00940b78d40831f04f46a2812b004a3504037801100ce34d413680b318de31cc00280b1034634dc0c78d3f007a0f5c0be90fb0dee023400590651a86083c22f82c51d96067469e418f834634dc049813d1a8a04ac0128d4100de00440338d3504da02cc6378c7300c202c41a3818f211602346a1845f1d96036469e828b1a961fbc0338d3519ae1ae20c7c1a31a6e024c09e8d45004a350403780110162063c0d683bb1d96036469e828b0fdd06b60d18d37016206b469e81b70d8637ea0dbc01100ce34d41368c730166) (q (ReplayFast.packedGroup 6 0x38922ded02f22c507860f083348b77025c0c545b782ce16922d6c16708c916a6346836729bd1696184877108c90ae6354834705720eea2d0c68b25a1165e32e8aea8b0f4f740198583239911be0b3846e8abb1dcc3b683e3059d156e35485430db636dc0d481388ab3151443a455586560a0c955454985220caa29dc3350f1642ea29bce3310f114d60e081d28a631a143418149024514bea00922c8a4b15840d384e68a3b18e4626451182ce12b43bc83028a1301bc1fb88a282eb059c0ba450781924f74284444d88b227aa044c0890a1a1134922445988b2141c50b45098d62419c43b4507862e27b2273cdc303a21582270ca470bbe295226ec6a90a861b5c080c6db0eaa04046db44b183823762087c10f1c5512be57a85d715e5129e52084f3146511fe25d84e888f7315c80844798d0a4eda237cec721691196184830288b30c3c18489fc88a7071c9fe420f8976083a228cb310c262cca225c6990c264e92223c1c72749083e107851c888b12ec2a48f790d52146427444439bae39f40a78e0c8883272c4c681c712a1083e25d820f1bd510ce92d8c24885b3f3c916440d9b5614f403d8562880f22dc474410f9b5614f408744058c4a538a201d2a314890f8e1818301230a1c8c7ce42b98a9a3c7a08fc11f02f5040608082b887bb1034a7243cd8d2a224a1a0c341205109b6081826c825b0b94096408b8d5a022a1d4c1030ead0e9e36a8ef2874b15eca5a43a38506513a1d0c6ad28bd0e7623191ec8143054c05043878d5253721b8c4b329490dae7e29402868711a48674341a3fe4e0a19fc6b1277d0cf62bb932286771a84121405780ae4072196c055069210cc1c843298cfe457a18fc4870c5a0ec4964431d89160dec21b431b8ba62e8a18cc5491f2a4acc6f64315864e3d2a188c1c702190b9e0b38fbe85bf3d7435b42d988d2192216ac3b325190b4e2ee935485970ecc35684b309c90b1e4988c7d1bd90ae622e800a841b083426742ad8d1a175415642af8d1a3afa156c56b03d63b9a14bd1b9237d0a361478242850f059c187817484fb0e148df427b9b86128c2af4279871a0e4c02a843a84eb304c0b38a5684e709cc6208613188d09ce305860d187909be6228c4b0c123122136c45d0e9d09ae35684ea84cf18d462642558d1a1a3c5b9424f88225304261813300b201448e0424b8c161f4c8e3422d8c0617f4145864a845353343354215818a030c3a8864a842712d429e8dab02ca0d24107c51909cd08362af8fd10ac107ee2758111276907be146822483d3059c0e0830920421ccc18141e5844e19920f1c68d2021078680a82ce83bb1a5c44141d78a9212ec70741cfa01a425c3c48557066906fe5b981b789f6266a0d6c5df0bba2ed20d1d37d16f20d945dd419d8d5a14420ccc685055e0ab49a941978c7e1b5a0c7c37b0b3505f643990ef02923f820bacfc502e320b43b987bd204901de230807682df01bc9f6415582ea05ec0d8851c82a3007401681328287030c3904141805a00c499f8dfd072504fe02c8e28827b0154714413b8d4e1b6a09cd15d0db504b60d9828d064904ae18483171649047622b8414823302f406381d6820f045c94940ed8be21ddc18040e7a7c21a22002c0050bb2039c2f085db1859039e2ec80e7186d03a623987fc81cf161c2ec93ae817300c41298259051637e205bcdef0b2d02d631286d881670c24058c1c1251502be14c94d2815b50f49858def06e24cf2055c6291ded029e1c384d4811b140c4b9408b8afa4e5203cc43f087601de1a4841c80eb0d7c1918543149d01ce2a793c680e3535c97c4007800e362c6ba825b1b09019e245843e80c738446ed81511a0101864d389a909e626ba02fcc51250100f664f88b0807712cc9844035849a5262012d2cd066500860e082951cf239ec2f68e6e802710dc008cc6b0879003e3479144801b1a1433e82ec80170a44828400991662194189831712d9001e0038ef904be3ad2003c26104ba3aba002ce771fca39fc5d840038c86192c23186028003002469a8d1d00160b140048d35000e34b40598c6f000a34c40aa80010172004406d8d39020a09c413580031a9634dc6a08d490c1e330c2ce85bf1a861d4c8fc8c7e8017002469a8001001634e4135826f1a6e003c69e400b801234d400080071a5a00440058d3719d211e2005c00b1a7a00240078d34801700440818d45001234d40038d2d016631bc0028d3102aa000405c80b501b6129c03986f70a0e489a004cd3b000209cc69b82791a7a09ec6a58011017e1cfc6a2826d000e34b40598c6f000a34c40aa80b9016a036c62780091a6600ec87486fd0e021cf43d98d4907c6002c8838e9d1a8e34bc2ac8827221a0c443ad400b8002001c69680b318de001469881550022036c0048d3321d21bdc83780b502810026000826d046634e2002c001002203fc69c826f1a7a09ac69b82711a9609b469a80b9016631bc0028ce10ded001600880ff1a72000c6a0800104da34d465b8cd4800700041378d3d04d634dc1388d4b04da34d464c87288003001c00880db016631bc000801300063bbc2238449001a351c6a58d3500be018a001c001016600840088105000a350c698800b1a82001c6968c6f004a34d400186f720de419408388530b3a33443fd4005800e34b4059844f089a0012001cd31004a) (ReplayFast.packedGroup 6 0xce40e084cf143503361b984ce817f040c889406fa98a3a52036c16308c901ae34384d480470334037806d00d6008c05f86a71a4502fe036806f0b920344067819c80d308146d64023819a02fc011806f00d2235c49583f507ee11ac0a9885103b223c427d8fe9125d076649a835b0046235c1bf891903b2485449741d980da01a434985910bba07e4900865e82a721448c9892f09f632ac47840cd865e0be405f8023019a0cc494d883f11ae13ec6f388c6819b212405f806f00d651344288501125d02fe7f482df0592008c16280cf017e01ac03488e110ba03340e4884906620a7491d8c9c819b24842b58069058a01b4066823f05264eea066c92100d201bc197802311c20fd41ad885d058a033405f81f9057e163c3ed878d06ba24f419881d900d601a44468c9702a6322216fc2c9058a034405f806f00d20b7c1fa83f706fe0dec235841f094a11347f488fb0d1e3c842a189410c1a4462226cfe91279107e16f806f00d20fd41bf82c9065e0cc417c88cc85bf0b247f4929a85930cbc01186950b420b2420f85d70d6e20543c6844d107e234416f8233089d0b7e2eb806d00d236b411f82df11b1113e162806b00d20a5464e835c889b1a5416285a10592107c2eb86b710261bc4037806907ee11ac7d442df85260b7a164c5a100de01a422683f505920cc44248501109a0dfc422444d907e13ec463832f08930af4715441f804601bc034885911ba247c1fa837f09f623da1d1c30924e23e9a16fc6950c120b7a198c497242d0cbe19786bf06620e8c42e88450cf6379ca34835b11da21421d1c331065e1afc16285cd00de01b4035885d1e4248b42a1852710c24934428841f10520c1c18983a2883f175c164885887470bac41b433180d601a401e80cd017e0742197c0cd017e07440358069007a20fa164c06f00d213cc1fb849710910b1616288bd1e423fa445c86a90a860b2442442f38c121962164d21305910b16162806f00d63c84916852705e63fa445c42f3a49a499c45742c989e6229a162c8b51fd222e416288490a0220f2162c8a300d2125c28442838d1a49fa139c26f1f0d09a62fe86030516525a0f3cf871efa17b478641cb822a133402b41a78d520ae4275419f864652da0cdcb110bbe2ba20cacc33186a4a74623419398524a245f04191a45e0e4a0c2c6d7065d060e28b846106a9042e0858bdb089209c432a861e82ff1a343478bec82db3eac26a416ba41e50aa0aec3ad25d9056e0bc8122829f1a24096c4c3098200ca094cac316b60c24588411b8612281a085c4490caa11f2084c5670356157a07fcae70a0625ea078c49d0cd1039610c823a81c3183c2ff40df8f6e33ea06dc70b207e0bb204dcfdf276d021e5b38bb706ce2f12032c44d08b22822031c52f1fbd014e034804b22a101160b9854b1bd500fe02783948073311462585d1187500b660084f51855005e6ed80170a32393c085802d058a0a9c71380531b2600fc0c1804502521c548a7906500c648c409680391e01018e0c1810b1e9205ac780870b21c1011628c8e4f03060114741815b1a0208d47958f630cd606447a4825d06623c0450987310516194c7b24045834e050c0e8873101fe3c0412e8f2a80733cdc76e402d802e14647278ddb008a00b4017811b0586014c6c9803900c63c0412e8f2b046a057c68040638e62050c0ae8e828073060c01f810b02521c548a780631e5640dc01c8f01036605ac7a440638306042c01f81290e321c1c38a914f01c2026c12e841f1e021c2c398873905163b747a48f6500ca066c8ef8455089e05b47b08f590a165172022c0170a32393c6ed804502fe45d47414045802e05340b481b3034e52dc2b18f491d0611349274039a06e3c040b58ed71e91005e00b8f2b010e00e46ed8e110212439c8bb90ab1d76015468080631ea252f437c904d0089005e043808f007242f475d82c31c4e45dc3408685002e01547a8859920323d2406d84070b123d8a06dc6d920821b6a043cd93010e3aec16182a901b63caca05825f1e01036e6c9808704c23aea043cddb007238440438f2b206e089c7808edd01b6037c1798f4881bf06a414183a3064a0a9c35582f081b708d403140879bb6364c01f80870072384407080e503ce1c2c398873905163b7406982691e923d940cf82c901be393c0c180db021237243af40df8072376c708810902f2036c83a844f08aa037a072c0e51b25037e7b0851b1eb1036e85380628073376c708810918ca3a0c0a781930072364c01f818501be413c06d80f11e9208240c8d23101cb097478040db9d760b0c130825f05523caca058f008073014c75d82c3055200e406180f504a63cac12d8f008073014c16182ab0d0a1a043438e271d0642ac68080e51bb638440a7809f0146029c02a85e51ea2166401c817f1c9e0e6c0d789271e921b6c00440399bb6340401c894d04e60d9c4a4405380a6036c04f40f1832a0424094904f0e2a0cc48378f2b0396089c76e40db81e63a0c6ed80f11a02056c01c80f51e56036c30c8e110a32393c085817f032204a4827871b06621bf47a4917b025a3b7230cc0f301e23a0c6ed8ca31a0109ce6808ddb1c22018c0848f2284df09cc137461589221846335843b01ea17922f3c1771c4213422f2c43b1abe10da2ecc5d50ad63b9a2e1c527257210a22dfd3090d06)))) (q (q (ReplayFast.packedGroup 6 0x1a548ce400f84aa034406e800f000a32e41d2857b04ce18d47648221048e02ec360877b1f4e054e54185dd150902ee59085dd1645003e12a801501a2037405d8153001e2e9c31a8176801f12b412a800f163e18d40d192e2801f12b412a8183034613cc5c7800f02ce28720d1c0231bf21aac8c391e10dae0c84191852709023f041fd8279086d060e30386350ff22e920a9c0dd017612b49688bb116460484355815282ef1aac25681538dae149c1738a248243181c3fc40bb895a02ec360877b0242054c58f863521f24b8a0a9cfa7048e0774a5c8ba6824329fc133863507f63f0429391ce817712b42b58121054202ea090ca8509e6156c53d40dd95d20374571863509850376011888f25aa296c3558aef08fa130a068cb8101a22e6413383fb095a04847e040d1973a2e7c7db8183173e181c2799163171a11ac3aa40a1851207d42279494802b464c00a40479c82054c7094015814209540688b5f16c212b456c801523a2149c1738a18802b2db42568b65118623045b3856b0ba61a5406e8b6926c64bd4402881b235609dc0bb804706c21f043ee82a50546181c00a85150b661e7c98d40dd96da189413b40d1814209540688b8116de2e249cc81a3170a4bd42e98b8324fa03720d1c625034343e406ec4f316fd034606880a104aa068414180dd11922dec968834116e9037612a80dd05f6068c472834085f72eb4279927d1721037612a84ad05f60c6c5d68ba70ada0ffc72280dd26520bfc2d187fe8637068c18d42fb895a0da419883ff0ada447c8e382fb0a4e1f443eb86070dae1eec3f186911f6a17cc17f86ea8663537c5d142fb87fe0e5a141c1a101a2028412a828316f61b043bd92d116ea4744a5590291c62149c1fd8307048e3f0433c8300850706841b480a10c4a0954331846b036e0fec87941b78046189433191d9221216ac2fe8f410cfa02d20d0c0d1014209545b98b9f163a12b40d08b9b07fe4ca47e1852723a22e6434a856f21e248320c1d25d0305068631288d523b2198c14981a1130e29f20d0c0230d5647847a086d6830743e45c640d181422b845748add01a22b941ff818501b9034631284c28143464c05080d116da2dac5b48b5f16ca4e14303827682ef15b413b87ff0c0e0bfc45f40d1814203445b78b7716e62dec1ff817716ea1a9c06e860716f22dcc5bd85dd16de2ddc1ff86d721f2106424f8b7108ea3e7a0bbcb79101e46da068c0a104aa060c0d080d102ee2e1c5d58bb1034715b41ff84ad06d24bd499491fb0d6a43c20bbc2550142060c0d080d106d205dc5c48db9170905de12a80a103060684068836902ee06541ff879101ba1e9c0d1417786d24bd45d687910fae05da0d1c651085103465cd8b81095a206c7e1909d0fc6149c12680d083432b945708add15ce2ba41ff83690bba0e5c0c2c6070985060e002813b06d2060c5c38bab17620ffc1cb93a72511060e1b48283174636e45d3413b836e2e7a050d19308b20282007c00f0243149c09d40a183064a140b180a116c22db45af8b6516ce130496a800f14ee149c43940a1800a11340c18005250a058c1c686c305f60da470d8121014105de8cc8671110502861b48b87174a028490d4121a50a0da40b181850cfe05dc09094050db502863ec87b50fa21eec2568d9d0a26132c1fe81a101421c9c3e6853920ee154c24f8f8e830b0a0c5c1800f0a4e467a0c1d19303460cc431a82670d0619fc1aa8fd50306035c06a927b0dba08840c244c3a1f22bba22cccb91faa099a198c00506621162260c023118a19fc279827716c611f62a1810086630014198844c831702640c5444f8cfe0d540c18fba8663001412a847d06d20cc4a6f8ba486630a0c5d381f389f626720d1d19303e60fec12a81a316c22db45af84ad09e63f0413b8b630a4e18ec13d427789e643e45b141a383e63f5465c81f31faa113c002844d04ee00141c68255095a0cc45738bb1174a2e740d186950ad6396478a82ff20950cc625683fb04aa11f41b487f105062e3c4028fc10f52170a13bc0050bf217ec226800504aa12b413b8bb1174a2e740d1856b0d2a412c14f92a884ef00141c6847d06d239647c58f930e163b942d88ae302ce13020f9d19303e60bf4002845905fa0e3413b844e85fb15ec31a860484ef0954002847d089a17ac36184ad06d23c541988e591f1a0ff426e82fd05fe3db436a86051f2615a42c08277209650047c585af0986524226ecae909e6150c56f447d804623545b98b9f09e613745c6445996da22ac5b342fb800a2e7c4558b9883e707cc17d869f2012437431e825285f707cc17d8b6d16be13cc1af8b6285f707cc133844f04ce00141c6825505f6116423e8adb02ce026472c8e611ac6108482e8e6488fb0da472c816708f90bee1c68255000a116422684ad06d23db472c84c105f5130e979862085f72b9c5d88ba505f61a542b5904a89830a0c510447da9be2b8a22ccb73173e13cc1af8b8c889f2e045b78b8717064e64141444d96f622ac5ba441f86d20a0a198cf911f1a143472c41f38512094c0fa81f30df50cbe3c6917283b31aa40ec42df96f64e6c5cf42c9838e2662162c0230e1d0766011853f1b7a040429f86d6833b0da458b414f804607f49c58581029d054e2c0945c827718d48e740d18d4e04ec36b83070c0e0c0433b85f0819f) (ReplayFast.packedGroup 6 0x2b7a0abc32f0d2e025c095868b089a055c50581bb0a4e05d40878b18837715842af91c508de2c620abc55308be0c0c15085530d2e026c0dd85610a4e20a436592070dde174c416882f01d63ff40ab87730eda0734a4c82cf0a1a1cea04dc2a10d2e14ec08693a5202e07842e985270c0e04d4105809b1441117e50f81770376158426285270bce05d45c084b5292505de2d2817708bd1136564844d2021130e345809715d6289c59284c320262e5a261cb25144e130c0e089a4898713742d2432f812e04ac3458a8714b627bc534832f202629ea197c6930d160cbc9fe844d83761132232c4c308ca229404b812b0a0e0a84284850b0a2a0b4634593550ba60b4458f45158aa60c0e181851385421a5c19a853b021a4e9480b85a503c21e242e984551ffa059c3b9853329321f1c286d0a31f39142e58e830305421a5c29d810d274a405c0f085a70a4e181c09a820b01362e62284ca1b143e282c27d830305421a5c19a853b202e07843c485d307c71dcc1f145078d162b24808830383760c0a232c4c30d16025c5758a27164a2df426e8ec708c913760b181671b562e2a262c4910acd12b61058607276d11369bb8560860746542b040bb812e12b405d8bb5173e2a14574868d144a11bc5c4881b02a70c5c7d6909d2036149c0a9830282ef04342d2852702a7058c71140bb82a6137428481ad062e0014150869702ee497c2ee80bb098a078408693a5202e082c293844c898b07044d0417782ee13720a9c097150e054c53e44ad812e095426284dd0a0e12b418b82a104aa14241688004895b12b4283815382a64d52256ca7d09ba2e742838faf17320c5c15084ac8a134d54283c097150e06b40ee44dd94b603440ee44c5976a2ec45428ae90d821deca4c8247298e181c306860b174e530c5d640e3852a038a261ca7909f6256a256c25505a1117e9528b8085a31a6c80690990ed620b429382cf05a21b24105844d826a181c04d41ad812e2e840d68bb2831300147a5412b831229a40c4812b159110a631b91e508be31320c4c59706121974543413ba1ba0962050c1c700bf026402f40478c4a011c05a40979fd2003e04b89a3014210a4007868b012e26044cd8999201a20343459013256a0c1c814899c812f0284214844d172a2c8c0e08b9f0d1a0754007936b0f1211141c386c10e6e206c84e8ae911ca2e240b381d308ca06240928a85012e067c17b8179080621bc09d444d8852130c007844d0d16028421481c1201a40444068307256a40a42808b8e814310a425640478142011a067cef10db1003e8c980cf1302003c59191a50987140458d44c189660e92067d193019d113e0c284d08203040436b40cf8852033c2278bb0819f10a400784b308721a34256900d019e1e244d181c106b9033e23e868d098a2084806880511061f543c487350ce2162c1ad84d312620494067896f133209244cb40cf852a033a256ca25128e140450e4177973e2c7453e868b061205da213c0c501aa0742212c54d01b110862128427084610846c744279e9e109c6c844259b263d642128f508903151c36d41978d5215340cb447d8bba113e4d08501172511362148439973e4a7c5c640fb848203ec11e430d84820c3411e40fb81f6020a068c0d115d110a68d2800e851b0a1414641cb847a332c12040f581ea028a011c023039505b6011816c825b008c0964101804604020b5c02302d51066011858680af008c02b44098046141a114c0230451100e011912c816f008c05b4199804606620a0c0230281041e011810687fb008c70e43a580464e4a0bec02302f9039e01180e68157008c0554397804641f21b0c02319810d5601194508017008c0054331804615c218dc02327950c160118dee85ff008ca2c42fb80464882173c0231bbd02b601180ac854b008c9f542a38046504a144c02327c10a0e01193dc84ef008c9c54267804637f2131c0231e7d0806011913283b3008c7f141a38046080206cc02301b106860118fb08067008c019418580463eaa0c1c58126b105de50f8ebf133504ee96b830480870a540214121849a03b2007d193114a076400740f3804650fc4009028801f464c00788a4802b12449488567081203cc8bb85e5003e3faa007c015001e12443aa400fa326003a068cae10bba2b9a042c05522ed003e00a800f16de2de458b8adb16e62dec2ee82550f221bc40428b7725ea0d6c1268fa9205e47ea042cb7316f617740ee8a790d56095440287350f221bc43fc8fa90c0e11ac04281f9054e0bdc7138a1b024a04fc0b385bb087d021629687d71f46163412385690bfd003e00a8255001e03440428b81170e2e2458c8b850bba1e4497a852d0de20d6c14a824d1f5209948fd846b012e0fec21c408581a2003c12a84ad027604840ca8005017615b43c888050a5a1fa43da8177176202145428221052a093413185f103f2162430384cb08f2049417b82c282ef1b043bd900d0ed60014353859d0bba03745418221054e0bdc1768307049a0c140b384028243095400780d103062ec45d68b23010a2a1409081768307060c27d89808307060c44186732511060e12a812121f2229206ec2a106121a5ca2582d109f60f8a068c00f002a09545708ae715d22b942ee8db906b606143c887e90b7a4eca007c25501a2003c5c38b8901ba2e0c31a81a081bb)) (q (ReplayFast.packedGroup 6 0xc14a67859305ae0d121dcc14505e10a8e0a582228533010c045805b052e166c6d6941f009e0a643358665047e1224a0b42998532022c021866300b636b486b8469052e166c8c78e3d21dd0a6602182990536166c045805b052e38f401b84891f9e0cfc06c429780d2113202dd1bf052e0dd402d42238d62124428b405ba45e088c33590bd08aa46fc02d86b10ae60ee401b84830546349c30a42238ae6088c35883b9006e124424e8e3d090603641db833e84c715d49e9408b8086022c01b80ad03321ac40a484bf09d213ac7e982f707ce395c33193e904c514be2858b4084471abc31782230b8d146e1f4822b23f9022e045804326161acc01b88a52846233c0c285150065145e71e830309d6164c1a384828a2b1ac4a16450ba8f607040e389c689cb2e3c2798b748907164c72585948903068c01b859b0b2a0e2c182438f806e099e2cd837504cd0c0e2bb806285073f3c8f4866284d7125424180d88117010c8df922f00b615cc01b808b237e48bc02d803706ea0a0c02d8573006e07fc0b5408b8116508c259831a81171abc1c78e3d0742022c1db826b09c907ce8028114831b1aac191848081a3100c181404381a2063402181f309660dc433d830b07220d349fb41bf892e06fa283c94d013226aa114d1b30e5a0fe20c6c04301a206340f9c497006e06fe72682290abd06360f9818d0bb606fa0c6c18d03e62e6427b8be683e717840c685d303e62dd2226d2d909224abc30a41f38bc206342e981f281a3010c068818d0a0e142c60a85db0899142e06884fd0a15144e0578037033e0e1c286c40301b21254335450b812e0cc40214507808603442f0844d812e0cc63558037033e0e1c20180370cd602bc24d8330839f40149e940d1839e034428385db171a2cfc28581d5146e27140e084b30ede2f0417b80991ace417422640d1839e034418bc50113ad034606881cf0d164c0c280831712e903460e780d08a17073c284c8ff138a13cc4d94507839e0634138c271182913764ef85011845073e2e9818d0d16073c57e8b411846271c1878ebf1471073e2e9818d039e14044ef41cf8ba6063434584dd0a0225dc18781ce89bb174c0c685011315113622680a489a701049e344619c46118423e44c38b0617fa0fac1f50c0111f625a94c0877318b41dc85c48373052c0dc4465818203142a844558c46198a226c38107f2012c26943e3890e126c06c42e3967e489459d42d182620b4209ec437027a10ea135c5c10b7209ac0a582e3239642b21d8d48d06690c2e01b830a831b010c0c68221054e0bdc03983438c56474474c85c886171244948822909890c0e24e866a85f70dc41c8867a85b31a0c26d933280af015c26a418d8086088401b83b326ea06343e2862b0c5e0b6417d946701b10bee2a2854b06850b669ba862f06061a0c110818d076600dc93793c705f60364201807f093608fc02d83f280e708843578072831b18b41d885c880e70a9c17b82ed05e24fa40d990c92761010e35980430ba61774039800516a2174c2ee89db0d661a2c16c8bf30ede38ac5e5812514920704402873503190b662ee85d302f713ec4ed40738086178403985dd006e08841d08465134213ec5bc8e2b06e2130a039c0430bc211f4181868304420ecc3e29375006e0b64a1783e30c8201cc1d280d900fe4ac41fa81030899044e089817a835b115412040438d6600dc1858043000a137433d8e2b06e20dbc5a5868b025e274c52281c10d6200cc10c81ac89bb08344e9407586be0c8403a447f87fe4b2a021c30b00862e7428189d28617175c26e89d108fe0c2c5a344dd8bc6010c58e80430bc6266c23f830b83820c2a261c2f7025e09dc07d41018a86040223fc47f0bae290a23fc5e3143e010e021846585b2117e1d9835f0a864a1c27682e526650b661d986b1006e08849c4830326ea4d242bd942f250e00cc16c807f050a0fd4226c05b047d111e29e92e085a304bc01942c997de13ec4eb420d89f62faa068c5011311010e98280d1008630642eb8c1480870344106868b0bae010c5a340d18d161abc11080d118322d2c0e381ad854e0bdc9c682ec81a30b2435985e3089a0b445cd80d1035a2c74349860b088d113616482f70d5e088415382f1271200dc22684550482052413b445587c64e2411086af00fe020414182ed05e20c8436f444d84420c0c9ba800d286e15221f1c3b10c7e1efa197c21903fa0902164c6b305920b4419785e308710cbe27e8b9c85a32e342f18c1885930b4419782c90bae09c2197c20d05a10c5e1879012860708848d842d19832175c60a82c9844215ec8d842718a022742106c50113a5078638594b8839b041c98341c5897a0e920ddc113026505de0e092c082eb15ec0ef4171862e50e4295816702e101b604d8175172a025c5cf868d176a2c8c5748a85062e1a6c98c881b21322e2484e852700da37aa0bac09b173e025c5da8b2315d22a1446f88e3144a154c34683170d3611bc9608209298e42640de81c504e2115492241578966083471540bb8a7a11fa04dc0bb012e04ac232832f0986055c0ba82a101360b4458e409b82ee026c0dd81c1059106ee1508697066a14ec80b851303c21e242e9850107c5026e1508697143a026c280855710521b2c37785d3105a15744174177943e2e340e3817682eb1a2c5648a012026) (q (ReplayFast.packedGroup 6 0x1a2c0328a1713fa294c40d909d24822822032c02302e6125c04480430d16403440d8789213a03ac03283b081d7010c50880eb13d905ce0448173148214044aa417382e60224021868b0d2606ae40d909d201a1e2403283352132155c4f98a3b006a280a0b9c08900861a2c50889ed142e206c84e80eb806a27fa044c08901d605cc011849700861a2c80687890762002427d85ef0d5a0ecc9a58e4d1fce48420b9c08901d6008c24b868b201a1e241d8830f0626010c38284fb14ba042e35684b3076603be0fd8e2a81d7008c04484972852154c2ce83bd0d16095c18580570f2214b40758ad7169e2d64595856d049a09946c186f501de042a075c68b201a20b40118497006e157c72682290356109c20140898046010c3458173011203ac806882d05c2493c80883090012140458040eb82e6010c345900d0f1206f400480eb0a022aaa0dec335202607044af40eb80121404372408982e6008c02180890b3a1a2c806881b0ed61e2484e80eb037a071c8098be501ba2c020e3c3090bde13cc58041bd85261a2c806882d0f121a5c18980ff0d9246d4303866708d612340e086b30d1601844d88f39254d03ae9d5833306720c240e38b008113010c3458303201a206c3c4882d213a1f8c35a838f066a404c19880eb037a2aac52f8aa5110242643648e5f0c2e09340448d9e871f22642f784f315550c0e021868b201a08243c488990672071c55541738046010c345900d105a0e3c1f383b9060605cc80d43e794da14044ac43b98012140444b8b44871f1a2c359900d105a0e1434b88911136406c36483b30a4e4a3a1c2ca6d09e629aa1bdc24d1ce10c0e56b8a7522ae2d62170c173246908a624b855f268a199a0b9c52705950486280895c81531ab49a14057a0ba08a2011c1210bae015c1c2802317560dec34586c10ef62c8492080a88243008c1c280570d162e8c360877b06f602a49208b1e80eb0a840904057806e010c011805702e60ee498582050b2a1a0c2bb8fd300ea3ffc18181690a4905ce1dc86b3006e081498585950d0615dc452807585a2134202bc3b90046015c22692d90c6618c41028fd300ea16541c782e102e61a0ca3640578772015c1c143b9808605ec1c2c3e7006e0e141dc444785a238aa1c2d42326160b44467844e80af0e1472e859b025e015a1f3c5db00460f9a172c09905c90f9e27b850313690ee62ed85e10046140c4e8408786c6021a054c0a90bae2b8a1bdc04314fe175c54142dd8ee61e341d142dba31a01b2011d18d004509f623e8e688047008c16d417b8d66026a07fc81b1f5a48d418985572021008e01182dd0bc2178c1bd850313a609f41ef83d900861a2c1dc817b234a084c4f389c301fe11bc4a843b9951646ec4fc427584ea2c4a1bdc0230bc6140c27e89ca863b15140ab4023863a0b748df94230ae648bc01b86ad0966008c268431d85ba0c74021830b0d5a12cc71582fb076e07ea1a2caa10a022582198ca6f13ea404c550431d89fa140c2f089c485bb463416e42e5824e0002170c375083a185216ed4db05b71acc021809a8447030c10f93b08177140c27b89b281532c242ed8ae680eb00dc286405b822a04ca021c04300b651a4054405b8152016c01b80bb044601d416bc0710bae0a8a14cc98b0bae2632111c0a90662016a0ffc0d903470a6ca6540a98446010c05d805b0d5600dc18e80a906be150c15c926f053207fc0d18361097a0b8472d4299a4de0e3c14c8e3d1cb50a6616d82e5061902a605d8299063a02ec02d86ab008600dc0cf838704c6144c985840301b23ffc33580fd0a2e0b741b080a905ae090a16ec90305ba08fa18ec0430b26166c01b8577034602ec18dc6830a29098e190863323c1016e021805b28d2098a14bc37f02f5098e02d82238446010a0bdc037099e166c25b84b9034502ee14b804280b70dec359804300b60a5c1318643063605ec2eb85e3063a1a2c5ba80bb05ee08147138345166212bc0928a2d0a6a2f5a1bdc6b30086016c14b82630c860c6c0bd85d70bc613ec18ec2630d62277c68d89d90176182c17b82a7040a389c1a280db12ee253c08989c1049a059c723417b8086016c13182970d6205ec3218bff17f249cc17b82a701b62bd41268f0282f7010c02d826306360a5c0bd84fb0467176c3458205063902ee3588037046602b40a480ba868b05949598446863f1a2c40d87e3063a13ec5bc8bff17f2063c9638bbb07f611fc0b28bd8863b206c3f189e713c22684963818f07f626b40b2847f138505ee0bd8bf28637010c14b831b0bae01c218dc05b054753545f085011371098e35880370aea36b440382632616068c1aa834b04d10a6614c85d70bc6139214cc299172613cc5bc42998bb613f460f42978ae608841d093d3006e068c917423386f6122c18e88071ff20fba0c9c4fd03250666234808b884e158a02dc0430116016c8958497006e02b40cc90d10466125c25f8263029221cc2a090d684670a6c05686af245e0c7c11082330772036202dc04300b6088ea1180372616233c0c28223006e15cc18d4057a84600dc2c986830cfa015a111d423006e12cc28a8480840f12cc2ac405b8086022c02d829727f6010c045820721a2198c02d82971c7a1934233846921dd081e021808b00b60a5c14c82070912127401b86b104460a8c0a4808301b2) (ReplayFast.packedGroup 6 0x3c93e81930d66084c04d41938766125c1f783f7037e02048b69291021207620b7c4b31c560dc409783a4802b003c03986ad096638ac087810b03f60edc00a82fa82cb0db41be80e6801f09c400786b300461a2c3c8827f0fae0b2c1a291c706b606f404d850309fa257a007c6b3011a042c00740dd8d66064a039c0dd00e6059406e816f05460b6422f809682df03740b286af054e0bdc11082f1239a15f40a4816f00e706ac039416f84ea469442d8501121d03760b2816f158a03720b7c6b3052e01b40b2816f234a0b6627b8503137105be359808d00d905960b782d902ca01ca174c2a70d5e0bdc11082f102923a8c13b416f863e0594359806d05b21a2c0b782138d16206c84e84f70a06267c4ae8971006a26f20b7c6ad096638ac1b884cf025e07ec109816f017a031c0648db103a2020c14e8331007a0acc15f82e9047d0cc64318835107220ec237884682df05bc1d2431f82ca1acc03682d9063d01de7fc807709dd0c7e27e8503139e27249c789c484eb09dc13a40a78d0e4e4405342d985b205941c190f90c0e025c01180bb0cb6267a16cc165012e469404640a785520b44053828884eb12cc0ef9313058615f4168408d89fa02320d5c2a70d5e0bdc11082ed05e206cc2a4937482cb059415386af05ee08841769375074e088415386af05ee0bc416c83b321dd059614b827502ca122c13f82cb00461a2c821835b25ea06aa165c0231582220a0b2c68b052e40343fb827502ca008c1d986ad01d60b2c9d683ef08d6121432c84510c0e07ec2e481a304620b0a165c6ad076606fc8a5848508a24ed214bc55b04e909fe01181dc84eb0594138c02303ba0482119c38106de0b44227421b87fa02a20b2c1650d5e0a9c11082f705da4dd41d382ca82cb05941ad81bd87661ab425981fb1ca50596011868b01ba19c434b91610355037601188828153086c11e824103ee09fc040829c80cb2c242e98b028047008c0b285d7037a0374021829704e208cc01181bd00ca02a2138ca9509f6258a119c04301ba048424081bd82ca010c06e85dd0bae2ab401181ab92c213ec0858a9281bb06f406e81ab02ca175c2ee80230086042c13841bd82ca008c03280dd0356175c2ee804302161a2c4e8849b234a30c40bb8b4681bb06ac0b285dd0a1206ac0b285dd0d16206c3b4909d01ba26cc5158b2f03824b04808918b17dd03762eb85dd09f6262406e897483574634011829700ca06ac16b40a9806e02a20d5c023052e081491781650bae019401180370d1606ac13a881b0d8208a47d6878d2756194c90e41879872174c62140a981524d3c198847f08aa1d520b2c16500ca008ca348233030e13ec5174187837a01940b28023040a51a40c383bd0d1608cc27d8b3517e63afc8c5831e846706f403281650046061c01b89db046609d62a1846708aa022a0c3c02302ca51a42364165895e0194011804302ca042c24d4165895e0194011804302ca042c241416589ba06f403284bd058e070401184af0d161dbc71591a50cf604941b78165030e4b0413a42c79696174c5a841658a7a0594163808b082d137603281bd094e140425e41bd837a12ba25ed4c913a512be25e868b1d8e010c03284af09ba13ec5fc924115e9137603289e1248225ea257c4af153112f6032898d09f62cd224dc49b0bae52ba0dec1bd004512be27d896686634d2c35690430a3648ba0dfd14b26961ab41d98331007d04860df84f30241129e60c85d3183d126e52485d314891156242845508cd120e0218ab10ba62ae2240d469004511fe14783b888db0194151446786be373487c445589320ecc1af854321f2084427643e780860f9c2798aa688a319fc341932a82b338340ac8cfa87cf010c54c85dd15250ee622e86488763121c24d831789660c5a1c7c37f0b350e162e9808886731a0c342867d024606d40d986da8667153c8c4433186964ed20d1c3eb2641022645688ee80cb019404491a503450c5e1988316834702241c3802300ca1dbc0ea81a309360a6c04080570209068e02180230112019401b81a3062d0cc63548330834712cc35480370cf638ac1b7812f05a207ec13b902707d208fc12084031eb6068a198c0d90dbe068e2a784e880cb008c0d18065004600dc0568089269a02bc25f86a901b2153c0a384e8862f52dc173846c860745fc85e843e801743e41af8dc3001615920dfc95f09f62a42032c023006e06fc03282e380e2174c2844089804601940448265892e4b1486b93df08d2035497f422997ee13ec4ef41ab966213ec4c540898112008c14b81ab00ca13742e98317183906ae0118089052e0194044822900861a2c806881b105a1f8c13285d303564b1c977861307f6149c90e8ded05c50996345826505c3262c2808b4084cb0c4c12bc50b202108a602191d70a022a8c2e98aa0838f4f7c9c041ab84524dc45a4408980861acc34581ab094e022444881c70d82404c3bd8c2724822c020d5c6b300860194997868b113640343b5882d0d9206ac30985a704ae0b3c1508ad312f23afc50242578d160e144fb9013154908a61988c1701fe2d220d5c6b3265e226c345900d105a1b24360877b0ed608a40d5901315462f7406e8afc84532d042798450837b010c0854173805e12f49da40eb8d0e0aac9da4089955613cc54e4065a31a00dc1a080890086))))) (q (q (q (ReplayFast.packedGroup 6 0x129a364c36526ce3dec61e45fd806e0eec4914533871a127c7d08f6b1e1614cc1b286c50a2d150630185410bf91b161b1836717910d961b283671779037682b80dd0bc60772327d1af186914de8768b048233046429b4299853212f64f289dd2942275214cd32f097a220c7af8298897b279c25e9354830f008c321864e8073061c01c46c3880e227485b80888d73278c4be89e51d2e27a235ac00904122642350c1431fb20912334c1d50cd11a7e1718fb90a111a4e5ae8c2b2026296233fc4fb00e2142428082a3212a2f920e1c1c303822d0a220c4410cf227742e889e48cf3177425e46738b6600b49d085a08ce3002432046698d1a09d462b4641864e0754320465f876637cc1d483f280c323d403080991b19119632e855108ca035c302465d81a60304302409b830a026a32cc6830f460612320c2751cf918f696a89de84bb3c34798825d1b310e16203838511390f261938d550c790efe1df8f6c87870f241e18f6a8a1b1904286465781a6183419d465597f643b457b46538c861946011889d0c9f09bc7a646418bc617844e94421884218a4514463f800a343c1e78f74848740dc121463d9b62032c06381d50aa218f4454890b10fa225487b88a08c7b20e44258863107620d40b888468c7736c40478091191600246ad88348c63008c317c97d12d20a84011800912fa27544f1862b8d1a43b2310c621080d18a65768a8d177e07a459446218c3e3fb2037c12b080e022430f806e8bdb0a2405c85ec8c3f02242ea84068c3b031414e833a87771a3484941f5877647a442980d703e9186e718857b0c463aa230cc9d5253e271230bd3e30bf900be01784138826522a306c0d301820a72220c32703aa0024748924f088209d484a850b1315182606982531c6249e2302c29d29c117ee069829d048917e6385823a8be71aa431d92ac8be30a2495445ed8d0a103c14445eb9876182c61a4187830e175c2ee8c308bcf094c2a345cd93d2426434d93d08b8b425c4f345c38f4605aa2dec5810a7e3fbc325440f881e180a2cec36f0b3916ee15085b9849a184c07645b393ba2fd427a8c208b6300b44f445af8a1242dc038451394b2144c02f8bd48b570da45fe45a38ba217745258c45157630242378b0a89cb139461d45a197fa279427a8c288b3b0eac1fa4597988e2c445618bfd235e312a2c9c45d216116461a884ea868f0d1c1ec40df81be383217dc67b22220bea2c6c67b025e484488891ea8b13066c58245878d1a074a2b8cf330aad144689182c489cb291c6028b0508de2aca251cc49157e49b4288447389ca2afa20dceed09dd0d1e1a3839287cb116c25143dfa52e00bc20d43db944a2db45bd82e513450f661ed83e507b20f7c68a43d7992648e429243c58ae211cc1e283d71ee515c67b58d0707963d9a2b2d0f908ba119a2aecf1909f2140c51845578af6153675681c500650f868f1822c87b70f841ed83d31a550f8668b83e11f1d00569aa80148a972ec45b68475172911ce68483bf1a1911c623889cb08e626a22a4d455082913966248c3514a22c3c2728c0e8a1b27942ef89d489cb1a3423744778a1a1392238c47108ee26b20bdc17b1345151e00185fe8a830a2c129453f8bfe180404a82c48a77016402d453980b20e4a29ac8db118a223c4348521119514ce5fd836317a114465288bfb161e14446074347868e323a296c02f003e04ca27ecb9309fa288a286cee90a1914966498d1e8a37146c68083c719f9146e1e78f5486b31a141ac4517849a2bc2289c9e91856070c52c450da4ea2eca27ecae717662a0c0b88b8689e749b462444e59d362eba26ec4971c9a042463644b9863e140c4eb44af941a059c59d41ad844206b2241d4a70a0213ec5964481a65e220a23fd0b3013e124c2b3446d851e1b6213fca6b13e229745478a9d02ce50520cec365033906f615582a90b320dd41c48032811b100c3344023804609fc4b2850309f62a0454b867b021651a41ad8ab719522aba011c02304fe11b4046812110724d54080896a811b09fc236802308fe220c9aa869512d6258c8d2808d12b60dfc0de447f84fe11b4011896111061a54349896312d64694046895b037a0d6c98a446d89f609fc2368121004621fc0809355153911b6011827f0a061404236847f28d246949aa8a8688ff51a453d446d804609fc281850108da19ec8d2835b26aa4c5455a446d954229ec085867b27522a8a230d2f713050cbe0e0832e88bf0ddc144418b941a062c5934455808a1072212c2751d0d0ef601781c4876f401495443a797e22ee42ec8b7683e707cc09942f388ee0bca005c543070e125c00543a58202032c23343718d0203ac1d58288868b153c212418f840a063a140c28104490d0e1f1866a865f284c0e48a3c84eb09d49539259167d0c7617b832e82031aa4080414180520502103c20706390cc6248843e863f025c5d0417f8d1605fa165c4b72721050600e8140852f12eca604275941a25340e48a3684e30144950423382621302111cf751a1e0f147b6421388fa105c06a8e8108c1076688881bf80b20e520d5c36706ca269a039d24f1d21003e8c6800f00e60a9c35782f704420bb417881b30356088419590c90c5e50a4a678223034608f20d5c2210685064e34384b9096e09dc161409b8466133a00ac4f70a0626f2007c01500e6) (ReplayFast.packedGroup 6 0x1f4145821f0e1617fc76d828f1f8e013c12283cb0c1a3f64286814d19150a3e1938f42851701b427b857b0aa60c9c145832d009e08ec306940d1fb205346ad86e2851701b427b857b1e660c9c14790ab04be094c145945a80fb15ec799835b051e01f419d870b0bfe3b6c9da433ba8b60a1411e41ab80d2077c384838d00da0c9c05d84f71e85037603481df0af606ac05c85390af6119406e821f02e30fec12240dd88ca03740b841ab80d2077c1c6870900da13dc15b857b064e054429680bb0d5a06ac344870b0c0617fc31b94b2835715ec79986ad0a9a014c028823b2816097a05dc3650176140c0d541df83be38aa0cdc68d0bc2066c2ef8c4b158611bc608431f8af61474398860283bf1c240ef40e99792291c61b8b4d13aa070414a80e882e30fec232823a80df1d4407d40178d7e005c102817103fa096401181f9064e01b444e806f094e165c32787910bbe06543eb91690da501be00b81fd00de448c10182c1089d06563468fed038a065212ac24d1609071624783e682e301bc00b82b50406081405381c502e238a410ac3930cfa02e20b8c1f9042a095418f87910fae05c48e08c6b095105c627e925114422b8c53f8b83175205c45c7421583f208540f68327077e31ac21580c3020603f419d42158256101c28b83670c41071600b81fd04060b0408cc65909a101be00b81f9040a085416081fd04060ad408c806f0c86008c193874704e5046612c8023064e1c24036889d06a604640b683912902071210ac017040a127c10181fd05820c9c053813f037a16a40f68747042906f632c84d4827f0e44a4082a50b021b42053c2b5040607f42b84017802e448c09f82c30d0a06f41cf813f05860a7c00b9123014e0ff4321868100460c9c21986bb04e510ce35e889c87fb008c384922f00da05fc2cb864f113a20842ef86550faa4724219439f827e0b0c1548685002e448c2f6839f07fa106e30285e70bfe50342fc43fd802e448c09f82c3014e33ca1cfd0ab009e01f4215428f8816017404e85fb01b25034122413f87fa0adc00b828f0a220e7c351813f0a5a054420d85850d12016c25d827088371194296943102a2093c299841a88cb42ac366843e88371974232841a8a67448c34181070bce0144061842a8a232294147c3fd002e0c9c2df8747026204bc07d860f051e008c3218471913a09ca147c5110a7e0a3c2a3442ba8ae10fa1fec70903be22921fdc6f3053a040c21f41df856e05d40ef43b59ed60f1c7b34189858a16f4049853e802f1d1c193818905861a1c3408017004604ec44e83b5245e01b426883538a66165a06ed40d0475005e0c482c30d021a1c155801703da4ed200bc18905861a14340868704d20fec15582a9093e0c9c917806d07fa005c1c6817f01ba0d947b58fa114aa10ac5e940dda45e127c0c482c30d0e0aa415586850d0209a403683fd01ba005e19384d5054a07540278353115211c400b43fd80da13dc26a82a503aa00240278c8b06a7501c0b4814d01aa41220c4c3270312008c44e8353076b008c24f864304de31a47c2881b0a963e847d68b5b1896487456143538046227424f8327245e01b40ef838d0b2e0d947d08f6a83bf008c15b81df026204bc2bf83fd0afa3fbc0648648842b01b41c683be83db214c0fa8353076a08b20c4c6eb042a36b40c440d781ae03142a3829d03da08ea0c4c32703111bae15b81751149085615b812b113a1bac04485db09ee12cc098812f01f60294307853f000e085414246eb82ea13da370c6e115d91ba61b28f42897b12f44b489e90626263a12fcf051d7a097c6ca46e7850a4f6c11e46058bee0a14302828f04751b9636685668dc733ec73e8e0d0e963632324c6490dc5079e01b809501260c9c49d889d03cd1b8e04983271276227c4a1893f113a3a5a370cb29151a49045e846df8dbe2c2a1e8cf871eee0f4468846df987a31148d78aba8dbb4f5458a46d597f6093457b46d386ce2fea1eac1f907750d6634383588787374c6f08c8d1b9637746408de2877f0efc1e18f6707aa3dca1dfcf75077e3e0a327cb0518762acc3278bec881f160405cc0b9081d1b4611680d70bcd17de06180c50c9516f632182c50bee03242de469fa01a3fb441686768b270fdc2c982448c3b160430b4285850a0a7222ec45d07dd129634f807088bb1174252428d851a187432544a78d1a129a367c89d20611296252808107e9187e2ed85e117cd0f4e7c483d31f1e0f1c7c5431f97322e7418f8a7d27462c721e9c3d307823e6223acbe317fa11d45de43cb9a1e3e0c1e58f748b53101c28b812b0112187c2d446cb97fa182c60046c5800a09bc3218f9284e70014139436586ca1b145f643e7804622741f3420f8a7a083a33bcb05186e2d3461d93c1185d17be2f781dd156917be0ee8aad24ca2ac21d3c68d10424d8c7f687d525e20e9a263c68d10421f5413f85a3178e00e426383690b1e15ac5248b09180e11bc55c44c7a9a22ff213fc68d0d821dec41087d51fda0eec74a86771d26131c13f453785520a02263c4c706d214dc8d58e9303ba2a2229bcbcf1d261a7454644f7913a13dc28bc5ef15960c3c1898a5c84ff077413f44a78d1e317428b8be88503091414082408903008c1378c4516a6487455d43e7960a2acc61a82a10a6d03fe0bf84810bba0f9c163803901fe)) (q (ReplayFast.packedGroup 6 0x34a07ec17f064e501c7f38d5b1b56131c069849b09c902a600b801f007a01d416082b5064e03f405484990cae0fd40e884e7075618ec26f84d70a7a056c13b40fd80ce439c8cd40d382fe4034416827f0bde1392054c3ef0abe159c04d83ab0a7a51740a185f70e62180203ac03d01be00f400f801700ea42ac0408067015205440ed809b07d61b9c91681a28153133c4988683096e026c242811d0459026e08481d10acd01d601e867b02a20a0201ec0171fa600f401180f7113a01d408f817f015207f410182b5013608ac80686c1105a1dec07383b30a9a086c2e440a980ea00f407b801705861a0434293ad00fe0a241d6815d263e0d6203ac03d01ee005c15b82c100ea013610a93ac807b005c04d807f007a07f4026403d802e007c04d807f1e6600f41b882c281374eb400b403d8af63ccc15b82c1015200f404d807f010204cc09581a3022e1d4411e409b8af63ccc1208245043e1c2c30681a10bfe17041f9403d8262026a00fc327003e00f4329406180462274819900d0d821b7c416877b20da039a01ec01f1fa60184039803d2156219c06f81d5064e07e40698519088603fa069c1d51ab623d433f8dd71e861324518403d9fa6007c03080fd03f20754069803d01ff110433840d3803e018403983271fa603f40fc86c303aa05fca0380d30d0615a407f946f259e356c80688f5105a19fc5078f5f0b4103fe0bf8641077603fc2d185a081a7005c00f806101fa0ad40fe85e701a6053425f868909c60fd206fc0df058501ce03584d503fa080c32c40619fa6007c33d886702fe0c9c03081db03aa09cc7ef8527201a20b41b5803900e509ce00b80610cf60544040801f05821b9c0d14061803e19ec43382c1064e09cc00e8051083619740ea86830cfa3bb401e935f049e0182139c67b0582007c433832703aa0544099841b0cba044408b867d26be00f412780a500c1088e0c4841a834704ac2ff870b047901f62c18188803f005c7e9801f00fa008c07b889d023e05fc80686c1105a1dec07386ad0766410c1fa934901d601fc161854d0346086e759928681cf008c6248b1516ba4904563407d803e005c053857b1e660b0c03e86870d0201fc07385ed075a11740ae404d856a15c200fc017056e0b0402680f700ea007c10ac07f03b604cc08b914280eb04c4097821b00e9007e1228241043e0fec14e80c50766007a095d40d053901f61fc824507ea1834a06880280eb04c417f404d8582005c15b857b01523ccc026807f039901362bd865f0489007e1f990b10489005e35f807d009a04ac00f806d040a005c0118bad08ee2e9c5428ae90ade01d203ec6bf00f903f616186850552106a03ec04d1fa601b2026c01f00fa081402686bf021d013607e807d056a080c102801f03da065435f832709ee001402641959c5208541c6404d877e0134111410f8c86008c193847081fb077c03ec6bf00f90386493815480fb007c193807d002e194a06bc38b08bd005e6d6801680070e74001821703ed005e00b801f071a037c161840f0a7102de06b810f07c1005e00f801701be0b0c09881ab01f60a04146860f098501f600f832700fa02dc011864304de22746348f6f04e6166498b857704b23c3c36a93e706c60f047bb9431179a2ca45e993a3151902de03e801f100e00140f680b681bf1a1415485e70186503437380e1047902de19384f71eda0f047ba407d803e0c9c0358131025e01f401180f70c86227405b827280fb01ac0978131003e03ec307853f0bee020c146401f8e120b6c03e80230e12007c0fc820504060a2c0bf80fd01be0d6c1c983dd038a11ca06fc70900fa007c0fc8205051603f410180df002503f60bf802306ca06541f340df803e005c384807d00462274193829f01be013607e804c81bf0c9c00b807d0e12008c44e801f053e502415a820303fa0b0407b832d025a1ab429e8dab0a32037c2778c670d710cb622b83bd08390a7e1df92b31ff210fc29e90e70ac50a2e00f81df858238aa07bc0230192032c324401f802e1c2403e8023113a48bc0ef817f003e0d6c07b828b05861a1c14f82ab291611cc272931521da1622145c2b700b214e401583bc81ef0d2429c83930586006c343868100f70d2463e840d253201da00fd22f0e12077c0bf807d0046227400f807b05861a1c14f82ab291611cc27287910caa1f5c9dc92570336295203dc01f245e005c38481df02fe01f4011889d064e01ec8558ff5087a0d947b48d950d821dec37084231ed603f41f2856080f70adc384922f02a2096403d8051087a0d9412f407b82a209640998111022e056403786b8803f03dc00b870900fa48bc0ef90ab05160b0c19680fd08ae1a1c340813b0106007c20e82ab004622741938dab0a320e6c03d943708861ae2196c023113a0c9c21f836525660ed2145c0f72156077c00b807d1fea1b3421f85630a5a4d4207bc095002e1c2403e8023113a0c9c14582c30d021a14155828f01ee115c02e8289069e4caa147c3c5081a3fe2145c1df002e1c2403e8023113a0c9c14584570a5a4adc20e84931b5617ec740428b878a4acc12286f3087d06ae7fa86e480d701ac161411f8326135203ecf3300fa03760fe8203056a155a03ec06903be005c384857b1e66037416186870d020aa41558269035617b4208811f082201b42bd832709ee) (q (ReplayFast.packedGroup 6 0xd84161402d802e000c03380451fd200b2022c48d22fe10fc14d90ab217a027c00e8280805b011400180671fa6010400b8087007a0c9c004817f03aa3d0c7a582e310aa206c4028fad0ed21cd403a81d5088600b409a940720da356c2d382cd13f5021e9678903014501d64a989cd135e263c6e0930c8013145c44e84fb0011011635f804480cf3f4c3a38045002e000c193806d114a01340338491295a214c1df406780da013419383151e860d9430f85db010d0116020832700e6047c0118091011e02f4063889d10f207446ad4041802e0b04022805900ea01041c78595261604cc140811107d248b2020c04500b2000c16080751206027c35f8017064e0104296815102660e54140914722fe0fa4033822f2816219c05480b7a2e23c32020c045000601d435f835b002e0c9c01e88e700823f241f4866b045e3d2c054c1d5266e528c2978e7c8083005c022835b00ea1afc001803d11ce07541608903064e0f241208281048a183c0f88217008219842ff863119f6058473e404187ee198c1d780410156193203ac6bf008a000c00b82c100b202a405380750356000c00b82c1008a01640548075056e02dc18591ad050102de0368059016e00c48d6849108fe539c28d40b7825e01641ad82a500da013419382071dda16340ac867d0c2e008c4f1931513a902a6985890301060a0203ac04500ea029e296853880eb011402c82c1000601d402284cd00da0164160801700060c9c4818281048a0c3404f8031235a0a4c307902703e2539c3488c8f04da10bc2ff847d0046227433483d10d821dec073909909e64f14309850b24d5013644e8503001101160018045007a0b04001804d009601d64818082809b0b0433d8151002e0a02022c67b02a214b416080030b36005c026828100fe076c0dd8133008a161408a8fe900df1a44011886702fe1a4c819806121321b7c29386131bd6128a022c2811206166c7f4802700de121c24683eb245a167c30b83e3008a1052037c32710ce05fc01386630c0e02ac0228f4b05c6206c7d688570d25013635f88a4802f000c00b803d00de1c24001804d06b601d40538023015207e4102817f0c62071461284f517f502a6193800300ea029c0118709113a075400b922f058618c434382ab0152110a03ac04d00de005c00182b7058201642968151231a240c099839500ea009c08b848d0bca4b6ca14862d0ea211540e5404d83aa1c24037801700060c9c7e9817f009a029c0118631113a193c22188210d82501c3ea877b016e0b0c0fc8203017e123418140bf804602943708d5b14a23d5c51840b783aa0c9c3848003009a029c011889d1fa618c422180170d0e0aac054c16925b9029e3118e3100ea199481b82a905850136037804d002d01d63118e3128161992037c10b002d00f626e912a802f1c240018017114a00f40378075040a080c1c683930692185203ac61b245e0b0c1c686870d020aac03d861480df0b0402c852d032100f600187090c36005c4528023113a0c9c7e9806d00de00f485583310046227419386e8807b3f4c30d8709007a1ba4248829f086d00f67e9861b0e120b0c12282ab007a03d4248828f086d01be7e987090582240ca2082450de600f619886e8802f19ec00b8e2a803f013c7e492e70105005e001861b00461c2415b82c100b204bc266806f03ce1302001c3270d7e00f43298075007a005c00f800300ce1afc03480a7058207f410182b50152452c245809b0bee157c08481f90d8605fc193919b1cc6050c63681791ff619141e1829902be33ea054c35500fa1b42053c01700d201d401e801f0006019c06f80590a5a0e54350919a80eb00f435f83270ca6007c00b838100ea0b040fe811880eb007c00b838106f200f4001806701be04bc03e80b7044500f600b801f0006019c35f8075007a03dc05381fd040a0ad4356934b06c2122c8a540a78d7e03dc1208245043e18340d0934a807b3ccc06e803c80cf02047e4809a807b01a42bd8f33000601d400b801f01520b0c3438681085209a40b28349007e090412286a10c1a02fc2b340038d7e0c9c0538003007a008c321826f113a31a4030403d8006029c0348867007a037c0fc8067097a4cbc252406782fe19fc339403d802e007c05382c100060544034852d00b20e541278133022e044415b8067010200f2033c65d083619f49af403d87d248b40334003814e007c1ad8017064e0dfc47381871c56007c1ad80a7002e0de41bf88e707020754160812f099a034c001832706b60dfc4738669201a1e241c0803d07d213b427585270d2242642e685c5249e0d744c8403d8446160c01e4003825e0b0415b801f002e0e041b78327115202047a5803705a20b1409581a3047a000c307860281a7501c6d88eed02d2388c16280d507c1029e8c68075014e008c07b801f06b6005c0bf864f10421f5435683b32692034c0758173058609dc0fc937b1d59034e02c810703f5029e053801f00ea01a4054857b1e66005c16186870d0209a40b28349007e090438585ff0b82164a054c57b1e660adc02c8151039901d60858016803f1afc00f406783460b0c0a886e6807b0a342ff870b0486090200fc03d003e190c1938650803f00f400f80171fa601d40fc82c100e61b0c05490ab0102019c04d83eb02fe403441680fd09da149c29e836b0072) (ReplayFast.packedGroup 6 0x75413a8d690a0e140451b809917810136030862300990186193806d0c36033444e866900c2005c156807480832294987827c804b0054063848d004a1044308402580060be405d8015018e1dbc020886702fe123404880750b624dac34c80dd21321e2430380252789010605d800305f2031c3b788670081031e00182f9018e0c9c00182f901a62274334801501760024036809100ea17544528e2b1eea0f3c1e38d0f0d9a3e0a06ec0750d321b3a03ac9dd00ea3112069c0bb00060be406640c78822031a066c06d010a4cbc2f0881c818f09f445240bb8c36005205bcc35179230bc61d92fb180902a69ef80f08123306c5598c3b169a291c602852b0621021621c85030c3101ee25980cd088d005e00b89d480c32f0c514901316510106090848305c64a2c9aa924e802f005c0544039931e070c50a401580060be400a80390046010462389e516b62b0c625869b1622018413793a503822952030cb1115861a6c2b980350eea1dec3b68831289612b49e4404180060be401c808500462274020807b00c248149324085a31a005203dc02316ae29cc027860b0d36494a030c023157612041899204807301a400a402da72e2d5a00ac01500060be401c802d186e312c3468060805b227403d802d187501ee030868d0cee2c145a680e3106100e600a932f00060be4048803900f602dc04280bb017f174c9aa40bb8d16274c75f8a44816f0b1c9318b4a8123000c17c801500f64cbc2eb888280f70224997868b016e01ec04889db16122ae45a8936b20220a843b5900a816f4cbc01c40918d160b4c03d4085861e0c4c5324061913a0184042900d10421b0434c876b0f1220b43ea877b206249945ad8ac31622512c1d185a71d2902165a98c41273e2aea03dcc2d168e4e7c556407596a6292c0bb8aba807300e4441406f85ae1ada02ecb53165201561b4927e809f008c5ab8a73006a2b5200ac00305760052020c023162a312c5ae8ac727ce100200ac00305f2010407b805d002a0af402a8231043e1ab41d9804f26960fd4a038c7d077242fc16a81b508b606842a8405580de42ac011889d064e1ab41d9804f0b96501c7f392871ab6149c5288a07049a0152037c3b3010a4d2a02ec02300ea005c61b8ab318762d34902921c80ab29444fd8a5514b215b4363404f8766450c276922d1be611a4228404d8af64d1a024ca0712fa3afc56a4041808218dc31c857b002a012435683b301d63ab49da93492966094c79d404980f615ec00a800301723ccc35683b301d63ab49a485cb04ee00cc118837d086a0172020c57b268e0052016d37916b9007e1b782d0802b000c17c8015021e000c17c8015000a01ec036802d009208e411b8327003e3b046cc82611e6100b600182f9002a01b4193804d03da18fa00fce2b09ed00560168015003e013c7e4808301f2159a00fc003002a08dc03d82f9005a08e411880410092008c44e832700aa38ac0bf80bf00de02ec00f8f6c80df0e8410792a0808315ec03780910d0e1a0415482ab08f218e4a4b8041009e0a943014041809201b41938e2b09ee09740208e630176097a020c04100d902460248091009e38ac0ca409180da0c9c2bd86ad1c560e8410786890b9610a427b84d704f610f46b5825d00830244020406f80960acc3668083017a01bc0b7819480df01b406280bd02de15ec296805b1fee0f4a030c0c7002f2d3455983131875005600b80151c56000c17c82b301ee05ba02ac17b176228945918bb5150a2eb430585e8802f005400180171c550106270889d064e066c61b84e5169a0a546304015802a000c17c8061008201b423580d300dd01060208061002a000c17c806d09ee0c9c1a3801d0406015406982590a1a02da020c061064e000c17c801500da13dc069804080c30374030838d085e15ec2a0831f02810186193800305f2005403684f700da01040bf806081bb000c15880dc808314340208f6c81bb000c17c806d0af60f641c6802d017209e42058c8f0abe3fdc26b868881a7157427c8c0115362cdc57b8bfb0d36070436593a480df1434037401f803e031e61b8f5f169902fe02089e5131e0a542868f34803f177c00f40a9948e3afc5a6401580f638ac00182f9002a01b2048c50d0bc617841064085847e0ea42e4407b857a000a00ac2d90bc6005203ac5eb186d0186030855c80df278c4f289d513d20104125406189f2300454d8177166d01064ea8367137500b6001844900060be4452401f94aa3afc5ad4017856605d2004c85303ea00c430e40038006005c020802d007e007c030848d22fe0df41b686630536179404a84630512100c1618277046a3fa4246866308c6435c2fa80950c0e0a4c26e837900120de40ea817f028e12fc64581650d2240c435a40618e8e01d40018041007e007c0168061092201bc855804f0fca10ea037c003008200fc00f8061092245b400b8075005a13140a18427010a10ec1a48393003a006c1018225058608ec34386810806182403d406180ea229201fc2050b2a1a14161401f9fd2000c00f803d00ea05fc016914b0006005c0378fc9007e198c01883490c3a181c030406f83aa00b4020801700060c9c31d808703fa0ad413b835506c20d2c30e815500dd021e29b82c2803f00b400b8003003e01d41c6933f040a0a0203ac0411c55019e0348022808b)))) (q (q (ReplayFast.packedGroup 6 0x10689084bb0d660874331807b1cae14640a58dab07c60102076ce27025e04c416282a7096a00bc168821903ee094403d90e0817300ac04a80bd286a17942468392816b0b1405c803281630ea412240918e161ce4a0580b105d501ee94a93ff0a3d01be00b80610d56098c3129109016a0c8c331826b008d018600b80610029005e00b82a700de024400b806f00f601340ef800c81d700ac071c585239901f60978131054e01f48e6400d896613440978131054e4734267807d069a161410c800d047901ee00b804d00de010c153868b0d5646948e6856901d607e40fe820301ee01ec0718319039e16141b0835102da02ec09286c107760bb439b8275060e03b207bd1a5008603c61dd80e681d701bc00b82a7239a15a425991a5009a033435580430d16389c0928131025e1114267835b01d6015c01180cf060e07ac2c586c104ea1cdc076d011159e12bc0c540eb8d1620843ea858b01cf213c280890881c70a9c011818528c101be00b82a7009a01bc357822125ca003c17681b30af61a2426d85cf0c6a18e419540c7854e0bb471390c9016501be00b806f018d037e9b183bb26aa15ac61f40c78086031a06ec3dd0b0a472a069c4e70ac2052c218400d8c1a503c864800d03ed03363558321043a0bb2063c8ab26aa08a200dc0270036045c0a4851502fa395c20493fe817f07f4096841304ed01be00b806f031a150c273406f80e21bb434a806e817708ac29283f5012d02ce17880b183b608ea048c00f0af64732044c68909aa0d342c24065804a16140198689099a50d2022c19302da1a24802804480af389c09886ab054e009416882190ede03ea012c373226e004a011c2c52399005e00a855b002e005435380230c6a15ec0f085c6802f1a2c02b8025002e14049688b4080af1a2c02b86c1201a1e344068065011209d4a6c83350a020c2455040898cf24ad42ee8501183d019644181dd0d2a2a8c280896280af1a2c360878d0112019402b40899106077434a8a62809f18948ec8663281600c408e404d85ee013c0448023002a024422c8023016238ac259804c816300dc8b7888281230bdc222801480cb17740324089809e0bdc011801501121dbc2598e2b10820136a5282b3025e0132044c2f7009e469400a40478c4a1aa4202804680eb1894023c0470dad013e17b8015009e0186011862522120e1c199840323b1013e17b80150ab60bdc027405792ea2b3c581934115f5013e28482a3270e0482026c2c5255100960128988806b1e2419b40258a022cfa00bc98d13124e1c4ac401580060be400a8017040a36b4011889d0b2a15a4985918d0b360c9c12c8025089a46cc01a804d14b24f9c5ea80991af90136026804f00ae27ec55f8abb0382112a02bc2a100ea29442dc8a4a809f299c50386dd0bd101364be896913c60a841268c5d21d900d6011889d16a62d5c5398b5d0b762b52012c00305f2005c98582051b5a0964011889d064e0754012803508f601260e481c1147d00d60ea8b5715aa00e41bd4025804625f44f4898f139a015c12689e2802f000c00b82f9113a101c00a80230c36022499792d2802f013c012800305f2005c61d800305f227a41578a58802f0184012800305f2013c00b8ab3055e27ea00bc061004a000c17c804f002a005c026804900ea294401a8a4680eb070419a810d0f12149c3b992f72932055c36a4049960a1a34024404d85f2186c03a8091148e0134525409183820cd42d2810d0f12058c0b3852726d637ac6024075960a0abc503406180060be40278025002a18bc4be896913aa186c02689dc809f005400b8023004a186c0278061156a25ac55e89fd09624ad2030c06100ea02440588a4d256a42dc40682dd102902c60e080b30b4a174c0b181671b56302a048c03d097101d631e89d680c325fc5868b071412174c058404f802a0094011861b265e1a2c09b92c320610096030800305f200945a68a7315aa0a845ae869b0d1a22ec00b8327002a2d5c027856d049a1dd4076876d0fd6181c30982cf09562d4c10584790b921ab496c816f076604ec594838d033a3c12030c02500060be450a8b4d15aa2d7453980150c362d4c346846f167a0a8434d868d0d8242648d5877b0a4e12ac4864025802a00945a78a750d2e008c30d92d316a9009600a80230c36009453780bf14e100960018015002e008c30d802505f2008c30d80610d16140c03692c50c0e531a030c68b128a26244ac898b08de4ad44c2880d1016054c2304025959e02fc568401780060be400b8023113a01d40128c2b27ce0182012c00305f2005c011889d004a309457f8aa9183600d63469156804b000c17c8327002e008c44e8075004a008c334901314a2254c4fd81c90ee200d2012c07500060be400b8023113a009203ac00305f2005c0118b57113a29cc56a82a10c562d32030cb1513d22b1c0e487711f4d00964be80251609015e4a9896924c2114a026c56b0d1a1a6c80686c120621dac3c4877b28960e8c04840258392078a00bc00305f20c9c00a8025009a2274334801700924034360876b0ef6015c1508301048e38c403a856b0d3a0b3c03090110412493c12d90310123169c1dd406183aa2d7401c90310b4e3a4202bca7312d24dfc554404d80c201349978057070a220a02bd32f064e015c048868b1106174c12b82e08123) (ReplayFast.packedGroup 6 0x1d6050898e809f06dc03a804f0cfa384a083c12700020264314405582fe27944d789dd137601544ea40f5942a2ca41728b36814326bc4a980a1139901de0ea807681d7291c5a68ab3180a07a458240c3969a09d407540a583aa1a3413a8c58803b4b3c07a90ab0146029411f80c3003a0892031c59100c5040634686c10f221dec3eb86e11dce17642b68c3c805b2d6c5a6802d16a501be354806f00ce0aac1db406782d2019a075cc05148e2c142db8ab2807b27344a9803d2025039609c81a90db5032e4be89e512d2263c29189e280430324065887910be22ec49d893f0c8e0082062c98f166e13d45a1405d969a017459b40a79ebe029c9b9407194aa2c444f2807116b5029e024803c810721e442f889f111222ec0f4890680ef2854594803900bd01c656181e9182101be25f84d900cf42a436d406182f206bc0d886da807b25f41848968804f00cc083811109d100460258280801f00440138069001d009e0088fd30022009c1ba8205007a0bdc71380590b7e063c09980610b2a0a0ca1740618022081401e82f71c4e009c2df805902660444030818f00ce50749f48c532621019e0088205007a0bdc71380270b7e0164099811727ed018600880611fa50146950805118d6027c21b80c50cdd018601e8011004e01361ba820505ee389c02c86ab0b7e063c021c53b063604ca013c0111fa60044102803d05ee389c02c8027054e52ec026804300c205440998259022221c42ca82ef05e24fa410e832b01aa019c21690d680cf0a7400340618022081401e82f71c4e01640268027054e0ddc097837f042647342bc8305067a3fbc05e85350a1e020c64784a101a6149c2818847106a20ec1438862804f00447e9803d054e0044355820505ee389c02c804d0d16018402d8133004e0444178820b0202206c3ee8569008601c4a178695073216d2030d11100b204bc266837f04261a2415c8579060a3fbc05e85350106323c8d284a0809b01a4008403d80ce004200bc0d71d1d004602680170022003c311887b0682000c35782210f0d004601e8061054e005c026806f002201dc01480ea80ef1dbc35882a700ee04c409780a70d9a31ac06e8373226e10f206ec31d0065029e03b812f0262006435882a7013a00c4032409d8d620a9c019821905da046417840778596037a00cc6b1054e098c1c3819f088a073c94180d9080609ac21d8437215602741b9803304ee0392008c01700de00f4030804d017601dc00c86b1054e029c71380df021a080c89b91110021029e2968151014e037400d92a100a204ca086c6b1054e037c89b813c80ef02ec24681c7120202e42f286b1054e027c21f836d01be0544083813301ba044403b40df9c4e073c13b40bb8d620a9c1318387033e111494180bb027a09ac00cc019017102ee246917f05361792032c131025e0192054c18d05cd021614d80a880df0184026806f002e00f404282a70176010c06f810c8233052c2aa40df8d161e443eb80de821b075421240df8d62010c15384b30d1219ec2b48df481771ac413282fa810b0184026806f007a010c15380170d661aac1318387033e473425991a5088a15a406f81f903fa1614015911106a2036405d928721c23f5c9c083bb0109037e15384cf222216140148219080608f2037c061007a043403781f90086005c06f826500861a2c80683a7101a42ec16440df81be142208ac21d044e40ac0f2410d80c20a9c026810d0706043e2a180d2821b01bc00b81f90b5e125c3aa406f807a01841538017009a1acc713806f12061ac406381d9041608740f980190096091408688a501a6026c2a28200821b1a2c132881b00e214243ee83f507320f32084d1cb25760a5a070d4e9025a01ea037c061009a389c01e80170d56098c1c3819f1206036400c81f2807b038401e806f002e018402681df01570b040788227043a080c15381fd0b861a0c055866b001243bc05c946504d502ae246820303fa0a9c335866301720a6c11380b50156051419482eb2196048a070c03d00de018402680e101e3080c0fe82a70d62170c17882ed0b020524a74827681c300f40fe820301c21964030822703f20a9c00b85c30ad216040788391058206f2078c0432256134407882d081c300f41138061043a080c0fe81f900de005c02182a70b861a0c2b486650cd6189c2fa81090012038419f849d01b20eec28240e18d0643bc9ad942f01c2456a084c017007a089c1018061054e07f42e1856903f2010c89583bb0a1103fe153827707c6052409181af1cad023e1c89481054a187201ec06f002e0184153804d1c4e00f435880e7026204bc3b780250832024c0478095017a14fc21d80830161039e35882a71c4e054406380910212039c0a886b101fe02542fa816b0a764c02084c21d0bfe18043318495091a0e5c004814b245903fe21d84370de601448bf8e2881cf1234020c6cd016100f6030804d1c4e0a9c00b80430d160104098812f0966473416285690b021e443eb84cf06b60e442c5803d01cd010603086b1054e0134713806f002e05442968091018e010407b868301f203fc05886cd03b60fac27540ff8d0608740a8809101fb03f472b814b029204cc00c8903015503f62aa93ff09a503e6300811d0cc503de9fb86170bfe189ca594041a3960a5c2fa8040818f0a9c17890d9018d)) (q (ReplayFast.packedGroup 6 0x215474a8676802f23cc61d4011843208742f3400b800e000c0348e2703fa080c039808f027d00062228017008e0e1c8c98007001e032400582a7019a067c2018343232600d400088a48017002c01a8017001e011c8c980c9004e1aa400381f302a2080c008400b801e005c0239193006a03240138107070e001c00582a7019a067c713840303f20d0c0bf809703d61b22005c0350002005c00780472326032401380070016025c354805f04060dc4027827706a205ca02fc2c3010e01fc1b8400b820e04042ea8bf509e23082000c0172326003c01a80470192009c1c3800721f2000400586a903e60544101804b021a0902000c017001e011c8c980c921f20e1c000800b831a03440544001802e003c02391930192009c01a800b012e0d941c6854306be1aa403090fd01ca157406080a3000100d600b800f008e464c0648027070e001c8d28e2b2976075402f82a7019a067c20180d9006a025c1d88081020900d602f82a7239a15a48d28e2b001e52ec00b9193008e049403a80c9004e041c0388035011101c65a980711651022634688050f221cd43eb8ee7178628a45768249177d017e0078e2b2976005c8c98047234a049403a812f0192009c08384b30d52001c02f8097276a0eac13b8387120602bc18b4071967a2d5c5a183ff2379017e080803589fe03aa018ce2703fa0222013c6a9000e081401f8fd30b2a01641a68903015e4c2c1a28026802f001c7ed80e90242001c00780170062045c01681f9006a389c09294bb025500d60078121002e047c018c031002e003c07481210d52001c10281d500e20a9c0668e27024a52ec06785a100ee01d4183804900be1a3c806803480bf2ef402f8a3080e30814354807102a20a0404086e70db20434629823c80e3081416180870b361a1c15583e9276900c609088a5002f003c07481210d52001c25984450192005ca348107005a1a3480687891c560494a5d813100ea012403882a7019a035c018817d068a02042ce40d7854e38ac09782d104ee08641768307257a08f2038c1070d1a029c0384017801e03a422280c90242001c00b82a7239a15a40338107012e001434681eb201a3b9c3fb8bd317862f341798bd080cf08142bb857905a2389a00bc121093e111400780e9000e005c0338106802f003c06484b3040a035c0978131060a005ca5d81250d520f7c210807481af0b0c06b84d481d303a403491930242003c09181292976049403b812b80ea05fc2d0806f0b6640343c885d10ad61fdc3eb8fa908ea13d48cc8bc282530a9c0c18007019a1aa40078e2703fa080c39884450be6018420a80ef0c0614c40194123a32603a403482a70306003c8e684451c56160c092808305a103a6074806923260484007811f82fe018c06240e982421aa4003800f096611140918fdb01d238ac092812f026207ec04182c5075617c2074c097000a0294074811f16a60ab4594411f9036427408f82ad178613fc4d741238aea201c38e80168243150c09084670aca022a090c00f000e1afc2ad8069234a06342f9835f21f20a442a180ef1b86036208fcb0b149630242d68aba823b16ac5e9411b90aa2f1c2e885aa823320143c887b50fae163c33a856b09962fd208bc17f10361e443f187d70232045c42a9251188e2f4c7ab8bfc823330d461b8c2f01ea4cb2083cbc9186a2c145238c0501ea059c33640f584aa30d2077c8fd126623ac491841f127d032e109913708f901d60ea8074819324ec43c889f11d6148448340998d1a0462041c87910be227c45d8923120e07042c3406f9236275202ec05d0d1a030a02ec03d201a012498e404f897e0eda010d01126e604a200ec17f00ba2d6a003c00705ee005417c800f003a0084027806f008e111415e817f010600f4041817f00921b0440d90110ef61f8c08e86e1023e041c08d408381ea263a037c2f90042013c0bf800f000e0bdc00e8055019201240ea809902524042031c0a70b41013e01082f705f2003c00a86a9096611140658387009e01bc7158125057e0acc097813101064aa4031922d09d216442a78033080607c411f808107d60b9c333406389664aa4354806281d7175461040cb85f2003c17b8015088a0084003801d01861a34715812500e2029c03b4067812e00140804021857a001c0ea802101960bdc00a86a9261604341028595015e166c17c800f088a01840338db101d5019e34183870d5203bc03380ad034d03be19c81ff1ffd032e10285950d06166c17b80150d520e3c15c80ee8043003c17c82051b5a001c0ea82f7003a032c01080c9013229540948bfd18521a3c80940c9942a2cdc093807681330124053868f18a22ef404c8a30804308146d6800703aa0bdc00a86a905f2003c259844507be04ec0108e2b056604bc09883052551008605e80c9053a0082075c80110f2227c6a68888800f0bdc00a835f1002048400782f9234a43f40d786a90a86039400e80070016025c1c683650aba0af4000cd5d03020002003c2f7003a003c17c801506be04848d2817f21fa06bc6d580c121f20a44183828500aa048c09282bf02a201c407582531ebe001c2e88b52824703d47af8a55020e2ff2090c01506be43f40d98543040a3f7c2ca411f94ce2acc54f8da7157d047654d8bfb24822bda08cc1eb022f163c7bd856b1879043611281ef08d9) (q (ReplayFast.packedGroup 6 0x4c0f9801f003701641384013800e006400a82f7000a1ac40638219043a00241538001002612ec890807b1cae044413340138a5a004c02c80388033001c007800904de005415382f70002389c0fe82050406073c0068037124624fc32d893a800b0024003801505ee0a9c35880db001e09bc32180010ede12cc01d80051e4a473407a856900320f54098800100760a9c17b802b01f50066000803b054e0bdc0184009800e005415382f7001201f400d82030031006e003801500020bdc00486b100fa009c10e82a700320164025817080330544009c52d0023006c0994009802a1ac415382f71c4e00440fe82030b861a0c0c4853102f205143f382f4800f0004003800900260a9c066801d033e0e1c0178019017600b4009401980020a9c066819f070e00bc35591cd02620b0401285bf0b0a00a400c402f8c4a4424135808c805b00040268fd280570864032401d8012004c15380cd0002001c713803f03fa080c0cf801d039e003401580e301710076312910904d6198a009c445000e00041c3801322fe4b6c246829b0c4a23e404f807880270004003801d114a1aa400080090ede12cc71582c1005900360b58033016a4aec1a68012800f00240008007006a00bc00681d707ba448400f80de801b00bc01a80070d560a9c000800f007a07e40fe8203001a0e940309187016a0b04298816a807b003c017803502fe002400382a7019a1aac0008e27022614b408785a10b6601bc93f835b286a0fec452803d04e207ca01ec1d5019a17cc01e8081048900f606c8345064606e2017c00f006a001c15380010ede469401791cd012e00140fc85690776275427f8c1a806b001c3558009000208140c785bf0042389c222852d006a00e60288598806b14b43558389008500be00780070012389c092800100ae3554041400d82fe168403790850b65001e222802f001e001c2ad800c805f003c00380010ede469404b8005014a005a016c02d026203ec813810c805b01ac161830d05520432003c001040a063c2df8006804308142df88070aea1c741ba838900b60b0c342828907121662004c2bb001100360bf80028013111400082f7001a0074224800f018a003c00082f700121124006801d114a45fc149805c803b43e41af85430c660c940d492de801b0024224817f05ee0004007801d0006075c006802c8007018c50a8ad500722cf400181d2803b0bdc2ad4017801a263c27f8b42801b00f401080a7065d002600085bf031e0bdc003c55b1149000e50a898f024e2cda000c0070002000c0068009002e0a9c25d86b1052e44dc00e8069001606fc013821d00f6395c28c81db1bd6137c1fa401da982105c9a880d51d02147a004c0070002000c35280088017000c25a8d55005e04bc13b80ec8013003400380010006002c00b8009003a007e15381510211007600182a7239612ec3588205018e08741ab807b0a32395a004c0070002000c0068017024a002c25d86b100d2017c45280091b560cfc740401780060a9c8e584bb1c4e07f41028011039e4aeca45401180064484713820303fa1ac415380f1029e08740a480e11cad002e003800100061ac400682a71aaa002c09781310022032a005c0070006002c02240119aaa000c05f80ec801b001c00080030d4a005c16080070002000c358800d002e009c10e8151002200d42968585037e003c064817f2976049400f82a727ee014c00e807703aa0284806851300921e2412282932842241200ec0d30a8a135c0d083f08023005c16080070002000c358800d002e009c385852d02a20a9c01a81d92976049400f800f002203dc07c801d0162076c1f5922c803b19ac11783f880231c2c10e80ef00220074341812b009e15640d04035802e007c003800100060a9c007820500d203242ca930b015a15dc00d4017801a003c00f80070002000c35882a71c4e07e40fe8205040600d40648017039e037c1b0816b075615a403883bb0236071c08a936505e20bb40a582112192199201ac00f000e00040018e27040a080c0fe81f9003e003415380f10b86087411582270d0615a42c080350cd617f407f4035831201540a48531006a322a013c0030582031a00fc0070002000c352800f0002007c006838d00e6010436280070006032435880270a5a01c40fc80c7043a229404280470a52122406c8545029613b2023c0850135010601382c10002001c00186b1001a007c013812500be14b40a882a7018e024407c804102a214b404880470d06087407e405f801e001c001817f00e6017c002900d0f2207e441687d7018e19dc9118010804f001c00080030d4a001c00080031c4e4b3c0fc800d003e0e34007802700ea03c400483db04560f5a00fc0070002000c358800d040a0a9c16193cd1fa5003600380010006003c25980670d4a13440929469010619eca34800309661344098812f003e0dbc0fe800d013a0fb418e4067800e1d1c03f80070002000c35882a7001e032403382fa810f000c04e86cd01b9019e259806727ed01161538e2703fa0814101804480ff001c00080030d620a9c03482fa80eb07e4038807386ca0b7a038c099002f005c05b405f82fe40343c8882d0fae19dc08c885524a20472027c04f0c021054a2e808a809f066432540478a92185a01ac1a502f1009e0bf8005201a1e4434f882d0fae) (ReplayFast.packedGroup 4 0x870900021ab400182f7054e088417680050012001c8a994e88013000c17b82a7000208849729285000a052c35682ed001e001c0498095017a53a443c889f1176217c48382fd03a207040b3888b1275001e00082a70d5a0bdc11092e502920ba411980c70d5a088405992e5029603340cb81ad068203647ec81031bca2292002c00100060a9c17b822125ca052c0078e2703fa080c1748571017a21e444f893b03a2459a001c015088a00240078001002a03cc0038003001e1a3c0bf80690009001e0048001001e001c085806d01861a3400b40098ab60052003d18d0003001c00a86a50001001e8c98000800b2bdc54d8b3717fa1b5420040018002001c00a82a7000a00240058011002607f410181cf01720032009c0150d620a9c17b80011c4e031c10c810903e614b400d4011802a0a9c17b8001040a1654a12803f0aee15e4008400b800e00543588009000a0bdc00080210156039a004c005000e38ac0048131025e000400a86b100761dbc15382f700ca00940148086801338ac098812f0002001c00a803b000a0a9c17b800f0046002c8b689431266227c45d8923120e245434c830f26d90016003801500121ac400280190026081410181f2802700640028007002a1ac400480010a5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36375 : (runProg 6 (evenMask 217) (s36375,get4 s36375 0) p36375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h22 h28 h30 h44 h46 h54 h61 h64 h76 h84 h90 h94 h107 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s36375 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z899 90),(R (R Z4967 u78 78) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1893,Z5788,Z1893,Z1893⟩,⟨(R (R Z2769 u118 118) u125 125),Z7220,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u84 Z186 84),Z4341,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1161 71),Z5450,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,Z6724,Z2058,Z2058⟩,⟨(R u121 Z2957 121),(R Z7447 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4632,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5571 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2261 44),(R Z6843 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3359,(R Z7647 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z654,(R (R Z4826 u76 76) u96 96),Z654,Z654⟩,⟨Z1753,Z5681,Z1753,Z1753⟩,⟨(R u121 Z2550 121),Z6976,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,Z7788,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z952 84),(R Z4997 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1925,Z5845,Z1925,Z1925⟩,⟨Z2851,(R Z7276 u116 116),Z2851,Z2851⟩⟩,⟨⟨(R Z295 u78 78),(R Z4420 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1248 57),Z5488,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2078,Z6756,Z2078,Z2078⟩,⟨(R u121 Z3046 121),(R Z7477 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4686,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1597,(R Z5595 u96 96),Z1597,Z1597⟩,⟨(R (R Z2345 u110 110) u125 125),Z6868,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3425,(R Z7676 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R Z4846 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1787 u43 43),Z5697,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2617,Z7024,Z2617,Z2617⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4004 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5041 u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1977,Z5866,Z1977,Z1977⟩,⟨Z2869,Z7326,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z320 71),Z4469,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5505,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u121 Z2126 121),(R Z6783 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7537 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4730,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1672 1),(R Z5633 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2432 107),Z6894,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3489,Z7722,Z3489,Z3489⟩⟩,⟨⟨Z770,(R Z4878 u76 76),Z770,Z770⟩,⟨(R u44 Z1820 44),Z5732,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2658,Z7073,Z2658,Z2658⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4046 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u22 Z1088 22),(R Z5425 u93 93),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u71 Z2018 71),Z6497,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2914,(R Z7386 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z337 7),Z4506,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,(R Z5526 u93 93),Z1379,Z1379⟩,⟨(R u107 Z2234 107),Z6817,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3318,Z7599,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z564 44),(R Z4807 u76 76),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1720,Z5655,Z1720,Z1720⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6926,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3547,(R Z7760 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),(R Z4898 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1836 44),Z5771,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2680,Z7140,Z2680,Z2680⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z910 90),(R (R Z4978 u78 78) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1898,Z5830,Z1898,Z1898⟩,⟨Z2826,Z7239,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4364,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5459,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2064,Z6733,Z2064,Z2064⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7454,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4652,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,(R Z5578 u93 93),Z1554,Z1554⟩,⟨(R u44 (R Z2267 u43 43) 44),Z6849,(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,⟨Z3382,Z7654,Z3382,Z3382⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4832 u76 76) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1757,Z5685,Z1757,Z1757⟩,⟨Z2576,Z6986,Z2576,Z2576⟩,⟨Z3615,Z7798,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),(R Z5010 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5850,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2855,(R Z7281 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z304 7),(R Z4440 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5492,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2082,(R Z6762 u116 116),Z2082,Z2082⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7502 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4696,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5606 u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2403,Z6873,Z2403,Z2403⟩,⟨Z3441,(R Z7691 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z739 71),(R Z4852 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1791 u43 43),Z5701,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2621,Z7038,Z2621,Z2621⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4022 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1025 22),(R Z5048 u78 78),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u7 Z1987 7),Z5871,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2875,Z7344,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z325 71),Z4476,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R (R Z5509 u93 93) u96 96),Z1358,Z1358⟩,⟨(R u44 Z2151 44),Z6795,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7554,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4741 u76 76) u78 78),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1692 65),(R Z5639 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2439 107),(R Z6899 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3503,(R Z7736 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z777,(R Z4885 u76 76),Z777,Z777⟩,⟨Z1824,Z5741,Z1824,Z1824⟩,⟨(R Z2662 u116 116),Z7089,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4076 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R Z5431 u96 96),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6597,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7405,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4540,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1387,(R Z5530 u93 93),Z1387,Z1387⟩,⟨(R (R u107 Z2238 107) u108 108),Z6821,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3326,(R Z7616 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z611,(R Z4811 u76 76),Z611,Z611⟩,⟨Z1729,Z5659,Z1729,Z1729⟩,⟨Z2507,Z6937,Z2507,Z2507⟩,⟨Z3572,Z7770,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R Z4903 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,Z5775,Z1848,Z1848⟩,⟨(R Z2692 u20 20),Z7158,(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R (R Z4987 u78 78) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1905,Z5835,Z1905,Z1905⟩,⟨Z2833,(R Z7252 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4380 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5466,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2070,Z6742,Z2070,Z2070⟩,⟨Z3018,(R Z7459 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),Z4666,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1558,(R Z5584 u93 93),Z1558,Z1558⟩,⟨(R (R Z2316 u46 46) u61 61),Z6855,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3388,Z7660,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4837 u76 76) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,Z5689,Z1761,Z1761⟩,⟨(R Z2586 u54 54),(R Z6995 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3627,(R Z7815 u116 116),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),(R Z5019 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1954,Z5856,Z1954,Z1954⟩,⟨Z2859,(R Z7297 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z309 7),(R Z4452 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5496,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u57 Z2100 57),Z6767,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7513,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4703,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1614,(R Z5612 u96 96),Z1614,Z1614⟩,⟨Z2415,Z6886,Z2415,Z2415⟩,⟨Z3447,(R Z7703 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),(R Z4861 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,Z5705,Z1797,Z1797⟩,⟨Z2632,Z7055,Z2632,Z2632⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4030 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1062,(R Z5052 u78 78),Z1062,Z1062⟩,⟨(R u7 Z1995 7),Z6041,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2884,Z7363,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z329 71),Z4490,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R (R Z5516 u93 93) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6805,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3255,Z7570,Z3255,Z3255⟩⟩,⟨⟨Z548,(R (R Z4748 u76 76) u78 78),Z548,Z548⟩,⟨(R u65 Z1700 65),(R Z5644 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2451,Z6911,Z2451,Z2451⟩,⟨Z3519,(R Z7743 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R Z4889 u76 76),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨Z1828,Z5748,Z1828,Z1828⟩,⟨Z2667,(R Z7118 u28 28),Z2667,Z2667⟩,Z3775⟩⟩,⟨⟨⟨Z141,(R Z4103 u78 78),Z141,Z141⟩,⟨(R u7 Z1139 7),(R Z5438 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z6714,Z2041,Z2041⟩,⟨(R u57 Z2939 57),Z7425,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4570,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R Z5545 u93 93),Z1391,Z1391⟩,⟨(R u44 Z2253 44),(R Z6827 u116 116),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3335,Z7622,Z3335,Z3335⟩⟩,⟨⟨Z625,(R (R Z4816 u76 76) u93 93),Z625,Z625⟩,⟨Z1741,Z5665,Z1741,Z1741⟩,⟨(R u57 Z2521 57),Z6950,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3589,Z7776,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),(R Z4956 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1866 u108 108),Z5779,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7173,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z945 84),(R Z4991 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1921,Z5840,Z1921,Z1921⟩,⟨Z2847,Z7265,Z2847,Z2847⟩⟩,⟨⟨(R u22 Z267 22),(R Z4404 u93 93),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u84 Z1215 84),Z5470,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2074,Z6751,Z2074,Z2074⟩,⟨(R u57 Z3029 57),Z7469,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4674,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1574,(R Z5590 u96 96),Z1574,Z1574⟩,⟨Z2334,Z6863,Z2334,Z2334⟩,⟨Z3415,(R Z7671 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),(R Z4842 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z5693,Z1765,Z1765⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7007 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3645,(R Z7825 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3992 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1013 84),(R Z5037 u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1973 u118 118),Z5861,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2864,Z7301,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z316 7),(R Z4462 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 Z1322 90),Z5500,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u121 Z2119 121),Z6772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z7525 u28 28),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z499,Z4712,Z499,Z499⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5616 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u43 43),Z6890,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3470,(R Z7716 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z754,(R Z4865 u76 76),Z754,Z754⟩,⟨(R u107 Z1808 107),Z5713,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2652,Z7060,Z2652,Z2652⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4038 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5056 u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u71 Z2010 71),(R Z6341 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7375 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4498,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,(R Z5521 u93 93),Z1372,Z1372⟩,⟨(R u107 Z2228 107),Z6810,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7588 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4800 u76 76) u96 96),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1706,(R Z5649 u96 96),Z1706,Z1706⟩,⟨Z2463,(R Z6922 u28 28),Z2463,Z2463⟩,⟨Z3527,(R Z7754 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4894 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u44 Z1832 44),Z5765,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2672,(R Z7131 u28 28),Z2672,Z2672⟩,Z3782⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4116 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1146 7),Z5444,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,Z6718,Z2052,Z2052⟩,⟨(R u57 Z2947 57),Z7438,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4580,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5550 u93 93),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u44 Z2257 44),Z6838,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3352,(R Z7641 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4822 u76 76) u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1749,Z5669,Z1749,Z1749⟩,⟨(R u121 Z2542 121),Z6965,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,Z7782,Z3595,Z3595⟩⟩,⟨⟨Z864,(R Z4963 u78 78),Z864,Z864⟩,⟨(R (R Z1870 u108 108) u116 116),Z5783,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2761,Z7195,Z2761,Z2761⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R Z4972 u78 78) u93 93),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1894,Z5821,Z1894,Z1894⟩,⟨(R (R Z2770 u118 118) u125 125),Z7221,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z189 u76 76),Z4342,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1163 71),Z5451,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2059,Z6725,Z2059,Z2059⟩,⟨(R u121 Z2961 121),(R Z7448 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4636,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5574 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2262 44),(R Z6845 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3372,(R Z7651 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z657,(R (R Z4828 u76 76) u96 96),Z657,Z657⟩,⟨Z1754,Z5682,Z1754,Z1754⟩,⟨(R u121 Z2551 121),Z6977,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,(R Z7789 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R Z4999 u78 78),Z961,Z961⟩,⟨Z1928,Z5846,Z1928,Z1928⟩,⟨Z2852,Z7277,Z2852,Z2852⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4422 u96 96),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u57 Z1253 57),Z5489,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2079,Z6757,Z2079,Z2079⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7478,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z436,Z4688,Z436,Z436⟩,⟨Z1598,(R Z5596 u96 96),Z1598,Z1598⟩,⟨(R (R Z2346 u110 110) u125 125),Z6869,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3427,Z7677,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),(R Z4847 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,Z5698,Z1788,Z1788⟩,⟨Z2618,(R Z7025 u116 116),Z2618,Z2618⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4008 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5042 u78 78),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1981 7),Z5867,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2872,Z7332,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z321 71),Z4471,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5506,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u121 Z2128 121),Z6787,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3211,Z7540,Z3211,Z3211⟩⟩,⟨⟨(R Z519 u43 43),Z4732,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1677 1),(R Z5636 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u107 Z2433 107),Z6895,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3498,(R Z7733 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z771,(R Z4880 u76 76),Z771,Z771⟩,⟨Z1821,Z5736,Z1821,Z1821⟩,⟨Z2659,Z7074,Z2659,Z2659⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4048 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),(R Z5426 u93 93),(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z6545 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7387,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4507,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1381,(R Z5527 u93 93),Z1381,Z1381⟩,⟨(R u107 Z2235 107),Z6818,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3319,Z7606,Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4808 u76 76),Z599,Z599⟩,⟨Z1723,Z5656,Z1723,Z1723⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6930 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3548,(R (R Z7761 u28 28) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z827 1),(R Z4899 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1837,Z5772,Z1837,Z1837⟩,⟨Z2683,Z7144,Z2683,Z2683⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R (R Z4979 u78 78) u96 96),Z917,Z917⟩,⟨Z1900,Z5831,Z1900,Z1900⟩,⟨Z2827,Z7242,Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4368,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5461,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,(R Z6738 u28 28),Z2067,Z2067⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7455,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4654,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1555,(R Z5579 u93 93),Z1555,Z1555⟩,⟨Z2295,Z6850,Z2295,Z2295⟩,⟨Z3384,Z7655,Z3384,Z3384⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4833 u76 76) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1758,Z5686,Z1758,Z1758⟩,⟨(R Z2581 u54 54),(R Z6990 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3616,(R Z7801 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z999 84),(R Z5015 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5852,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2856,Z7282,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z305 7),(R Z4442 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5493,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2083,Z6764,Z2083,Z2083⟩,⟨(R u121 Z3057 121),Z7503,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z462,Z4698,Z462,Z462⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5607 u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2404,(R Z6876 u116 116),Z2404,Z2404⟩,⟨Z3443,(R Z7692 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z740 71),(R Z4853 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1793 107),Z5702,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2622,(R Z7043 u28 28),Z2622,Z2622⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4024 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1028 22),(R Z5049 u78 78),(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨(R u7 Z1990 7),Z5872,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2876,Z7347,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z326 71),Z4484,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1359,(R (R Z5511 u93 93) u96 96),Z1359,Z1359⟩,⟨(R Z2161 u46 46),Z6799,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7555 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4744 u76 76) u78 78),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1694 65),(R Z5640 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2440 107),Z6900,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3505,(R (R Z7739 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z779,(R Z4886 u76 76),Z779,Z779⟩,⟨Z1825,Z5744,Z1825,Z1825⟩,⟨(R Z2663 u116 116),Z7098,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4080 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5433 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6653,Z2030,Z2030⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7416,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4548,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,(R Z5531 u93 93),Z1388,Z1388⟩,⟨(R (R u107 Z2239 107) u108 108),Z6822,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3327,Z7618,Z3327,Z3327⟩⟩,⟨⟨Z620,(R Z4812 u76 76),Z620,Z620⟩,⟨Z1735,Z5660,Z1735,Z1735⟩,⟨(R u57 Z2509 57),Z6938,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z7771,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4952 u78 78) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1851,Z5776,Z1851,Z1851⟩,⟨Z2719,Z7160,Z2719,Z2719⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),(R (R Z4988 u78 78) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1914,Z5836,Z1914,Z1914⟩,⟨Z2836,(R Z7254 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5467,Z1182,Z1182⟩,⟨Z2071,(R Z6746 u116 116),Z2071,Z2071⟩,⟨(R u57 Z3019 57),Z7461,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4667,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1560,(R Z5585 u93 93),Z1560,Z1560⟩,⟨(R (R Z2318 u46 46) u61 61),Z6856,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3390,Z7661,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),(R Z4838 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,Z5690,Z1762,Z1762⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6996 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3635,(R Z7817 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3974 u76 76) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1007 84),(R Z5020 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1957,Z5857,Z1957,Z1957⟩,⟨Z2860,Z7298,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z310 7),(R Z4456 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u90 Z1317 90),Z5497,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6768,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3071,Z7516,Z3071,Z3071⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4704,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5613 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z6887,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3451,Z7706,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z748 71),(R Z4862 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1799 107),Z5706,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2634,Z7056,Z2634,Z2634⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4031 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5053 u78 78),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u7 Z1996 7),Z6077,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2885,Z7364,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z330 71),Z4491,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1366 u28 28),(R (R Z5517 u93 93) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6806,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3256,Z7572,Z3256,Z3256⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4749 u76 76) u78 78),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u65 Z1701 65),(R Z5645 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,Z6917,Z2454,Z2454⟩,⟨Z3521,(R Z7748 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4891 u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u44 Z1829 44),Z5750,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2668,Z7119,Z2668,Z2668⟩,Z3776⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4104 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1141 7),(R Z5441 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,Z6715,Z2042,Z2042⟩,⟨(R u57 Z2941 57),Z7427,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4571,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,(R Z5546 u93 93),Z1392,Z1392⟩,⟨(R u44 Z2254 44),Z6828,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3339,(R Z7633 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z638,(R (R Z4819 u76 76) u93 93),Z638,Z638⟩,⟨Z1743,Z5666,Z1743,Z1743⟩,⟨(R u121 Z2535 121),Z6953,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,Z7777,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R Z4959 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1867 u116 116),Z5780,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7181,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z947 84),(R Z4992 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1922,Z5841,Z1922,Z1922⟩,⟨Z2848,(R Z7270 u116 116),Z2848,Z2848⟩⟩,⟨⟨Z269,(R Z4408 u93 93),Z269,Z269⟩,⟨(R u84 Z1227 84),Z5471,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2075,Z6752,Z2075,Z2075⟩,⟨(R u57 Z3031 57),(R Z7472 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4676,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1577,(R Z5591 u96 96),Z1577,Z1577⟩,⟨Z2336,Z6864,Z2336,Z2336⟩,⟨Z3417,Z7672,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z719 7),(R Z4843 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1768,Z5694,Z1768,Z1768⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7010,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3647,(R Z7830 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3996 u76 76) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),(R Z5038 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5862,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2865,Z7304,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z317 7),(R Z4464 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5501,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6773,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7526 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z514,Z4716,Z514,Z514⟩,⟨Z1659,(R Z5626 u96 96),Z1659,Z1659⟩,⟨(R Z2427 u43 43),(R Z6891 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3471,Z7718,Z3471,Z3471⟩⟩,⟨⟨Z758,(R Z4866 u76 76),Z758,Z758⟩,⟨Z1814,Z5714,Z1814,Z1814⟩,⟨Z2655,Z7062,Z2655,Z2655⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4040 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1077 22),(R Z5419 u93 93),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u71 Z2012 71),Z6425,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7377,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4500,Z334,Z334⟩,⟨Z1373,(R Z5522 u93 93),Z1373,Z1373⟩,⟨(R u107 Z2230 107),Z6811,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7591 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z557,(R Z4801 u76 76),Z557,Z557⟩,⟨Z1712,(R Z5650 u96 96),Z1712,Z1712⟩,⟨(R u44 Z2472 44),Z6923,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3531,(R Z7756 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R Z4895 u76 76),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u44 Z1833 44),Z5768,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2674,(R Z7132 u28 28),Z2674,Z2674⟩,Z3783⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4316 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1148 7),Z5447,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2053,Z6719,Z2053,Z2053⟩,⟨(R (R u57 Z2948 57) u61 61),Z7443,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4582,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1459,(R Z5566 u93 93),Z1459,Z1459⟩,⟨(R u44 Z2258 44),(R Z6839 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3353,Z7642,Z3353,Z3353⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4823 u76 76) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1750,Z5670,Z1750,Z1750⟩,⟨(R u121 Z2544 121),(R Z6972 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3596,Z7784,Z3596,Z3596⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4964 u78 78),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1871,Z5784,Z1871,Z1871⟩,⟨Z2764,Z7196,Z2764,Z2764⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3839,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z4975 u78 78) u93 93),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1895,Z5826,Z1895,Z1895⟩,⟨(R Z2771 u125 125),Z7231,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z194,Z4352,Z194,Z194⟩,⟨(R u71 Z1165 71),Z5452,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2061,Z6728,Z2061,Z2061⟩,⟨(R u121 Z2962 121),(R Z7450 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z386,Z4640,Z386,Z386⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5575 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 (R Z2263 u43 43) 44),(R Z6847 u28 28),(R u44 (R Z2263 u43 43) 44),(R u44 (R Z2263 u43 43) 44)⟩,⟨Z3373,Z7652,Z3373,Z3373⟩⟩,⟨⟨Z663,(R (R Z4830 u76 76) u96 96),Z663,Z663⟩,⟨Z1755,Z5683,Z1755,Z1755⟩,⟨Z2556,(R Z6980 u116 116),Z2556,Z2556⟩,⟨Z3613,Z7790,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5000 u78 78),Z969,Z969⟩,⟨Z1931,Z5848,Z1931,Z1931⟩,⟨Z2853,Z7278,Z2853,Z2853⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4428 u96 96),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u57 Z1254 57),Z5490,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2080,Z6758,Z2080,Z2080⟩,⟨(R u121 Z3048 121),Z7492,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,Z4692,Z440,Z440⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5597 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2347 u125 125),Z6871,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,(R Z7687 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z733 71),(R Z4848 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1789 u43 43),Z5699,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2619,Z7026,Z2619,Z2619⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4010 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5044 u78 78),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1984 7),Z5868,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2873,Z7337,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z322 71),Z4472,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,Z5507,Z1341,Z1341⟩,⟨Z2136,Z6793,Z2136,Z2136⟩,⟨Z3231,Z7546,Z3231,Z3231⟩⟩,⟨⟨Z531,(R (R (R Z4738 u76 76) u78 78) u96 96),Z531,Z531⟩,⟨Z1680,(R Z5637 u96 96),Z1680,Z1680⟩,⟨(R u107 Z2434 107),Z6896,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3500,(R Z7734 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z772,(R Z4883 u76 76),Z772,Z772⟩,⟨Z1822,Z5738,Z1822,Z1822⟩,⟨(R Z2660 u116 116),Z7075,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4068 u78 78) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u22 Z1100 22) u30 30) u54 54),(R Z5428 u93 93),(R (R (R u22 Z1100 22) u30 30) u54 54),(R (R (R u22 Z1100 22) u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z6549 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7390 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4508,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,(R Z5528 u93 93),Z1384,Z1384⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6819 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3321,(R Z7610 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z602,(R Z4809 u76 76),Z602,Z602⟩,⟨Z1724,Z5657,Z1724,Z1724⟩,⟨(R (R Z2505 u108 108) u128 128),Z6934,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3550,(R Z7762 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R Z4901 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1838 44),Z5773,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2689 u20 20),Z7152,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R (R Z4985 u78 78) u96 96),Z935,Z935⟩,⟨Z1902,Z5832,Z1902,Z1902⟩,⟨Z2830,(R Z7248 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4372 u93 93) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5462,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2068,Z6739,Z2068,Z2068⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7456,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4662,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1556,(R Z5580 u93 93),Z1556,Z1556⟩,⟨Z2310,Z6851,Z2310,Z2310⟩,⟨Z3385,(R Z7658 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4835 u76 76) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1759,Z5687,Z1759,Z1759⟩,⟨(R Z2582 u54 54),(R Z6992 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3619,(R Z7806 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),(R Z5016 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5854,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2857,Z7294,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z306 7),(R Z4448 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),Z5494,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),Z6765,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7506,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z464 u26 26),Z4700,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1604 u96 96),(R Z5610 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2409,Z6884,Z2409,Z2409⟩,⟨Z3445,Z7698,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),(R Z4856 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1794,Z5703,Z1794,Z1794⟩,⟨Z2623,Z7047,Z2623,Z2623⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4026 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1032 22),(R Z5050 u78 78),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u7 Z1992 7),Z6005,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2877,(R Z7356 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z327 71),Z4486,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1362 u28 28),(R (R Z5514 u93 93) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2171,Z6800,Z2171,Z2171⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7568 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4745 u76 76) u78 78),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5641 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2444 107),Z6901,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3506,(R Z7740 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z780,(R Z4887 u76 76),Z780,Z780⟩,⟨(R u44 Z1826 44),Z5745,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2664 u116 116),Z7101,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4092 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5436 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2032,(R Z6665 u116 116),Z2032,Z2032⟩,⟨(R u57 Z2935 57),Z7417,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4562,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,(R Z5540 u93 93),Z1389,Z1389⟩,⟨(R (R u107 Z2240 107) u108 108),Z6823,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3331,Z7620,Z3331,Z3331⟩⟩,⟨⟨Z621,(R (R (R Z4813 u76 76) u93 93) u96 96),Z621,Z621⟩,⟨Z1739,Z5661,Z1739,Z1739⟩,⟨(R u57 Z2512 57),Z6939,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R Z7774 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4953 u78 78) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,Z5777,Z1857,Z1857⟩,⟨Z2735,(R Z7161 u116 116),Z2735,Z2735⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R (R Z4989 u78 78) u96 96),Z943,Z943⟩,⟨Z1919,Z5838,Z1919,Z1919⟩,⟨Z2839,Z7258,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4396 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u22 Z1197 22),Z5468,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2072,Z6748,Z2072,Z2072⟩,⟨(R u57 Z3020 57),Z7462,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4668,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1563,(R Z5586 u93 93),Z1563,Z1563⟩,⟨(R (R Z2320 u46 46) u61 61),Z6858,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3412,(R Z7665 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z713 7),(R Z4839 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,Z5691,Z1763,Z1763⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7001,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3642,(R Z7821 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3976 u76 76) u78 78),Z35,Z35⟩,⟨(R u84 Z1008 84),(R Z5031 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1963,Z5858,Z1963,Z1963⟩,⟨Z2862,Z7299,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z314 7),(R Z4458 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5498,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u121 Z2115 121),(R Z6769 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u44 Z3079 44),(R Z7520 u116 116),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z493,Z4706,Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5614 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2424 u43 43),Z6888,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3456,(R Z7710 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z749 71),(R Z4863 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1802 107),Z5707,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2637,(R Z7058 u28 28),Z2637,Z2637⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4032 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u86 86),(R Z5054 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u7 Z1997 7),Z6269,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,Z7369,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z331 71),Z4492,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,(R (R Z5519 u93 93) u96 96),Z1369,Z1369⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6808 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3257,Z7577,Z3257,Z3257⟩⟩,⟨⟨Z551,(R (R Z4750 u76 76) u78 78),Z551,Z551⟩,⟨(R u65 Z1703 65),(R Z5646 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u44 Z2459 44),Z6919,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3522,(R Z7749 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u96 96),(R Z4892 u76 76),(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96)⟩,⟨Z1830,Z5752,Z1830,Z1830⟩,⟨Z2669,Z7122,Z2669,Z2669⟩,Z3778⟩⟩,⟨⟨⟨Z163,(R Z4108 u78 78),Z163,Z163⟩,⟨(R u7 Z1143 7),(R Z5442 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,Z6716,Z2044,Z2044⟩,⟨(R u57 Z2945 57),Z7428,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4576,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R Z5548 u93 93),Z1393,Z1393⟩,⟨(R u44 Z2255 44),Z6833,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3341,Z7634,Z3341,Z3341⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4820 u76 76) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1744,Z5667,Z1744,Z1744⟩,⟨(R u121 Z2538 121),(R Z6957 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3593,(R Z7780 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),(R Z4960 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5781,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2757,Z7182,Z2757,Z2757⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R Z4995 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,Z5842,Z1923,Z1923⟩,⟨Z2849,Z7272,Z2849,Z2849⟩⟩,⟨⟨Z286,(R Z4412 u93 93),Z286,Z286⟩,⟨(R (R Z1232 u86 86) u96 96),Z5472,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2076,Z6753,Z2076,Z2076⟩,⟨(R u57 Z3033 57),Z7474,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4680,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1578,(R Z5592 u96 96),Z1578,Z1578⟩,⟨(R (R Z2342 u110 110) u125 125),Z6866,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3422,Z7673,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),(R Z4844 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1771,Z5695,Z1771,Z1771⟩,⟨Z2613,Z7016,Z2613,Z2613⟩,⟨Z3649,(R Z7832 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3998 u76 76) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5039 u78 78),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5864,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2866,Z7314,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z318 71),(R Z4466 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5502,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6780,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7531,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z515 u43 43),Z4722,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1663 1),(R Z5630 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2428 107),Z6892,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3472,Z7720,Z3472,Z3472⟩⟩,⟨⟨Z761,(R Z4867 u76 76),Z761,Z761⟩,⟨Z1818,Z5715,Z1818,Z1818⟩,⟨Z2656,Z7070,Z2656,Z2656⟩,Z3735⟩⟩,⟨⟨⟨Z87,(R Z4042 u76 76),Z87,Z87⟩,⟨(R u22 Z1079 22),(R Z5421 u93 93),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u71 Z2013 71),Z6457,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7383,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4502,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,(R Z5524 u93 93),Z1375,Z1375⟩,⟨(R u107 Z2232 107),Z6812,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3263 u125 125),(R Z7592 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u44 Z559 44),(R Z4803 u76 76),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1713,(R Z5652 u96 96),Z1713,Z1713⟩,⟨Z2489,Z6924,Z2489,Z2489⟩,⟨Z3545,(R (R Z7757 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),(R Z4896 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,Z5769,Z1834,Z1834⟩,⟨Z2677,Z7138,Z2677,Z2677⟩,Z3784⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4320 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1149 7),Z5448,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2055,Z6720,Z2055,Z2055⟩,⟨(R u121 Z2955 121),(R Z7444 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4584,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,(R Z5567 u93 93),Z1461,Z1461⟩,⟨(R u44 Z2259 44),(R Z6841 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3355,(R Z7645 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4824 u76 76) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1751,Z5671,Z1751,Z1751⟩,⟨(R u121 Z2547 121),Z6973,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3608,(R Z7785 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u90 (R u84 Z892 84) 90),(R Z4965 u78 78),(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,⟨Z1873,Z5786,Z1873,Z1873⟩,⟨(R (R Z2766 u118 118) u125 125),Z7209,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),(R (R Z4977 u78 78) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1897,Z5829,Z1897,Z1897⟩,⟨Z2825,Z7232,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4360,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5453,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2062,Z6730,Z2062,Z2062⟩,⟨(R u121 Z2963 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,Z4644,Z387,Z387⟩,⟨Z1553,(R Z5576 u93 93),Z1553,Z1553⟩,⟨(R u44 (R Z2264 u43 43) 44),Z6848,(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3375,Z7653,Z3375,Z3375⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4831 u76 76) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1756,Z5684,Z1756,Z1756⟩,⟨Z2560,Z6983,Z2560,Z2560⟩,⟨Z3614,(R Z7796 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),(R Z5001 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1937,Z5849,Z1937,Z1937⟩,⟨Z2854,Z7280,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z302 7),(R Z4430 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5491,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2081,Z6761,Z2081,Z2081⟩,⟨(R u121 Z3055 121),Z7495,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z453,Z4694,Z453,Z453⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5602 u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2401,(R Z6872 u116 116),Z2401,Z2401⟩,⟨Z3430,(R Z7688 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z736 71),(R Z4849 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1790 u43 43),Z5700,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2620,Z7037,Z2620,Z2620⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4020 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5045 u78 78),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z5869,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2874,Z7342,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z324 71),Z4474,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1352,Z5508,Z1352,Z1352⟩,⟨(R u44 Z2138 44),Z6794,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7552,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4739 u76 76) u78 78),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u65 Z1689 65),(R Z5638 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2437,Z6898,Z2437,Z2437⟩,⟨Z3501,(R Z7735 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z774,(R Z4884 u76 76),Z774,Z774⟩,⟨(R u44 Z1823 44),Z5740,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2661 u116 116),Z7076,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4072 u78 78) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),(R Z5429 u93 93),(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z6577,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7404,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z340 7),Z4524,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1385,(R Z5529 u93 93),Z1385,Z1385⟩,⟨(R (R u107 Z2237 107) u108 108),Z6820,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3322,Z7612,Z3322,Z3322⟩⟩,⟨⟨Z609,(R Z4810 u76 76),Z609,Z609⟩,⟨Z1726,Z5658,Z1726,Z1726⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z6936 u28 28),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3551,Z7769,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z843 65),(R Z4902 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1845,Z5774,Z1845,Z1845⟩,⟨(R Z2691 u20 20),(R Z7156 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R (R Z4986 u78 78) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1903,Z5833,Z1903,Z1903⟩,⟨Z2831,(R Z7251 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4376 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5465,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,Z6741,Z2069,Z2069⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7458,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4664,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1557,(R Z5582 u93 93),Z1557,Z1557⟩,⟨Z2313,(R Z6854 u116 116),Z2313,Z2313⟩,⟨Z3386,Z7659,Z3386,Z3386⟩⟩,⟨⟨Z705,(R (R Z4836 u76 76) u96 96),Z705,Z705⟩,⟨Z1760,Z5688,Z1760,Z1760⟩,⟨(R Z2585 u54 54),(R Z6993 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3620,(R Z7810 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),(R Z5018 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1951,Z5855,Z1951,Z1951⟩,⟨Z2858,Z7295,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z308 7),(R Z4450 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),Z5495,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2091 57),Z6766,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3059 121),(R Z7510 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4702,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1605 u93 93),(R Z5611 u96 96),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2411,Z6885,Z2411,Z2411⟩,⟨Z3446,Z7699,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),(R Z4857 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1796 107),Z5704,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2630,Z7053,Z2630,Z2630⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4028 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,(R Z5051 u78 78),Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z6029,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,(R Z7357 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z328 71),Z4488,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R (R Z5515 u93 93) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6803,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3254,Z7569,Z3254,Z3254⟩⟩,⟨⟨Z547,(R (R Z4746 u76 76) u78 78),Z547,Z547⟩,⟨(R u65 Z1698 65),(R Z5642 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2446 107),Z6910,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3517,(R Z7742 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z783,(R Z4888 u76 76),Z783,Z783⟩,⟨(R u44 Z1827 44),Z5746,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2665,Z7112,Z2665,Z2665⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4100 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5437 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2038,Z6713,Z2038,Z2038⟩,⟨(R u57 Z2936 57),Z7423,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4568,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R Z5544 u93 93),Z1390,Z1390⟩,⟨(R u107 Z2241 107),Z6826,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3333,(R Z7621 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z623,(R (R Z4814 u76 76) u93 93),Z623,Z623⟩,⟨Z1740,Z5664,Z1740,Z1740⟩,⟨(R u57 Z2518 57),Z6940,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z7775,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),(R Z4954 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5778,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7162,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z944 84),(R (R Z4990 u78 78) u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1920,Z5839,Z1920,Z1920⟩,⟨Z2840,Z7259,Z2840,Z2840⟩⟩,⟨⟨Z247,(R Z4400 u93 93),Z247,Z247⟩,⟨(R Z1207 u20 20),Z5469,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2073,Z6749,Z2073,Z2073⟩,⟨(R u57 Z3022 57),Z7468,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4670,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1566,(R Z5588 u96 96),Z1566,Z1566⟩,⟨Z2332,(R Z6861 u116 116),Z2332,Z2332⟩,⟨Z3413,Z7667,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),(R Z4841 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1764,Z5692,Z1764,Z1764⟩,⟨(R (R Z2610 u116 116) u122 122),Z7003,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3644,Z7822,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3990 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),(R Z5036 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5860,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2863,Z7300,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z315 7),(R Z4460 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5499,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u121 Z2117 121),Z6770,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7522 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z496,Z4708,Z496,Z496⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5615 u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2425,Z6889,Z2425,Z2425⟩,⟨Z3458,Z7712,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z751 71),(R Z4864 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1805 107),Z5712,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2651,Z7059,Z2651,Z2651⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4036 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5055 u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u71 Z2007 71),Z6313,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2897,Z7371,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z332 71),Z4494,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1370,(R (R Z5520 u93 93) u96 96),Z1370,Z1370⟩,⟨(R u107 Z2226 107),Z6809,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7582,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4799 u76 76) u93 93),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u65 Z1704 65),(R Z5648 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u44 Z2461 44),Z6920,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3524,(R (R Z7752 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4893 u76 76),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1831,Z5763,Z1831,Z1831⟩,⟨Z2671,(R Z7128 u28 28),Z2671,Z2671⟩,Z3780⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4112 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1145 7),Z5443,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2047,Z6717,Z2047,Z2047⟩,⟨(R u57 Z2946 57),Z7437,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4578,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5549 u93 93),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u44 Z2256 44),Z6836,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3351,Z7637,Z3351,Z3351⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4821 u76 76) u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1746,Z5668,Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z6962,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z7781,Z3594,Z3594⟩⟩,⟨⟨Z859,(R Z4962 u78 78),Z859,Z859⟩,⟨(R (R Z1869 u108 108) u116 116),Z5782,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2758,(R Z7192 u28 28),Z2758,Z2758⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R Z4996 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1924,Z5844,Z1924,Z1924⟩,⟨Z2850,Z7275,Z2850,Z2850⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4416 u93 93),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1235,Z5486,Z1235,Z1235⟩,⟨Z2077,(R Z6754 u28 28),Z2077,Z2077⟩,⟨(R u121 Z3045 121),Z7476,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4682,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1579,(R Z5593 u96 96),Z1579,Z1579⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6867 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3424,Z7675,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),(R Z4845 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1777,Z5696,Z1777,Z1777⟩,⟨Z2616,Z7022,Z2616,Z2616⟩,⟨Z3651,(R Z7835 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4002 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5040 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5865,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2868,Z7323,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z319 71),(R Z4468 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1328 90),Z5504,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6781,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z7533,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z517 u43 43),Z4724,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u1 Z1666 1),(R Z5632 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2430,Z6893,Z2430,Z2430⟩,⟨Z3488,(R Z7721 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z769,(R Z4876 u76 76),Z769,Z769⟩,⟨Z1819,Z5730,Z1819,Z1819⟩,⟨Z2657,(R Z7072 u28 28),Z2657,Z2657⟩,Z3738⟩⟩,⟨⟨⟨Z88,(R Z4044 u76 76),Z88,Z88⟩,⟨(R u22 Z1082 22),(R Z5424 u93 93),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u71 Z2016 71),Z6469,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7385,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4505,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,(R Z5525 u93 93),Z1376,Z1376⟩,⟨(R u107 Z2233 107),Z6815,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3317,Z7598,Z3317,Z3317⟩⟩,⟨⟨(R u44 Z561 44),(R Z4806 u76 76),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1717,Z5653,Z1717,Z1717⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6925,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3546,(R Z7758 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),(R Z4897 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1835 44),Z5770,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2678,Z7139,Z2678,Z2678⟩,Z3799⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4332,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1158 71),Z5449,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2057,Z6722,Z2057,Z2057⟩,⟨(R u121 Z2956 121),(R Z7446 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4628,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1464,(R Z5570 u93 93),Z1464,Z1464⟩,⟨(R u44 Z2260 44),(R Z6842 u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3357,(R Z7646 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z653,(R (R Z4825 u76 76) u93 93),Z653,Z653⟩,⟨Z1752,Z5680,Z1752,Z1752⟩,⟨(R u121 Z2548 121),Z6975,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7786,Z3609,Z3609⟩⟩,⟨⟨(R u84 Z894 84),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1879,Z5787,Z1879,Z1879⟩,⟨(R (R Z2767 u118 118) u125 125),Z7218,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36375 ok36375)
