import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s39548 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 7453205264187376533526) (lf 57349)) (node (lf 87046201075363972919820304) (lf 918833289358835764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12685107373) (lf 9150395803058917769260) (lf 12685107373) (lf 12685107373)) (node (lf 15101255893) (lf 1026938370301657174) (lf 15101255893) (lf 15101255893))) (node (node (lf 352267) (lf 3326247) (lf 828753601236353050) (lf 352267)) (node (lf 11879637157) (lf 102262098051079) (lf 11879637157) (lf 11879637157)) (node (lf 6644359235) (lf 8043699249423435006004) (lf 6644359235) (lf 6644359235)) (node (lf 193520556818464) (lf 6493920521460625080328) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 14027202705) (lf 3539287) (lf 909828290939273254) (lf 14027202705)) (node (lf 4228259887) (lf 1026938371845161046) (lf 4228259887) (lf 4228259887)) (node (lf 14027366537) (lf 981884781439172662) (lf 14027366537) (lf 14027366537)) (node (lf 135805726941351) (lf 7231790286609372577804) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 50029859676187) (lf 837755301926486044) (lf 50029859676187) (lf 50029859676187)) (node (lf 9002857885867424759956) (lf 8412526031313100505116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192783) (lf 9150566950839874437184) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023669) (lf 6272586620770541846548) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1335429) (lf 3227913) (lf 7674593214670058078230) (lf 1335429)) (node (lf 6644129827) (lf 98963563118599) (lf 6644129827) (lf 6644129827)) (node (lf 96111964126363120197550110) (lf 7822338316140471222316) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558295504352788506) (lf 1035947768579670106) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 112711552868493) (lf 3408183) (lf 7305649331493499338784) (lf 112711552868493)) (node (lf 12416589961) (lf 981890277923356683) (lf 12416589961) (lf 12416589961)) (node (lf 55531042021381) (lf 963869283820683316) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 8559964864919107715080) (lf 6913040483) (lf 6913040483))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 1044936280029069354) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 119854284357643) (lf 16040452263) (lf 16040452263)) (node (lf 120410416439491) (lf 8486367067296275890234) (lf 120410416439491) (lf 120410416439491)) (node (lf 15638257893) (lf 8559964867118130970636) (lf 15638257893) (lf 15638257893))) (node (node (lf 15944730714125) (lf 1035913685262712860) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015777091751) (lf 7896044218846057807900) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167571) (lf 8265096220299510841420) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 8191075026037589147668) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 999900282413105174) (lf 4630585349)) (node (lf 11611185315) (lf 963870384875814966) (lf 11611185315) (lf 11611185315)) (node (lf 35738356162593) (lf 1026915280557473836) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853197) (lf 1117018059967430756) (lf 14832853197) (lf 14832853197))) (node (node (lf 647215) (lf 3506497) (lf 8560081971703559094304) (lf 647215)) (node (lf 96218878664867) (lf 981896874993221643) (lf 96218878664867) (lf 96218878664867)) (node (lf 14295801989) (lf 7084387493895012302902) (lf 14295801989) (lf 14295801989)) (node (lf 7047258149) (lf 6272631650169745866760) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516339626117) (lf 3473779) (lf 1044957171689521246) (lf 99516339626117)) (node (lf 12953460909) (lf 125351842578443) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082829) (lf 981886980462428218) (lf 114912724082829) (lf 114912724082829)) (node (lf 876589) (lf 6272640659568023879692) (lf 876589) (lf 876589))) (node (node (lf 121506840682645) (lf 837764092583575563) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115288719541) (lf 954848890023739420) (lf 106115288719541) (lf 106115288719541)) (node (lf 8043744303020015894674) (lf 1035940071998275660) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161192) (lf 8560054943508725055508) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1105927) (lf 3326235) (lf 8560226081394077073430) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1116992772475125814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288670369) (lf 7896044232040197341236) (lf 106115288670369) (lf 106115288670369)) (node (lf 105784551419033653416149022) (lf 1103473178908606496) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 5435957261) (lf 3260747) (lf 8191246169420499304480) (lf 5435957261)) (node (lf 3288702989) (lf 1026937272333533268) (lf 3288702989) (lf 3288702989)) (node (lf 15503843527) (lf 8412634131997808754742) (lf 15503843527) (lf 15503843527)) (node (lf 57731273252903) (lf 936849886690279432) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 47832446984211) (lf 100064618266635) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170899) (lf 136348502524016) (lf 12148170899) (lf 12148170899)) (node (lf 6375989323) (lf 8412634137495366893632) (lf 6375989323) (lf 6375989323)) (node (lf 16040911023) (lf 5682272796012252938260) (lf 16040911023) (lf 16040911023))) (node (node (lf 6375596059) (lf 94567060602924) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814563866) (lf 1026906484061798428) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 65427317907479) (lf 1026937270790029396) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577847519) (lf 8560289130689348747284) (lf 16577847519) (lf 16577847519))))) (node (node (node (node (lf 548869) (lf 3252619) (lf 8781370837496880168982) (lf 548869)) (node (lf 123708011454609) (lf 963869285364187188) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953559197) (lf 7822239236948668891180) (lf 12953559197) (lf 12953559197)) (node (lf 16711950551) (lf 9150621006130030886998) (lf 16711950551) (lf 16711950551))) (node (node (lf 1400971) (lf 3309867) (lf 828755800259641370) (lf 1400971)) (node (lf 12416589991) (lf 1116994971229945914) (lf 12416589991) (lf 12416589991)) (node (lf 15235326147) (lf 9150503893848021368884) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212065) (lf 8191020976244990836744) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1812111379) (lf 3490139) (lf 1071957877524906022) (lf 1812111379)) (node (lf 7449468971) (lf 117656804786262) (lf 7449468971) (lf 7449468971)) (node (lf 1712265) (lf 1008906379606097974) (lf 1712265) (lf 1712265)) (node (lf 9076870068535266394278) (lf 8191020978444014092300) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 85232590957989897410068490) (lf 918820090991050763) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499191) (lf 9150395794262824747036) (lf 1499191) (lf 1499191)) (node (lf 12396716465226540220432) (lf 1008911877164236864) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023651) (lf 7305604288900155785236) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597575) (lf 3178765) (lf 6494019608349008805910) (lf 1597575)) (node (lf 15235063971) (lf 1116991672695062580) (lf 15235063971) (lf 15235063971)) (node (lf 106115691405495) (lf 8043735273822407524396) (lf 106115691405495) (lf 106115691405495)) (node (lf 121510733373595) (lf 8486529217773582450784) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 6346382602072256233604) (lf 3391803) (lf 6494001599448057430048) (lf 6346382602072256233604)) (node (lf 828759099600830600) (lf 1008911878976176192) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 11953940565910645915652) (lf 981883682330198068) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6913024035) (lf 828747002958528520) (lf 6913024035) (lf 6913024035))) (node (node (lf 5704425491) (lf 3309929) (lf 8781695110963702595632) (lf 5704425491)) (node (lf 62126769446959) (lf 1026943869671735392) (lf 62126769446959) (lf 62126769446959)) (node (lf 981896882577490058) (lf 918836586081779770) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1908967) (lf 6272586616372495335436) (lf 1908967) (lf 1908967))) (node (node (lf 1279039888305635340) (lf 85770967580700) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 135802102669479) (lf 7822284264148849655836) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151171) (lf 8043744298613848326220) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 6493992585651732906004) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 8560145016600784257046) (lf 2483200005)) (node (lf 125905692565667) (lf 1008906381149601846) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926222913568) (lf 1116987273641803820) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101304989) (lf 136347495825514) (lf 15101304989) (lf 15101304989))) (node (node (lf 1433745) (lf 3195205) (lf 936849888300892192) (lf 1433745)) (node (lf 6862972516324592599178) (lf 112159515033676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 125907840311429) (lf 837769593765707830) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425509) (lf 7231871349203642138632) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 810733704834072708) (lf 3408249) (lf 8781695123058330501190) (lf 810733704834072708)) (node (lf 864788446912544912) (lf 126450951569419) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121509793800333) (lf 1008908578629353530) (lf 121509793800333) (lf 121509793800333)) (node (lf 827469) (lf 6494019602851450667020) (lf 827469) (lf 827469))) (node (node (lf 6936696433977169445004) (lf 954857688062918700) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 136902151184567) (lf 8412679153700431380508) (lf 136902151184567) (lf 136902151184567)) (node (lf 1531270608053633044) (lf 8043744303011894837332) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712016057) (lf 882806691967041556) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 581639) (lf 3490077) (lf 6051252716781923729434) (lf 581639)) (node (lf 10846928735012479320070) (lf 954865384644313146) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7121298999747529801888) (lf 837768494254080052) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025195735) (lf 1103509463463952426) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 3288604689) (lf 3244369) (lf 828755800930730020) (lf 3288604689)) (node (lf 103915460059301) (lf 116557561544788) (lf 103915460059301) (lf 103915460059301)) (node (lf 8486466157489704943750) (lf 7896161326730020814902) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 8560172030501967134728) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117657878806662) (lf 117656804573195) (lf 117657878806662) (lf 117657878806662)) (node (lf 12550824099) (lf 7084324429206577840156) (lf 12550824099) (lf 12550824099)) (node (lf 7449862223) (lf 8043735284817523802176) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 6272568606372032331796) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1318945) (lf 1116987273641295883) (lf 1318945) (lf 1318945)) (node (lf 103916399648923) (lf 1035913683719208988) (lf 103916399648923) (lf 103916399648923)) (node (lf 12618104419007622332438) (lf 1117009263874408532) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753999085790) (lf 7010456384819777716246) (lf 140753999085790) (lf 140753999085790))))) (node (node (node (node (lf 286731) (lf 3326211) (lf 7674584207470803320854) (lf 286731)) (node (lf 1008911880453062800) (lf 981883680853491723) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7084401006900703232156) (lf 9150404810258172526636) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 2040021) (lf 8486511200076538052698) (lf 2040021) (lf 2040021))) (node (node (lf 80999653353768227677749252) (lf 3309873) (lf 7674611231267590848538) (lf 80999653353768227677749252)) (node (lf 15637880999) (lf 918839886160166976) (lf 15637880999) (lf 15637880999)) (node (lf 14161633475) (lf 8412670159695316156468) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 6124994647185017716744) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10403094675) (lf 3277151) (lf 8191264187117543702566) (lf 10403094675)) (node (lf 11879702699) (lf 1117010364661170262) (lf 11879702699) (lf 11879702699)) (node (lf 1663051) (lf 9150611981338590085174) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 5903633720499123699724) (lf 1908841) (lf 1908841))) (node (node (lf 120409073868947) (lf 963856091224653852) (lf 120409073868947) (lf 120409073868947)) (node (lf 65424633159703) (lf 7822239228152575868956) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085573325) (lf 1026926275673751616) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 6272613642368306118676) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335443) (lf 3293453) (lf 8191120063133374562326) (lf 1335443)) (node (lf 8338730055520019054755) (lf 837769590141796363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575607) (lf 963864885371519020) (lf 12953575607) (lf 12953575607)) (node (lf 120410684874907) (lf 1035951067114553440) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 7527046286980775231620) (lf 3522875) (lf 7305658338692754096160) (lf 7527046286980775231620)) (node (lf 1044936280432230536) (lf 105560230330379) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15369543875) (lf 9150593965840568942644) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 828750301493461000) (lf 15369789603) (lf 15369789603))) (node (node (lf 3556941829) (lf 3162479) (lf 1044939579503476798) (lf 3556941829)) (node (lf 11215908654132681342992) (lf 123154362925152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436448843) (lf 954865382698156090) (lf 5436448843) (lf 5436448843)) (node (lf 7181459531) (lf 7305604284502109274124) (lf 7181459531) (lf 7181459531))) (node (node (lf 88521223397517) (lf 1116978477548142603) (lf 88521223397517) (lf 88521223397517)) (node (lf 135802505322647) (lf 864776897476165660) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698586323) (lf 8412697194487219961932) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 6272640663966070390804) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 8560172038198548529174) (lf 11074084997)) (node (lf 15369347237) (lf 100062672109575) (lf 15369347237) (lf 15369347237)) (node (lf 106115691389105) (lf 7896026217641687826484) (lf 106115691389105) (lf 106115691389105)) (node (lf 8265136760400524181660) (lf 1103486371437723656) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1433735) (lf 3211591) (lf 7305766425083811184672) (lf 1433735)) (node (lf 837765199679471754) (lf 1117004866834595916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 56630687883331) (lf 8043645207327418089526) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003056068993060733092) (lf 8560036922513145774088) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7822230220957683957892) (lf 3506553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 1117019160485757030) (lf 3557187619) (lf 3557187619)) (node (lf 990904631520952460) (lf 1026922977138868282) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929895) (lf 7453250294686092181516) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 8117414155484147122316) (lf 963864884028997643) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16711688377) (lf 9150548916650155622428) (lf 16711688377) (lf 16711688377)) (node (lf 14832803989) (lf 8412697198885266473044) (lf 14832803989) (lf 14832803989)) (node (lf 2105533) (lf 1044936278552674324) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1630343) (lf 3178789) (lf 828750302701420570) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 981886982408585274) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602264933327044768) (lf 7896071253637961613364) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101321423) (lf 6124949611188743929864) (lf 15101321423) (lf 15101321423))) (node (node (lf 10805715085) (lf 3391829) (lf 8781695104366632828964) (lf 10805715085)) (node (lf 846773498580123812) (lf 1117009263874179083) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13356277897) (lf 954863184077553718) (lf 13356277897) (lf 13356277897)) (node (lf 131407277777095) (lf 5682263784414951669772) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1543675913) (lf 774704907143184412) (lf 1543675913) (lf 1543675913)) (node (lf 29140480991253) (lf 6715425576528734748700) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040730831) (lf 954868681635692608) (lf 16040730831) (lf 16040730831)) (node (lf 62129454063665) (lf 7231799298206673846292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4362346525) (lf 819754097556504628) (lf 4362346525) (lf 4362346525)) (node (lf 102816351084699) (lf 6715425585324827770924) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967038103) (lf 981902373625217110) (lf 14967038103) (lf 14967038103)) (node (lf 135255903944894) (lf 6051252714582900473878) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 828753600967917590) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1026919680147488820) (lf 2885984291) (lf 2885984291)) (node (lf 35738356244511) (lf 8265006130714777223212) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 8486529214475047567450) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 86321394720901) (lf 3424565) (lf 8781695098869074690074) (lf 86321394720901)) (node (lf 15637815461) (lf 963875882433953856) (lf 15637815461) (lf 15637815461)) (node (lf 46734412128323) (lf 9150539922645040398388) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101206689) (lf 7010438362724686807048) (lf 15101206689) (lf 15101206689))) (node (node (lf 12013723795) (lf 3408225) (lf 7305703380186586021930) (lf 12013723795)) (node (lf 11745452199) (lf 119855827992666) (lf 11745452199) (lf 11745452199)) (node (lf 99740291233317385788735498) (lf 100063075188790) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642341) (lf 6493929530858903093260) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 981886983751221386) (lf 981870490002604060) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11437512780695877238806) (lf 819740901605031964) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709085556881) (lf 1116998268758081600) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007269) (lf 7231844334202947633172) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1089541) (lf 3244303) (lf 855785094336987158) (lf 1089541)) (node (lf 55528894275589) (lf 918834388602028086) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819325103) (lf 1008900881645305900) (lf 12819325103) (lf 12819325103)) (node (lf 990912328639266970) (lf 1035953265735155812) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 647185) (lf 3350935) (lf 828755800662294560) (lf 647185)) (node (lf 58827831894059) (lf 105562445316160) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295867589) (lf 9150611980239078457396) (lf 14295867589) (lf 14295867589)) (node (lf 1876069) (lf 7674566185375712411656) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840616371454885892) (lf 3342703) (lf 1044943977549987910) (lf 83418980840616371454885892)) (node (lf 11216124835161333661712) (lf 125353386131556) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5167996941) (lf 963872581952913466) (lf 5167996941) (lf 5167996941)) (node (lf 13355938164155175485482) (lf 7305631306099873546252) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 103914386186381) (lf 810742500255236140) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076653869361651925142) (lf 918820093407363100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134467) (lf 1008918473831350348) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 8560036929110215540756) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221601413) (lf 3195163) (lf 8560181045397803286550) (lf 13221601413)) (node (lf 99517413499013) (lf 100064618741814) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744801) (lf 8486322028001467220020) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690034719) (lf 1103486372243030036) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1187857) (lf 3342663) (lf 8191237162221244547104) (lf 1187857)) (node (lf 24741897609229) (lf 981901276059746388) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736550504384708614) (lf 864791191529979958) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731273482279) (lf 8560081958509419560968) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 5838659603) (lf 3416479) (lf 5838659603) (lf 5838659603)) (node (lf 3691405331) (lf 9329049706) (lf 3691405331) (lf 3691405331)) (node (lf 5436465223) (lf 102262098444346) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143666995246) (lf 936849886958714892) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 4228128799) (lf 1035922481355735084) (lf 4228128799) (lf 4228128799)) (node (lf 34638576115739) (lf 8412724189696705167388) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232641470535) (lf 1008922871877861460) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249001695) (lf 7674737328758622568468) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 1187977) (lf 3211559) (lf 6272631660065350516762) (lf 1187977)) (node (lf 15503581351) (lf 1026922978950807610) (lf 15503581351) (lf 15503581351)) (node (lf 5033730115) (lf 864790092018352180) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973774) (lf 5534689829625983565832) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 11879456905) (lf 3359063) (lf 828759099599880230) (lf 11879456905)) (node (lf 846773498580074636) (lf 1008923973335646294) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1908935) (lf 963870382929657910) (lf 1908935) (lf 1908935)) (node (lf 131407143526599) (lf 6272559594774731063308) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 153933104447496) (lf 819740903148535836) (lf 153933104447496) (lf 153933104447496)) (node (lf 169328347742228) (lf 7822230220953321111580) (lf 169328347742228) (lf 169328347742228)) (node (lf 14966972615) (lf 963875880890449984) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 8191029990041315360788) (lf 811091) (lf 811091))) (node (node (lf 4362346513) (lf 864790088797028363) (lf 4362346513) (lf 4362346513)) (node (lf 846779546229620890) (lf 7896017206044386557996) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122609976631447) (lf 1008923971792142422) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249018081) (lf 828750302432985110) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 7674566193072293806102) (lf 90117)) (node (lf 106113677893777) (lf 954862086109429812) (lf 106113677893777) (lf 106113677893777)) (node (lf 12685107357) (lf 6863008545114027376684) (lf 12685107357) (lf 12685107357)) (node (lf 1761493) (lf 9150611998930776129622) (lf 1761493) (lf 1761493))) (node (node (lf 614411) (lf 3162411) (lf 7305658335394219212826) (lf 614411)) (node (lf 12416508069) (lf 102263641997370) (lf 12416508069) (lf 12416508069)) (node (lf 13356277955) (lf 8412634130898297126964) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457250336) (lf 828743704423596040) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 7674638256168252833928) (lf 3359067) (lf 936849888703545382) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 1035945571099918422) (lf 7449485359) (lf 7449485359)) (node (lf 1908933) (lf 981884781841825846) (lf 1908933) (lf 1908933)) (node (lf 131407143297191) (lf 7305577262904345001996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 50031738724379) (lf 864776899422322716) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002839869819446395028) (lf 8486313007608072929308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192781) (lf 8412724209487914467392) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 6493947549655459119124) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1597573) (lf 3260681) (lf 8191102048734865047574) (lf 1597573)) (node (lf 11208532131) (lf 98965107114036) (lf 11208532131) (lf 11208532131)) (node (lf 11732417495893935505438) (lf 8412634126500250615852) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12765570287405265141786) (lf 119854284488794) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 112710479093893) (lf 3424567) (lf 7674584212968361459744) (lf 112710479093893)) (node (lf 15637881009) (lf 981890281211904064) (lf 15637881009) (lf 15637881009)) (node (lf 11953940565911115702338) (lf 9150548929844295155764) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7181475939) (lf 8781325793804024987656) (lf 7181475939) (lf 7181475939))) (node (node (lf 1220629) (lf 3391845) (lf 8781541985277836836906) (lf 1220629)) (node (lf 16040583343) (lf 1117012563415990362) (lf 16040583343) (lf 16040583343)) (node (lf 8043708269824413548682) (lf 864793390150582330) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638257893) (lf 5903651734897633214476) (lf 15638257893) (lf 15638257893))) (node (node (lf 18143888187405) (lf 85770967531548) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015777091735) (lf 8264979100320919928860) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107603027) (lf 8412670172889455689804) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 8560009907512451268628) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1409392645) (lf 3162391) (lf 1044936278686892054) (lf 1409392645)) (node (lf 12148056227) (lf 981884783385329718) (lf 12148056227) (lf 12148056227)) (node (lf 175926223028272) (lf 1035922479409578028) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853149) (lf 126451354255462) (lf 14832853149) (lf 14832853149))) (node (node (lf 81605370723245044590002182) (lf 3522881) (lf 855785095008075808) (lf 81605370723245044590002182)) (node (lf 102816082665643) (lf 1026932874287022156) (lf 102816082665643) (lf 102816082665643)) (node (lf 15369543813) (lf 7896044233139708969014) (lf 15369543813) (lf 15369543813)) (node (lf 57731139018789) (lf 6493992579054663139336) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 117108525670533) (lf 3506547) (lf 1071984267011932264) (lf 117108525670533)) (node (lf 11879686289) (lf 125353654616164) (lf 11879686289) (lf 11879686289)) (node (lf 112713566560397) (lf 981886980865081402) (lf 112713566560397) (lf 112713566560397)) (node (lf 925797) (lf 828753600296828940) (lf 925797) (lf 925797))) (node (node (lf 103914654638221) (lf 837764098019508268) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416639157) (lf 954848890426392604) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 112157703094348) (lf 1744981) (lf 1744981)) (node (lf 206716307161192) (lf 828759098391920660) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 73735) (lf 3375389) (lf 8781587010278994346006) (lf 73735)) (node (lf 1368103) (lf 864793392096739386) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 8043618184630142189620) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393756454942) (lf 1103486373048336416) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 2214731785) (lf 3342667) (lf 8560181050895361425440) (lf 2214731785)) (node (lf 3020201997) (lf 1026937269984591883) (lf 3020201997) (lf 3020201997)) (node (lf 15503909063) (lf 918834386655871030) (lf 15503909063) (lf 15503909063)) (node (lf 56631493189671) (lf 999900281473581064) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 84023517546408279781031942) (lf 102263641554955) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 136347495825419) (lf 12550856883) (lf 12550856883)) (node (lf 7449731147) (lf 918839884214009920) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 5903633724897170210836) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 4228112407) (lf 94565516541963) (lf 4228112407) (lf 4228112407)) (node (lf 1414162721943142426) (lf 1026906484464451612) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 65426780905495) (lf 1035944469642133588) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577847487) (lf 8781695095570539806740) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 286727) (lf 3260675) (lf 6125057705276382412822) (lf 286727)) (node (lf 105563922071696) (lf 963869282075574283) (lf 105563922071696) (lf 105563922071696)) (node (lf 12685058221) (lf 8486322023603420708908) (lf 12685058221) (lf 12685058221)) (node (lf 2040023) (lf 117655261233238) (lf 2040023) (lf 2040023))) (node (node (lf 1663115) (lf 3178801) (lf 7010528444612839030810) (lf 1663115)) (node (lf 11879637129) (lf 1116994970222805003) (lf 11879637129) (lf 11879637129)) (node (lf 13624729795) (lf 7896161325630509187124) (lf 13624729795) (lf 13624729795)) (node (lf 15101321425) (lf 8559955857719852957704) (lf 15101321425) (lf 15101321425))) (node (node (lf 3422724115) (lf 3539291) (lf 7453376409769309945894) (lf 3422724115)) (node (lf 4228243495) (lf 117657073221718) (lf 4228243495) (lf 4228243495)) (node (lf 15638077577) (lf 9150593966940080570422) (lf 15638077577) (lf 15638077577)) (node (lf 8781695141208057757862) (lf 8559955859918876213260) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 102814874558611) (lf 954848891969896476) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307680295) (lf 6863008536317934354460) (lf 34638307680295) (lf 34638307680295)) (node (lf 12396716473473078771728) (lf 9150593972437638709312) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023635) (lf 7453178241490100633620) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1204363) (lf 3195149) (lf 828755799991205910) (lf 1204363)) (node (lf 11476983971) (lf 1116991671687872523) (lf 11476983971) (lf 11476983971)) (node (lf 106115691405487) (lf 8412670155297269645356) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066955) (lf 1026943867457142880) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 7526974222789667537028) (lf 3440955) (lf 828753601639006240) (lf 7526974222789667537028)) (node (lf 1044936280432230564) (lf 1026926277217255488) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 11953940565911115702276) (lf 9150566944242804670516) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7181459523) (lf 7305604282303086018568) (lf 7181459523) (lf 7181459523))) (node (node (lf 1946329093) (lf 3342697) (lf 882809992917844030) (lf 1946329093)) (node (lf 35737416605713) (lf 1035951068658057312) (lf 35737416605713) (lf 35737416605713)) (node (lf 981897982089117834) (lf 9150503897146556252218) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712016101) (lf 6493947545257412608012) (lf 16712016101) (lf 16712016101))) (node (node (lf 1279038238836817932) (lf 85769423388683) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015642841239) (lf 7896071240443822080028) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839151123) (lf 8412679180088710447180) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 7305649324896429572116) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630814725) (lf 3293463) (lf 8781505945485701529622) (lf 4630814725)) (node (lf 125906229436579) (lf 1008906378532012043) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421881) (lf 1116987273641852972) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832804045) (lf 1103463281693196296) (lf 14832804045) (lf 14832804045))) (node (node (lf 1695889) (lf 3227973) (lf 999900283084193824) (lf 1695889)) (node (lf 783720904639398026) (lf 112159246647372) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 125908377182341) (lf 9150422830154240180278) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474179749) (lf 7305658325498614562824) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 954848892909928580) (lf 3424633) (lf 8781695128555888640080) (lf 954848892909928580)) (node (lf 1466419) (lf 126453166194790) (lf 1466419) (lf 1466419)) (node (lf 990906280989769924) (lf 9150593969139103825978) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 827437) (lf 828755799320117260) (lf 827437) (lf 827437))) (node (node (lf 8117288054694580748428) (lf 954857684640038923) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711622839) (lf 8486466129995403804700) (lf 16711622839) (lf 16711622839)) (node (lf 1531270608053633044) (lf 8412679184486756958292) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9445854497302812360888) (lf 891813891221798932) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1122439) (lf 3522845) (lf 6125039693076896153626) (lf 1122439)) (node (lf 10847144907794593103878) (lf 954865381221548043) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9445602264933595545776) (lf 9150422829054728552500) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025195727) (lf 1103509464806129726) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 5436088337) (lf 3260753) (lf 8560081973902582349860) (lf 5436088337)) (node (lf 95119232770189) (lf 116557293158484) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027382981) (lf 8043735279319965663286) (lf 14027382981) (lf 14027382981)) (node (lf 131407277777123) (lf 8191246156226359771144) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 963870385950048390) (lf 136348502523915) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550824083) (lf 7822194192156302082076) (lf 12550824083) (lf 12550824083)) (node (lf 14027448523) (lf 8265096213702441074752) (lf 14027448523) (lf 14027448523)) (node (lf 7584161873) (lf 6493929535256949604372) (lf 7584161873) (lf 7584161873))) (node (node (lf 4362346527) (lf 1116987274916986924) (lf 4362346527) (lf 4362346527)) (node (lf 105015911276715) (lf 85769424027676) (lf 105015911276715) (lf 105015911276715)) (node (lf 12618104422856248573974) (lf 8265123247394833252438) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140753999085758) (lf 7305604289999667413014) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 8191093041535610290198) (lf 548875)) (node (lf 123158188531856) (lf 981883684142137396) (lf 123158188531856) (lf 123158188531856)) (node (lf 1564735) (lf 837764095804915756) (lf 1564735) (lf 1564735)) (node (lf 2040033) (lf 1008926170412744794) (lf 2040033) (lf 2040033))) (node (node (lf 81000833945388945089052676) (lf 3326257) (lf 8560054946807259938842) (lf 81000833945388945089052676)) (node (lf 15637733513) (lf 954868683179196480) (lf 15637733513) (lf 15637733513)) (node (lf 15235375299) (lf 8486457135990288580660) (lf 15235375299) (lf 15235375299)) (node (lf 15101305041) (lf 6272568599774962565128) (lf 15101305041) (lf 15101305041))) (node (node (lf 12013707411) (lf 3318163) (lf 8191291208715307974694) (lf 12013707411)) (node (lf 11879702695) (lf 1008926169741606923) (lf 11879702695) (lf 11879702695)) (node (lf 58829979623499) (lf 1035927976967716918) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243941) (lf 6051207673089068548108) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 837755303000948874) (lf 963856087935844363) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 11437260579116744491030) (lf 8264961085922410414108) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101206735) (lf 1035933474525855808) (lf 15101206735) (lf 15101206735)) (node (lf 1728691) (lf 6493974571253223391252) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597587) (lf 3326221) (lf 7305703369191469744150) (lf 1597587)) (node (lf 1351717) (lf 837769595577647158) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 963864885774172204) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253867210) (lf 123152819372128) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 139275) (lf 3244351) (lf 7674593220167616217120) (lf 139275)) (node (lf 1044936280432214152) (lf 105562445267008) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111747289283) (lf 8486529193584326639668) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 7010483398720960593928) (lf 15504007363) (lf 15504007363))) (node (node (lf 5704425477) (lf 3244399) (lf 1044942878038360132) (lf 5704425477)) (node (lf 11216124826914795126800) (lf 123152819290123) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535388921869) (lf 954865383100809274) (lf 44535388921869) (lf 44535388921869)) (node (lf 7181262891) (lf 6125039685380314759180) (lf 7181262891) (lf 7181262891))) (node (node (lf 103914654638235) (lf 1116978478823964700) (lf 103914654638235) (lf 103914654638235)) (node (lf 135801968320663) (lf 864776897878818844) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916739) (lf 981896876067078220) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 828753600833699860) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13221568645) (lf 3490073) (lf 8781532967083465801750) (lf 13221568645)) (node (lf 12148056197) (lf 100064618692662) (lf 12148056197) (lf 12148056197)) (node (lf 106115691389089) (lf 8043600170231632674868) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826911) (lf 1103463281961631756) (lf 1826911) (lf 1826911))) (node (node (lf 1695879) (lf 3227975) (lf 8560145022098342395936) (lf 1695879)) (node (lf 1417261) (lf 1117004865827602443) (lf 1417261) (lf 1417261)) (node (lf 56630687948871) (lf 8265006136212335362102) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099004218327990436) (lf 6494019600652427411464) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 954862087519248516) (lf 3539321) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3557187603) (lf 1117019160754192486) (lf 3557187603) (lf 3557187603)) (node (lf 990906280989720716) (lf 9150611983537613340730) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856929871) (lf 8560054939110678544396) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 8117414157133615890572) (lf 981879286095626284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1116998273120780468) (lf 8265123215508996046876) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14295802005) (lf 981901274516242516) (lf 14295802005) (lf 14295802005)) (node (lf 2007229) (lf 1071957876316946452) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1122313) (lf 3195173) (lf 7010483408616565243930) (lf 1122313)) (node (lf 12282290339) (lf 981886979388424203) (lf 12282290339) (lf 12282290339)) (node (lf 9445602263833815416992) (lf 8043645206227906461748) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 14967070935) (lf 6272523563778688778248) (lf 14967070935) (lf 14967070935))) (node (node (lf 11879456909) (lf 3424597) (lf 6494019617145101828134) (lf 11879456909)) (node (lf 792728653582860428) (lf 1117009265149542484) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712327) (lf 8043744286519220420662) (lf 1712327) (lf 1712327)) (node (lf 131407277777063) (lf 5903624713299868942348) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214780937) (lf 810733703893778460) (lf 2214780937) (lf 2214780937)) (node (lf 169328347856932) (lf 6862999529118679597084) (lf 169328347856932) (lf 169328347856932)) (node (lf 13893198023) (lf 8043744292016778559552) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 7305586274501646270484) (lf 974947) (lf 974947))) (node (node (lf 6509830173) (lf 837768495797583924) (lf 6509830173) (lf 6509830173)) (node (lf 855787295844221098) (lf 7084360466799689891884) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14430036119) (lf 981902374027870294) (lf 14430036119) (lf 14430036119)) (node (lf 2105593) (lf 6125039690877872898070) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 7010510428015306260502) (lf 1106053)) (node (lf 2886000675) (lf 1026919677798285323) (lf 2886000675) (lf 2886000675)) (node (lf 35738356211759) (lf 8412580083304722071596) (lf 35738356211759) (lf 35738356211759)) (node (lf 1558297154224275530) (lf 1026940568922259546) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 112709673787525) (lf 3506485) (lf 6125057710773940551712) (lf 112709673787525)) (node (lf 12416491657) (lf 963875879145439243) (lf 12416491657) (lf 12416491657)) (node (lf 55531042021443) (lf 8043744285419708792884) (lf 55531042021443) (lf 55531042021443)) (node (lf 17248821409) (lf 7305586267904576503816) (lf 17248821409) (lf 17248821409))) (node (node (lf 14161207443) (lf 3440993) (lf 7453277332776530870314) (lf 14161207443)) (node (lf 12819226795) (lf 119853881704459) (lf 12819226795) (lf 12819226795)) (node (lf 113813212455107) (lf 1116992771199942710) (lf 113813212455107) (lf 113813212455107)) (node (lf 1621357445551800420) (lf 828744804203675660) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1286173) (lf 1008892084880637963) (lf 1286173) (lf 1286173)) (node (lf 11437512784544503480342) (lf 9150404801462079504412) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101206673) (lf 1116998268758130752) (lf 15101206673) (lf 15101206673)) (node (lf 2007253) (lf 7305631310497920057364) (lf 2007253) (lf 2007253)))) (node (node (node (lf 872488965) (lf 3260687) (lf 882806692101259286) (lf 872488965)) (node (lf 10773132750418740527108) (lf 918834384642424843) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292335) (lf 1008900882047959084) (lf 12819292335) (lf 12819292335)) (node (lf 999919527894007962) (lf 1035953266137808996) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 385035) (lf 3375425) (lf 7305676353091263610912) (lf 385035)) (node (lf 90067113590792198824411146) (lf 1116998269764829248) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15369609413) (lf 1035926877858742324) (lf 15369609413) (lf 15369609413)) (node (lf 7047258211) (lf 8191075019440519381000) (lf 7047258211) (lf 7047258211))) (node (node (lf 99516339626131) (lf 3482023) (lf 1071965575314260038) (lf 99516339626131)) (node (lf 11879702701) (lf 125351439925259) (lf 11879702701) (lf 11879702701)) (node (lf 44535388872717) (lf 963872582355566650) (lf 44535388872717) (lf 44535388872717)) (node (lf 925803) (lf 7453205258689818394636) (lf 925803) (lf 925803))) (node (node (lf 121506572230797) (lf 819749699241558060) (lf 121506572230797) (lf 121506572230797)) (node (lf 9076626847213796245654) (lf 8043735265026314502172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134419) (lf 1026932872340865100) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 6494019607249497178132) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 3244315) (lf 8781541974282720559126) (lf 11074183301)) (node (lf 125906229502117) (lf 100063074762763) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171377) (lf 819754095744565300) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690001999) (lf 1103469879702585366) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1140957193) (lf 3162443) (lf 8560172043696106668064) (lf 1140957193)) (node (lf 3020251173) (lf 981901273039798283) (lf 3020251173) (lf 3020251173)) (node (lf 12027736550504854511622) (lf 7822338321638029361206) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029942616135) (lf 855785093397463048) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3691241495) (lf 3383707) (lf 3691241495) (lf 3691241495)) (node (lf 12282405043) (lf 136348502524010) (lf 12282405043) (lf 12282405043)) (node (lf 6376005711) (lf 1116994970223198266) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 1044936278015803404) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6375612447) (lf 94567060553772) (lf 6375612447) (lf 6375612447)) (node (lf 34638576050203) (lf 1008892085552283676) (lf 34638576050203) (lf 34638576050203)) (node (lf 47834326425623) (lf 1008922872280514644) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248936159) (lf 8560181044298291658772) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 1138699) (lf 3227943) (lf 6493992588950267789338) (lf 1138699)) (node (lf 15503646887) (lf 1035930177937129530) (lf 15503646887) (lf 15503646887)) (node (lf 6644342851) (lf 9150449850652492824628) (lf 6644342851) (lf 6644342851)) (node (lf 1843297) (lf 5682263782215928414216) (lf 1843297) (lf 1843297))) (node (node (lf 14026940553) (lf 3408215) (lf 855785095410728998) (lf 14026940553)) (node (lf 1433647) (lf 1008923970718318603) (lf 1433647) (lf 1433647)) (node (lf 1630345) (lf 963870383332311094) (lf 1630345) (lf 1630345)) (node (lf 131407143526567) (lf 6493920523659648335884) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 153933775552520) (lf 819740903416971292) (lf 153933775552520) (lf 153933775552520)) (node (lf 99517816152213) (lf 7896017197248293535772) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040714439) (lf 8265123235300205346880) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 8559964871516177481748) (lf 811059) (lf 811059))) (node (node (lf 6509830161) (lf 864790093830291508) (lf 6509830161) (lf 6509830161)) (node (lf 855786745484361882) (lf 8412526040109193527340) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 118211661586583) (lf 9150593984532266614870) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018049) (lf 7010483406417541988374) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 8191075027137100775446) (lf 155653)) (node (lf 123705863938193) (lf 954862082686615563) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953559221) (lf 7084369473998944649260) (lf 12953559221) (lf 12953559221)) (node (lf 16711868629) (lf 1035945569153761366) (lf 16711868629) (lf 16711868629))) (node (node (lf 1155211) (lf 3195179) (lf 8191102050933888303130) (lf 1155211)) (node (lf 11208532105) (lf 102262098051083) (lf 11208532105) (lf 11208532105)) (node (lf 13624713411) (lf 918833287144243252) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457250336) (lf 7010429355525432049672) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1204243) (lf 3391835) (lf 999900283486847014) (lf 1204243)) (node (lf 3154468903) (lf 117654858416139) (lf 3154468903) (lf 3154468903)) (node (lf 1613961) (lf 8412724203990356328502) (lf 1613961) (lf 1613961)) (node (lf 135805189808295) (lf 7453151215494289850380) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 85231410240267290920763402) (lf 864776894657298443) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857884217955877012) (lf 810733701947621404) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192721) (lf 8486511185782886891584) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007251) (lf 828747003763834900) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1204359) (lf 3293449) (lf 8560036930209727168534) (lf 1204359)) (node (lf 11476967587) (lf 98963563118603) (lf 11476967587) (lf 11476967587)) (node (lf 11732417495893667069982) (lf 918828889097732140) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610379350219) (lf 1117012562409242714) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 112711552835717) (lf 3522871) (lf 8560027928508030550048) (lf 112711552835717)) (node (lf 15637815433) (lf 1008911876090232839) (lf 15637815433) (lf 15637815433)) (node (lf 11953868503918561476612) (lf 8265123228703135580212) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181492323) (lf 6125012661583527231496) (lf 7181492323) (lf 7181492323))) (node (node (lf 1946329107) (lf 3457383) (lf 8560199070791429079082) (lf 1946329107)) (node (lf 1450033) (lf 1117012563684425818) (lf 1450033) (lf 1450033)) (node (lf 927853687049044106) (lf 864793390553235514) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712016103) (lf 6051225687487578062860) (lf 16712016103) (lf 16712016103))) (node (node (lf 10477894764999764770828) (lf 85769020735499) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 135802505339063) (lf 837755299711893532) (lf 135802505339063) (lf 135802505339063)) (node (lf 5704933443) (lf 954875278302806092) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 8781370836397368541204) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483134469) (lf 3211543) (lf 1071957876451164182) (lf 2483134469)) (node (lf 15369281699) (lf 981884780365135883) (lf 15369281699) (lf 15369281699)) (node (lf 175926223028256) (lf 1035922479812231212) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305045) (lf 1117019159479009382) (lf 15101305045) (lf 15101305045))) (node (node (lf 1187979) (lf 3547567) (lf 882806692772347936) (lf 1187979)) (node (lf 102815948431523) (lf 1035940073810214988) (lf 102815948431523) (lf 102815948431523)) (node (lf 125908377247941) (lf 8412553067204515938358) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 828752500516749320) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136348821) (lf 3252619) (lf 8560226106682844512324) (lf 117110136348821)) (node (lf 106114751766673) (lf 1117018060974129252) (lf 106114751766673) (lf 106114751766673)) (node (lf 121509793849485) (lf 9150566947541339553850) (lf 121509793849485) (lf 121509793849485)) (node (lf 925773) (lf 7305658327697637818380) (lf 925773) (lf 925773))) (node (node (lf 121506840682637) (lf 864785690750451723) (lf 121506840682637) (lf 121506840682637)) (node (lf 136901614297269) (lf 9150539909450900865052) (lf 136901614297269) (lf 136901614297269)) (node (lf 186922681647172) (lf 1117004865827848268) (lf 186922681647172) (lf 186922681647172)) (node (lf 25233924214) (lf 7010555462912068419604) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 188423) (lf 3391773) (lf 8560289131788860375062) (lf 188423)) (node (lf 56628540137507) (lf 864793387331960843) (lf 56628540137507) (lf 56628540137507)) (node (lf 141300197695649) (lf 8264979113515059462196) (lf 141300197695649) (lf 141300197695649)) (node (lf 12913153249393488019486) (lf 134702523793446) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 3288473609) (lf 3178833) (lf 7674755349754201849888) (lf 3288473609)) (node (lf 97318390292645) (lf 1035944471588290644) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023044291) (lf 918834387058524214) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 1044936277747367944) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 118209782145171) (lf 105562176487435) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 136348770959472) (lf 12282388643) (lf 12282388643)) (node (lf 6375989319) (lf 918839884616663104) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913489) (lf 6051207677487115059220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6375596055) (lf 94567329038380) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559979) (lf 9150611967044938924060) (lf 105016045559979) (lf 105016045559979)) (node (lf 12618104422856248672326) (lf 1035944470044786772) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577716415) (lf 5903651740395191353366) (lf 16577716415) (lf 16577716415))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 828752501456273430) (lf 548871)) (node (lf 123156108116112) (lf 963869285632622644) (lf 123156108116112) (lf 123156108116112)) (node (lf 12685058205) (lf 819749697295401004) (lf 12685058205) (lf 12685058205)) (node (lf 1843413) (lf 1117010363386036310) (lf 1843413) (lf 1843413))) (node (node (lf 1155085) (lf 3211569) (lf 7305676349792728727578) (lf 1155085)) (node (lf 15637815463) (lf 1116994971498381370) (lf 15637815463) (lf 15637815463)) (node (lf 14161600707) (lf 8043735278220454035508) (lf 14161600707) (lf 14161600707)) (node (lf 17248821471) (lf 8781316786604770230280) (lf 17248821471) (lf 17248821471))) (node (node (lf 1812127763) (lf 3162463) (lf 7674737338654227218470) (lf 1812127763)) (node (lf 7449468967) (lf 1117010364392734806) (lf 7449468967) (lf 7449468967)) (node (lf 1908873) (lf 1026920777712959542) (lf 1908873) (lf 1908873)) (node (lf 9076843046387410583718) (lf 8781316788803793485836) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 120407060603027) (lf 954848888546885643) (lf 120407060603027) (lf 120407060603027)) (node (lf 30239992635415) (lf 7084369465202851627036) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396716473473078755344) (lf 8486529200181396406336) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2023603) (lf 8781343814799604269076) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335435) (lf 3244301) (lf 7305676347593705472022) (lf 1335435)) (node (lf 12013887651) (lf 1116991672963498036) (lf 12013887651) (lf 12013887651)) (node (lf 12953575611) (lf 954857686116761644) (lf 12953575611) (lf 12953575611)) (node (lf 122610245066907) (lf 1026943867859796064) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 7527046280383705464964) (lf 3473723) (lf 7010510433512864399392) (lf 7527046280383705464964)) (node (lf 1044931881714614408) (lf 1035933476472012864) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13758931139) (lf 8412724202890844700724) (lf 13758931139) (lf 13758931139)) (node (lf 15504023779) (lf 6125039683181291503624) (lf 15504023779) (lf 15504023779))) (node (node (lf 3557007381) (lf 3391851) (lf 891817192172601406) (lf 3557007381)) (node (lf 62126769446957) (lf 123154362876000) (lf 62126769446957) (lf 62126769446957)) (node (lf 1679437) (lf 8043735281518988918842) (lf 1679437) (lf 1679437)) (node (lf 1908965) (lf 828747003226963980) (lf 1908965) (lf 1908965))) (node (node (lf 1279039888305586188) (lf 85771236016156) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015642742935) (lf 8265006121918684200988) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107586579) (lf 963882477960216652) (lf 6107586579) (lf 6107586579)) (node (lf 2040055) (lf 8191093040436098662420) (lf 2040055) (lf 2040055)))) (node (node (node (lf 9463472261) (lf 3326231) (lf 7305793441184017317910) (lf 9463472261)) (node (lf 12148121765) (lf 1026920779659116598) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421873) (lf 7084369478396991160372) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832803997) (lf 1103464381204840456) (lf 14832803997) (lf 14832803997))) (node (node (lf 1433739) (lf 3342661) (lf 1044936279357980704) (lf 1433739)) (node (lf 837765199746654346) (lf 112157702848523) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8412670172895966150788) (lf 7527136373262611120182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099005867797004484) (lf 7674593206973476683784) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 954862087519248530) (lf 3449251) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3691421747) (lf 126452897808486) (lf 3691421747) (lf 3691421747)) (node (lf 936861435992506508) (lf 8486529196882861523002) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 630829) (lf 7010528436916257636364) (lf 630829) (lf 630829))) (node (node (lf 8117414157133615939732) (lf 954857688331354156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953526453) (lf 963856089278496796) (lf 12953526453) (lf 12953526453)) (node (lf 186922681532436) (lf 963886875604074580) (lf 186922681532436) (lf 186922681532436)) (node (lf 2105589) (lf 936849887495585812) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1237127) (lf 3178785) (lf 6272613645666841002010) (lf 1237127)) (node (lf 10847144912192639614982) (lf 954865384912748602) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602264933595545760) (lf 7527136372163099492404) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101321435) (lf 5460866824533992112136) (lf 15101321435) (lf 15101321435))) (node (node (lf 5436219409) (lf 3342673) (lf 855785095276511268) (lf 5436219409)) (node (lf 97318390243469) (lf 116555749425163) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630405) (lf 8412670160794827784246) (lf 1630405) (lf 1630405)) (node (lf 128108608643271) (lf 8781650052977196253192) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117659959222406) (lf 774704906874748956) (lf 117659959222406) (lf 117659959222406)) (node (lf 6863008549520194945170) (lf 774704904928591900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448519) (lf 8412670166292385923136) (lf 14027448519) (lf 14027448519)) (node (lf 7584161841) (lf 828744804740546580) (lf 7584161841) (lf 7584161841))) (node (node (lf 6509830175) (lf 819754097288069172) (lf 6509830175) (lf 6509830175)) (node (lf 105015911276699) (lf 1116978477548781596) (lf 105015911276699) (lf 105015911276699)) (node (lf 14430134423) (lf 8412697199984778100822) (lf 14430134423) (lf 14430134423)) (node (lf 140753998954686) (lf 7674539171474529533974) (lf 140753998954686) (lf 140753998954686))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 8560027923010472411158) (lf 286739)) (node (lf 1335331) (lf 1008905281637974068) (lf 1335331) (lf 1335331)) (node (lf 35738356244535) (lf 837764096207568940) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354475983060) (lf 1008926170815397978) (lf 136354475983060) (lf 136354475983060))) (node (node (lf 81000834017446539126980612) (lf 3375413) (lf 8781415875692177211418) (lf 81000834017446539126980612)) (node (lf 12416589989) (lf 954868679756480523) (lf 12416589989) (lf 12416589989)) (node (lf 8338874188302428700867) (lf 954862084163272756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304993) (lf 6493929528659879837704) (lf 15101304993) (lf 15101304993))) (node (node (lf 14161191059) (lf 3342687) (lf 8560226090190170095654) (lf 14161191059)) (node (lf 12819243183) (lf 1008926172627337306) (lf 12819243183) (lf 12819243183)) (node (lf 99739700883462732043010058) (lf 1035927977370370102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 6124994649384040972300) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 981870491076804746) (lf 963856091493089308) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11437512784544503578662) (lf 8412535038512355262492) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101206733) (lf 1035933474928508992) (lf 15101206733) (lf 15101206733)) (node (lf 1108019663920054450) (lf 828750302298767380) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1597603) (lf 3162383) (lf 7674638250666331865110) (lf 1597603)) (node (lf 55528894275619) (lf 864791193073483830) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911309487) (lf 981879283881033772) (lf 105015911309487) (lf 105015911309487)) (node (lf 999920078253867162) (lf 1117015860944126048) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 253969) (lf 3277119) (lf 8191102054232423186464) (lf 253969)) (node (lf 1400875) (lf 105562176880704) (lf 1400875) (lf 1400875)) (node (lf 125907840311491) (lf 1026919678201331764) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 7231844327605877866504) (lf 15504007331) (lf 15504007331))) (node (node (lf 5704687637) (lf 3285391) (lf 1071964475802632260) (lf 5704687637)) (node (lf 91882494649641645491191824) (lf 1117015860944044043) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5167996997) (lf 9150539925943575281722) (lf 5167996997) (lf 5167996997)) (node (lf 61030076604459) (lf 6272613637970259607564) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 121506840682651) (lf 810742499986800684) (lf 121506840682651) (lf 121506840682651)) (node (lf 7010591510958326464662) (lf 7822338307344378200092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916691) (lf 981896876469731404) (lf 14295916691) (lf 14295916691)) (node (lf 2023639) (lf 7305658332095684329492) (lf 2023639) (lf 2023639)))) (node (node (node (lf 10000375941) (lf 3522841) (lf 7674737329858134196246) (lf 10000375941)) (node (lf 15369412773) (lf 100062672109579) (lf 15369412773) (lf 15369412773)) (node (lf 106115691323553) (lf 8264961099116549947444) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034775) (lf 1103464382010146836) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1695919) (lf 3260743) (lf 7305793446681575456800) (lf 1695919)) (node (lf 26941055131685) (lf 963886877550231636) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027664488512300269574) (lf 8412580088802280210486) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099005867796758692) (lf 828755799051681800) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 9060614250) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 1035930175990972474) (lf 1695823) (lf 1695823)) (node (lf 62129856897071) (lf 8781415867995595816972) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214846491) (lf 1008900880973791243) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 8486484144393913319452) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 9150566961834990714964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1810621) (lf 7305793440084505690132) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1188959098322862084) (lf 3227941) (lf 7305631313796454940698) (lf 1188959098322862084)) (node (lf 15503515811) (lf 1008908580441292858) (lf 15503515811) (lf 15503515811)) (node (lf 1597507) (lf 8265006135112823734324) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 6493884492663606050824) (lf 14967070927) (lf 14967070927))) (node (node (lf 14026940557) (lf 3490133) (lf 828755801064947750) (lf 14026940557)) (node (lf 846773498580123788) (lf 981902375571374166) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15638077639) (lf 8412679167994082541622) (lf 15638077639) (lf 15638077639)) (node (lf 135805324288199) (lf 6051198665889813790732) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214764553) (lf 810733698323546123) (lf 2214764553) (lf 2214764553)) (node (lf 169328347856916) (lf 7084360458003596869660) (lf 169328347856916) (lf 169328347856916)) (node (lf 14966972619) (lf 8412679173491640680512) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7453160227091591118868) (lf 974931) (lf 974931))) (node (node (lf 53328528777233) (lf 837768496066019380) (lf 53328528777233) (lf 53328528777233)) (node (lf 855787295844221082) (lf 7527082324569524437036) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16577650839) (lf 8412724221582542372950) (lf 16577650839) (lf 16577650839)) (node (lf 2105569) (lf 6272613643467817746454) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 7231871356900223533078) (lf 1138821)) (node (lf 3422871587) (lf 1035926879402246196) (lf 3422871587) (lf 3422871587)) (node (lf 35738356211743) (lf 864785693569187884) (lf 35738356211743) (lf 35738356211743)) (node (lf 1558297154224275482) (lf 1026940569324912730) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 95118293082253) (lf 3522869) (lf 828752502127362080) (lf 95118293082253)) (node (lf 15637880997) (lf 963875882702389312) (lf 15637880997) (lf 15637880997)) (node (lf 55531042086981) (lf 8412679166894570913844) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005126304) (lf 7674521149379438624776) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 12013756563) (lf 3490145) (lf 8781442906086034505770) (lf 12013756563)) (node (lf 16040452267) (lf 119856096428122) (lf 16040452267) (lf 16040452267)) (node (lf 120410416455883) (lf 1116992771199991862) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098150) (lf 7305586270103599759372) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 18143888236565) (lf 1026906486007955484) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015777091763) (lf 7084387479601361141788) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229322190992) (lf 7896161338824648720460) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007221) (lf 7453205263087864905748) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1409359877) (lf 3293455) (lf 891813891356016662) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 954863185621057590) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 864796144299327662) (lf 8486529189186280128556) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101305051) (lf 125351842627684) (lf 15101305051) (lf 15101305051))) (node (node (lf 385031) (lf 3408193) (lf 7305703374689027883040) (lf 385031)) (node (lf 90068884478223274941366282) (lf 954875276826345483) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758931077) (lf 98963563561012) (lf 13758931077) (lf 13758931077)) (node (lf 57731139264549) (lf 8560009900915381501960) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 117108525670547) (lf 3359091) (lf 1044949475108126800) (lf 117108525670547)) (node (lf 106114751783085) (lf 125353654567012) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436448781) (lf 9150548933142830039098) (lf 5436448781) (lf 5436448781)) (node (lf 876645) (lf 7674566187574735667212) (lf 876645) (lf 876645))) (node (node (lf 88521223348365) (lf 819749693805658123) (lf 88521223348365) (lf 88521223348365)) (node (lf 9076653869361651826838) (lf 8265096193911231774748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569923) (lf 1026932872743518284) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 828755799856988180) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221666949) (lf 3277083) (lf 8781559988681230073878) (lf 13221666949)) (node (lf 125905692565637) (lf 100064887177270) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557171361) (lf 7084387492795500675124) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332690001951) (lf 134702523662358) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 2214731789) (lf 3195211) (lf 7453376406470775062560) (lf 2214731789)) (node (lf 26941055082509) (lf 1008922873824018516) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 8043699250522946633782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616103) (lf 882806691161735176) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5838725143) (lf 85770966892555) (lf 5838725143) (lf 5838725143)) (node (lf 12550840499) (lf 136347495776267) (lf 12550840499) (lf 12550840499)) (node (lf 7449747535) (lf 1116994970223247418) (lf 7449747535) (lf 7449747535)) (node (lf 13503521126143398363182) (lf 8560172032700990390284) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2080595991) (lf 94565113888779) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629418) (lf 9150593952646429409308) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 65427317907527) (lf 8486529211176512684116) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248936127) (lf 8560199058696801173524) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 106507) (lf 3260711) (lf 828752501724708890) (lf 106507)) (node (lf 127005875364007) (lf 102261695397899) (lf 127005875364007) (lf 127005875364007)) (node (lf 5033746499) (lf 7822338320538517733428) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 5903624711100845686792) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11879587985) (lf 3424599) (lf 882806693175001126) (lf 11879587985)) (node (lf 3288719403) (lf 1008923973604081750) (lf 3288719403) (lf 3288719403)) (node (lf 15637995657) (lf 9150548930943806783542) (lf 15637995657) (lf 15637995657)) (node (lf 127008828350631) (lf 828743704692031500) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 153933775536136) (lf 837755301658050588) (lf 153933775536136) (lf 153933775536136)) (node (lf 101716973625493) (lf 8043591149838238384156) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040845519) (lf 981890278997311552) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 5903651739295679725588) (lf 679987) (lf 679987))) (node (node (lf 6510092321) (lf 918833289090400308) (lf 6510092321) (lf 6510092321)) (node (lf 12953559227) (lf 810742498040643628) (lf 12953559227) (lf 12953559227)) (node (lf 122609976533143) (lf 8486529212276024311894) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248821441) (lf 7231844335302459260950) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 8560009908611962896406) (lf 286725)) (node (lf 123708011454621) (lf 954862086377865268) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953559213) (lf 7527091331768779194412) (lf 12953559213) (lf 12953559213)) (node (lf 1843415) (lf 1035945569556414550) (lf 1843415) (lf 1843415))) (node (node (lf 1269899) (lf 3260715) (lf 6494019610548032061466) (lf 1269899)) (node (lf 15637733541) (lf 102263910432826) (lf 15637733541) (lf 15637733541)) (node (lf 14161584323) (lf 918833287546896436) (lf 14161584323) (lf 14161584323)) (node (lf 193520556703776) (lf 7305577260705321746440) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1543675923) (lf 3440987) (lf 1044936279760633894) (lf 1543675923)) (node (lf 4228243499) (lf 117657073172566) (lf 4228243499) (lf 4228243499)) (node (lf 1908945) (lf 1008906379203444790) (lf 1908945) (lf 1908945)) (node (lf 9076870068535266394310) (lf 7674512144379207122956) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 85232590831888008332066826) (lf 918820094950866972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002857885867424645268) (lf 810733702350274588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396644407632502292496) (lf 1008911876761583680) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007219) (lf 7010456383720266088468) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335431) (lf 3326217) (lf 8781397859094644441110) (lf 1335431)) (node (lf 12013838499) (lf 98965375549492) (lf 12013838499) (lf 12013838499)) (node (lf 11732412989545260630046) (lf 918828889500385324) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610379350171) (lf 1117012562409291866) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 112711552966797) (lf 3359035) (lf 6272640670563140157472) (lf 112711552966797)) (node (lf 15637880969) (lf 1008911876090232843) (lf 15637880969) (lf 15637880969)) (node (lf 11953940561512599404548) (lf 8412697181293080428596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913024067) (lf 6272586614173472079880) (lf 6913024067) (lf 6913024067))) (node (node (lf 3556941843) (lf 3228009) (lf 1044936280431722544) (lf 3556941843)) (node (lf 35737416622125) (lf 1026943867054456843) (lf 35737416622125) (lf 35737416622125)) (node (lf 981897982156300426) (lf 918836585679126586) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712016103) (lf 6125012663782550487052) (lf 16712016103) (lf 16712016103))) (node (node (lf 1279039888305635348) (lf 85771235967004) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 101717107859607) (lf 837755300114546716) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107619411) (lf 954875278705459276) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 6272631656766815633428) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4630618117) (lf 3227927) (lf 7305766419586253045782) (lf 4630618117)) (node (lf 99517413499043) (lf 981884783653765174) (lf 99517413499043) (lf 99517413499043)) (node (lf 1441187619047604256) (lf 94565517049900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305037) (lf 1117019159479058534) (lf 15101305037) (lf 15101305037))) (node (node (lf 1187975) (lf 3178821) (lf 891813892027105312) (lf 1187975)) (node (lf 102816082649251) (lf 112157300195339) (lf 102816082649251) (lf 102816082649251)) (node (lf 117111747289221) (lf 837769593363054646) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134550210374361710628) (lf 828753600028393480) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 117110136283269) (lf 3375481) (lf 8560226107782356140102) (lf 117110136283269)) (node (lf 12953460881) (lf 1117018059967332363) (lf 12953460881) (lf 12953460881)) (node (lf 114912724033677) (lf 1008908578226700346) (lf 114912724033677) (lf 114912724033677)) (node (lf 925741) (lf 8191102043237306908684) (lf 925741) (lf 925741))) (node (node (lf 103914386137229) (lf 864785695783780396) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526455) (lf 8043744272225569259548) (lf 12953526455) (lf 12953526455)) (node (lf 186922681647124) (lf 1117004865827897420) (lf 186922681647124) (lf 186922681647124)) (node (lf 25233924200) (lf 8191147083631627206676) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 319495) (lf 3440925) (lf 8781695096670051434518) (lf 319495)) (node (lf 56628540203047) (lf 864793392365174842) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197630113) (lf 837768493851426868) (lf 141300197630113) (lf 141300197630113)) (node (lf 12913148743045081579550) (lf 1103509463195516966) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 5435957257) (lf 3211601) (lf 828753601907441700) (lf 5435957257)) (node (lf 97318390292621) (lf 116555346771979) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023109831) (lf 9150503894947532996662) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 1071957875511640072) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 100065692762246) (lf 116557292929035) (lf 100065692762246) (lf 100065692762246)) (node (lf 12282388627) (lf 6641602571436743295004) (lf 12282388627) (lf 12282388627)) (node (lf 7449731143) (lf 7896161332227578953792) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913457) (lf 6124994653782087483412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6375858207) (lf 1116987274648551468) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559963) (lf 1035913683316555804) (lf 105016045559963) (lf 105016045559963)) (node (lf 12618104422856248672278) (lf 116555749605460) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16040845503) (lf 6272586621870053474326) (lf 16040845503) (lf 16040845503))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 7305649325995941199894) (lf 155659)) (node (lf 123158188531868) (lf 981883683873701940) (lf 123158188531868) (lf 123158188531868)) (node (lf 12684992669) (lf 819749697698054188) (lf 12684992669) (lf 12684992669)) (node (lf 16711950549) (lf 8412724223781565628506) (lf 16711950549) (lf 16711950549))) (node (node (lf 42334217805837) (lf 3244337) (lf 7453250302382673575962) (lf 42334217805837)) (node (lf 12416508041) (lf 918839882200645639) (lf 12416508041) (lf 12416508041)) (node (lf 15235342531) (lf 8265096207105371308084) (lf 15235342531) (lf 15235342531)) (node (lf 15101321377) (lf 5903633718300100444168) (lf 15101321377) (lf 15101321377))) (node (node (lf 10134659219) (lf 3244383) (lf 8191246172719034187814) (lf 10134659219)) (node (lf 7449600047) (lf 1117010363385823243) (lf 7449600047) (lf 7449600047)) (node (lf 1044949476048404616) (lf 1026920778115612726) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870068535266164902) (lf 5682272791614206427148) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 120409073885339) (lf 954848892238331932) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 7527091322972686172188) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027448525) (lf 1026926275271098432) (lf 14027448525) (lf 14027448525)) (node (lf 1859795) (lf 6125039689778361270292) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597579) (lf 3260685) (lf 7453250300183650320406) (lf 1597579)) (node (lf 15235113123) (lf 837769595309211702) (lf 15235113123) (lf 15235113123)) (node (lf 106115691372719) (lf 954857686519414828) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245001371) (lf 9150612004428334268512) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7527046286980976582794) (lf 3506491) (lf 7231871362397781671968) (lf 7527046286980976582794)) (node (lf 1044936279761125512) (lf 105562176831552) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14295802051) (lf 1008905280094470196) (lf 14295802051) (lf 14295802051)) (node (lf 15369789635) (lf 6493974564656153624584) (lf 15369789635) (lf 15369789635))) (node (node (lf 5704491029) (lf 3457387) (lf 936853188446388286) (lf 5704491029)) (node (lf 62126769446929) (lf 123152416636939) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388921925) (lf 8412670162993851039802) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040041) (lf 7010456379322219577356) (lf 2040041) (lf 2040041))) (node (node (lf 88521223397525) (lf 1116978478555529244) (lf 88521223397525) (lf 88521223397525)) (node (lf 135802505322663) (lf 8412580074508629049372) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430150867) (lf 9150548943038434689100) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 8560027921910960783380) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 10000343173) (lf 3408153) (lf 7674728322658879438870) (lf 10000343173)) (node (lf 11611185285) (lf 1035927978913873974) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421857) (lf 7822239241346715402292) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832738461) (lf 1103473177297993736) (lf 14832738461) (lf 14832738461))) (node (node (lf 1695883) (lf 3162439) (lf 1071957877122252832) (lf 1695883)) (node (lf 837764100167843978) (lf 112159515082828) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1630279) (lf 7822284278442500816950) (lf 1630279) (lf 1630279)) (node (lf 1099005867797004452) (lf 8191102041038283653128) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 954862087049461892) (lf 3473785) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959857203) (lf 126451354222603) (lf 3959857203) (lf 3959857203)) (node (lf 990906280989769868) (lf 1026922976736215098) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1957999) (lf 7305676342096147333132) (lf 1957999) (lf 1957999))) (node (node (lf 8117414157133615939724) (lf 963864887317676076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711622837) (lf 963856089681149980) (lf 16711622837) (lf 16711622837)) (node (lf 14295916693) (lf 963886876006727764) (lf 14295916693) (lf 14295916693)) (node (lf 2105565) (lf 999900282278887444) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1368199) (lf 3277089) (lf 6493974574551758274586) (lf 1368199)) (node (lf 10847144912193109417990) (lf 963872583899070522) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9445602264933595480224) (lf 7822284277342989189172) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101321431) (lf 6051162634893771505672) (lf 15101321431) (lf 15101321431))) (node (node (lf 9731940489) (lf 3375445) (lf 8560226089090658467876) (lf 9731940489)) (node (lf 103915460010125) (lf 1117009264881107028) (lf 103915460010125) (lf 103915460010125)) (node (lf 15637995717) (lf 954863183674900534) (lf 15637995717) (lf 15637995717)) (node (lf 135805726957799) (lf 5534689831825006821388) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 2214780949) (lf 774704900767711243) (lf 2214780949) (lf 2214780949)) (node (lf 1482805) (lf 774704905331245084) (lf 1482805) (lf 1482805)) (node (lf 14966989007) (lf 954868681233039424) (lf 14966989007) (lf 14966989007)) (node (lf 7583965233) (lf 7010438369321756573716) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214830097) (lf 819754091852234763) (lf 2214830097) (lf 2214830097)) (node (lf 105015911211163) (lf 1116978477548830748) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967038151) (lf 8486484176279750525014) (lf 14967038151) (lf 14967038151)) (node (lf 140753462083774) (lf 8781343815899115896854) (lf 140753462083774) (lf 140753462083774))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 8781388851895389683734) (lf 548899)) (node (lf 2617548835) (lf 1008905281906409524) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244527) (lf 7896071249239915102252) (lf 35738356244527) (lf 35738356244527)) (node (lf 1794139) (lf 9150593986731289870426) (lf 1794139) (lf 1794139))) (node (node (lf 81000834017453136398098442) (lf 3391797) (lf 1044936278955327514) (lf 81000834017453136398098442)) (node (lf 11879620745) (lf 954868683447631936) (lf 11879620745) (lf 11879620745)) (node (lf 1613893) (lf 954862084565925940) (lf 1613893) (lf 1613893)) (node (lf 17248821457) (lf 828744803935240200) (lf 17248821457) (lf 17248821457))) (node (node (lf 10403111059) (lf 3375457) (lf 7010555475006696325162) (lf 10403111059)) (node (lf 16040468655) (lf 1035947770123173978) (lf 16040468655) (lf 16040468655)) (node (lf 99740291179273090748661770) (lf 9150620988537844842550) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 6272568601973985820684) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 981886983818403978) (lf 981870486713761803) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 11437512784544503578646) (lf 819740901202378780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14027432081) (lf 105560633327680) (lf 14027432081) (lf 14027432081)) (node (lf 2040053) (lf 7010483405318030360596) (lf 2040053) (lf 2040053)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 8781442895090918227990) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 864791193341919286) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325111) (lf 981879284283686956) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253801626) (lf 1117015860944175200) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 385041) (lf 3309887) (lf 8560036935707285307424) (lf 385041)) (node (lf 58827831877675) (lf 105560632983563) (lf 58827831877675) (lf 58827831877675)) (node (lf 125908377182403) (lf 1026919678603984948) (lf 125908377182403) (lf 125908377182403)) (node (lf 1035953273856082082) (lf 7305631303900850290696) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 46732801187861) (lf 3309935) (lf 936857586492899398) (lf 46732801187861)) (node (lf 11216124835161333678096) (lf 1035953267681312868) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 42336231399437) (lf 8412679170193105797178) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 828750301761896460) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 86322065875085) (lf 810742494416699403) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361651925158) (lf 918820093004709916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698602707) (lf 8412724216084984234060) (lf 14698602707) (lf 14698602707)) (node (lf 2023607) (lf 8191102047635353419796) (lf 2023607) (lf 2023607)))) (node (node (node (lf 11074117765) (lf 3162395) (lf 8191246163922941165590) (lf 11074117765)) (node (lf 15369281669) (lf 100064887128118) (lf 15369281669) (lf 15369281669)) (node (lf 141300197744817) (lf 8412535051706494795828) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690034767) (lf 1103475377126588436) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 927837190414745734) (lf 3293511) (lf 7674728328156437577760) (lf 927837190414745734)) (node (lf 26941055131661) (lf 963886874261880843) (lf 26941055131661) (lf 26941055131661)) (node (lf 12027736546106338197510) (lf 864791191127326774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 8781415865796572561416) (lf 1892455) (lf 1892455))) (node (node (lf 3691175955) (lf 3219847) (lf 3691175955) (lf 3691175955)) (node (lf 3691405347) (lf 7517061131) (lf 3691405347) (lf 3691405347)) (node (lf 5436465227) (lf 1035930176393625658) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 7010555458514021908492) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214846487) (lf 1008900883859898412) (lf 2214846487) (lf 2214846487)) (node (lf 34638576115755) (lf 981870487788011548) (lf 34638576115755) (lf 34638576115755)) (node (lf 1761367) (lf 8412724220483030745172) (lf 1761367) (lf 1761367)) (node (lf 140753864720572) (lf 8560172037099036901396) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1122437) (lf 3162407) (lf 7674566195271317061658) (lf 1122437)) (node (lf 12282355879) (lf 1026922976333217803) (lf 12282355879) (lf 12282355879)) (node (lf 4765294659) (lf 8412580087702768582708) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 7305541231908302716936) (lf 14967038159) (lf 14967038159))) (node (node (lf 10805715081) (lf 3539285) (lf 8781415882289246978086) (lf 10805715081)) (node (lf 846771849111306380) (lf 981902372551442443) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027382921) (lf 8486466144289054965814) (lf 14027382921) (lf 14027382921)) (node (lf 128108608413863) (lf 6124985642184786214924) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 153933775552532) (lf 810733704162213916) (lf 153933775552532) (lf 153933775552532)) (node (lf 1387137825643986964) (lf 7527082315773431414812) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16040714443) (lf 963875880487796800) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 7674521155976508391444) (lf 974899) (lf 974899))) (node (node (lf 53330676293661) (lf 864790093561856052) (lf 53330676293661) (lf 53330676293661)) (node (lf 855787295844155546) (lf 7822230229749414133804) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122609976631495) (lf 1008923971389489238) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105537) (lf 6493974572352735019030) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 7305658333195195957270) (lf 1204357)) (node (lf 6644097059) (lf 98965375500340) (lf 6644097059) (lf 6644097059)) (node (lf 34638576148527) (lf 864785693971841068) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224209946) (lf 1035947768177016922) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 112710479126669) (lf 3359031) (lf 7231862355198526914592) (lf 112710479126669)) (node (lf 15637717129) (lf 981890280943468608) (lf 15637717129) (lf 15637717129)) (node (lf 46734412128261) (lf 8486466143189543338036) (lf 46734412128261) (lf 46734412128261)) (node (lf 1859683) (lf 8191029983444245594120) (lf 1859683) (lf 1859683))) (node (node (lf 14161240211) (lf 3514795) (lf 855785095679164458) (lf 14161240211)) (node (lf 12819226791) (lf 119855828041818) (lf 12819226791) (lf 12819226791)) (node (lf 120410282221763) (lf 8412580091001303466042) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835916005) (lf 7674521151578461880332) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 18143888236557) (lf 1026906483658555403) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107957927) (lf 7822257242551085383708) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 8043735291414593568844) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7674566191972782178324) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 936849887629803542) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 954863182198259723) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581121) (lf 1026915280154820652) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 1117018059967381604) (lf 14832853205) (lf 14832853205))) (node (node (lf 647199) (lf 3440961) (lf 7674638256163890004000) (lf 647199)) (node (lf 90068884532267569981440010) (lf 963882479503720524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15369674949) (lf 1116991671688364084) (lf 15369674949) (lf 15369674949)) (node (lf 7047258181) (lf 8781370829800298774536) (lf 7047258181) (lf 7047258181))) (node (node (lf 117110136283283) (lf 3391859) (lf 1071971072872398928) (lf 117110136283283)) (node (lf 12953460911) (lf 125353386180708) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082885) (lf 8412697184591615311930) (lf 114912724082885) (lf 114912724082885)) (node (lf 876621) (lf 8560009903114404757516) (lf 876621) (lf 876621))) (node (node (lf 103914654638229) (lf 819749699509993516) (lf 103914654638229) (lf 103914654638229)) (node (lf 9076653868811560468630) (lf 8412670146501176623132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569875) (lf 1035940071595622476) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 7010528441314304147476) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221798021) (lf 3293467) (lf 8191291199919214952470) (lf 13221798021)) (node (lf 125906229436549) (lf 1116992772206690358) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557105825) (lf 7822257255745224917044) (lf 106115557105825) (lf 106115557105825)) (node (lf 52232909938767) (lf 1103509462390210586) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 3288473613) (lf 3244363) (lf 7674737335355692335136) (lf 3288473613)) (node (lf 3288703013) (lf 1008922874092453972) (lf 3288703013) (lf 3288703013)) (node (lf 15503777987) (lf 8265060179407863906358) (lf 15503777987) (lf 15503777987)) (node (lf 65427989127239) (lf 891813890416492552) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5838921751) (lf 98965106622475) (lf 5838921751) (lf 5838921751)) (node (lf 12148170915) (lf 136348770959466) (lf 12148170915) (lf 12148170915)) (node (lf 5302214727) (lf 8265060184905422045248) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 8191264172823892541452) (lf 16040911055) (lf 16040911055))) (node (node (lf 4228112411) (lf 94567328989228) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629402) (lf 8486529180390187106332) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232641372183) (lf 1026937270387376212) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248805055) (lf 8560226080294565445652) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 221195) (lf 3309863) (lf 6272640667264605274138) (lf 221195)) (node (lf 8486322024707295297670) (lf 102263910383674) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5570617411) (lf 7896125296833490157620) (lf 5570617411) (lf 5570617411)) (node (lf 193520556818512) (lf 6124985639985762959368) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 14027071633) (lf 3490135) (lf 891813892429758502) (lf 14027071633)) (node (lf 3288719399) (lf 1026938369496236039) (lf 3288719399) (lf 3288719399)) (node (lf 1712325) (lf 8265123229802647207990) (lf 1712325) (lf 1712325)) (node (lf 135805726941383) (lf 7010429357724455305228) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1269787) (lf 837755296490422283) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759972) (lf 8264952078723155656732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712209) (lf 981890279399964736) (lf 1712209) (lf 1712209)) (node (lf 1666396739890462770) (lf 6051225691885624573972) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 53330676293649) (lf 918833285130780683) (lf 53330676293649) (lf 53330676293649)) (node (lf 12685107381) (lf 810742498443296812) (lf 12685107381) (lf 12685107381)) (node (lf 9076798001593970114710) (lf 1026938369899003990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 7305631311597431685142) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p39548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b163b48588a53301c494c52c3810248ea921c8cf1039066604392430331203e0318083101e4922960c85911a14aae03192aa906f030c46e8836a54711f49515239a472030a95fc30524454af608092b8a577234446ec95711b94ae6044831101ad149e0458526a53317cc0b4483580c6030c41a8955103a01d4003922691a703f41064839818620d441c8955128a2074469929909a914ae045852aa56f01bc18980d6a56b077c03f810d25670e3c91d52b18b2e035a957c03b01294ab6072855f10114aae19b919b244549262ab806324914aa603184d6a54f03942b286e110114a964728588907f20fc06152a38e6a1462938c0c3106a255440e806324e14a8633e9178a53f2084474480980c6202294ec83501854a6e061883512aa207403a5227a44e09aa94cc00900e924fe4ac893f0efd4a5e27185fea52b0f6c21052939042223a948c441066d4a3e33e858aa47348e413748b5926a22d2402c01901862014401488992262222918c08924614a3603685f102d1232e4a288ca91b322e446c528b9226217a43bc87701854a2641b80c2901b0f6c061880d030945e6061858b22f220d2943cc9508914a16410882c85770f6c15d52838b4e195430e528181020aea454c959115149fe47688b9106549f644489131061495e04280f305da495a64ac94b117d2e1693d8c95025e2e1293dc12d026a2f0293cc5a32429205e40b88f4a4ef46d4340490592b224124a5c94d129520f641e80c291e325644785199869e0dd2441c88323320cc293ad20506e549ce1a78372a4e3010403a526f913a23144a9915aa4db0dcc935c89d118a254c3e2521b81e2486a934c57101ad204e0778812a4cf01b41d18166a4cb2554441526384361b941385261928a21ea410c945104148ee03280c32476058a453c95b114d497e39e8e3aa4bb0dcc92dd2050f854966442888d0665481e90387c29057255c415521da43a0cca92bc057015149564ab8884a47348e443d5253840e11ca925c067249548de0ea819f0186024c43bc83512aa20a2409c085009a02a2407c8d90186204c41f480190ee21fc400880f103a235c91b52519072030a404c0c3106a20e44008809103a234c91bd23700e9493e4a288d2a49b21fc48988d6a497086c135524988fa135a923c1bd0415491623e85df09b9490e01882d0a48303fc34c8212a47f0244198882b111b255c446523d811615ac06b4847928a211a91dc8472473251441c4891901e224291bc00909ad486e04281bd2435210e4aa884290bb24d442e5235a3360cc2915d22b10ed48ce4aa887690b3255c42c5231844a0b42467c955119d48be061880d90b220164ab8836801b061c42c885d100a203441b88e10186003428a4197810e065a916c10f02cd2126424893510f948ae4aa881c9083255c4205225811248928c2c08b230948a6407887e925b2564496522790fe030c407883ca44b0c6c1665221810e4882911c21b04d1488608b8198a43f0cc490ec0c31116255441a521b80aa02a290cc73b1895485e12a919e914b021c0cc4819903222928efd1df114d48562e3921391ea1f1440bc81712a148460f98680a41f027c2a9520d892e154a905c183034d482647a834f102e226c1ba51d3a3a6229a903c375240b252444bc959112d47fe4a487c491f31e748ff48159296205445f8442903723e440d89470f89480e2d085c6a40310343eb51ff86b60e028fec12306e947ee8f18680a3f31df41ba51f7845200da8fac1f70d0147ce0fe8680a3e323cc2e351ef902e247434051ed923a205c4608444a3d7168c30e51e983fa11128f3c445072e479645d889f92b6227a8f1c8f112b224628f0c1f70889226644c8445102a22fa8efc95b112947761a68374a3b7057c1cb51d990ce23ce4a688f29207240c4ad8862a15b1eb43f550a7823e04743ca506ba15a41ac1ed90a690a7205c42951d791de47564ad8902a3a7256c4a351d18c92073a8e7c8ef239b256c47c51cb87ea0fdc1b482caa393219c8e3c94d1131471601880330d6d470e117831d059545b63d5815f0bcd1e0e3c1916ca38310243eb51bf86360b22197c32f03f211228dec319059546ee32584c50a9546e63e091b78cfe46d64a5894d12351b363cc86cca3671fcc3e551b18b4217128d7c3f507f246b6044822506360b2a174c22505d20b228d1c579234546ae21683f4a35317f42fb8120a34f191c10651a586f6044c0a45177891645da8d1c5ef0cf146860458573091614aa8cfc79d079a10141bf519d8666466e43b919992aa222a8cbc40107f146562bc85fd0cf1464e3fb9191880e1f5a8c7c0cb0419463646a918b926a212237ac6ed0dea1e528c4c3ff06ba0dfa8c3c0cf01a600da114c22704521e528c2c5750a55460e2be80d6a303191c2a7517f8ade19e2486c955121945f63238552a2f7161c467917992aa23928bbc08b0ae6148a8bac79d04aa1b52344c20b041a1ff434487d6a2e7022c242853f0ad6148a8b8c78522df193c20787d6a2db10248b5c64f0fad45a618e82cca2cf08ac164492392b2248a8b2c78522c7191c3eb51618e0645422c9c5930b36035a8afc7a30f89457608f8194a2b71e943e251598b6616d401b51578f8a1ddc1b95155a2aa1d0412a8cbca2ab094412a8bfea2a70d5420a83dca2a308ac18c827ea29f19548a6c5a70c35) (ReplayFast.packedGroup 6 0xd3c1f15387844a0b2a9c2c34108d54e0e3f283f4a70301fc03e937f83ee06a29bed283120e4dee4a587c4a6f315dc3b153778b4618829bac7b50fe14dce03388d7249e48a4928801104d54dc60418563123d4dbe04280f101ad4db63208638927b1ba4492893ca6d7016405553698a4e14ac242917ca6cf20ac468536588fa4d8e26b9243a48601d22fbc5790bee4d3431682050cf14d8607f92cca6bf01942ef893b231a058a9aec84310514d6e020935981ca01d29abc301088220f445b84208a6f14dc0239244a6ab19240e95353809a02aa9a8c11702cd4d3e08b8192a69b18b48ae534b8eca1b6c3ad46698b6e18f43348632a69304440d78192a68f0384023853b01294d160c98197023e18ca92cc2d504324962923c81d00e9117e07e845f248d06fe0e081bf25c94d0e22a8212a683070c3eb533ba676255299fc6f90dfe1e5299ec58b26771d142c3445f88be118407e921b037a015417680ab260e192c3cd932aa67319343eb5337862a0d22247c7b70fd11236247848d0f294cd646c84d4901b0204183880ca667052c206837ea66348ac135532fa4c609aa996c0a706914cae233845f0fad4ca60a7864d039d4c9e2d1861aa64b02443a68092a64748ac13453218f121f2a926d24d04d94c7e1ad837ea63b15e4274531b8ab6247a22dc45b0fad4c663da87f50cde1fb298bc31706914c56228843ca62701b406b53118c2e0622987c7f70fd54c3632587d6a6170f6c0ef8184a6130c5496753078296054c089837ea60b11dc26a530388ee200a980c26b002e135a97fc3b107561e528c1c3232305493692684daa5fb0d3c1ee52fb8a76024a177c2ef0fad4be600484d4a33b0bfc36e8767233a09aa97bc5df02c54a9648f92a4a5eb04ec1218036a5e71f7c3eb52d3a5a610f2978c5f102d94bbe1ea843ca5db175c36b84e8a5d70f540c252e9a4564afa973c82100e91b2e36582b0a5cb1a6c3eb52e391b2135a970c6e124c6492a969c3230fd14b2e21f8212a56b11dc26b52af8f6a1fa2956c323255715ec06b525985fa496415e52a991ca161a953c1c301514a8e0188119070209823c1c4bb0f061b3294ec19b1025220e04082d50432220a244c489090e1e52948c1e1123d4a3e3fa87b50cde1fa291fc0df008a0b7491f43bd877a05a20e5c05503950ef63de83b6876b0ed43c683bca4c7493426b523580ce48d2006c0830019220e17e8882a47f01f491f524580fa4b2a913c067244d48e60339238a46f037491b51a781064ab24adc2ff254d203e2af880e92b30bfc955480180d2200243dc06710f50aee04082ba92af039c2c349558ab64a3a4a6c3012521251604192a292870c2c95a494180d2498a49dc561248924e632791a6926f01c496949358ab24aa2498c07d255d01d60318074830b01fc0c2426980ce09a204ac07d01290af604082bc830f01fc0c3418980fe062226cc06909b1135e03484d6812301f404845178106145a26ac06909a9137603484dc89b701a426d426d80ce09b2138c06704e109be033826e82c701940b1451581061452049c07d0125025e03e8096857f020415f45198106146247ec94d11f9228e4a688a290a32534428486592b22192403c945100d249e4a2892690eb251443a491f92aa4a723ffc9550ffd236e4aa8930918b255446d48c3918a230a458c8c511612276462889c90d723144354855918a215248ec91f1239242648f890891ff247c47f48f5923e23d2434c91f10d124be49d892e924b24ec492481192b6204245cc8b9127124ae45c892a922b22e448a48ed917223b2466c8b91199244e48989369253244c4944911926a2442437c93510dd200e4ab88029193255c464487392ae21ca3bfc9430efd24f64a0877e902324f43bf401990220062405c80b0031201e40380189007200c00c47ff8ffe006296fc3db03be0c1c21052bf80ce4afa8e1c089238546f604491bca37f02248df51b38f2e46ca8d1c68f2345469602d91a485d3022417445238116148a058c085016102b604280ac8d9f1e6436743838f3a0e0a1c2c79d0709458603791608a4b022c2924529811614a213fc06f04fd0b4604482d08593022416442cb81120b2a166c0890599459e0449166859f0224167416d80da05b2055c085015502a604280a8815f0214057416b80da05aa0b4c06d02d11b563cc86d48da31e6436846d38f321b4a2eac79b0ba90e063ce8380870f1e741c3437f8f3a0dfa3e5c7970f954576043915c832b021c0ca4193810e064a8c4c79d231145460379150839706f40e552dd8fea1f5a441c883057948b6036922c839703c404280a90416072c20382f098cf49ec63341cb81e2021405580a9041a082c17787fd22c5059e03681668393072c3ea81c8a5b7102c17852d988ca1f5a79dcf3b033e06747824f3b9e7606847ce488d860203a42208330910b2234442517f8d2245fa94ac68f04194a2e347820e89d301c42745223908e22ca45bc913116d11c6185806703be4a54238922290ff4a2c43f52d78f9e1f54235487b8616077c1ed9223084e11c643d8945116511a623887d108d1238e45c88e290af255442b5235a4460adc91a5169811245a296ac7710b1509ae033826a90771a6410640c39076030a969c10125a315b406b52cf82024b362b780d6a59721dc04a52c9867e035a963c6070425)) (q (ReplayFast.packedGroup 6 0x291e062820d08ba114c230802b003a0524044808715d227c40968e571f02060c523863d25b12ba6015801d0292021404480871592060c7dd8b071df20b745744b07940e51dc0968a1295d33c947df8fa7071e0a0c7d84ac99e523f9c843908b071e0b7483f828320f1269e015801d079a05241e88a6128b22b244bd8ae9160e0adc4d34b0792ee2c1c9379198960f033c0458089140e51dc4cc8b071fea057c3018994960f05bc81786192062180c306867895d3022404389a7056e3f9c7c0816f20d92b26015801d079a0524a2c8085010e3cd478783cd159200ac00e81491e6a0adc791808b010e516c31c863728ee2c1c2cf865315d2520c52b4f23805600740a48f35056e51a2564c02b003a052479a82b728b22b24015801d02923cd404280871e1f3cbc7bf8f0f02de3c8a7bfc2d705b2068c837829520d13cbe04280871de20b5c16c8f83052a3dfa793cf0f1e4e0e3c7974ac9a8d219043a68ac89f7702140448f4903423eea7abc2d905aa3d5a795c085010e0b6416a8f2aa8db022c043866d0c6d3cd6044946d1e6a067c0d08f909e6b51b404280891df2067479a5469a8d2269aa42c649040e073aa40c741159151ee2d185c6a8ef022c043863f28f53c96792946708a63dba503d477025e04b4503547792ee04d44c754679ec23bbc0cf8f629e4b3da41ed8f6096231eac8ed4a61951a298479294811366060c59294850c7e2bcca3b8355026e0dd444d88f52406519c5885485951a3c94a4089b303062c94530808b010e516c31b86391622194c2cf85b115e6520e3d5815f025e179c8e785c6a90329841aa8409010a00ac00e8087079a28b483d8465290207440a7879b0fad5206326864315e62c94a3fc5a3026a51f62e3947386ea4ca644e88f6a0f70214015801d010e41ea792c085005600740439473136610241e6947d28f227ac792846120f74ca40e44f25810a02240438f2516be0adc79482dd210d3c960428089010e3c9483c82d720f551f61e68a2d14c20d54119829524e6225445383e328fa27ac15b8b5ea8fb1024042808905e951ee2d88638a8f31024042808905ed51cea39947903360214015801d0112021c1e68149145a04b47788f7f05b23e02a3cc19b010a00ac00e8089010e0a541e68149145a04b47788f8305ae3e02a39c9eb010a0224a3989eb080e0214044829505e951de1e68a2ca8eb2d7c39d8b64a8e70d0417954718fee1fb2375c6eb0f2951962059464a8df101c0428089168551b60428089010e3ca483681a31f0151ae01d93658abe4d924d6c747135951a60c18b1ca8cf022c04385b70ce618ea4f2c9e516b21d1c4ef49e58e761d044f24b4386820bd259ecb3d0e861cf45ac4b3d967a1cec5a15465849a0bda40cc7a51031518e1ef88a9114120661cb87c51032254a9e3c79d278d51862e388f528bf25448ad545d8e82295aa2dc08b010e16dc31c51e78f4a0d5420a91e6a8b300ac0b34817902e171aa2bc7b50fd9515602c80aca8a708b411787948f9b1f443e683690f2a08bc1fc54518caa513e48289190d01513604082fd1079512e20780aaa577157c23e84dd25761462a24c1010b39511e03382170ffd51162b1847d0dca1372a21c5250a5619049f054418106158448f543f8616079c928543d842e08eaa1dc0f305ce02b2a1cc3ef032550de07e80d6a86b0c441728225059150ce18a8455087950c608681dd00ca4a24928923b100649842688270a85f11148abc8bd117e225c4a59156a76b16dc9da542d8fba1f5aa15d40d01ae021c1fc54298a6614bc7805427992a456aa12c4030fad508e2bd87e8a84303fc0788f06a83f416482d86dd203d0e6e2ac924309b50e4e1c987770735507639a9258a837186428a527d85ae49f2a0cc05b029d49f6048927d2501505e381827ea8271fe43eb540f8f1a114c1c4940f0712114c10980c9087a0d74a09541590ba20bc04954138712182c1e954118c0a053aa07d40506ba18241e9529fa53e1622a06c0890636035aa05c803103d502645e8444a80f017c01b5405887a0c8c33794038fea1fa2a00c7bb0f294ffe1a2840701420bd2442c2fd0662221494042bd85fa086416a82bca7fb159c36d84d6a7f717cc9fcc11702d54fde1ad840d07014fd61f7831b08794fce1f791bea7e303cc05653efa38e22fa0e0c46d03821f5a9f6c42906c60fca9f5c64f014e074a9f4c1e90d014f9e126837ea7cb1fec3eb53e38c8a1f5a9f0c5b70c69054e0888192829b054c00f814ca7bf12ec36653dd8b4206ac8ec85c6a7b703d42ce53d9814e0be29ebc0f501594f563c886d2a7a70d741fc53d18b6217529e7c25b07094f3626285d4a7971ef42ff53c9880a09541c353c7880a1f5a1c1c35b07054f162028380a787131436953c19156471c8cc53bf8ca618d29dec8f311554eee103846ca773190c9da53b7923219fa9dac18f0c694ece34391b50f894ec63588036a75f01fc04193770b4647c68f88906a75b12ec2a953ab9232246c478894b0b8e1dd43e253a983fa1a1a9d1d3a306e94e9e0a185d4a74b1ac43578036a7471ddc3e253a18ed61a1a9cfc5b10c654e763c58632a7371e643eb539988021f5a9cbc7c5192b32542225395840a035a9c9c1e90d394e460a28384a71f0c8c3b14b4f826e06aa5a4cb4f0e762d229c6c41308894e2e4538862a713) (q (ReplayFast.packedGroup 6 0x1cfc68c47738c8e1dcc21b8acb9a32242639f8ce48ee734a439f8d588cd340a42168cc88a6b1e843b98e4316164c6494787730cd20f5420987770eea1d7c7118acb17d6060c1ef88ab115e23cc48486211b8219143238de70a6a370a6e0c51126324a3c1918b5516b2035c33787f50eea18046f385351b86166434e936f230114d629a85c495974c6494783230ebe2d545ac80d70cde1fd432493950d3a16647dd8ab99b861d34623477387aa2c2c98c928f064619bc3fa87a10f4a1dcc68a8a5d14b21d7c39f8ce50c8e10f406b892f8412166434e47738ee619143238649157237ca456c73f1b811dce585931908621d04947866f0fea1e843b980cb0ae21d7c2bb869d188a1cfc1058dc1014e46023b9cb0b263210c43a08669251e0c8c33787f50ee624bc39f8acf0b2a22b2497c7f516164c64337928f064619a43b9860108621d041ea892f1be63cac56591710d3a4e5455c517196164c649478323159618046f98fbb15712b2e39f8aca9f77035c9ca80f51b593cae39f8c269be71cfc6d34dad881e073c9aa8d3b8222229255ccb0b2632104c3d087a50eee1dd46bf812f1a76171c9de8ab89a7734ec0f894089aff1cfc5dc4d3b8eea23c42e3873f025e2ee2497c3d50f3e22b42cc80d72626006c012807115d62ad44f08b1f114a17fc8b88699029626a40c181f11e5522b63cf869d23024dbc078806d00e2278410591710bfd1dce045852b0a4e00a406b85990d3a4dbc9b4466987aa2c2c98c928f06461d3c209866f0fea1e943bb87750ee618f4a2d93e10cd218040bf85110aee0f7c45588ad115223cc49788bd1afe1d0439c873f056a36b42188d3b0d3a07a42228ab51ae2307c6b280d70b8a02849064dad887a29646078ce527fe035a6bfcb0b0cde1e946bf8d97205234626bfcb0b263218f433784130fea1e7c21f94051a764e4c2224d3b96161e7ca3685b70cde4f8494786690aee4c6430083230d3234ec2ff80710916035c2cc85249a772c2c947857726320c8c3cf8117269e0eac989859901ea340c3ca879d0fa64d540a780230a49340e2bb84930a492c2e3fa87a10f461e943cf8cfb16122c2c7038d031be619b43f687e908761d7c06b8e0b0c7a1e8c3a08c330e7a1cfc7008dad0b3202849d64d038f421e8c70387a519f61ddc3ba8fbb082610ec21b8d7f0ca619c45858b0901ae340c69d4d7f96162c243fa879f0fd21d7c6bf511ba72a40ba681ce0b0e7e36b468183df223622ba7ddc7a30f3e1e847038b0b16121fd43f687eb0ce21d846bfc0d71c161cfc6d685991c16185c3a08c3301424da48c04d038b32185c0c18bcf013e4da47dd4ab9a63219bc2098ab91afe40a42168d03199218f49f091d182fe0f7a6bfd319082619bc6bf8cd90c7a4f8421b817f07be349255cd319251e0c8c20991d1156a365455c8cd90ebe10dc06b8d971a4a0f741ef82b702fe060c60f8bb3081e02743249395039d474698c928f0646104c3379029085a345452e8a5919921d7c1ee83df01ae346415b817f030608246078b99081e02748e8526f87fa4fb28c8d191025a04d45df5191970204bc6485127a24e25cc09a898aa24f04bc0968a02a23b01b40b4802b01ad446e484861ca2331874481c9030351445e1fe87d6a1e71ecc3f450798f421f02837c7bd0f2941a63fe9190a0631dd43bb947ca05f192434e50298f6e10c4a384ff587a23e127a4c6ad1e913f161b0813f07093efe20780a705e93eee3238599013e153a7d8c4b1098600da7d3c7af1f0b1fec3e54f819f0227927c1c0850112096c17b4f81810a02241a0824d05e53dfe12683869eaf4cc403a4f55a2423d6c16b91269ea723bc7a7d1cd0bcd3d3609792029e931c843664f41880a0dfa797c08b010e190c31b4f2b825e3df2792c77f11ea1712791c74b16513c5e3fb87d69e1f193c2a74a798e9a5202530cf951f0a067c77e49ad8c7a51b24d3c3d114c2269c4d6946f137e0f347878f170c9a29e278bc9b906aa273409a8a469e1f0f344dc83550f4a3c3c4e6813513853c3e1e6879b14f2102496c907a94f30f344dc835514da25c2519c137138749ac1ba49ad934e0f445308085011228cc4e187a5150e26b44a487c30e320d0453c89f584a20bca4d6c9a713860f445308a33135a260444b83cd13ea395e1a6812d06e926b6a3c8233135a048c1be89f5069a49bc1bb49ad880e021404480870392118417a49a787a229844d389ad14652b262048085010e52124d6c3cd13ea0d344d6898114db04b4523d26f06e926b64fa834d010a021c204915b1292225c1ba8123026a07443268a6c934f0f445309459010a022404383cd134e102483d846108a6291ca2e8ac9079a102483d846108a6291c066808b010a01ec044802d135a3c3c72b8f2305ba3c5c1c78f409e4740a41c790f29caf0a4413f828f1cad3c3e0428089222e0b747a64e578dae077c20f8e571ea23c5c7a48f531ce601948d380e51e9e1c0c7aa8767160d395e36b82dd008a40a4769911b00ca036c9b291190e0644749b89246960f158c574c75d122620f24d6c3cd0e8226b2523c085056e2ba41ed8f57148d2ba615b8f2b148f295c4d6ca1f24de49ca4d3c3cd28b20314015801d0292269c230845308ba08344d68a4715d23cbc503879b0c8a4b62574c02b003a0524042818307b62c1c77f82d71f89) (ReplayFast.packedGroup 6 0x1e242ff54d382e63e6aa68c7930f1a17faa67c1f70d0d533610d9226a4970c1492554cb881e0d22a64cb61065a2aeaa63c2dd2439496e3d2925b23b95316012801b0f3a1e6c0a75491831e0d8c1fa526b8f6e5242598d26b23312cb6598873b1659530e4a4889723b9087e10f821d1021530637194bf8f8220444a354bd8d5a1b3aa5dc9af03ee2aea91bc07f246d52ae46e88788e1f225c1bc470b8e1e1e2438554a7818e084aa51d03b02e64312a4fc01309b93cc6798907503423ce2798c1a3033a3cc2a4ec1711f354f362d7864b2799523e0538552a6c70e3c22251fb8b6219e28f1c453042546ce10b946c9ea72cfc3a589e09d3f49dc3e34af988fa1452524c9e7145208dc5a24a158e9626721e2c0c70426526a1c8c72f0c16184474f8af902be0e440b881732962031c1098a150afe01c403580250036143c24b8a491ea60f1451e4f538b4247ec2e44a49804a006c1e28a4895f30e4474f817102e628542bf807100d62be4308850f15aa125c34091e30b993a7e1c894b1018e084c50a857f00e201ac8d98e9f02ea1844287948f092e52743d585a11ea6172274fc0e700e201bc0369005200e3ffc7f985590dc220048e78e9f04d5473e00b800726c546ce50a839101ce52c4063821300e201bc03694a3200a401c7ff8ff30ab21b84400826f1d3f0c3418590090fce3fea1c8d4b1018e084c50a857f00e201b403583911d1e1eb4a4e91b30c22143ca4784970b4252ec036806b1d4201c474d806f1d221b8474f83890f56473c2f3870d0e1e23fc34f87e70efe0e2c74c4391a962031c1098a150afe01c4037806b293e0e240af8a9915f25274308850f29563af47568eb7092e1eb4370838f0722529c8e7549fa962031c109807100de01ac012801b297a3af47568eb70f5a1b848d983cf079627b452786110e1e28f40a78135293d52f6a5894a3818e084c012801b294618441e2c3c5029e0f2ca4d54bb8796528aa5cc7ad23652ab62018aaca93701b4035949aa96f102499c54b5903a233c26a54b3a6ce024aa58c72f0ff60f443d687caa39f293c5728b030b42057c8e74f858f620f247c254af826a17321e2c7b1078a521a949d293066552b61a58413077d52ae063806b03fa084c75d549ba7d6526c741806d00d652a60b78e96a93701b49f5806b1d615046012801b029610340a753eba7d605cc0ba8f6ca7d73e540b88ff89ee309c442481629d1305cc8654e79818e084c204820c965701b40358e9f1d7605bc7444add881e4faa556c643031e073250acadd1ee2522c1e587ad0f923fd41e7807100de01ac012801b29462ab40fe8a15282218440a7948f295639e409a8b2b1d121f9c387541180de01b4035802500363a440b7815f1cfe504457c4aad8f5a522c3e48ff515ba3dc41e7806f00d6009400d89f729522ab4308814f291e526ca55c07100d6009400d814f291e04d474386e11d1552a6a4583cf0f5a1f247fa89f707962b74a518f7100e201bc035802500361c3c308814f291e04d47448e7f0fce39e6036806b004a006c0a7948f026a39e41c78e84a94729240fe8a3495bb1eb4a4587c91fea0f2c1e7860b0c22528c56e54a78e1e1f9c7594f71a9161f241e787ad1fea0f2c3088f7115ba182ca5154a5912e0dd256ec06f00d6280c56e8a3d15261a141a689191242225c4618373089208cc19282aca947009400d814f018e084c038806f294604d47cd8fa31f1e1b84595949f0e1d528e5048a1513da168434294a1922e45b2a4fc06f00da3e847b18f8f0fce3e5c1c78f7794a61cec52c4f71804a006ca4583cf0c22053c06387ad0f923fd410980d300e201b4071860b293e05cc0ba8f771ee63de427f859d0cf23dc4296804126ca01d47ba881f0c5e15044158eef28ce024aa4fc07100de01b40b981751ece3dcc3708f7aa1a70e3c8694f7782e605d47bb4b2b96562ab450e8a4f15ca07f41a681350d0a0dd48e3891aa93b2be40fe8a98a93704d473f5499885a525e1fe846ea92b29a409a89f2a927190c3eb549180de01b421b8363077d523e56e81fd1525473e2f391cf0b8952360af8a4ea9171eb439791b2a91301c4036806b207a3b7c0b990c6a90f01bc036835b07755216038806f29031ab43864917a39a245aa3ec06f00da10c41da54798b4251c48e7916ca8e304d4901546d85fe489aa34c80104d547968f28444a8bb1e3c3c98230a8b70b44165945986c6501620083f4a7db0c3413553bd8b0e4e4e97388e8a6e3155c2978515094a232c46f53318196084a96cc5431b831214291485f8f6e1faa15dc3db05ae0aec0c28005002a370215dc85f10ba222441782bb000e024293ec0a9015a4836201916aa2e318640c44f2b83ce0c3c2134dc185fa49f2694c1dd021a058a585c5b9150f124c3ca4a83860a09c22fdc11b0bf605aa52ec1e302c51dce0fe8669992a1f1a29ac7a10f4a1dd43fa8b0b26324a3c3378413064614d433487730c0229746ab8a8715063494699875f01ae356439f8d290b321a740f493951e562e9a52ecb0b26324a3c19187a5086e297452c87a11a2a1d7c06b85350cde1dcc3fa917117324e5434e8dc10b3233928b8cb0b0f4a1e8498c928f0a6a19bc33487730c0210dc67887f50646297452c8d150ebe035c66c84130eea370467285990d3a07a4795c12f088a171c47988be9b83)))) (q (q (ReplayFast.packedGroup 6 0x1d04611563d97fa1d34642563b826e574a6d1c73f0e7a368ab1cc32505e158de13d870caba740c4ae94db9ac6e38ac3a48db8ac6f1cfc39e8db6ac6b1cf462b4d618e7e1cf46b04fa59f1a3e940cf8f0cac674eac34356318b7e064431a562f8f1a46aab16c56b0a4958ae21b96298f6e1fb28fcd1f90b9532d624e91b09907320c65a87491909589e24585730a49320e39f873d190554f6a9e87eca4eb0d3493a56258e7626aab11d38b2a8d588639d8b40ac3f04dc9d7561d8922047c8c3852aac374dcc26b561996ae1cf45a053dd826e4f72b0bc7b50f2958564a48905229d33168cc8375069a3312ad5c4072b555716ae287c4ac2704f401b5205a40a1f1ab08c73b1941583e295856b0aa558360f98baea36b1a048da87c0ac1706540659609806614aa9d3c7431b2d131e32584c7274d581e1e383b4ac0b101c9f2558b82220522aacd58b2ab1580e20a9426ac031fccab755ff8c9612e40a485d4a76f24149db55fd82fe4e22afdc73d1c39389e39d8e26abf30d341bb55f78976523aaf6c0292bd957d60f48444a8271e5ca0955f38b7200daaf8d2870f8957be09a9278abdb034c29555eb892614aaaf1c4372bc557a63fa90f2abcf1fdc3f455e5869e52fe35287a1297d578e3db87f0abbb15dc18e95dcabc3124c24286ccabbf08bc11286ceabbb0b4401a852aab1f125cac750798e2e41e2aedc4bb1e9157661dc95d7822e0652aeac7110f8d574e3e295d19292557644b88f12ab9573e3be85c6ab9b49d43e35579885a55e2585cb0b0a55561e1a09586ab971cf465b55c98caa51e2ae3c2a105f157163878948a3af168c9bb91d70b89570e9f78448ab8303b495255bf8e7a35b2adec73d1b0556ee0979278ab731e043eb52158b424852adbd2130b9956d639d8d50ab670d1417c55798fee55e29f2c79727c956c68da87c6a3bf4e248ef9272ab5f089436955ad826e480a392c7250e1156ae1a082f8ab531d0c6a755a781a200daad2c4bb0da5568e39186ceab171cf4ac552158f464852ad0c73d0e763802acfc5972b3b12f42a9559b9bfe1d0c70554c3a986456aaccc25d0da5565e396850eab2b471c8ee55938e763522ac8c73b1af1563e12886d2ab1b094436a558b8e763902ac4c2510d9d561e12882f8943328643a18a22ab0b1d0c6f3558383ee069aac0c7290e1555feab18beaaafb1cb436a5573aae6365aabdc22b06320b42abcc7ef0fda1ecca8f55778e7655d63a18d8eaae71cf46c8557181920b440188192aadf1eb43f6556d82220542ab5c1f71b3555a639e9190aacf1cf439d8d90aacb0d0c17c55638e761cf45f155618e761cf4716555f8e761cf46f0555da3f2171aaadcf9f0ede3e4aaacce490e8638fa59ccb390e761cf459f4b3996721d0c5aa5557aaaa32d439d8cb6aaab1d0c39e8cbca77b039c9de4dad8c9236b215dc30105754bd612992f4901b077c40652a3821e4a8aa21c57728854dc623c9370a87f019ca1f439b81ce0e6a9afc1e526bd4d2e2b3934a901f039c407495981ca2562a96c7912a5954463d19510aa1b0214a86534381fa4d0aa6dc04529b5539603394e4a2e307848b85553807e50f297dc0e125f5554618a9436a9071684a41495581d625524a6c0e9129925162af894492830c244a0493b80d224eaaa5c6432a9554d631f9534aa0b155ca8244658d361192a71c04329c5523e327948eaa9f045c94c54178642505a9dac64327694f261e693c89263036c49851ab87fa46aaa98c7f72a6154be1ae952e85d30c6c1744f8388163e0a856c7f32159459e18c9166aa9b1b94a34554b831e18daaa4c18f0c6a1e4c1fc554780fe02049c455458192032c16580350a49550e2be831d01ad55068e48374aa7f160c33f553d8f1a0fcaa9dc12306f154e63978ff4aa6f081c8175535831e5422a99c363076d54c6218885eaa5f0ffc1f9530f8f6a4c3aa96c3f507f610048e152a781e24a9aa95c91f00261352a94c7910e19549e1b9877d0b8954960729468a58f1e4c1dd445f88a64b1a0e5c45f0395548e1ae83ff07e9548623b84d8911b0b54446551f8aee0c743b15469a39e51a2541c21b1505547633993e0aa371fd43f6551986760982a8bc7190e2e3532a8ac7190e2e38e26e1cdbd1b861d143a18dba9b8736f471e87491b8536f639d873f0e7a36f2a89cc2d0e8e379aa88c5a10bd1543e1fc82e5235d543603580ef2305542e10b830b04d14d4e0779352aa1316c431a55078d6a00daa82c4790a5e14528dec22b2379540e02586c3094d123e247843caa03045c93354ff844609faa7ec7f708d945e618080ed0ee245e2a7dc07f021a077440254f9841a41a410553ed8dca4fb2a7bc64f03a521d64168875047953d632585d4a9e706c405554a78b461712232c465294d53c640a87c6a9df1a2c30b8678a9db18bc0ca42e987ca0ba2a26d28111125132a75c38927e953a6224868729cf2474460523f85ba085c17f923f29ce10fc416887524c250f4134836f07120f4aa73c2dd0121206e19684488d2f1e8c40d85e48d271a4c34b54e38346538aa72c0810436200aa71c0dd0125538636694df8f1e1752a6ec6e105fe03a49b984dd0026005ca3646978d2e1f5a725c06b004a006c3ce879b029e392aa6dc2dd012953661c4923888c723c42e4445b88c6116aa6bc21704d15356038806d0f1e) (q (ReplayFast.packedGroup 6 0x194ca9e574f95a21d145b0574d8b7a149228dd18126d2146c8c2573f80565cfaba5ccd702be35da65dc7150e3232eaba4c23305515d1e324840325b95d1629793bca78f1ff49e355d592a25752ba1c24306fd5d062d185a11ae55cfe00e814f2a695cf633693b8ae7710b498c57398ca654dab9bc8dd11cd59b62d3966c8fb310e43ec83f28b3316642c880d6add3140c15655078d66541a35ac6b52dd112ce25985d4a6fb1e8c8d5817f26f95cd60fe815f1ff1090e1218253006d5cce3dd827b0d66137c38657318e82363ab97c123240549fe93f8586988f1d2c3a1873d188d513617e944cae5b03b43b48303243959ce3d29672acdb1eac0af966d0c395cae06189110cc15ca64789202ae4f0d34b92c13506e95c8e1e88726a89f513c8a75721824605da163c2c72d155c7e19696c8ad175a2c39d87410e7a31029f7d1e927de0dd2b8ec897109d5c6e1e7948aacdb59b42f357198aee2a1c29552b18b1e4ac2955c07125555b360c796ccae2f048c2e657158caa1a02483c5a70caa241c9415713891a13a2a39c13528e55c460e681cf00aa053ab4cc0352d3151fe1a6947eaca3057c90181fd2ca15c3e2c193a89863382c3a38c30858f2ae4b5487f3058d5c363d1937c906f20dc28b570b81aa0c74b84c7f7261e19e43f75707823605aab82d4a10cfd16e62dc9616ae0759b48a7570184aa1b42b7fc5b90f295bf60a0825f07095bee28282aeadf3194cb7bc4132c0154fe32a953eadeb169c32a916cade7194c2ff56f19f621b32b77d5db15713fd63958ff4acb304d4b2c51cb885a472ab76c5750a495bae09a947aadaf1ee4b6b56e984ea1c32ad3c2252b4d5b9e30e96e58ca61fb2b70c7bb2daf138c38656c983fa1122b1ec7b52bd9484e30d96c90c41338e3d29212980f301c3a6873f1819301e6718741180d484e90994a69017217440551b7a36e1f125facbf52c7950060e681d101e202b29dac7990d5a5002163c2c715711f3612b86d4858f1f341638c278ce64ed2163c4bb2dae5aa432787cd2dc2583c04282c72d6e100c3c886b107e6309c3ef94d4aa27544c39d8741185d5b8e39693deadc3193c01180a30992583aa7bc12303d253dab6fc51d0a955b7639d8cf09c271cec709569980621704b4c56db86d20fcab6ccddb0e7637623e6c7cd0c295b5e35796b6adab05a41da55af8d62091436942c7ab5e03441638c26ada7149cb68c5750aee592ab64c17f2d915b3e0358071018e034c2ce850ead9b100cb6056cb87ea0fdc0448368ad93194cb1756c7810e02241fb56c58afa19e2b61c0c5042641ea613c40306d200dc0c596888f9b309c3e656bf819619e21b4c36906d600daa9ac087010a07428d7c6b104611f3632691af0b6251dca9a818f0baa18e409e81430f9a2ae28e5c3f707ea02243c691caa35f46bc55c562fac5e57b2a64d4c913cd46beb5f864d0baa100c8d756c1839a07440788212ad7f1e3cb5b560fac1e1542ad3c3110595472e3fb842d23960fdc3ecc31d0fd51f360c784032d52147c3ec87df0f9a569c8e556bd892a00dab5dc0d50cf15ae61f991c30f2957b63fb842d0fd946beaf691bb0aa2141c0db91aeabdb57b4b5bc72d0d995ad626296b3890a1492b4cc79906d21ac43ca53b78eea188290cc655276e453a613c4c515732ae439f87410e76309a61bd2191c461d0461b52198e765a62624cc490e824862b58c7410e76303ab57c74718195ab6101846ead571eec13d86ad0e461c228fec59f0efa47f28d7c6cd235e1b52b54c79924195a9e09189c2ad4b12fc7a451fda3fa17527d3c17f0c411c9e3938fa6ad470d8c21b83f4ad430d8c21b83f2ad3f1efc5f5963b1c915a763a38c1cad371d1c5f54c25825a0de2483c90711fa45b255ccab90e8a1d1c6124c499c921d1c624566d91fa241ab25c7f32c9555e61fe95790fee59b2b4cc74718695a2eb4587430e8e30fab45ce3d0e96311aaf6c64b098a1754af687910d62124cb44852b022215acb458194a40b48141bc56978e221b32b4ace5718195a4e0f981a6ad231d2c60e568f8f761ad43ca568d80aa03cc054568b8c96022c2638037090a154c0db85d4ad130fe41fa831b05955a1e1a689c2aa77225ca9d5685a4ee1f12aa0c34d025a55040d556838d62091436756818f7609ec1df567f8e7e36aab3ec63f0b62017cb3dc05b0ba959e63cb83630f621e52ad7d5af059559de1b183faaca70c94b29520f8c9e483a8ebc49d23ad5856b0a87c0aceb04d42e355af8d6256bab39c34d127e47fab20c27b2c8159c609a95d2acdf03c4054566d885a54f2b35d4730b9959a649488d6accf1ec41e483b6accb54741f387ecacbb1cf4b2e5663869a1ea440853b18daa1b3c26493b0985730acb31874b1bbd598e3a08c2b98561cf461651af8f2246bab30c6ad2c6f1eecb1b565f8e7a597a93ad27522b5597e3a58b6ca4db0d34936565d8e82306aae7d1c711e6573c1bb565b811a06b2b2cd47328e1595e0bf81a6acab23dc42a817caca707a4224565191ee21540bb564f87961f2ab26cbb50e7e2f02b25c7ad0fd1592611b9647869a0dcaaa4c64308065522543c491150d59161fe93e497eb1d0439f8bf49b7715dc06b4c23984636eab21c3fd06c610a41fa56418f7654ca6ddcdbb0e961d246124dbb987e1d346dd563f8f1618d2611c73f0e7a) (ReplayFast.packedGroup 6 0x2c223bdc7b70f66194c1c58b2d1fde1e7c32a865b11fe293c58b834d22be20644a3889f0732414c2d0877b15c9414e18591cd0bd2087c4088481265d23fe59686551fde194c1c5879f11fe1f144a3889f239a17a4829834d073241763719672a0a71e7c3db87c5128e25244788a43163e20443528a52947329642c18a38963f1fdc3db87810f160d3c51783fd277225e43eb863f2b5a28f247fcb2d0caa3fbc32987bf0f6a1de43be85d911fe1dec30a48ff8f6e1e7c0698a4322be20644a78413124a5c243a786e70e2e2c7a3bdc7f70f021e2caff438b965a1ed43c0878b14121fdc47f86530caa283c1c585a12bfe280a1c5c7b5141223fc7f786530fee1e7c3e28949129e251c492889f20a60e2c3db89ed0f6628743cf839907261dec20987ef0e9e1ba438b8a22871747343cf85e90f6e27b43d98a1d00da1b9437186e10715414e3db815f13d923fe3db89ed1fde1ed4504807100de01b447f905302be407a829c7b51fde23fc3db89ed14121e7c3e28947113e414c3be85db0731414e3cf8fef0f6a28243db89ed0f8a251c8e6916c91ff1edc4f687b3143a28243cf806d11fe1b9437186e10f8225244a3905307170e2c82dc72d1431414e2ed838d1021412e2c2924691ff1edc4f687b3143a1e7c038806f00da412c3f0815f0bd6507c47f95d4a09701c4036815f20ad3fbe7f787ad1451411e8298b60a06f24fc45083989fdf3fbc3d687b50c29409e32193e49fdf18447f7501b89a2134c4025017a96e404e59680c700da009400d89af029208340f9812d1ec53fbe3da8b0d226e0f1c52f815f165a25ac2e1843f0f16034c037806d00c22d843d98b512ffe518c80986790fca185c80d904b09a6416c81382670dc2411c833862f0a0e1cb414e82a31fde418c5a29017206e077c2c28237243d416e3a88b5aa0a7160c568504b80e201bc036905b283e141c15190550ed240ca823c06d00d61b943708ea320ba419c283850320c6414c0209370a03701c4037806d2096406c3729046a8c71fdc1a6879f0f16194c32a87ef1646104c216863f0c6a0e5c544817f28c55ffe3d98b510fee2d841e38a5f02be1e043c587e12026195459195ff8c7e44febfe8634a02701c4037806d004a006c81190570dc2419428385030e5a0a7482f90130b062924568948f2bfd44de3c0878b004a006c3fb91372bfe192c8e051378f6e297c3d98b5116c22cb406980c700e201bc0368ad10b3a160c89b9103207e0e3c372912f0fc644fabfec025222e1f5c2048192aff71d245a257f994721d2452657f7826e1732bfac7b500e201b42db97f4afe71ef4bf957f58ce617fabf9c3c3290d5fc60b8816f1d795fbe037806d2fdb1e443c483baafd70d3c40854478e5a095480a5247807e511c92357e98a0617521c5d0670fc61f8482490650716176449f57e7a90a2ce2bf2c5650cc55f8e31f87d6a817502c03a57e180e201ac2ef81731d0d205e40b87c0afbf1e6c3ca85cf07095f76038806f00da1eecbcd8791077d5f6e3dd94868e3f1ab4038806f0e3d5f6624b857f0a1d5f5e18e945328b5561e2039586aeb7029cbad57338e525ccab7ec40d2df954de3fe9536a9b7037ca6d556f8fe655babaac6432ea950c60878168a47f036c91f4fbb8c923eea9abc07f28612c1e0418b06838310240e0523583b24d5a15cc2b92469498e372926327d9570eae19198867b0d1419e80d69b8f1fd431e8dc6a8e751c41a79472afab10b42378345239555be3d687e9064655babe9c40f28254f9e20593e6afa31ecc3b087eaaf9f1b34b418fb0af9b04dc8cc57cb88161f5a8ffc7a323fd5f2607f9268af8f1db422457c5a4165f0e8e491988fb31fac18e87d907ee04740ca57c184125ed2bdfcc950f855ef61a797bb825a270abdcc51d0c654f8e3fa93e2a3b3168c09785c723b2482abdbc317286d5ed621980d69b8f19b434e4dc59b8e39243a28dc49b8f1cec39f8dc6ab670274ad957b3810a022c2a857b1810e022c31c57af82ca0eeabd6c3b905060efa1d2c3a50f295d5e0438085018a5d5abd5c78b0f1a0482bd4c4c50d995e9e07780acaf4b1abc25b86cc8577037c15d546b81b651aabd1c17502de3a52bd0c859103d5e7e3808794af3b10241039354af371eec386576b89965daabccc5b10b6a2292bcbc6b104921b3abcac11503a1577eaef82d0af27074c0e7811128315e4602e814eaf1f00dc0c596caadff1ef4b7f54a9a7d63ac4a548e82af1b13142a9578b85aa110abc4c4b70b6617521fcc08701120fe2bc3c7d103a55e0e0459782af0b10340c5813b03a15d560c69754a5f7011c97d42cf844a0b3abc1c485006d5e0618d82d0aeff1244291577d82d20eea44cc89906e541be1ad906eaef7147c2a543bd877a0ed2bacc6430b7e0634bac9779adda18e2bacc6432eb218d4292818d230d5dde3dd976d0f295dd61dd977382361e52bb8c6cf0f221abc3588385027600dabb7c35f06c200dabb5c40d096e5daabb6c3652ed917d62fa85ed0f295db61b38036aed70514bb4cfc5070a0d7c01b57679f625d963de85bb06ce1e52787c0a71e1d5d8e3c983b6aec31ec4bae54138c92504abafc113022a1e5238fc71f0f5e1c32baec367076d5d6e3278550aeb3190c3195757842607226d6d39501ae02746d657558b7e18d2ba9c25105ed5d460bf83ed0c3e))) (q (ReplayFast.packedGroup 6 0x48cc134826d01761344a0540b380da087c0358e8f00e23ffc03080b7016603941348ff710f20a544018ff109020dc4408477f80d601b406382131d1e01c47ff8ff906ee034c068806f08260c2cb0087ed0c2a0f4c3e783bf0f260d2c3bf946901ce039406d90032be23fdc788859d265a404a3bfc6e10dc6401c3bf850310a65c842ea44178cb61974038806f00da01ac4af89ed13ee49ac0fe89f31e2e3fbc7fc8fff1d1e3bac2ee85d9088a1124209841712b60394b0083bf28d228a41a594c09fdf07f44af865b0cba01c40358061004a006c2ef8eb7291205c47758f9b088a11240a785d3082e039493890d49e2f01c4037806d1fe6177c8584eeb80e201ac45e88bf118223c44a5891d22be28a430887c9140646c4bec868692c71e8c59845e38f7e2cc430a812327a10d4e1c88b2d018e01c4037806d00d6018430a904106a6297c4b5902924d62aec1098fef151207f409185d32b86401475d90b521c243648cc80e50bb605642f1804108ee225410f940a86a741043cd8b2d22be1e8c4a8891d24220d4c4bc864d12c6102478b496387222cb406383d3146a084c77543539292225c59680c700e201bc035902924d6084c59581230ba62cc4531896303fa07fc1ba83791d7642d487090d906a641e623b9246a0832cb41c880c700e201bc036806b00c228a44af89ed22be1e8c814926b128e25444a989f7042627cc48e88c303fa2cacaf88445200a1a1475d90b521c2174c18080e50832176c0ac855921b24a2410f804126053e8646584a69ef3009400d8611029d2cae0368b2b20823e840b98f78a08305c40ba90049fdf2cb4063806d04262aec59581fd1f4205c48024f5f897212fcbfd8ad094471d24555438b8f1a1e2c0c793b908064e0a1bbc37707161eb43da8b0c87170e2c1bb8a23165a031c03687ad0f6e297c10983d32e69288e3d68aba86ef0e2c1bb89f70f7e1e7c3db8a3507a60d34b5383c486ef1edc3cf8b2d06ee1f144a988c30f7e0e2c037806b03fa112419283d3078a048cba495c493fb08cc156437786ee194c596879f0f1601844af87b713da456c4a4895112a62194454891d11861ed4504865d0caa196c5078f5f0826106c20a89f3277225cc0fb86872be203b4944882b1fde05fc9bf9583008627f429692a5103602524fec9fd0b06288a7f7c78d0f1618d43ea83f49ebf3c9c9dc864313e618d41aa91d09e4f47844b941ff92a6230c4a8891d03fe1a1407684488dd3099c3744eed8e5a28ce526874314b10dde3df838b0f6e0f4c1e283770f6e1e7c09187b514125a1c52043778f6e0ddc5194eeb83fa432a1bbcb2d0716031c10983769347190cb6643778f3e1efc3e28947239a227c4a4889707a61e34036802500365224a4d8123029229c44d191990fc21f941bb8a2f1dc7063c744c40307e90dde1a6815f22da0ddc82283990b522c7e2b3821724c529c603689f72e6a27b2519c5d70716031c10987bf01a619e43db83d3134701b40358987a0823a2477146298f7e18522f2caeb0e862b8223fcb090e862c021c5c47f07163fbc3da8781165a034c3fb85e50cf21f943148a330f3e1edc3e28951123a252444b8781018e006c4c38641232602a44d1868114e2294e5298741137529c653891dc9347268c3a0896c930f1f144a8891d018e006c055867f0d0228e41a689c314e2261c2c189a89467189cbfe46298fee1e0482945e59fde2cb41c587b50fee11fc3c0878b0c5217945198643227d28ce2f2878b004a064c31a863f0f3e1edc3e2894911e23bac5208b1f12f228cc51e4eeb869a449c4e14a7180de01b40ce81a31e4d17963cf87b30f6e1f144a8891d128e227c4a48a7108261f8c33f868101d63d7c2f2890511521e7c5208a2f0b4e453c1a792fd127e1cdc52945e5a39a227c48288a9112e01841a68395072e3bac5818a7b0b4e453c941919924e64bf42f2821f08fa157c024830529f53bae0b9807100d63bac3728eec9ebf2bd4521834d23b529c606887f70fde1ecc06987628c531fdc23f838b1fde1ed43cf87810f1a2cb4012962f02fe18a40ca8a71222e193456c937d15a929c63e2894911e224148f5947115e918a6b1787b708fe0e2c5968fef0f6a1e7c3c59079277218fc32086290f8a25244a8889711e2247433f8a711ebe290489b89909ebf006c06380ab240646c409b89870a7614bc7af4a71a422262a23fc38b165a3fbc3da8a7108fd44de09b91dca0f31fdc3c09116a0a7190c8e04a718f6e194c3cf87c5129223c48298a7120c6057c4bc8b1f2f75418e520899120b30d34bdd4a718f6e1e7c3c68025032a46ac538834f20b24176bdd8990a0b319540af8a42a0a71edc3fb8409157e414c52086551485414e32987f70f3e1f144a48409157e225c3c0815f15ea414caf78a6f15aa58bc32697fca0a71e048cc813526722b52538ca6f0caa29c255fc78129251dee1a783de8ef3175425c84bf157e1d2458046e792a241e22d6c897069e49cc8cc893f007e049c371848125c6006223fc38b1fde1ed43bd87b714820d343d98b030fee194c21f879f00e201b43e288191292253c4a38413112e249444f87ef07321d3c133826508fe417437386a10db22c04396905888ff079c4b480610ef21b9c2b2847f09aa234446a88b51222108c333919924e616b402488028dcf1e7c37388ff8e2e) (q (ReplayFast.packedGroup 6 0xb227f0cfe10bbe3f6a7b0c53f1ec13fa60ec8fe89fdf1b84a344f618ad65aca740c35507bd0f761ee97a31d0139ee7b081731cf53ca6040807f1e51221610c82d51109220e77d8ef511063be27bcc16f1df93d7e17e83369e4f43fc1c7912c9e2f23344194eeb822e05a274ec04f029d39e62b9848b09d12aee9b984d71557004c54fc017244d1d6e3a387410eb52a6635695a2952701940338398952318f4336863494e3043c0b54a63826a529251ac0e5252601d2517c5570b11017e02f826086ff0f3c12a8a2f06fe1f4499086ce945f1e443674a2387fe0e124fec12f0b99139635984e50e1927de0a293f693e74d442ff44938f1e18d431c84932dd9260eb2a85cc92cb15d4291495b8c96154a459c405116523e61fe97c908dd22ee1e088f891670f0498f48a180be5e0a405c54127b51e0e32996f708891dfe37286dd22711de617f95248e3f0b0c16346df841a082c323932a8bc707149a045e181da4b122d6c0632535120607683330b1223b4449447f81f601ac966447b8abe11f426a444f822e53b2225c459089e1f5a20bc1e525ed0f760ba81731ed50d4e31f950884435b9434040b381660884396847e844302cc1bb8b2d018e01bc1a982211532084c0fe9489219a42ac3708b03290a11fa110c3530442031c3fb83dd2936185473c820d0f364ce21a9c0b304422c34504837701a601bc03683530fee0f7422587ed0cf211ec1df97dd06962c0c3d089c32f7604d44c88ad50c86105a23dc0d306a61fdc1bb80b304422c3422587ed0cf20f745048a410f4a456c83189490812190c44b847b14de063c1fa8787222d11ee3218409018e01bc0358b3124e604d41198ad5055a11841a085e303a612e4a2a444b961a2824037806b08a210c452084238f4a27f493643dd8fee009400d8149029e5314a5b4353965a02cc1108b0d14120ddc54c83d324d629bc1a783dd02462cc49f787a106a50f769358a6f069e2a6459681fd018e084c58680d100de01ac30a83dd025a2644326841708261114a1788bd046622a415683df02fe532cb60441780de01b41df87930ef10f761a781fd00e22cc49f78fa31f361b7c1a9c4132fba2c0a110c0b314120ddc596807100de0e443f986530fda3de43088ad5026a1cbca5c81ed04423e8c7cd8f8f0dc22c0c38f8b3884431fcc32987ed03fa07cc54c89912052112c520947f204e2bd20f6c0c723c502ce05987ab07120ddc59680d100c207b41c887f30ca6197432a87ed0826057c1a9895f141e3de43088a030b42105c21e89f308460d54450893f115223c490191b1026604bc094847b07be0f740c382211015105e1bb8b2d018e57b410989f714e22ab40fe8eeb1e4d0d4e0af87f306ee0e4432987ed08262cb432a87ab069a0e5c450889711e251c41c48f790c222b648ee83770fe60e4432987ed018e449c1a994952bda084c55643538c8603441ea843d08124f920ffc409204d07b630a80b303fe07b420b8a29165a057c8af83770f36254448e835288471fdc3f695ed082627cc1aa8396882f2cb406980c70c7e19342e88679141e083432a8b2a86a71fdc88b87d713e610241aa89731032484411ac4132dc907b6059861503fe1fdc0af879b03da405a0fdc7832d9d07b6059834d0c2a07fc3fb815f0f560ddc59680d322be20644a4894712a2104c44b889f239a24743f683990ca619e4185916d0bd618fc2d491fd0a0613fc340806d00d607b40fd89c302ea3a7475085590dc2586a0ffc15f07122cb4063806f00da01ac10983d3293629c47fc8e972032048c2e9834d03fa07b40fd903b1576010440c89630616108c97388b281672cb4063806f00da01ac0598653072208d4109861506a627b44b083d3146a297ca4d948903fa457c3d181230ba63fe475890ab03fe5714862815920f10d4e06980b30cf2194c1c88b2d046a18542d8863f06ee49ac1a989f71576298c3d185e3097212fc5118a9086a707f41a98a2906e349dc8af435383fa01bc036806b06e22a247af85d502460d4a1b8c1fd22be1e8c4a489532be2225c461832523d2104c1df834b06ea0dcc09182332dd217521a9d19923de226a11ac0b30ca60e440698679165a1fdc11a89ed14be457c4a4895111e22474a389211147a25e43cd863f238108d61e3947c81670ddc5968025004e0d4c32a80b32bce57b481489ed14860db451782350c2251cc51e42358c2a297c3cd863f0b621e8c2f186330f2a12e468140b386a62cb432a8377018e01b40358213082e02cc33e81f303fa260c54f8a350c8649ac53194731526184455d87a312c6178c0ba816f09fe3a72059cb2d06ee0d4c0638213082e02cc51a926b14c60dc411a861128e62a4a1b8c07100da01ac74785df1d6d08d64b28b2d0caa2a7c06382131e2e196c038806d00c2185455d863f22be1e8c4b185e3129205c425f88971ffe2aac93985d9046a16b2059c353018e084c78b8b2d06ee105c32a865d00e201ac012801b016617842ef81591d6e52240b88f9b0292053c2e990d500823de41e9926b06e20394af895c315110dc60cd807100d63adc068802700ea207440f8857246620ac0c392bf20ea42ec0db82c91e720b4c04840b386a6031c109807100da3ffc2ec85dd00d63a3c7fc8b2d06ee105c78b865b00c21dfc8f488bf1176214410f81770262049c0598075103a) (ReplayFast.packedGroup 6 0x84c0428087003a00ac0a781c9140e022c4c0897712e20d3c4bd8a750ca229fa4c0c9fb153a2a5ca398a6692ef0214043801d0056053c0e48a0712e20dd444d889710d222f44bd897714ea2b7ca398afc92f726544c79473130125de04581f71e6a560c7ce84450e660f6c53f4971810a021c0e4808b142e25dc50f865183ee3cd43998f9c8b830e5404580850b8213cc276854d14f117064b886171d820e5427187970ea203140458085005e00ac00e808712f61be4279861109da1704109814f0a9a59e40e48651137e4b04200942c92f70e5427180cf0ea225c430b86792c9525c63d78751010a0224043871112f626644b891970f2252e4392828905060bca4b8cec1018a022c042802b003a021c4dc89d3138e275c16389df28ee08440a88971139a07dc09b8f351f3a1cd47d249999d820e543a880c501160214015801d010e13cc30884ed0426053c2a681c9140e2ae4760808b0112021c960919708261f9c3c9834b0c76284c55193ef162925ee1ca8751018a084c04280871d82184400e802b029e072416980cd018a0d2416984e300560074016861109f613b40a88169140e3d241308e6f2d4e27d416c82d71f511d46309947487f31e343c88706872b0e54042808928ca27921cac751072a51d21cbd0c302e640e21cacb43072a25ec1fc8999072e100c83d49998056059c062801d010e05241058073133205c40ba8fe487f300ac4bd8167072a2d0c06680c5003a10f44d98149041627ac1fc8a0693d7022c042807b010e27d47788f8b1f0e3e247be80db00760c1c0ec855f0b5926ce0668b4312f610f40158085003a021c1cb81c907f2053a4ccce7b1ef925ee3888a2c872b1c445a180cd010a00ac00e8087072a0e5c83d81c90fa2100c0a787b1087a0fe64d99600872f2d0c062861304250e565a180c504160e543088a06872b007401581490116021404383951ce63cec042802b010e0e5c3058169141a4faca3383cb02be27c21cbc711151a02140158087072e182c3088169153a2a5c9f594670bbe51e41e58a36872f0334042802d03e23bcc7ca80db00760f2c9b286d70dc209fc7c74395803a00ac0a4871112ee2a344f58981072a0fe43d8439580560224043816712f627d41a68375112a226c44f88f5072a104c1fd83f70f261f54b0097b113662664a3d898e872b022c1ca839701c605cc1c98f751ee60c142af9468872f022c0428f9b1de651ac7ce43958f520e541cb86e129a52a360158f8507a2059c9f549eb87aa03340158a2d02ce10f44f54a2d879652e24f5c9f507b627aa4fac0891f2205cc7b449eb9f2e05cc7b743f98fa20fe24d9c0cf28ee183c30286788ea31d444fa43f986c60fe23a8cec31cea033c0668089010e1c444d98f852c860d045af8b53151a1d8c5b289eb056e1d4476b912305161b8487b49b3967a39d4761871120ea2d4c5af80cf019a0314042802b003a0224043876306922d947c195891e6209443a88a2d151a0bdc36a87d5081e12ec25f8493136605445798b25026e060c7c65075819a031404280890f621f44ba983489e6302240438363232d3b0e73a8b3d0e22598273acb3d0e2239d4356958913c939d606280cd1cea27d45a183489ceb2cf406780cd010a022404387112b0e562412887910f120bdc3b191970fa210f43f54e739e6241d24facb3d13ea2792737c085011239cc7618e6f05aa39d2761c2d705b23b0a4fac085011227d2a94c78d2a513d960af8f64ad4f02140448ef91dea0b5477d49bf937e274c4dc947f1399595677a86c31e012d0e042808913ca101c5a1564f8112021c76953d384f61c343c883b6a5830224043840107ed269e0448087078e269c769c3fd07ed3b06044808707fe4f4a49dc93b258245c2739ce731d820b7476956398e5e1ec2b0dc03500660db2a6fc64b098a537c9e155ff806616f40c9936c8a3b14743358632ab33132cacc55e185ee03cc05542498d6209249e152af8ce64abaaeac2e7102556b63178678843b085c10e8372ab47085c136554d919e231aa92c55922f611ea2a3c54726d552ce070847b0a6652caa84cc970e863242a7dc7450b15532e11288a0a98314cc9de54b78f4a5efa5e2cbc5026a2e22a42c167006209faa31c2f12d1551563dd83bea85f5784292541fa20e410c1c79130a7b710548a98443056a58e29c2d75d25194e0e31d934f0bfd4df6248862b0a554dc63fb840708624e129a0c2c5232d02c602a80b0a67315f4bdb47b18f62593a997c3d305554cb62db977ea6431e642f153038c1a1332973c06325cd4bde07292f686a30d441ba52f781d203b475c52e780ca01a474d4f5f81ca1dc47af52e38cfa080285fc0e701c642fa966c06301ca0bf406152c5806a00b4013802108065b6a94dc79b2fc546e63d186552371487e31e86490329418e3ea82f4809b0134bd34f2da43e418c79652778222045431a52718c9a1752936c3c3263d498e044831d2f91487e0d18f2ca25b44b437090faa3df0c2c13751e38f165d8a8edc2ff23a31b8455d5093810201fc849513f8ace5532870c0db00e943663b1857d0fd9435618e82d0a1971fdcbda87eca0f3228c47e83970efa17a283acf031f36067c7c44f2d9e6e06747965063834241c243ac04505ba21d4a6d504180620522813d75f0291405e0868186a02710240e75005a8a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d72138c5ef1e1100560f18065071e3dc4928923b24c200541384f71801e00447b8519b8ed203b417d831f06363bdc77c8b4b1dea492c8cd8e74a583020410d946c9eeb0bec18983151dee3bfc10d838f125309c44248d288e371da4ae047019dde1bce1d68efe861302043818f0300d21bcc78580d90196032406283091cda03ec07b90391e0e3bcc77d85590ee20bf416a921d03b63dd47844309843208cc3818f030de63c2c36b80d9019600fc03a9365103a207c4128f05061221cc4488efb05fa0b5411e83332caa1dc42428f070a7e1492184c1011e0e0c242ac855d1e061c0c786430981fa3bcc0808f0701b200fc36b80811ca61c6c781839b0bae24a418383091dfe3c3437d870125823bbc970c5df25ab1f9c78452c1875a05ac95ec1192ee524a60318173123e3bbc0ea81d91de23bfc1d693f88e370404783803f1e5a1b5c119881d104a48cc49492bd1dee1c0c37b8f0d1e161d9438d84ed2ca94af610c830504d548ae9158074a5431f9c786522782e647c60b38eee9e6b175c2ef8f34951b07940f08a8ca3a7233c5b3916122a23c0c36b84daa32f17f478451238ab64a8287bc4f31e0d434e1f7957aa1874c5477e507b9dfa0a0c77a5075964a3bd281cc06b01f2035a7d4c1d90602247a7d2c081060e49423edc0b90ab2155c2ad855d1e063c147848f0d011639e499c87db1df53e5e17f83051df64af477c4f8d8912501a7c4cefd074e3bba7c3c06b01ee141478084fb0a123c0c78384770ab21434785802f1dae15f406b82fb063a0c8477c92e11ded3dd60eb81d51dde3bc47b7c5f11dd53da610b82ff01da15f42bb8f091e0a020c2ac80691ed2235c927922924a209a40f281e107122a365468eee9ed311f428689f589ae1b84785488b80d23bec076803f00ea2074467923311163bdc17f821716b209a478683890afa15dc7848f05288211ec0f281e10bae3bbc9fc8ef091173bec076803f00ea2074467855511161b5c5678f0d0afa15dc7848f05010611ec2eb85df1dde521477583ad1de23bfc0ef89f491174924782857711163c327abc0f7284239b479dc03f1e593cd60b58eee9e5b039c03a4ed78a0a3c0423b8f0d0eb61d9477d82971cdd3b0e77d82a11df939ee07692d4958b1d6c7858a75158a39b273ac2d5066539ce1d38efc9117222c49a4e6f8db659549fe96690e35237e23e894511be493c9fe4b6b8aea4df25b3c3a11df92d9604094cc96972d645a54b5f802e4fb25acc0ed061a44fa58ac62f23411d6605a86dd2496220445c87590e6a3c1458a91a088ff1d9c36e802f05fe019c10a8011002e001c10d8ef906360b2c16882d307de0ccc778888f249e20849fe80751e0639b423f8f090ad207845a9447f80e20c6c2bc847f281a3c1c07b855d2e5a075477947598ece1b7417f8758859b1d9c36e8b53010201fc0088ef91de246741f7831b05a60b325a9c2ff00ce489c8d9921d042a086c77a82d31df20ba49f991bf07d65a224e9c6dd15e6274a58acafd0afe2d4ca108ef303aa076c58a4b538ae601c436e940d1df2086c925919d24660b5440e8ef52c4e14fc780935b169739b4592c29b1df92bf6783875b1e0646845928afd1dfd2c960f381df162b3c243178ef095fb3c1c3ad8f03091601c436e80bf005e0bfc7298afd1de207740f08eef1e1217f431586251cf205a40b6801f07125ddc1378881092623b429685e095fb18bc78481e51dde540477e45fb9e0e1b5c17f8af3005e01cc1928e53106a15642ae855b1e063c3478480710fb63bcc08191831dfe05cc2fd8eee95e7000c0088f568fb715e403886f11e1600bc3b087db01ad249e041855710691f6e3788f0b01ee39b43818ef70dae394c3f38eff0bf63bbc276838f1e0247bc915935a8bf7137c271802f0df21b5c03885fb071247bc919881d00ea00e40b4811b2eed17ee0b585fb02324cfa227ce530fce3bfc0ef81e31de23bbc317844f022e22943ed920c911711dc780875b0a063c2a3adc769060603b444583330db6156449389330eb5249e3b4830301da222c19986db124e1d2c38d488b8db60c0c3b485591116236c3ae4acf9df60c0c076913f1dee2b3c56fc2831df92b3e77d8ac51e160c0c2ac80ed1dea00fc03a881d104e236c476934b0e7e1782562c30301da44fc77b8aa385223bf254ec167022e05b477881e1152f17c47844a8da6a23bc253cd3ed1e0529d61538efc94cf00bc3b287671e0e3bec18a893694c31b9423b856709b928de1f2840f237d1bae37786ea945f103c04e81d2943f3cb45304a17a9fe0aca506ca0d16d604d45b34a0d825a04bc5fb4a078c9e152a4fdd4a31db927d618085ac93e3039c9c989de93d701540a849df8a5e28ba4e9c30d1069273618392a4938f401c86990b68c37168c8f8861a937f1a2c07f845d042526e608e8192936707dc9054995828a2652017cb3d005e27924ccc27b056100be017871104a22a6436a84bb13321cfc5678717158926660178b590e2e2d2a4cac40d0c9a54d24c7c255153126062c1868692f7022c044808707ee0fec3ea87930c7125de8ad91d322a525c6042808928c91d4632584c52f6517061198a98872b192496e40cf811602142a7402fa8ea0e54067802f0b82182c2744651810a02243e882f68b835c8c2e08711079e52e22e0c6110b820e542718751018a) (q (ReplayFast.packedGroup 6 0x23640f097231e1211f42ba8f0483df07d477f8705022e046ca5188871e0e15bc2b5863b03de39b407280e31df63bcc22a924083df3bc4a518f070ad63c142b78f090c3215b47868ed71de607240748efb03de0a9438541ef9dae3bcc77b94a31e0e15b478186e503de2f52470c1f51dfe238477e83a3153923862aa87051dee019c08b8ef100fe02dc061883d24a22174914924f11c23c3495685731e061b945af97238aaa135a956c1171de201fc05b85550e0a3bdc03380c310ba23847869251249e04140188f0505a20f548b88f090af23c0c372847d09ad2a7e2aa851908fa11e49568f0291c30414018857d0aee3c249688f0483eb045c7788119020a00c420981f511c2217454f857d0aee5c8c7844a9f91c221740fa8887022e3bc420987051dee046c08c80311ca65cd436b933f1e062a7cbb9c1df016e041401983db16ca5d8e0c4855f2ea7185cba4c52b1e095cd63b181f4ae473c148b883db153d59de29585250c8218d2a21d443272553662fe939291c304640fa81171de2077c03f80b70e0a3bdc03388870186155443e841300621d8c36b924b153d221e012802b01b2528c06b85711e0d07d608b8ef103be104c08c8105004a00ac0188f0d110e0364a5180d71e0e15b42b7856b1e063c24782861903ea23844a28a9f93ea3be20fad4a31e0e15bc784856b1e0a186405c885d1222061c331819b0cf607d48c78ef2910f3c3408b8ef103be1c1477b806700fe02dcb3b96e924a2493c44385d70be63c0c3728a9f09b9221e08b8ef100fe02dc0ef87051dee019cb74883f11c6536478488870dca1b747818f0b1cf213d478284ef1e0e1864a828f00a9b35ba4019931d1e0605b43828ef70dca045c778807f016e077ca6c56e98232045c2b485670ac63c247818f05235239e2b3bc6d71e1a221e08b8ef103be104c3828ef700ce046405b803113ea3be410d83db110e0afc39a8f0516ca3e5e0198025005615542ae852525623c1a443c07f016e0414443925510ba4a240c485670ac6185c78191a11e0927d6168940505951c16739870491bf159c1458e6d159e0a3440486db1e151c1608d81190062394c13f88df1e061bf637e87050f29237e729811b023200c413f83e51e1a1b5c08b8ef1016e3e5c9318e6d13ea159c0828031294603947838efb0ad615bc1468f051e123c2c23e861909ae237c4688ef910b24b468b8918d87aa0b424fad26313ea39b27cbce5302360464018827f07ca3c34012802b01ae3e5c736828b01f63c1a7cbc02b004a035c06c811b023200c413f81171de202dc4fa42879e160a1c77a49f59ca60f9478685670dae01fc54e88088df73c1ca1083b381f60eb677981731cd902ee012802b01f64b4205bc0b701763c34181946686130ecc0b140bb816e0bec0828031017615ec2be85771e063c24782830904fe0e241d68eef0bbe105c1d9d18d08f50eb601880b705f60c2413f8e53022e046c1d983ad1dfe5f5cb7443098ebe02ee05b82fb004a00ac01880d701760b4477c8763061241ea05dc02b05f6009405b8033003e394c1b480bb0ec60f9637d979e817700cc0158025003e0da41ea80b705f60414018811b0b7e047c777852b1de23c1405d86d70e063c0c05e893b25a902f6a0291bd07f502ee13f843728b659da05bc2fb0066007c012802b1dee0c3418582ff060a3c3477f8efb1df23e5c78380bb2aa240e47798e6d017a0da41f783e52a1e3bd43f38763007e3c243f1867d016e046c403c1731ddd02de36b80c1016e394c3ca933f1e064d949de8f050a5a340a05ecef705f60c1477c803105a102ee77b83051df20bec01882d1061a3c342bb8f050af63c0c23e857d1e1200941828ef905fe3bec1858eff018202f405d81050066007c01583d506d20fbc1f28ef122e2216c927950f1dea085c403803f1cda0a944fa4f97861a3c342b88f96aa03156c329950107463bc40b685d70be63c0cb918f050c3211ec46a972d9222199ab91d26700660e8c0b695012e463beca218f0d061a0a2477b57238606510c78653ef83ce2a741d18efea247076c89148b98dba0c34135888111724fba494c30d0bbe1b9449457218aba159c2b18f071e063c140458936adef05cc77956e9860e3be2b66c6d70e0624d478156a78dc20a9c7855689862e49a2b3ccef92cd3020416a921cacc348a454154a381ce03aca51565589f639b2ae0c2a71ef154d653a8e6ca9ff141c78549d3861a274aa69d45305a14c46168852b07aa4c42a66c0e901ca528e7798ed71cd90cde1818336a90b156c2d6547589e63c0aa36c5df09b551ae9318e6ca8cf50b477d546595463c2aa16c2891df90cde3b38336a80f0104956c4ed1e011d66038802f01ae503418f83151df23bdc77d808104364ab4072875928d94fbe18685550eb94fae07385aca72715ec2744e6f81fa4c4a27ec4fd1e150a4e78084771cdd0a2e14582931df61d6c7854ed79dae498e1478efc9daf3b5c27d8f029f0f03b43b889de9daf3bdc53a8f0b0dc2141478084771f0e3c242b284d711ae48a49258ef91dae3bf414d82a11dea498c77d4ed794ea3c2c28484fb1e0e3b5c781534b85463bf298ad6690e39498e18e808901ee01ac9318f071ed2035a956c02f0dc21b7478192ad1e192ba618c8ef901020c4c77d83211e1a019417d80ed0aba1da45744f719172) (ReplayFast.packedGroup 6 0x794a51847f89f639b44e984f91e150a160338eef00ca02dc14285550af215cc2b6857b1e123c147838f0d03ca020ca51883f11da13b427c8f011e161d944ef428588fe462c41184fb1cda158c77b82851df613b42b4d35b1e010a1e03380310aba156c7868f09282e0d9c58a937d02410a1614283132e420a1a2b1c4fb1cda11fc8c58823109648a405b85190ac63bec05c82848ac702dc27ec4fd00e914669ac84fd800e09a223fc0671dde00cc72985191dfe13f405f81e503ae07747848ef31de23b5c08e811f1cda11fc77b85ef09d2158c99f8f0728423c3427a87591e15158e1428efb016e00cc72984e90dae4cfc1378f0d11021da47b8447f863e11fa27ec5191dfe019c77780b7020a00cc012802b02c6175c27d84e91cda1b5c0b984ed09e613e47798efd1e023c1c78595510082528c3ed8efb09fa1dc477b85ad0742296a28cc0671dde02dc0828033004a078c52e85d709d21b5c27d8e6d02e613b427984f91de63c047838f0b0fb60104a51828509fa3bec77b87710b5a09ec52d44fd95e648e2142c0671dde019405b8105006613f4189831506223bdc77f8ef903c602041429251294643da285c849150513f60338eef004a00ac27bc0d7207213ae07e83ac88ff00ac01280d700ce3bbc0198e5303ca075c0ee8f091de63bc42fb811d0dfa17bc27442bfa85a3bda143cf0d0e061d8a142c84724c2058c9768a8283eb216c930821b03df0e3c1344067816e041401981171de201fc0f7847f03ea3c3418b8323063a0c8477d8eff1df23bdca6683db00ce0a141438f0329b23c24a218f0522e21584917428783de07d478683211dee0a1c18e8ef9043602dc06483171df609ac3708f0b06463bfc95f8efd0712045c77883db299a05b414e8ef5110a10fc220931904263bca143c1ef03ea3c341908ef700ce045c77883231dfe0c7477c83db062e3beca66847f01aa01fc05b8105006621e493088592ec64942142c1ef03ea3c341908ef7063a3be410d83171df653341918eff01aa045c778811b023202dc72986d7267e3c0cbb9887f04d507d60f781f51df60c441898ef91dee0a1443c82870dae492a143c28510f207bc0fa8efb06263bdc1888ef9043629e40f781f51df6045c18a81190e9e035401984e923524dd2142c1171de207bc0fa8efb062a3bfc1888ef907b60c4c77b821b08fe035405b81050066495442c82bf03121cd4ba941f5850a3c0c0fa8ef703de035401982790be613a2142c1f51dee0a147368063022e3bc40f7831f1dfe0c6477c83db299a11fc064807f016e04142b3883d101a22440cd8287087e11041058ef2850f53344428337050d0a1608b8ef103de07d477b831f1dfe0c6477c83db1dfe3b5c7798441299a22141428ef483eb533423f81171de201fc0fa8f090ad213ac736850b1e0613dc36e84fc89ef533427b450ba99a1b9427bd1b320e913ae23f8067022e3bc403f80b724a2493c41e922909d63c0c37293ed2472005c1c484dd0bae05b2275c47f022e3bc403f80b70b5a274c0208f0b09de3c020fac0b703ea15742b396e91e0e3c0c36b85fd09d613dc7808e6d26b62074919826f071205b20fac067299a11fc0f781171de201fc08d8119016e00cc41e8891245207d477f85191cda3b5c779894d0ece1da4785850b1e0d146623f81171de201fc05b81ef01aa00cc28c8f030dca18ea28cc5fd09d21b5c41a41f5a99a0354064831b059a3be4785821b14ea4fb473681f51e0511fe0f780d50192045c778811b023202dc0198025005602d405f81e103aa077c7848ef31dfe460c76b831f1e1a39b477b81f5227e3c0a0face530eb217f478586f509d107be08b8ef10236046401980250056394c3828ef703de035c28c8f0d08fe3c142b18f0312663bcc07f8e6f1df607d40f08f090bfa13a457e86f51e1507d6015802503de035c4998ef3284214647868e6f1df61da42ae80d903ea3bfc3828ef7022e3bc403f88e116a524ce23f8f050a323c347cb81171de20754470847f1e0a00ac01281ef01ae03643828ef700ce01fc05b8105006600c4061885d16ca4c4477c48e18ac63c0c23f8f050dae17cc73c456388fe3c1428c8f0d005600940f780d701b21c1477b81171de2046c05b80330dca159c4998ef303aa2384b3b447f8a323c34015802503de035c06c87051dee019c08b8ef100fe02dc08280310ac611fc78186e512663bcc0ea80c311c22d9442e8f0925a23be2499c0d90ddb3b5c89f8e6c88ff14647868563005600940f780d701b207d477f87051dee019c08b8ef10236046405b80331ca62a7c27486d70f661e543768f0b14ce2c1c3ae81d512663bcc9308e6f04d611fc77d4a9f8a323c342b1802b004a07bc06b80d90e0a3bdc03381171de201fc08c80b70bae46a478481e10c325cb406148e180fe18ee91c838925e11466015802503de035c06c81f51dfe1c1477b8067022e3bc403f811b016e041401980310fce3c240f096771e0a1584061885d22e20f541688ef916ca0a9636b876283df1c1477b81ef11c23be42aa8067022e3bc403f80b7054a3c0c2bc85730af63c247828f0d03c2186439a883f11c62a7a152c7051dee07bc4708ef90aaa019c08b8ef100fe02dc1528f0d0afa15dc7848f0503c2186423e883f11c61ccc28c42a58436155408b8ef1016e4fb4372888116ca))) (q (ReplayFast.packedGroup 6 0x4c77c84dd06321b5c13f87b707710f6e16680bb1e0604140338eef082e213446c82791dee07942ef80b705123bec26a94cd002648ea166c2791dee019c77781e501763c0c2ef80b7071250b477d8efd299a0a3c1418e6d1dea00fc03a88270bfa16b446c86d7293d09e613c82cd1de509e613c8efb01763c0c1ed8f0d0dca142c0338eef09ee11fc2128389071e430c77f450b81763c0c0338eef020a0c4418a8ef91dfe0e3c285841689ef0f6c78682791df6062477880bb1e06019c777810507aa062c27b83151dfe0e3c7959223082d13de13c8efb01fa02ec78183db1e1a1b940338eef08fe10941c78eff1dfa1144105447f81763c0c1ed8f0d0dca019c77781e50bbe02dc0fa43db84f23bec0338eef03ca02ec78185df03123bc405b8105062e221c142923b059a0e241c78ef31dfe115407e843d0316082a142c1891de200cc018808101063be41428f04859b09e477d80671dde05cc7bc82a11cd909e60338eef03ca02ec78185df04f239b476b8ef329ba570478542878dca07d213cd4cd00ce3bbc0f280bb1e06177c0c48ef1016e00cc01881f50dca1b847868f0b04f202040418ef91e0a0c74142c57705a20644295427980ce3bbc05b81e51dfa02ec78185df03123bc408e8105247605cc1c4838f1de61f2477f845307a60c8c21e829d144507d69b98aab09b906260fa81891e1a019c777802500560c5c44384f703123c340338eef03ba01fc05d8f0300ca02dc2aa85770afa20fc7828f0911b209e20fac1891e1a019c77781dd00fe02ec7818065016e3beca668285107e23640fa85770afa3c14784827988fa177c26a41f581763c0c0338eef03123c3477d81f504f23bdc1c78eff0fce3c242ef94cd03ba02dc03f8065050a20fc48a80330cce185c30c9748850b019c77782791dee07d41c78eff03123c3405d847f1e0507d677d81f501763c0c0338eef004a00ac1438efb050a3bfca6681891e1a019c77781dd00fe02ec78180b7020a4b8491d428583ea533401883db050a0b348c68ef887b702ec78180671dde00940158286854f50841d641f5a99a062478682791dee019c77781dd01763c0c05b810500660354191831d1dfe3be41c783db03ea5d8c142418984f23bdc0338eef03ba02ec78180b70dca159c37b81891df65334382838f054e3bfa0c4c6f701aa02ec78182791dee1b940338eef03ba041418883151df23bfc10d8f7507b60e3c49485d712821c1478488792946216478394ef03111bde05d8f0304f23bdc37280671dde0414012802b0dee1c1c06c94a3299a109406b8f071df60e3c2b7856b1dfe3bf47848f0508a24bbc49d470781763c0c2b382791dee1b940338eef03ba01fc03280b7107a20fc91488d90e0a4fb400b815f09b91c1605d8f030ace019c77781dd016e01fc13c8ef70dca48e237bc0bb1e06159c13c8ef70dca019c77781dd00fe02dc1c49239084b02ec78180671dde0414012802b01b2528c06b8f070ade15ac784935f1e0909e605d8f0300ce3bbc0828025005600c413c842501b2528ca668f071df60c4c95b9689259e09fc2b58f0d1e120e241468f051e161b6c9af44258dee019c77781dd00fe02ec78180b7084a3c3477e8291051e3c2c73686db1011109603f80671dde077405b806502fe09e437b80c3231620f445b97ab01763c0c0828031064209fc1c483672476105c09085d71e1216fc2be86790fce1a3c77f83b91de6109414484411df51bde05d8f0300ce3bbc012802b0aaa159c2ac8f0d1e0e0c84be483b38766035a23fc56525a91086a3692d484f309e4a3242cd81763c0c0338eef00fe077408280b72476177c7848065107a22dc9448859246a10840c28ef3087e066c945428581763c0c0338eef00fe077408280b72476177c7848065107a22dc944885926160f6c96f819b246a10fc9458ef284f305fc05d8f0300ce3bbc012802b0e2209e41908285050f15542ac86fb01ad0a1603380bb02fe1c4413c8321110e1b5c0338eef03ba01fc05d8f03016e3bf414788091cd909e6bd583f90e0e1e3c09040bb80ce3bbc03280b71ca611fc36b828701763bdc38186f71e1a3c2c1428ef100fe077413c883d122650b477d87670eb909e623f80bb1dee09e4012802b01b2528c06b856d1e0d0a1608e811f0df902ee14280671dde056c01580671dde0a141c78eff016e11fc36b8287017639b415383891dfa1c1477d8451126e3c1ca518b65059a3be2382c0bb1cda0a1c23f86d7016e533437acaf310690b369fa8ef100fe20d2153c31506363bec77c94cd16c902ee14280671dde1bd431d847f050e019c7778ed71de6075c38280bb1e0e528c36b8e531dfa0a8414d82a71df63bd478591b3059a01fc7868ef10dfe1be485347058dae0c5413c831b1df63bdc77c94cd25811bd677f838f0c77498c77b42878aaa0a140338eef09e63c1c2ab855d0ab63c147868f09050e3bdc1c785638fce3bfa274c0671dde009401584e888ff11fc87b44e9a612040477f92b7071e3bda23fc0330ac613a413894a300ce3bbc0f2855b2caa00cc2b184e90b760a141c480671dde02dc0b984ed1dfa3bcc78080410bfa3bdc1c7847f1dfe3c342d68453281e0c8c040843d02420fbc77c45fd816e454477c80810b59158e142838900ce3bbc01880d50aaa15e42b6857b04fe3c247838f0d1dee) (q (ReplayFast.packedGroup 6 0x3c2c017806b07ca3c1c07d82930ada035ca6683251dae3bcc00a8321063a0c8c77b8ef91dfe11045928ef51106221415c838909fb0e3c8f8429387ca3c1c07d8a751e1600bc76b8ef300d63c0c27e82931e1a15c406b8321063a0c8c77b8ef91dfe492c930888f111a41d2149cf0307ca3c1c53a8f0b0ece2c94280829289fb03ec53a8f0b005e01ac37086db1dee3c34190926887cb18ec53a8f0b002a13f477783e50a164a64781450b85fe15643708e7b11d2493c930930089fb0bfca668a751e163b5c77981d709f63c0c2ac91d088ff15dc18b903887cb3b5c77980150cfa0f5e9468f0884c7156495a41899e063bdc0c48ef504c63c345ac875b07c9062617f80692946155400a8b4b1e1a15dc2be8f051e12020c23e8189157620f448f92510dc248a440e924f1e16135479a838909fa11fa0c4c01503b607947798eef1dae0624736847b11ae23649148827051613f2131c32501aa3da44458e6c84573c342bb8f050afa3c2423e8083042a01a4a518555002a098c111822b1dea3be417e82d50a1659a441e9251289a1dc4444924f057a135426b87371e6a17742ec85df127a3bbc1eb86f28a1713a454644f79df61dc4a66857b0ae63c3478284f7044608ac77a941d1df113de2b98f050af23c242bd8f0d299a005413f84e909ba51aa274c1e503ce1c0226ec06301060c0c2aa871b0b5a50a401c8483230d113e27685ef1e0239e427c80411e0a3c2ca168efb0ee227c2212c1731f110ece06c8074859b48cc46793ed002e4ff2145c38902cd0a162bf82ff299a018c36b8af3123e17ec2ae8f0b0de23c3213cd51f01063c12108d34b1e15062600a81638bae05a208fce6d0177038c77994cd1df6528c7838efd016f118492040b583b65102033c1012d11005601980bb1e06062477880150aaa15942af84251e11005600a82791e120b34108811f1dee02ec78180671dde02dc05a8ef303ae05cc0fa8e6d2d4e3de205ac015016a3c3414282791e120b34108811f1dee02ec78180671dde019405b802500563b5c99c8e6d1df620e40b188d711b248a4413815b0a31058e05d8f03016a3c3413c8f091dae39b40338eef016e01941088015059a0a1441c857d03123bc4019847b1e0a18bc2278522816b005413c8f0901763c0c08f8ef70dca0b3410880671dde02dc0fa81d70dda3bca00ac211023e3bdc05d8f0300ce3bbc05b828b016a0ecc78686e5002a3bfc18a831b1df63be48cd924b1e0e220446c944514c23c148b98f00816b0354108811f1dee09e478480bb1e06019c7778105016a528ca668f071df613a418b831102c63c3477c884b0dca59821d9c211023e3bdc0338eef016e0414191831d1dfe3be40f1838f25850a2e108811f1dee09e478481891de2019c77780b7020a18bc782808305160ecc78683231dfe078c95943b38516062477882791e1218bc78286170422047c77b80bb1e06019c77780b70dca005495d8eff0e6a0c6c77c428b81aa084413c8f0900ce3bbc08280b5294653347838efb09d20c5c18881631e1a3be442288dd0515084608f8ef704f23c2405d8f030bae0844a5194cd059a3c1c77d80d50d1613a418b83110cf23c3477c86e5150652ac145421181763c0c0338eef0bae047c77b82791e120624778802500560ecc0eb81e31de63bfc76b868f0fce39b4786821126c23c1c5ac8efb286e115499842118d1e032406a86790866063410843b380ce3bbc0af83b287cb54d478543b387663bfc13c8f0907ca4a821d9c0bb1e06019c777811f1dee019405b838f07660f94786828524a2208493084dd0dc23c2ca8584fd08fe3bd226ec0b7023e48e477b447f853e39b21f2c11f1dee02ec78180b70dca48e413c8f0903123bc401980831e0a15d41f243b384f23c240c48ef1006603541d98083084b3c141f2c62f0a550ece08f8ef700ce3bbc03280b724a249841d98f0d063a4afc77c43b381763c0c05b86e504dd047e0338eef023e3bcc0b98f79051e39b2145c1891de202ec78186170c5e2514782411f823e0c7c19080d5019209e478481891de24a54347818d04264c3c33c411f84f23c240c48ef1023e04740338eef016e04140188e53059a10941458f0d07ca0a1413f83892476078c2b1428b87660a2c73680bb1e0650b45674425876609e478482cd03123bc405d8f0300ce3bbc05b85d702ba1094786828b1cda05cc779868f07b63c1404188de884b019c777815d076615fc13c8f09059a0624778811f023a019405b8025005600c472983e5050a15f413f891f01ae20743f387b72f5a0ee477a8289051e3d5c081428b81760a2c78143db8aea56b21d9c2791e12019c777802500563c1c9b0856f07650b36012802b01b2528c06b856f1e0d09e613c8ef7059a5334a3342cd83123bc432982cd07b60e2401882791dee0c7c13f8e53023e04741f284251df2020436b80671dde079405d8f0300ca02dc41f88d928d910969fa87f721e50f6e13c8ef7059a0c7c0338eef03ca02ec78185df03123bc405b810507b648ec04090d31df10f6e05d8f03299a221c2128efb08fe3c32166c2791dee02ec781802500560b341ed80d9294653347838efb2d120c4c786842508ff1b6c1468f0a87b73bfc1ed80bb1e0604140338eef059a105c42688d9108e09e477b81e50bbe0624778811d00ca02dc018923b1f4a) (ReplayFast.packedGroup 6 0x5c1458268831300540b38efb017e3bdc15e85d707122a5c17f82931cda00142b280b703b63bcca108f2d0a32002499a8880816f001406c82931cda018c0fa821b016e3c1a05fc0151ce6059a05bc83900063cb2002c0051e0602fc05b857904563c2205bc0bf04f23c1c0028f0300e2084477b80b7052639b40c48eef03c607740f281d71dfe3bc47848ef3281a021c8c18ef91e1a1da40f689590d1e4b2a15ec01502d10ae62f98f02817f09e478380bf000a3c0c03880b704223bdc17f82931cda533400a82bd1df20ae47808041050a16b440e8083002248cc78282690ae60e24a0684fd1dfd0ae615e8ef9011202fc0028f0300e202dc1088ef705fe0a4c73694cd00c60ae492880831e0a15cc06b831d1e1a0b5436b8af285ab001478182111dee13bc5a486dd1e150af605f80b704223bdc17f82931cda5334031808124a20ae61498e6d04f23c1c41082851e020014143c4ed1e050a160208f2c84f30014a3a40bf800a3c0c05f8f090ab643da05fc0051e0613b42f78f0121ee0a4c7368041017e001478180b704223bdc2ab8f2d1e0a20741428e788313001478180152531001600a8189017e00120f6c389002a056c8f8418983123c1c1498e6d016e53341088ef705fe086ca344163802a175c0ae82bc800b00140b1800500da09e42af81ed1e0909e60c48f07016e084477b82ff299a07d410dc6e129fd07b60c48f07247a062478380b704223bdc17f82931cda533489f8f0d29fe0c743708ef92496220491988d9103a13640049358800b062478380b704223bdc17f82931cda53347778efd04361b5c13c8f0d29fe00bca3491a70aca3c1478483ad0d220a1c0028eff03da460a002c38f23de21f4919918b103a29740029358850f062478386910bae45fc1ed8625137e074494a4279852639b405b82111dee0bfca66913e84373bbc05b82111dee0bfca66821b1e1a1b942b382871692057c91c421b83123c1c05b82111dee0bfc1498e6d29fe1b848d38f052a3e3be49259233103a4d6c27f8f008313133c05b82111dee0bfc1498e6d299a2d640c485591e1a51a436b821b1df2022418e80d700da3bbc15c8279059b018c92885ad10724984003815f04d10ae60f182cd1dfd086e1088ef7052639b405b8b591e1a133c0c4801505723bfc191821b059a3bbc98980871de207841eb42cd83ca4b5210dc2111dee086c0408559052639b405b82ff299a018c00a9251107249842eb826902be0af215cc2111dee086c0408559052639b405b82ff299a018c00a82b924a220e493085d704d20e3c15ec1691ddd0ae62ac82931cda02dc1088ef705fe00540f18eef057209a44409233103a4d6400481690bae4cd215cc1e31dde0e2454e4281959e3c0a108c21106423c3405b82811e0e1da42ae83191df2020418f8eff05f6033403794cd052639b400a82bd1dea088c5628f0305723c2422786d709c609f40b58eef03c62ba215cc2931cda018c00a81e7290a247c01c88e505710af60408063007e0b5410c8075103a20949328891057a4a04166833108321d4c48f428184220c6477c83211e1a02dca6682931cda2a8c785876715be3bd492c82cd0e6a223c78288211ec215a2108c06f04223c1c91e8f0506120a04781430984223c1c037856d01ae00bc27a8f0a85030844783806f05023c242b780d7005e53fa140c2111e0e01bca7f80b7052639b401780d70ae23c3436d8303234e08ae1408efc842301bc05b8325052639b45518f0b005e035c10884f71e061d6c786822b0afa15dc13f8f091e0a0e242748f890bbe0c2423d800511b2209c7964211852639b478580b7299a005419c8f030e0615e42b984e71e1a3c24782827b04ea05ac10884dc86731b5c2aa82931cda02dc3b894cd0eb63c342be85771e123c1492488d7249e22444748e7b12aa19ec7798213087e3d7c19c8ef905a646f2166c2fd1ce90a069f7821183ca3bba08fc04113e102de77d80b7042102ee9138ef2816f0afc05b802f0dba1b847868f03062e4aaa05bc2931cda047c036806f00e23bbc05d8ef71e0602dc1408a4f071e3bfc77e82951dea085c01f8075103a233c91982cd04d63c3406084208503047c1498e6d00de3bdc05d838905023bd414a8efc816f0a4c736811f00e201bc77b806d01761c44a9480b707121eec1dd82951dea0a06ad1803f245502de77e811f016e01c403787112a521c2c781806d1dde034400a87e708a23c2421e856528da3cd40f287e311aa0d243868911052a1004a6a8665070a19ec05940b7852639b40378ef700e23c0c05d8711002a3bfcbee830b28d215649138efd1e0e02dc779411f857e0a0478682931cda0c341f292b91df2047c9259233103a1404781856728d114061498e6d280e01d21f2c30d005e0a4c73680d50aaa0f94a348f03126e15e42b98f071e123c143b28927117207840f3821b1de23bfc77c83ef286a085c77a43e58526047a140c02f052639b403383171e0e035ca5185550af615dc2be8f031e0a3c24924808311ae493c9149365007e3bd41408ef7287e492c77f8ef9286a0ba41f783eb2a1d0ae601b848309163c044ef8f0485273b0c5928a751e160ae4786802f00d60f9478380fb052615b406b8ef50c7629d4785876705f6533476b8ef30dba085c135919d24c20b544478ef9129a0c6c77f42b994ea)))) (q (q (ReplayFast.packedGroup 6 0xce43d28cff2d560ccc70744e783e219a226ec3430559120e20781cc889f1e943d18339251e33cc3d08def2d5637b4199c74306651096271842184f6560220cc7c702ee214c4a843e588164f3a1d6c40b049a49b21d4c2f305f21f5420095dd0a9d0ce61d4833306720eb470943db84b2058a1ebc43126310eb61d686470e761d146d943ad8fea1d7c3b087a30f4a1cec58e8b191be234043379319205258ac2098d7d0f8e19a44a981e903e2230c34e8bd708863eec1968c3487531e8470f873b06650ce619987110f461e843d2879f0e320ce41d48deb19fe383c271827b29010ea63d186070e7637c219cce110c0e37ba199c5351c290cc6019802302910c66097813516fd0c26184812f026a2e1a184cbc3025a325a174c2d5177604b464642d5825e04d45be42bf811601bc1908dba857b022c2ba80d685731954a2742a78b2a45f2149d03f1f9a05c4770428d8ffa10249dd428b8ff63e14b33828d08d50a1e1828b6485031e74be54279881a4e42138d5931a8d08ae27f927084470d3453191fe843709640a38384842303d405441ed84a22a620dac55b03ce247a0c4c32301ad02fe204846e8177156c07085330c32061c430885d11c620bc28a8009012502de3e79786802b15049eb80232c590046075931a801f101445d4005817e3bbc1498e6d2dee003c00280fd1df60c0477f82fd1df20c0c78682ff1dee030405f8eef00223c0c00a881d25c2474a00ac00501fa3bec00782ff1dee3d5c83d4011801e0c0477f82fd1df20c0c78682ff1dee2d9c8b0400f800a031c00780111e060054a1087db0ab609c200ac293002a0014081800f002251d200ac0bf1dde001414984ea802302fc777800505261564153400f80223bdc00780bf1dde001406c80c9052639b403181731dfa3bcc1d0828308a6508407e8ef5087a3bec00a80b71e12058c1e980bb0522592c7818f0b1eae177c3b8881d23a659e20b1c35d144502ee05b800f00223bdc00a8005017e3bbc1498e6d02e63bcc07e8efb1dfa0e8422982831dea508406c806307a60a44b258f0b22c21dc4b3c40b7801e004477b8005017e3bbc1498e6d02e63bcc07e8efd07420324229843d28421a3c3f3820f1e1a2b3c4d191a31e0500561498e6d017e3bbc77e83a1000a03240b98ef308a610f407e942103ba07947788f0907da1f9c00a82811e1900560029421017e3bbc0f28f0903ba3bc41498e6d1ca6113c2fb86fc802302fc77780151dea085c05b881d246609a477e800f000a03641498e6d00c605cc0f68ef3123e114c00840b7802a3bd41498e6d007e0ae200ac0bf1dde001406382931cda00540b98ef3284202ec40e82851e0202dc440926111b2058c04080831df2532c7824163852639b400280bf1dde05cc7799421050a3c0406c806324a2058c2768f0325f23cb205bc005017e3bbc1498e6d02e63bcca1080bb103a0a14780818904d207b40af80b7050d06261498e6d000e3cb205dc00f052639b405f8eef1dfa05cc7798453000a036403180151ca648cc008891f03da07740f292bf1de23c2477c943905d206d49794011810201fc0088ef91de253ac134400f817e3bbc00282931cda0a2c00280d9052639b403180bf1dde3bfc0f1818924a2498448f881d001e3bdc1c78518801f003c05f8eef1dfe078c1498e6d00c6001406c8189123e207405d8f01042200e401f8ef50446001406480c7018a0a4c736801504fe1b5c01b978309063c148d38f02842302fc7778eff03c60a4c7368063000a03640c4891f103a0af20c4c00f1dfe02fc7778005018e0054040808300223be478281891dea08944508f010176207491981ef15be3bda05dc005052639b400a8285284202ea0c4c325017e3bbc77f81e3000a03641498e6d04660844779942104363bdc1c78189055a140c780421b800a003c1088ef328420a4c73680811df2004c00180d922a21b5c77e82911e161dc403a881d119e236cb66875d1e1908461498e6d017e201a007c0bf1dde3bfc00282931cda084477b821b04f23c0411580831e0a001403f8ef1001e000c1c480bf1dde0a4c2bf942d02060af440e884314ba175c2768f03082e3c2434783da857b0a4c73682b98766001213cc0bf1dde00141498e6d04f20a2e77d80fd2ded09e610d80831e0a020477c80bf1dde00141498e6d0456001406c8efd04f22094413889111da0a4478587710b120ccc29682d32a8909e614982851cd9086e05f8eef03c6001406c82931cda018c48f881d04f2086c1428f0084f302fc77786fb000908aea1096f6843702fc77781e3052639b400280d9018e031400a8e531dfa0e7c1d4821b1dea00fc2d6421b84463e32108c389017e3bbc77f81e3000a03641498e6d02e63bcca1080fd1df6062478084ed1e060b34001801126464d620c4c041050a16b440e8011246609a205fc00501b20a4c7368063002a0af42eb80bf01fa3bcc0c488cf0422489c2128efd1dee0e8c2f98eff1e060764185952a8423001405f81011e0e0af42ac855b232e3c0a0fac67d0cc9062605f82bf103a001405f80fd1de6040478382bd0bae17cc2f88f031e1215640ed80b706163bf4a808efe817f0af415c8efb017e3bdc17f82bd0bae062440e88cf246607d410d826b002e13620fac2bd0bae062440e88cf1df602fc77b82ff24660054783855909aa) (q (ReplayFast.packedGroup 6 0x1f1c3a9817d24221a1c3ba87770ed6039c32c86570c420f7c1f180830a62273240cc40b081e2e1c2058ef08e3711dc2fd43199706102c20786070e36180c18c88190f7a101c63781fd1df2316464981ed2a1131662058717192d2e0e38d840b081e181c301831910321ef4203812f16ea07f477c8c5917061c5c1844c59881e102c0f691910e862e1a18cc319191d2066205871b1032316462b874318b5316638d88190816103c5b884070c0e313462a81f70f6a3be40f68c590e2e316a38dc6030e351dee3bd83e3082637bcb72861e9bdf1ccc6b7471b880e103c38d812d1bdd37ce6f98de69dff2f0c39d8bc09dfb1c8477e4def8f6a181c20786031bde04d43e88bbd03fa08d477c88970e2249cc11986c1177e1c04b264235923222f40fe823523d13bf63e997971e921ab4bb34efb8ffe21c411e4ef98f8e254448e87d10cd208d611a8680844324741104def8c06102c200840f1bde102c200840f0e76319a5d1c69f0da5206620384010816103c40c8ef50c0e0e243e88efb1746456c0fe8951123a1a043da8ef89df7101c200840b081e206477a83890c0e1f440968c6522b6254448e87b523ea3be632986649deb2e740968c5c90333be4203840f10320d543d2840b0e763bd277cc4070816103c40c8ef7976604b463c4ef590c25eec5d84819882a0d54a13816f10312fb639d8bec9de71cec39f8c869de31cec4304eef846652f26a9cd530e7a356a773c73b1b1d3b8639d8d6e9c3f060c09b8e1e9daf029425e82a69d87090412780369d4f04b40978c5e9d03111445e88bf112e252c9d14e75a41251ea739c73310c139b63299456978b2f14097812d1931394ebb681209c834d7404a4da7882a3a02642cfa32fe2401a37cc401081e1be46424da59b4a1cec6d34e358f220d9cb784bd7a0da3f9c0b98ea696cf1d0c39d8b668df31ef42db87d50fa61f4433992af2a3a1fb45eb843b0c6615dc9a786f92795321620084070fa219cc6424e1faf86211a709d5bd1b0d38460fe81f1174537be6998ba7026e31a26ddc73b173133ceaca88668df31be43b14cbd9a1e1cf468c4c858f6a199261ad57b05590c1e185830721e924f661a873b127a38d25edc93d1b0e07c45ed4c359c6e55ac5f74bfdad3e379a5ebc5b72a3a26e4b0b4bd597c632dc6f0963b1c812df69a793e096cf2f844308e3f2c76377a5b2c17f277d2d7e3c687870f26534a5acc67728452d4e08c816a96971e443c6879328a655ec86a8708964b064c31c4b1dabf6388a27ac36709e9113e12a844e83df0c2c0f74b198aca51b258ac51f2bfd2c1e20496ac95fb020496645e18aba1782541c03115052be620495b295e72654b6142bb83be0aea574c55f15f11466323851895bf1564982421b8816086a23fc08b08fd12ce32584b28a3b18f428e4acf878e4dc2562c0e5217d2aae01d90e089cb1ee4272480b8ad6202a497c647125d1c163fa8704954718fc9cf4563837a158a54fc1af0ad12a7603e8f2886ff1cac1bf454781ea151a1f4c3e92ea11f6621c87d8952f1034bb84a8d88065e3a3d7c3672ee91c963d787249507007cbac445f840a117a53cc4332e1529d600f92a294cf1904bbd4a618f3a41ba52ec3fd2395288e1b2968e925f1ff44974a178c62587204dc09b2b3d27c61fe96ca93bf285c15849d381e253ca4dfc05b23ed268e06f94c6889b113422b87d692b30c749c3494d8f164b1a4a2c6470b2a250625d854a927b07cc0fe8bb0927756c490849378f421f12499c1f729d124a632d85ac924f105445c4913898a5e94366878f0d6249c426396129203104c58848e38f261e2caf6862d235523861e387c891bf057c20c48db8fee0ff4bea47c98fee1f2245dc22521a922e61aa8b1089d31cb4274488f84ee09ec3b1488d8c8e4b72444c7b72d460d8c21b95d890c332f4444886091171cb4ac64889997a1d1caab8bfd110f0944442c72d0e01220e13d9606902f04bc40b487f8f32458a373c8f50dcd21863a28c8490bb17a40bd88551201213609792148a030914280484b8876217a424c0a10a35211e09b81a6872f0e5c76d4845a19e41140b98ee6877b0ef40b348438e7a5a4241ac7b72ef9209608c836c904703f4109480983e6153e0af854e900f1cac7c247fba15640640b98ec68fb70c7c13f47cd830607c420a920b27163a023e4c6fb0fd91d9e21686fb2bd91d761aa893e8eb715642c44759808e129478b80928ea70194031817a8e6f439c876838f20191cd60a185d32d791c6e096813517511ade19886b7238a00840a446df81fa1b7a383c72d22e91c163d986710e071d7c3f4470189761b5237ec7150f42497237dc7f708da11ac99c87ea8def0084018814a8de70c7c21e41418192082a09dc1410276541a1bec37d283102be07880ae8ddb154c320852b0a991a463d987ec8ccb4b4c3f6463b86164faa2fec561283517ee79685592969073e0e78055039917de02d805703a1177608a95f28af71b34357960e8af34e9412d86d28adb102c12d97688ad304440ca456381e202ae02a80aa8a9f04b40bb971d23b914663c090688a17011c06e819f282a061a280d3a50da113f690f92dc87b705041ed44f78282058a27ac4292c86045c1e383b889d710540f894b689d35f3cb4193a51f621f32227d3d5242d0ce60f8812d2b850cce22787a11c22) (ReplayFast.packedGroup 6 0xe3ca134381828a10349388793070127ee036806b13f5347e3d295b6999f1edca434ab5882601bc036941e955f2abc55a4cb18c160f3c30980b299571eccbf34aaf8e762aba652c79507e240123b3c3fd085a5b1c3b349db8e7a1d2c4ed4c998f461e945204b5f86362d7a649c1f92be203940be4c8f898a192ca704c898066009429c92f524d931ee299893098eb55ec1784c6f810e035a0e4c64303920b1c4524c65abce10f262cc53b008e11dc131954d094d15d631585752efd02d633e80b48acf159c26d43f388020fca5f6c5130c352f4e8ac85d4977b2ef47fb80df1e212ef607480dd1e312eb62d38d6897072e0c33c4ba98fea5f425cec795171716fc2de803697071fd43f54aa99afe2faa552c48509761492540c55d0ed2162a3d8c72b0f6115262a4936a874f0ab4159827f074e394a1d7c3af0551299e53381dd03ae078c8394a6794ce07540ef8ffa94cf3fa47f24a4788163dfa4e6c5770a4926ce56f9367268d02260449542934701fc94840b58aae03ac05a92a887db0fb44dc48bf81ca4a4c9ad484781b644fa3bdc79b26191dde21683fd07e51bee0af8b7a874b5db41d246f98fd64ce43f644ad895a299a341c08105fa49422e5d02908620f0437d453987864fda29bc7930b6616d4121827887bf029cb0743198f6e19b4a8d422188765f42005c60b081e002c1108bef0016182c2078bed0443181c00586f90c160c641ef84010442352c0968e172332226c43481f124150886110800b0c161be47138e24844308840c1860b0016100429b8d2b0e7e356a29bc60b001610044438d5284430f7c1108137063207dc00586f90c1610044238867238e23cca3d97cd1a89088618c800b0df2182c1ef84010c06375469a812d04410c660058607080e0c643058d8a86331be4203800b0632182c6c043198016101c29b8d9b080e002c18c85378a6e101c3028ee1080e14dc3028d708a6f0b4c20384010816103c1ef8537026a39d229bc5d71dea51ec47b88f110aa2464a3f96eb11ee21ac44e813523320de43bb8b9c883f4ca4a3d43e383e647621efc60b0c0e1be4205840f0016100420387d507be32fc6358b891956060c63d8cb103ee0f8c48c86830afe160c64486031932168c88c8743011a4eb465c43e398d62e246558183120a47ac3018c9887bf102c20386070ca61f4400586f9195632c43da87ed0826103c5c48c7b03ee5024205840118d6103c5c48183115224141ef83e10efa39cc31043338e8632e218cc73b1b310886be189b28017180c1f1831900160ccc8cc889b10d2088437c840f0a6e26cc20f453786320f8c20795d31dfd107e3e895d32332225c45e889b123a2eec0fb91e12b86104c3da87ed0ca61a0c3b78dd286671be4203840f07c6002c18c87d10c06574c8cc8895114e47541a78d6917520ccc0c187bd0ef50cce8cc889b11ea0d3ca3d8a47199d08861f1800b069e0c6430386f9081e101c1698221066635ec5d68aa50c06060c6b585a30a72334c8cc8e1f112a226c8ea88a710d223d49bb861d07be06ac2e5856103ce107c06e85368a73101c303800b15522cb41f183191dfa36143d0834f080e481c38b8d8886670f8c005834f06321be429c88bf03060cca45fc3e30632002c8cc889b11ea088430386f9081e2f4c3018bbd0b46172c428c497111514e61f183190016466444a88a723aa0d3c303840f0fa20f7c6d3841310a214e45c986030f7a1fb45de865323d521461f1831900160d3c37c83338666270a29cc3e30632002c8cc8895114e0d3c1ef8413113621a48ea82210fa206ac04688510a7239b430f485187c60c640059199112a229c1a783df0826475430386f90fa2180c4288da10b461ed4b7348518faa12ec2bd85510e2214449db920684430f8c005834f0632181c37c840f080e1f441108d8317b2383c0c19199112a475445383df1b4e104c68287bd0fda194c30e85a30c06375a110c73d0e86181c719400b8802181c138840107c60c64203800b0442530c66042218802103c18c83e3080e002c5ce85d705a60e241108d210f4257143e2894912a22194429891d0eef07cc0be8177034e06b434380e7007e34a429e8e408443101c200800b044207b468f42218e863492005c401081e181c1f183190fa2002c7088e8108261ddc4e183750f3e088444d47778eee0d343e28b8b12a21ef4110400b87c60c640fb800b0f9b1124af888bd0eee5292005c1f71d02104c3e887cd001657141bc879f0cae226a005c76d03ee3a0418086c110a21f143bb8375113621a448e81a7035a4e048fa868703be156c29e89a3001621d2428c94912a2219444b891d035a0d4440cc6870a7a21d23e6c1f71d020c0420082d30f8e48144a4895110ca24740d381ad23ea1a1c0ef804501be156c3b7853d1502491232bc7ed123a14c632991f487c7206420584070c0e103c20087d107c6319462e8e110a6222fc48d84452422104c73645318802102c1f186f918c60c64479947b0c06317a1f1c8190c0e1be4205840706321f441f18c75194a07c43e6818324163154433886310d21ef44a591d51182111422484130fda194c30e87750f861db465743e390320c640f983e30df2102c2038c730f6a3be440c853112661db4654453188161be43b58ca887c707cc0c1920b10ce218c435894b10a2475445389210f8a))) (q (ReplayFast.packedGroup 6 0x3e3c7cd86e11f461cb42838503168a3e7c7cc849b094217ea136c1250c0e2cb41c68aaf03ee180c655806104da0b343d095f10f8a25244a8895310ca2474461938123ea1a1c222855b01da0c040f3876f0fbb48743a692a4859b04bc572426d824a181c596838d155e07dc012801b0c06052c2eb80c7041601c4037806d00d63d8c73e8f8f1f360b349d591f50d0e159407387dd0ef220048e795f10f4a09b23eec1f70f421b843e286691292250c4329582859b031c1058071024a181c5968aaf071a07dc012801b0c06052c7cd806f1f1e01b47b182cd19560f1457286e10786139c1c78a3c859b04943038b2d155e0e340fb86030c1632ac1e2806f00da449c1e98377059a2b9450187a12f7652b474042cd818e082c03881250c0e2cb4557838d03ee009400d86030296449c7cd806f1f1e01ac73e806d1ec632acb1d93ab143a257c8fa86870f4207942b280e7059a57c21c6c1250c06182c4c589af071a25cc89395d2871b049430589af0c060f143038b2d195626843d08aaf03fa5a143e28951123a1a1c2ad865329aa251c4ae80250036052c2eb80c7041601c40378061078625e44be815b071a05c40738f8f1f36099c41c438d92f2031c105807100de01ac75b8ead0dca1b8c1c7838d1d7e3acc40887e30fba167c6ad497d878a0f0c4bc80c704162abc038806f00da25f2092c3c5024a271c65889ae938f04944c88cab1342009400d89c70296031c10583c5155e01c4037806d22be251c6499127142a0f0c4bc815f12fb479c7f98fff12fa1b840b1829d200d324e092899122be252447889c72406262a50acaaf03d607e44c585a10f4e25741e2807100de01b40358061026604a4893817502de0f0c74d8e9112f2134c268821f04ce2012092c9c7018e082c012801b029628545968613155e32ac1e2807100de01b403581f11a4a2b944b38aef15aa1e846498ff31d1e3ffc7b186e10c7613440929007248e0a747f84c93955e457c4a8885319562b943d08967004a006c0a580c704160f14038806f00d6057c0ac8a3d0786280c89395c5192639f47c78f9b09a2491a692caaf03e2271c063820b004a006c0a58a15165a184c65583c500e201bc036812f1ec63e3c7cd8d2516a21b847d182a30a0e556c5b04d25825e2abc0f883c52ba634844268a410786282250ac3c50cf60f3e05983cf0c29271e063820b19560f14557807100de01b403586110c1a261c59683c3138e293c5818b510f4a057c0fe8ff31d1e3ffcaf883710cb61de24e3c60d165a261c30880c704160f14038806f00da0f0c4e38a5f161a52ec0af8ff31ffe1b84803872d15b1271e1e28aaf0c1a2cb43d087c512a2214c4c383c3138e3ddc50a899102be07f40bb91e70246058c4be4a15955e183459687c512a22474037806b03ee57c43438325055a1cb43b78d25167d271e1e283c3155e031c105829d04aa093450a81f7138e35ee526874b1375285650a896c938f2abc037806d284e104c4e387170e2a2cfa6b5c7930ba9354e25c927099571ca46554d4b83fa1a1269ac34d2cb134a620a978b22a5349635c8b38999f1c5c59b47138e321c4c5a84ac38e861d145614b5b881e4f6256ccb5b0e7a2d124d4c681088f539c223499d93521d0c4ce4a4393921d2c57047e5849a0aa234dc2e7069118ee07180e52be10f16a458aaf018e01c4036806b004a006c3f2863b0b86053ca5483c504161a3c303869b14522c3409a8f6d1f96177c7e7469b8c0e1a6cb38806b00da006c01285c3029e52a40f4806f15b11a6e036806b003600942e1814f0c0e52a434a869b03d2456c4a488972e4e28240af8e5d1eda479ca1294948c771f94557807100de01b403580250036290c6678a03029e259ca5483c503d24904303829315aa457c4a48953112e230c2228413076a28f48ee815f083a04c481e8e972032156431d4ccf8fca261a56cc9ed14120ed48af84131929290e3f2948b15de261e301860d01651f96a458aaf1a4a34d46a587e50f3a261c6678a3c930f259c036806b291201bc3fd915b12a2254c48e88c3130e159452186072fea2cb456c81fd0cb23fe47588687071e039c16684469487009400d949b029650441ca8614930f01b4035915b12a224744a391cd0f4a261c521861515aa19b40af8ad90b4e179a521c60723e62cb23f2caaf1a9634d4a4d812300da01ac692948b00de34a44c387e5076a290a3f2cd3500d601b46948987155e352c692949b0246522c3f294871487290c3038b2d275647ca521c615193219b43e2927915ea251c52185a102be3d3a694c0251a4a006c69a949b0296522c6a986150c9250446944d5b8f3a1e541ae86649aa7194c6a58d352936048c036806b291201bc3fd807129aa354c3da85ff0b3e171c47a895122b61f1c38886e10e1a293a6a9c07100de01b44a693ca859b0bfc1664d4ba916352c6a982551689354e3a18b609a97349469a949b2822522c55780d100da01ac98f918914be10f45448415072d35160bb9729109d34d6063820b042634ae324840d1a531e7496e4d25818e349430682129a4b522c557806f00da01aca4d94890c0618340a28b2d03fa3fe46928b0d02be177c52f8987076a1f94a434d2580da2cb40fe8ff900d6522403787fb1a4234941da948708261e7c9cb4d2599321f144a8891d148225e42ef92109a43) (q (ReplayFast.packedGroup 6 0x1b4012801b0e2a1b847b9814f06de0df48078217047d09a62698747161104e6038806d1e3a1b842ac8f210a0e3c7a001cb2d0c1a0f141328aaf0f421f144a988c30f7e04940cd807100da009400d8003027201d440f8827105621cc476826904da0c140028f1d029e1b841b78f212aa6141c3a3858b1e3d0c1603e923f0b5a0c2c221426d824a066c038806d201e3c4c370809104ce1d1c2c54269878a183409c8075103e20ac092819b155e01b4012837d000a0a5403e80911ed60c9c2d64139878a01b4012803f007600141be8f1280072cb43068265155e1e843e2895311862524478892302721b8c37083050006001c01f80410d8e09b413287bf078a01b4030925110724984134838907a6511c57085a10b910c16596860d0c0e09943d087c5128e473403a881d121a0c142d6896712d24ebc2d086630bcd0c161328aaf0f421f144a988c304db0c2c17f844284cf40442839014827304941e280d1018e01c403680251ee60df40db900f1fd600fc03f85ad05fe0c14819869b2059042e13287a10f8a254442980c700e201b40bb817b007a042c7ff821324821a3c33d905520ae039c2ad826c82170f141328aaf0f421f144a8885302ee05ec01e8953118604940cd80c700e201b4035802900361b8c370813904ce084c92084650cf6042c830850f01ce156479693bd103e209c296882b11da13342c5932110360244790410b818e0f1413287a10f8a2544429817b02ee00f437086e30272099c109868f2482251c4a4812500da018428183cf20be413c2b28477054640d417f935901ca207446789a3260a3fb42ec81b1043e24fc78f810b00fa1ffa1e7c0c704ca1e843e2895110a605ec0bb803d0dc21b8c09c8267042619ec166c0e70ab209b679693bd104e23b4a7d426784ca1efc069806d0052401c283850320063ff42ac84770bf6175c30a867b277a14b429790011b8e148a09cc03d024609943e28947024a066c063806d0b8618344c3821306de401c2838503200649c4796859f103e2044420810b027109960928cab078a2abc063807100de01b416683cf04ca183430189870c9a05145968213161a10341e196c103fa297c0bf815f120e3fcc7ff8b230dc216c4bf4900684cb0f1465582cd079e2abc06880c700e201bc035826d15de048c09a8133025228a41e18a5f04ce1264109826502e23adc75686e1071e5fc4759829d02c610f2132c96b00e201bc036806b00c23fcc7478fff04ca1b8480382a30e5a141c2818ac5168a3ff424d940a89332abc1e28cab059a0f3c1368aef026604a409a8a290786297c13387a912d601c4037806d00d601843038b0d0b42057c24c901f1fe63a4426892412042039ca0586a906ae40da24cc3c519560b341e78aef04da04d451483c314be181c586815f0b4219ec55781330252099c3d4896b00e201b4030826509423ffc42e85e924821a3c47d905520ae23c4073855b277a502c24c91b089430f1465582cd079e2bbc136813514520f0c52f826502be168455781330252099c3d4812312d601b403084d10dc61b84401881f09423cb49ac8585200e490483045858546141c81a44a18786297c036806b02f63a84427829d0eba058c544426792d601c4037806d00d601840ba816f03fa07e40f58e9b1d222cb413282670c0e406c58643cf99620f12166ccb116a109b61e28cb104da07a41e28aaf00e201bc036806b004a006c0fe8b2d0c0e2c34166817302be297c1e1814f2fc239fc7438b2b0dca1b847468e8b05460f743f384411d090b36557826d03fa2cb416685952e9d0b365778aaf04da07f45968607161a16843d3812503d20b3447791cd0bce194c3fa902e859b181c9018b0c84db0b3459686070c262bbc586826d14be057c6a2426d859a2cb4136868f078a49043038613161a2bbc038806f004a006c1e1814f14520f3c427817702fa05642508fb50bbe3eda250c3c3145216843d3896b00e201ac2508fd901ce16142878fdb092e1b642e488ef10220d3c9358a888b0b25ac038872d0a060a745a28fd51f56126c92344a189a21b847f085df05463f1c0729247053a3eb21e7c8f128e109b61668b2d0c262bbc3038b0d0b4225ac1e2807100de009400d83cf14be0f0c0a78f8f1f361b8413643cf8f4e0f14038806f00da01ac030802502be3fcc7478fff1ec605dc13284d10dc61b841be884f200e3fc449f82a30a0e00fc1ac8ac528150b3633d83cf0c162bbc1668687123223c4a3d97f516450f3e1e783c4859b031c33d8213078a01c4037806b004a006c2eb82cd21623e3c756837d029e426c1b7803f1e5a17ec40f801710e608ec1c6c74b047d0b36305896b018e19ec1098aaf078a01c4036806b004a006c1668eb71ffe3e6c1be814f21420dbc1e1803f14be3cb4133815b071e207c9f588730ab6554c16f89a8859b182c4b580c70cf6084c1e2806b004a006c2ac86e50dc209b41be814f0786297c13382cd071a429475e803f27d50e362ac860b12d6175c063867b042604941e2806b00c20a8c3968b4516c21d242c28ad110722d6ca648eae859b182c52f80c7042632ac06980d100da056c3b1900884db04941e28fa305461cb414e8f93168a53243a48b5b15a104966558aaf018e01c4037806b004a006c10581250bae182c301860702962cb41c681f704da2d44577812f1cfa) (ReplayFast.packedGroup 6 0xc0b886030bae2abc59681fd018e084c05d83c5004a05e40838017000e085c2fd8f9f06fa428a083c0bb165a031c1098aaf03fa0304301800302e205e41e28025020e099c1be8f9f1f321564281823f0dc23e8a133d0a30ab208fc84f86e10a06429211fc6030bae0994655924d1a3e2b92083c107017505e61e28071004a3e6c1be90a1042e041e01f838d2aa503065578b2d03fa031c10980bb000609943df8125078a01c40358025092e143c38887c712a6230c0608eb721be05c41428f9b103a04e4919860306fa428410b81ef08890306557826500d601c424b850f0e221f1c4a988c312a224744298b2d03fa031c10980bb00061efc09280c11d7205f4091810702f22b7c46a918b23e64d8c20b417981a601ac2eb85df0c2a3aec8fd9270818311dc24b8aaf165a07f40638213000609943df812501a605c402080c10c2a04e49388f9f0b6217ec094c6790bbe2caa060c04108ee2abc132806b00e2125c28787110f8e254448e8b2d03fa175c2fd86868177000c13287bf024a2abc063807100de01ac05d8b2d042607f48588ead02e23e3c06090b3025242bc02084770bf6175c09cc615028a02ca094c0c7042601bc0358ead00e242c413287bf078a009428185d32f2242dc30a837d06de175c84d803f1e760e6c2fd881f0e2a005c439823e8183031c109806f00e242c459682650afe13fc85780c1103a233c09487a1276504a6a908b1906e10306063821300de13fc857806b1d5a049406980d115564d6c79990a90b3a202cbad83488177000c1328cab00e201bc30380bb0a0e490434580c102e642c40bc90b4818301c4037806b1d963b4476785df11fe2c0a05dc00301821834303867b04ca32ac557807100de01ac05d816f03d605cc76581290bbe2c0c56a8b090dce04e2094c06b00de000c05d81730c1a05bc73f94111c96049432482691d9d02ee00180c1024a1924306806f017605e4133817102523e3c85a8e61282209a634687d6825319ec0cd80d300de00a434791131f6e06bc0de90851e8e0774086803b15564ef440e852d0a66215c094911084cf01bc0358ead0d1e3b3a0bcc00301820494324860d0c0e19ec1328cab078a01bc03581e50bbe2c0c56a87a10f8a2524478813902e204d47568e4f141211949004139a8f61984487924f260a13542d285c8817719ec0cd80d300e201bc0358029221a3b2c85881710d1e3ed488781af037a07948418f45021a00ec55580bb277a2074885852d10ae04a6291810b8c2e061a060c07100de01ac060810b0ab2156c765910f02e61a3c858410b80e201bc0358ecd221a05cc2b290b30d1e444a060c07100de490434580c102e642c42b290b4818301c4037806b1d9e15947654003955e01c4037806d0006407c08581fd165a03042b2855920461a2c81040c180de01b403580031d220f14557810b03f200940fe8b2d0c1a05d47b3837d201600fc03a882711da2074467826501821e843e2894911e204a499e902082531834038806f00da407c28384ff204a407438b930524062baa085c26501821e843e2895110a601bc036806b00063a44038901f018e3fcc0bb8213248200f433d82cd20410306037806d00d6000c7488071203e32ac0638061169203040bc8ff31292254410992410d1e23c442986070c1a4084811817716062b9407385590bb200f409491cf281611dc2e240c1995601bc036806b00063a44038901f155e09941e2802503fa07e40f58175165a3d9c303860d06fa2c0c572900b22be1e8c2d0803f128e49e403a91cd103a179c48697e480072abc1328cab000604e406081fd165a181c3068b0315ca457c3d185a1128e4734a8885650bcd030609c80b90182042c6558003155e09943df83c502f225444298177024600f403a881d246609bc1c491e707a629ec0b1824d04aa27643a58b3682f332ac13280c700da009400d915f22b62c0c52786030c0e5fcc5728213029e287409a8f628273042c0018265078a031c038806d027205e41098fff0ef23fdc14a8ff1042e099c8af915b2499099e9438aae82f3000c085813919562abc13286070c1a2c0c572915f0f46251c8e695110ef257c209ccaaf04ca32ac0fe81f903d62cb437a860706160bfc581881522bd042e0018aaf04ca32ac038806d00d63a6c09c81fd165a181c3068b0315ca457c3d185a112a6251c42a91cd02f2179c0918565021504e61328cab018e01b4035817b1d1e215410989530c0e457c581410b80da01ac0388e9b0006049455780d1018e009c0f481fd03f207ac5968abb050e0c2c17f8e931d323a5451b869b26a9000e5578265024a0f14038806d00d61e843e2895110a6042c0f481fd165a000c74d81790dca1b840918ea31d42141c15183dd08821fd474c87e7205d000e557810b03fa2cb4306860703d607e40f483c504ca1e843e28949124601c4036802502ea000c1828139007e01041338f7306fa403a133c60700da1b8c370855909a609a43638267139e09445804139965a18343038125033601b403a881f104e20ac43988ed04da4c9409c83cf093215942698af50cda371c283906489330f14038806d004a006c7b9837d029e403c1b7943c879f2cb430380c700e201b400d82d3015a14b42ca826920aa1d1c2c643058f421f144a391cd24f22b54269865f0bd509b613283c500e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99664c800301820d043e2895110a624741328a5284cf11dc58f4265804a006c0a5860d004a006c0a5812300060f3406380c1068202a40368b2d041a52242e9844f13f611dc4ce81f31ff23cdc0be868702be00ec2fd413984aa099409c8ccf04cb1c5438c8b4c8273095459f40c184da01bc03582b100060f1c09c8a5f04da01ac03782ad0466099451480c10afe01c4036898715de04d4afc889b11ea2474a3d8b2304ce2cb41bb80b30b6e5bcc33f42678c0e51c4586413980060f1c136806b00de0ab413280c1130e04e43fe86990c0e32643e28947113e0a1c5018ad5147a0d3482c8b1104ce262a143c607193209944c382870f8a252447891270b8e480c3be905d14110a1e06085950006099411984090d261e64bfc9275143104e627f89870466000c1e3857f01a6031c596837701661674166801b004a053c038806d004e0a1c1a486870ca607a4a6a85ff0d9a167c1308add224e518409c4349850e19fa166ca0324ea28f2143c919123623c44a587c50eea1e944f69675147909b628380c084cb03042838264818309b413280c1050e09b212dc25b05f10a1e3968dc30006191c9e342698f3e521c18240c184da03042818265800601bc03583cd05610306134806b000609b420280c700de006c1e680c1089e0aa41c0820d015211cc3e7855315860992134c26d0006185413483cd0182113c521426984d201ac038850f0e2209b4bf98305165a000c20282870b3e0b348da81e9079a1fdc23942cd8ca61e74a6a81292c2d0a1e59687112fe60c143e0894911e2000c20287f7059a11cc0f491b50ca604a414385c6860b1e943d08729149d0b361e68002850f048c9e2426d84d2000c038806b04da0a1c1e389ed0f4a1f144a4894711e247344c38a03059a1854182849720b6143a182d4a72fea283a166c0030ffa1e944c38607140628242d08f4d02be25ccb9c85e6850f01bc035905b056109b6136828700062b3c143806f00d63bb4156825114650a1e0018287078e294a143c06f00d6006c01382b105521cb4130426f84de5c94570426d84d209b44c385e504f31e943e28949112e5c9a137d6490e862782136c26900de01ac396842284d32b64038806f00d61cb428782ad09760944568874d13cd099e20980be824b5fbc0924265818209547a9423f8ffa1024929421f826a2cc210ec57f236d07be6b5838483bb051413c879324e104e60f98978825301c403694d0824b000c037806d0782253453041078f364f8a060c00300de01ac1a087e480c31684792403f80060f04a3e4009828a49c2003c63f27a1000e13281251956000c00386070c1a19240608949112e23c400481e902de05cc725803f15aa51ec57a80610177103496e4061804a006c504814f23322ab4537403f800600240b780070c1a09941e2815f00c228f401f896324d629a2030c2651956001c30380c1129223c4001800902de480a01fca3d0786280a004c3c5195609940038607018225444298949112e1834001800902be041c51e83c314060184098817d007e0de2030c0bb155e0f146558265000e181c06089531186183408380030012057c51e83c3140611144a48897043a07bc43e88b510f2112417f896715ca05640ae87a300c2200c2d486a7127e0d3c2134107800600240ac815f04ca1e8c1e28cab000e181c060894911e2251c0928649017601c403580610b42480c0b8813302521e7420681070272087c0f7887903ba200c2688eb708ca1f5a0eec3c312c104e665580070c0e2abc1328c95018104a655782651956001c30380c112a6230c2228265017632ac00386070182251c4a488f10012000c0af9203026a257c50e81330b4205640ae87a3120a0184209830b0252283ca53821f03de21e443e8803116a11e43539377127e0f642134129878a09943df831907a5042e2019490801332ac1328aaf000e181c0608949112e18340928b0315aa00243d08a09026a57bc8cc83751d022bd4537834b08263b8a083cb0307865232060c7c522be1e8458140078176000c55782651956031c596821303fa001c2bf80c10c06041c091868712364eac4a5893715c9041e08386871232246c478894b0f8e456c3708ae5149e5fd4bf98b172dd62872060c007155e2cb40fe80c70426000c13287bf024a034c30a80b3027208ac00481070b6204a2003caaf165a07f40638213000609943df8125000e02cc09c800922be254448e81070bbe0304342410780e201aca4e8eb6818309945968aaf03fa001c05981250f7e04e4004915f12a6230c001815d081a185432696c1018e084c05d80d300d615642ef8b2b0cf218b422485d525ee140c8ed97f11f45002605d800304ca0f1455783c31a422902003c0c1155e2cb40fe80c7042602ec0018265195601c403585d70c06001c75c8eb71d6a15642818ebd0dc22b9426d88d51306244409a8a1d2fe6293c3d2815b19c6199cb4240078bae03045578b2d03fa031c1098003024a066c069807102e2041c003887110e6233c42b881f155600247cf90df21ae3cf423d81b721ca41dc96c81dd021a042a004c6030bae0f1403880251e5a002401f81791f360df485041798ab21352083c00302e2180c2eb8aaf165a07f4063821301760994038806b00c2009400d836f029e3a043e695d31f363e7c0f1830b25ee259c2ac8838800f) (ReplayFast.packedGroup 6 0x164a01bc003006d0b660019158854710dc98c42959dd60ee2149c0a505ed09beb8a891b0f464dea134c66d15225d3431b4265a73a023a0fdc17f2a39072e7f08f7a83934d1431b41578f6e055a0c8c2d121aa0c6c3f54185881e029cbad81d10a223e9a0adc34116b5055e001843111c104e602c92a68253029c17b40d3880a034a092d23105e9034e00187b70b9503460918162818f100ca4940c186d60d740a440b9831e5b02059c5df2e55023e336940280530f6c014407180065d0a037d5ed0f020ff4b17819109f901b68f6868680d7000c280403f858a193c053803f090e12442a8403f8006100c546803707de5e52014c0032a924ee41628b8a804f0fbc0cb40258bbe26ca00dd2bd02d1000e001801b07a2009400d83910ca6000c39380d301a21d8cb2540258c26006e00d80b30006009401f814f079a023c0608341004e0a344ed806c804f023c013801b016600a403584cd0c9e00fca6280c1089a000a036c003003602cc012803f029e0f340358ae1168a048c01384970c2a173409288f528be2932035c003003602cc012803f029e0f34037806b04aa1cb4157403f8006023c20480c10682031c012801b00da00fc056979d0392074a01fc071007e000c04780c10c9e116a038d49b00db000c060803f004e0d0403684bb157101b6001808f0182009c059802900361334327932a807f1e6459c40278166000c04780c100de01ac012801b004e0f341518461078e0a540a7803f2d9e193c36a826908b601b4038838f1cc205cc727407180060304013846108a2006c0598025079a053c03582a3007e5b3c047864f08b6398c72c81751ca101b6036806b1cb639540ba8e4c807f01ac03880c1004e0a8c287801b0166009400183cd029e023c1a080c70b2a02b4bce40278182000c1a080d100e201bc036806b004e07ec09481cb053200fc81e90191d2e410c81d84770dc20104165902b2496220491988d9103a135c05c8074807f01c403580c103f604a40e582990006113c03781391dca3b7476f8ec70dc211dc0ab803f04d1055e035806f1d8e01c476f808f03360304001834101a2009c0af838f02ae056c26c8edb11a2235c42c922924963b5416493f307aa0614754413980d603040fd80030f3a023c037806d02e204e43fd82651f6504e600181fb089e01ac03880c10252072c14c8173027209a40ab815f0f3a023c1a080d100de01b4013838f04de0a34a0f8f27072e44acb67912d08ee119c020920d09b20b2446894e5223d09be06081fb0252072c14c879d00060d0406880c70036009c22a845713f65224866804108ee1b8426c88d111b2539441390b915560b2493e8f368273030414c800300de01b4b0397db08aa2b6409c90cc84d3030400183411af5072e001808f081203041a0843f01a201bc036806b004e0e1c8c4900d21ce3b14164817321d2427422a81af21da1cdc238907c825307ec3ce8003011e10241198387004e0344060834123120b2414981cb08aa07a48cf80b304de185409486530bae2cb4037806b055e141c09188b300e209a416c8f27060a0e3c7639103059a43f216cc06f00d608cc15787110182000c1a0806d2056106478d82d913cd0c1676d912b225e0b36020871a84d3297c13496848527000c0fd8233233e02cc1378615025201bc035806d13f60a4c3fd826729110a4e035829300da2112149c003011e10243f394fc84df07ec001808f0c924f1a132c45508ce07020fdc1fb0e5a030414c8711003602cc012814f00060d04037806d293611541da826514920c143e08949112e0a4c50c80b30182000c1a0834d04dd0a4e4f68a4d046e26ea132c06d00de000c060801b016600940a7949b08aa0ed439b8a3283f7006c0598025029e023c0608003068201bc0358027055e0984a4d8467040e07ea059c08f016609941c0898684cb000c1e689868167023c326879b0006030422d84b9130e030400183410036031c056808f0c9a1024069807100de01b40358145001e0e1c9e281d32f3a0a64a948455165a51241498a39208e030414c806f00da04e4a0f408f800602cc1e6808f004a006c1328603029502ce05987470e822d52132c0c72936181c10640b3811e0304001834113ce26d44b6812d0c06574c4e4408f8182000c1a0806f00da009400d8265016605240478349293611541da8c9906ee1d1c4dd82cd139d0dde047806d069201bc00180c1003600941328149293611541da8c9901662c241668a588693023c00183c71932030413280b30682294c166899120b22822166c2cd12e6088c306898a859b457c4a488f120b23d344c38a02811f006c0128265029202cc06380c100060d04054806d13ce26bc5868a29025a00140478ad10c8e0b341a482a3078e1c0452f8a491ec90d26060800300de01b4a4d81e908aa0ed42a78a5e859b030400183410036009c14a826129361e6499542658182000c038806f00da10141e68265001e4f241c393c5053254a41668b61161a297c5a2949b02be1c4c22a8ab520910b360608003079a10141328387053201bc03893c52a524f240078139293611548988ab51465099601f8264850f0c344234265804a006c0a585c300060f3406380c1068202a4038806d00d609944f389af161a297c0af903d1d2e3c6c01d8aab011e207c56888c9097240ec136c4770949)) (q (ReplayFast.packedGroup 6 0x7a464a421f843e059465b80710c1a59c46f0421f8f7601c4017827b02ca1c1437b837d06e60d2410f860d074f1cec6ef421f843e1e8cb388c9c843f555c10f95ef1a7d0dce1828dc6847f0f1c146823f062a0d1c06b830509c254dc18d842086a319ac319851d2a6e1484b16434986c6100cb51843706733bac1df407180e2094e4708e2c831b10dc085407191f201c20b2c7bb081a0d6c01787110a7232241e1926d04f60d241dd84e502d102663cd85b1144649c426084b9095e2a0c01b4071813232dc0b28253013201c40178e01031a1c6c6c8418d9c761e843e28949112e0ce46a8927304662cc409188f128e237844a8891d005e1c440fe95f12e2a0c9470e85b124e213042578505055a09dc1398037031a0e9a19cc4032d460cbe0bf818f2e1a38720b2c099196e01c4017871b013236440b28253ace2180c6f04165813201c40fe8e0122be25244a88953112e2474461971523d23874209810b1aa249cc119815482631d8405bc75f01ad02660388099081a1c5c0178539075a49b41a4973310ad0266038809908120d4204cc3390e2e0264a8b8cb31b1a07f43f28dfd016e466409a8252816f07f444b88bd2f8d026677388d704f600bc04c84130876035caab80790e2202dc11982ad06865a2a05bc76d1225026603883392aae5ccc46b871104f600bc098887d09c610943c8876128aa035c0b2807909d2026419782ad1cde019c28786030be25e4405b8690865f00bc40c413182620ca40aad15f12a2214c3d1973304f600bc38881fd2be20c94156807300ee05ec1ec815528a904c613d823302620ca639d8dfe82631e8c8af95c51292251c4a88953112e473442988c306e649cc3be834b14ee51540fe832f23d204c40aa95f10bce05ec19481e71251244e8ab844290331674b4543b584f60ed43dd975d0e224f4c271816889bb5cc460d4351805e055a19cc07108061c5c19c8cb3086e5a8c085817f1c325c34b3882531bf90ce60388403005e1c4413d88d72d425a8cb9982c70e3e062c2ce80d700f21372129c6031bb901c619c82531c5a1c5c71487cd00e20d423e6c429078e59021a8ccad1b062f6409681f10eda1f32129c8f904a60ce45f183511c761e841b18cb710320f1c6c881f7025a57c43e28e812b8a0b7c4a4841318822194b2b940490330ce40178819117f0ff40ab48198672094c5f18351196e217471d87a11b2207dc107812d2be21f147ca8e812b8a25442e9830105be214c86288bf02f9123618081b486a30d4465b8071878601c21a8c27b06c612341e38d9103ee04b43e68e81082651540aa8177109e21544328897124206b41a8881906f1094e19c82530e2e2f7c24683c7175e07f43b5876d29d1123621b964084a70ce41298429078e590448342538e761dac3b689331b1d01c68c48253075a0ffc3ce8363005e1c443dd827b077629d403884e9091a5e6a19cc3391207558c5f043398672240c483c73b2a290ce619c890391f2354442e8cb7069e180c70087a32f750ce619c88f9875a5a2a121c16504850ce647c88d90e761db4aab83391b1d23fe46b973304f61eec03b807907b20edc1dd843b262523e61e388b491c31cec71548d98e76353a46bc4e10ebe108246ac4fb084121c61ad800f10e222e608783ba916b5ccc13d87bb005e1c443fb8431205254c40ab97d127a6220c1db91e32eba15f43ea919507b2035c592809b2c4d22861a0968a90fb09ecb704871848622ca42ecbe31bc258ec65b48578e8e30f2423c111029521161ae83cd27cd21064ca853690731ff410380be902b0f3452341858c9e0612405c9030c4120060fe96028fff43643f547e58f461f263b695f084b3006c1da4247881617540f785b50b66096412380368ef30cec1a180d6891f123c3f74775a2723d6c8a0913d20860094899476f8196082a3b3c2030cf202240c78ed28e6f19dc06b473585fa43d2393c9e509211c0e3da86770e051c6e20481568d271a4c3f64713914a404a37cc43307a91bde21d8ba88deb10540fe91e511711b9e56e965316b509d613a945c8db345a491287f08253103c09446a9a6a25b02353c6f7070913d603787b72c8613d40ca469b885a1fdcaf68693ad8a1faa342c8e32af218ca250c3470941197e9a6819506d65ae22fdc20901ad01be336806e8bd75c642a6400380062f4a044c003011117960018c6e8bbb000c5ce45d980062e2a2e5c0030ecd0e9e00183a68b8b000c4df4537800614da2d2c0030df116760018ec28b33000c4f843a580060e922c9c0031c69162e00187c88b0b000c489457980061cd22b6c0030ad9153e0018578857b000c15e45018006177227ec003223513a600195068277000c09d44d980062282033c00300cd0626001818889af000cbbb44cd80064e92250c0032591126e00190ca8933000cb6d433d80060cf2248c0032f69121e00197c088e3000cbe4446580064ce2230c00309d1116e00188f888af000c546445180062a5a227c0032f051136001976e8847000cbb54417800616621eec0032ed10f66001976c87ab000c6d643d180064ac2121c00304850da60018368879f000c9d843c580063ec21e0c00325710e5e00194368723000ca06438d800650aa1c3c0032aa10e06001936e86fb000c9ca437780064d821a4c00325e90c6e001918281af000c06b43058006) (q (ReplayFast.packedGroup 6 0x1edca8d87eb0ffe19c4447894c8e371e6425d88d68b2700bc38887910e350ee63db802f0e22164c1dc471b896a0f62210c7b7005e1fdc21887ff0e360f1c064820d084125762728628929b0c5c155494b8ce2035a46bc02f0e22235a4a1c071127f07b4b774843867a0824203846e8d7b36943a28df289cb01c427286bd04aa210a35ec0710e221c0435e84e500e21c4438087e59de62182335c7e50cd5139630184e4926f0acc1d082ac915b1f744568e4292531edc1df82770ffd244e337869c92070954358421f8c9a1c4464786d5027a087a47fc88b157123e609e846091c31c0455c48d98e822ffa46bc3d110e122d632487fd238121f62ec863290e3143c73c9713140e153406580a890af1cec6f1484390c21cec8aa48358e2e1f9639d87471885139603884e504a213d6b38951289cb01c427287110e0213d438b87dd8e761d146df44f580e21c4438084f50d7b0eb455c44f580e21c4438086bd09ea321a35ec0710e221c04b388df28a27321c4308513195113963cc87110d5a09ec27297650d791eee12b8245006d1af6017871115325a0c12b80368d631c4436a413f8d5e1ac409f466b9c861d04622456d8ede1a7229cc13f0ad9087e38897a50f3200bc366878f0f12087a294c4cd0d9913d639f886089bb28343a08b84896b12d436643cf8daa12d41e744d7a38a5d7a25ec5a12fd5118e3a08c3c886b1d2c39e8c42884b1f144a988c312a224740fe92110d0e57c4222855b01da079c18087dc878718f43eb43bb803e02b21dac6b7204d073e0e780ad20250dce3dd83b7077209f488e43498f360b6426b432d892e46c2194c43b01ad0a5621a80d6848714a425e80a52c1d04fe0a3813e847f0d8ca9982950179087e2e285d482cb138438540d39aea1cf46bb409990861372038c0d300e2026438a871902ca180c6f241658e321c54b3884f481a7026403887190c060594069810a82cb1c4413d84e32a5213943de802f07860eec121832882171cf46f3409980e21c5438c810b09ea01c438c810b0e2a026470381550c1a3792085c0710e32059433580990c1a059408580710e3223e42e441658216026403887190a6a0cb2085c27b0f7602640388719005e042c1e3823f043e05945c3973310e108fe11f8bce843f042c03887190132087c0b2c02f047d042e04c80710e32042c5e7871902ca328429a83490c1a373a1a4c1350f8a57144e189490d861df4231410b813201c438c802f0e22042c5d9915f12a6230c1a48b8707860ed42098443064a23fc4cc43498e32087e0aa860d1785042e08581652aad042e04c807104f6183408541558b4204d43d1915f129223c410f410b8f461c64017915f1292251c44b81550e0a1bdc1be87bb005e1bdc1a483731a66374c2d3810a843f087cae24155a2be25244788424821749cc35e97ea813301c438c87150132381c3d1810b065a13d2085c0710e2a1c6404c8be900e21c5438c80991c0e38c4017810b0e363652085c0710e321c548af894911e2042c65d8539024605149018de4821701c438a871903fa457c4a8891d2e2a38844a988c31292225c8f48413021605546ab46a3a05215f4a984421886240a4a988469084215f418b80d689eb32ec1d6874b18890cb609686a2813301c438c80990f7600bc13d9733065a37e43d184f5078e1f344388d492f7a32ba27ac7a30e3236248af81f112a2254caf88853118611142098301076a0f0c657812d2b8a05f411c823714690cb603884f5065919ae65083ad0e9630ca196c719065913d604c819b0cd60f1c27a466b813218a403887190cd623e43d197331442289463c81f322be0dc413795f112a2254c329865d0cb632a448e88c315461a1c22288d70a4a03b4180852d254919ae3d1819b0e320dbc3358ef70d471b04ae2466b8f4607dc8af95f106e225444a9865b123a230c34391e106021d2c3a484808b93213464b44f58f9a22d2212c6bf2361087e36185c8813301c438c957f005e1c6c04c41558d8249ca04cc21f00e21c6413d87bb069255cc0b2955700e21c6401781551bf238cc6a487a322be1a8c1a789631292048c49f80990b4e38520aac0710e320554196c73d1c150ca613d802f0e2223fc157415583fa00bc3d1915f129225444a98897123a230cb8a91e90826055411995c524e6048c04c8d42843f01c438c816504f61eec0698ddb1b9e325c6b8915f069225244a98d33112e230c93991e90466104c0aa40d3ace2555a038c0d30c0e01c2069c0d31c02087c0388be3109a1f9209fc13f006d034e10f8071005e1c5c1948bdf1bfa1e8c19680d309ea32ccbde9516865b1c5c1948dfd00e21e8c10f8bdf1b1a07c4af8832d084a30f470c83ad0cd632ca3e4c1f10f9120661048421878e0d1c234432986521c44038821f0f761bdc13d88190e0a240c01784212aae0d6c1e183b7077620d447f8eeb021e26641579257070e287a210c7a3084120661b18437077e3bac0b483fb0062516a210d7bd11b1087e038802f0e36087c70085351b22108470e8819196e14e41e189f7024649e46f04819805e1c6c6c880710842387429a95ef0fcb18346f044218f6e108210fc21f0e2e37f43d18071084a38643358cb30a720f0c4fb812324f23772335c7171bfa1e8caf7860d1bb9109638b8d8d0f6e00bc210c66d2a36104c21d837322be) (ReplayFast.packedGroup 6 0x1f740aa84bf03ba087c38887e50497530c93a8123046649c43c786d083bb05140ee927104be092a1e2c60d02ab0f1435d83c500e205544b98cbc82ab0f140388cbd0f4a1f741e2815522b625244a988f1118613f40adcdc32d1609340ad44fd9b865a2cab9824d0dce2d6c09183250b9a57c435f81fd1c5905561e286bb0c0e13f41e2815512e709e4aab415580e2316c687815519f51146336845089fb34ac3ee44518e0a1fd4af4876109f90f162288711078a1c04b38915488a301c43888cf112e6325c93a823308a125ce388890384aa114638086bc878b0f1447f41218c921f5c0dc81c702da04821e2c7dd005e1c441b096fd08a10d863c8835f06c20f14b8042ed85da4fc247fd6710fc91f763ee84a90e220954380890311fe2aa2481c071159523fe3ee84a904aa23fc25f890291ff1f74388870122b6252447888ff0d7a125c4fe47ddaafe1f743068071197a1e944b989a12ac238ca4d0c7c512a2214c4a4886503e61d4cab98999a70210924b9c4a90fba101442ec7f71029215eb4583cd080a1e741268341108a4f9c5a582f0902b1dec6e147dd8fba12a41e684052d16093440a95ab00aa4c1a3eec4a900e25a2c205824d0e2b55ccabf81f1197a1e942e4812f0d77557c6f345c98f8a57c44a4832510ca596c17c44a98d76218439d86bb095218345c385c90c0e328235dc4a90c1a1aea13ac27505b11aee35d87150e2e59c442b47158d7659c46f287151bc2544c44386bc8edb36d439f8e228e131d8438446bb927e26d425480710c0e1b042a3cd0f1bc2088c70044a98d7612a438b854712e61db442e87dc92e71db4b5286ba8edb1aec254879b1b86192cb45876b23261db235dc4a90d763bc241ac7f7085a1a4235dc4a90e2e1aec39d88348d771aec25487192bb625ca35dc4a90e2e1aec3ee48359bc658ec5f346bb9b8607b455c44a98a8e1aec254883510bb12fc38886030c96576c8dd85531cf2143c4438812906b1aec25484bf11fd12a635d8711095220d48aa8700906b1f94254c6bb106a576c44384a8906b01c456594c30d7a04dc55446bbaaae266430180710d8224ca2a4c67313e64f82254c0710cd61c5c4d040198032233425445478d76217438887012bb6151c03889c9191e048c41a8549298645524e4c6bb10ba1c4438095db0a8e01c441a915513432ff44d0874116dd2686a898741026e530c607485d8a8e2ae235dd68b0a8f21742a386ba90bb268442e49c3977e480c5e4485d8d7621742a3c88b0a8e561a42ecdc30d7621744d7c79b0c96464a499ce2d1c0232dc5f188091a1d21762bf885d0e3226bc6568c911702464449949bb83e61a1a4d7c71900e2270c38c9191298521762bf885d0d8232bc64b89af170d26d638c89738e7625ca360c0710d8126ce2b7857118c926be184893383e658ca35dc9af0c1a26cc44389af13661aec2bf876d8e321db439d8e2b1b1e24cc5f046bb8afe01c430189bb0972192caab957300e21f144a48951112e24748fe89b50e7a1aecb398d18936b38b4a678be2936726cc4d7c9b5135d271e98c938f251d270e6768c572c762e524dfc7a30f4a33d24ddc7a30f4a33ea4dac887133126ce6e184bf111526be6e184ff111526a61a68cc884eb0b1413a49a18b2a370a4cec5090561266603887bf2aae2d9c5ea86c18d821cf493a8d18932307b46e144af8c9a051412384c1095e09341ee498b8972154a4c3c149006e12bc0014983a65e4544178497d880200cc00f84990586035a4bcc4ed0bfd25de7a68dfe92e7377cb1d8be092cf1e844b34451805e1c4412a845092db1304257844c92d7218411b927524e6331a4b4c05b006d1a9e1af86a68d9f114436787912df9259e3d187a519ed087e262821e8497092c16c49638cda258a15bc86117fe31e415b8c6892c70fb4a8d49618d5a5ea24aec6ad2f522ae24a6c6e71b85250e3cc888c90e3229433686648e374554a5e46b1858e38cc6c48d0918760adc6a445d18f8a252447888970d5a1b34a5e84970466549a2c9c14d0009152668c8741181d1396a538ca88843034490142b7856e25da1dcc34d0f4a456cb1d92751386254c5f182330246230c3738dbc869304d45f64071877201c425f888b00e20ee43888349191e2ae21a4c071077218340178549048a095c1a484210d6210dc25f89030b26133409e84110f22139421d87b70f3217443eb87df24ee2ae4388871b102615ea358c02f00e20ee42a4824504ae0d2416c860d09ca12fc3db85930f221334bd6810f0baa001c3e787ff2d761fb22c9c071077212fcb4b43498d5a5ccc1a4454980e20ee425f86b08773250c3db8071005e25742a4825104ae09141dc843b10e22ae43fa87b70f3200bc2c9894508c25c6401988d7a30a1fa2438c66d011e18f42ec93790c650ee63db84e512ba1fd4a8d807112861ffc13b854904ae0914128868b07720a6c55c87990e22164c25d887087731edc9c283b88a932574038871111ae0f1c4b0843b086e2534aef888b005e1fd421d83050e2215224b0c0710e221c044ae87f512861edc3f587ff063a0c5c0648277055a01dc4a682f128960bca46bc02f12ba1fd4388894300e2235c21d8305086e10c44a6888b2bbe152628289370686035c33885490d2a082c4afc40f2735152634e902f0faa152417b494d80e21c4447048d78fea)))) (q (q (ReplayFast.packedGroup 6 0x56d20a3c9670f82252443281470e7a2f2457f8df50e76266211cc6a50eae1ba20a3c79b0c8a1cf40a340d18832218406884991761034620c886129861614091825f12ce02ec3e08949112e16cc93a823901a21a843df83d312a6230c4a3860d041e2f6c86684452cc6140c27c85070a1a107420d85a7000e431c8648eb11636134c9f5441984be259c05d87c1128e4734205824d1f8a05ac20c84632e9610d41078bdb1b0e401c46f96f50a06048c0038d7c88c7097c12684190816259c05d87c1128e473444f843517b6580c273812308c5139e0b1838514fe14dcb7a896d000e3502231c0bb11bd10d620581068833259c05d87c1129221945e68d7709ce13ac2098d392a46058c0bf81232b0618346fb40d184be259c05d87c1128e227c4a48897086a106406884628833259c3e089470d822f2c24c8c9e81a3097c4b380bb0f82252444b8947113e10d420c80bb04be259c3e08949112e251c44f84350d7e093439e8bdf0d6607c4068443597ce38e472b88610ca2093421a4709981a1d1c68c47038e82305a368c0bb0f82251c35f86c18e7a049e5a481271965118e39e8462816f095405b46bf8e7a37f2359cdfd124e3532355c949112e251c8fe9662824f49d409394c2827f4f0c3a8813e8d530954353c9e515724f0c09fc13f29bd194605d8e051b26249c0f880d11aa9173e09188de857f0afc5c645b99b565bd46d844198e7a363210dc40b1f8a10643698791043514e67c197a52f2e1b5426585388b672f8472b88608b0b04b45e64147979213ac0a38d3681a3034446f4451935a11421b0c72d06c115e6015897c8a9f1fd448940299e5e00a22a4c0ed150111363c38b4a83eb156c0fa41dd81d6113205bc0b703b90fe63c683f883bb26540ee45018f6a2d6225ac6af09690fae1f58b5e89fb0eac5a944b38b6612ca27bc5cf0af10a2e1e4828a89d3018ca05445bac9e116a1f4c3f107d1137e3d5907889331e9482c449581d23ea2008c1db002107d60ed81f4889b076c97144398ea2161220ccf830a9d061eb63849882bb298c6b741598f7e0f4c05d860d0f8e254448e8861189a314462a81fd2e2a314c2d8815924e212fcb1a4159a19a1f1c4a888530336048c0de81af083205f47ad909702b2057455597a1030d108e6948d4e878329c4354438d9a1a1d2c606425f84be5a940adccbd0e86056a12fc03f084602ec3e3895311860e341e094c324ea370cb45825f024608cc37395768847555c4308ef30e4625821e0c7231dde49d2093c049113e0d345498126871b00fc1c687bf07a6053405d87291fa22e1449f87bf07a60534ab48fd0871b00fc3df83d301761ca4306820f219a5a941a1cbdb0e7a0bde17b81f12c1a384a17bcbaf03fa2f6215fc1fd17250a4e0fe8b7e84eb5a545b6414788024b7209dc0bb1bb233bc0fe88de816f2654211403f8b7209343ce80b71d820d740b186ab028e13dc094813b007e0a4a0a3c5b9081609340a386a70d560d0c05b8163024621141ae83ad03da1e7413a8549057e0e34052805d05f20bdcb0787cf0e060f021c6c7b306ba3b040a585010222043ca919297087219dc1c643438142559215fc64109f909d605d87c7129223c438a87430e76270c4bb8dde828f16e412680b702c60d74760840b0f3a3f140a3827509d20a4e3d98794816f1ca405b41ef85f20bdc19d82d0816f07bc2dc824d0d5625c414982bf089a1ee427186b50e16435496d8343067602da149c971049a102c3ce8292889b16e435581ef08161e743df888d0c290fe63c9896315210a4e52393e716960a4c0948023260d0a4e205879d16960a4c22642bf849a55ec14492da850317bc3f441ef8b72102c1268fc50f3a1ecc355864b050212e40f78651028e13a435987931696113496d84df06860fe438682bf09291ace205824d1f8a192c1408651097207bc0a384e90f665f7a355c9910b73263cb4545498d6616e22a3c63d0c8e36ca29bcd871bee249c6a344fd8f66138c2db854889532eb46b343c5a61e19dc24843b9885a1ffa185c2070c925e74088901284d7151c65b4185892e061210bce3d1b2237841dc8cb682ab36446f0815528f6309c70e415583fa1a040bb865302be00a46e5947b1bd902ee38881550e2e0f1405d81550e3201c40adc73b1a19049e0938216817713f40aa8719017612a40ad87a50f8a1cec4a8876b1b865a2caab8e2b123a1a1c20780a729ee530a05dc6bf005e02ec0a284fd0a6e354c6e1415b8c1a02ee05d84fd02aa1c640ad4217913e057c5888399042e0c2c135887910061aac2d4881082b71cecaab82791bbd02ee05d84fd02aa1c641d381550e3213f436086d11c56456c4a8876b02b6247434381fd1b1d1b4639d81548d83055438c84fd0e7638ac5f0812f03e64eac9d040bb8f3a1afc32480ba8d7f1afc27e81550f4a1c64388873b17c21f2442b8d8e8d7f055448384fd82aa1c5c38883c5878a576ca5e825115710f1645688870cd50cbe3d9870884bf5a2c6e180a70f4a1f1493a968712a608cc09188c32b561b9cab94247849a5a2a115c7d105e1087e39f8d6482ab01c410f8cbd043e0f143ee81550c9a091c30195571b865a2c36094c30972103c053948f1c0238b409181d104560cbcbcc4247843e1f740aa864d005e05146e1968b0972091a10fc7dd02aa01c410f8acb005e) (q (ReplayFast.packedGroup 6 0x254448e8853129223c44548009001602dc303897127b61cec2e18e2d1aa2058c091815481a31cf405b85c30e76085a05bc029185600a405b80bb01a204ec39e824d08161e945df84eb03e234bc0a0c1630246172209dc0292b7d034605b824d081600a43ce95bf22b6254c461873d01a20e546eb40d183fa112419280d0816f02dc0148c2a816f02ec3d287c112a6230c4a48897005256fc39e8c912c8e4774119812323221b9c6d140298c06002600480b7005233e48af894911e204ec384817b19dd04ee0ad8029805205040ac80c782422ae2014c14102b2095405d803f12ce02dc3e089531186251c44f894911e222a4004840b0276087c6bb93db1a72058c091947b1be2088c1ae879d00523b8c3ef80c6844707ac5e6421f801202dc0a0803f0176259c3e08947113e056412a813b129223c40bdc32d111504ee205879d017635bc6e689271a62058c091813b11be07c41ca8bc082b35a2c05b959b001202dc0a0803f049a02ec4b387c102b205ec4a3889f1292249c3df861508161e7444688f12406048c0b18d4f0e92349a0bdd5851bbd05664a391cd129223c44b38d6f2e96364c6bb8d8f0d423d342d08bb10eba179c691865302c600a4091947b1af9050605b800910c2056405b886102f602ec3d287c11292225cb23823302821cb4470417b816e21840048159017605040f689670f82252444b80b710c21efc1e9800923ba02e493d4141816e00240a0838d10c202ec3d287c11292225c623815dae4e377a0a0c0b710c200240a08159ace233ba0a0c0bb016e1f1c4a988c31292225c4308009069a0574ae691dd0466048c4a6927a826705041c040d196b6368a05bc0d1016e04cc090815a82671cec48441218e5a095438040d1816e00240688c512ce233a2068c0b701a204844268dba82431efc1e98009017604cc3cc872d01721854324816d20862ae4aed8701128a12ec25a97b3054e39e436687bb22721e3c3c885df02421a348a04133816e056a068c0b700125b7205cc72d03da0944207888b2f2e5bec4c1831304fd02de05c80b7001204cc068815902f61cb412a87011572456c4a488f11f06222c1b084972e2e0f920bdc7a52d16102c126817b03f304bc0f5c1f10b9105ee5e787431791056605c81332b421cb412a87011572051e12a872d1f061b3a099c0b922b6252444b81332e4e5842099c0b90012034639d8dce817302e401f8147109a04cc068873b17d1034609980b7028e21348ad8947113e249c05c873b02b20342099c0b722b6251c0a3889f124e02e401f894911e21034068813304aa1cec2108d56826700fc09940d1828e168405c915b129223c405d94bf01a20d2c12a972f070905661ff8ba682671cec92f40d18f4a057c05b915b128e47342d085e72a221594034894f124a252447880bb04721ceca5f84d12c320d641ab80d103d607e40fe8805107e04cc48a947b0cc503460af915b12a2214c3d288df02f604cc068414781720024aaf872d1205034631d84e8817302e43df83d30012057c05d80d102da410a068d15b1292225cb93884d0e5a140c283873b170e09ac3a48c47291e321a05cc7bf07a602ec05c872901a102e605b80090176456c4a3889f1292225c39d8927192e3794699834d23ba52fc09183090b3e169c2018dd32e7a190c05c40b7816e049e39d8cd881a305b40af9042816f02dcab3873b0e5a0954380821e816f02ec00487bf07a602dc0b6904302be359c13c8c70816f1cb4ac8873d1ada088c63b40098012097c4b380bb0f82254c46180d1097e183444580b714aa295c5288cd719f2341c60681fd04de206c6808425000e23e45cb40b781a212fc44587bf01761cb43068009024e02dc107841903e20afa05bc25f12ce02ec3e089490012034425f872d0c1a222c44b864d016e0b1c0ac91fd0e82302caf28c02824f1d0460240d182b6002606880090e5a12fc05b888b049610e45fa400981a2097c05d860d024e0024b2e8967081e2bcc0a383c1097235821e0c64d0f821cf463b84af1b190026093860d01a2097c4b380bb0f82251c4a488971b1e364c1e082c7183a118c004896a87831a845588d7715665d2c6c3864d113e02ec3df840f028e0f041e9886120860d34b3185070a1a1bf41cc85ab0b52365c81f904b1d2d049e068825f12ce02ec3e0841d024e126436884630d4a1934211449988c60022093c41d0c1a0344326825f12ce1efc20783c115e6051c1e9849909ce02ec3e0873d128e049c35295572cc6140c27690430bb644e2273c4990c9a02ec3e089470e7a555c09384af8d4a1aaa24cc49909721cf4b3f449981761f0432686bf0d4a108e3559556883b1834068825f12ce02ec3e08953118625244548897083a0b1c231800910c2311cb238423187d0026420800888c712e46114435882a1dca20ec60d01a2097c4b380bb0f82254c4618949112e103c579814710c2106eb2391dd0466048c4a64147881e12ba068c0bb01a212fc445860d028e106c38187410e0e30645b4880917e5106e3df872d0c1a083c25f87070daa0f4c11990cd24ea0a4e0f88292883343348ba83d2828f02ec068872d0f7e183410784bf11162f6c86686a907a50346b4584190176097c06881470c1a1cec49944198e7a03420a3d567049a259c0a3873d0f82251c44f89270c1a0bdc46f812302c6) (ReplayFast.packedGroup 6 0x9a212dcdfb03e62f42126c3170ec5092e48b96f4849344ec88486e1228508e6321939a8447537c3a884c50c965e24b0780570006092405480cb01ea14ac8dd421b8f6e18f410d866d011e07242bb852504d2087e0198192843710dc18c42178f6e023a068c5b101a2121431c41fb86c62c541ec41f98972001a0f6c3210fd507ae73c854a834f060c213418598261d1c6ac4163a9be1314124825d00050576a3d94a7024606120acc7f510e1055639d88d8828f47d45b295828283169cb31413fae8212a209dc66d2bd1049e262800681a316c4bbc835281732ccc9c089aa816f050c09e84cc807f1e2ca8d4029a91e113c787400981761efc0048029007e335c3e389531186346405c8b9703e2206c2248c0d064a002c05b812707a6346466b80bb0f8e254c46181f1103630340f68d130f420944005815501a233ba093c1ed04a20bc48a8872d055502e6014803f1a3202e40ad81472d5d02e6014803f1a3202e4b57403f80525ac401f813b005200240058141049a02dc093873b0e7e2e6429a8ce503e204fc2e4812f19e1050601f8009001602dc128813b0052049c39d8c5b173214d409681ea807f00fc01496b0807f00a409d80090176002c0a0803f049a02dc09387c712a224740aa81590e76342468a8cf103fa1e840684159857e2e4c5cc8981110e2e3a0aac24d04350506014814103da056a0a0c0bb0276002400580290f8e252444b8141024e1cec62d8b991a12345409681fd0f4217220a0c23304a21cf45ca8c2518ad04ee01496b1005204ec0a3815a827700a4b5880b98f7e0f4c05c80b782b600a600480bb0f4a02dc3e0894912a6225c4618155027600a40a08861007e056494789c70cde1fd42b8876f0d3a191c55c415982ba02ec3d287c112a6230c4a488f117b6069c0ac859f0b8e058c40d881716d9058e0978bea82bb16bc30081598f3a02ec3d287c112a6230c4a8891d17b6580c222841302c6206c0ae8b6d02b230e20b1c79d1c6607ec5f58159a3ea0d74a9786532c2e470c9ba414184ea47740ac881b24f618045ed40298276055405b80bb0f4a1f044a988c3129222a4004800b042e1e7401f824d0052050410f93db03f2058c5d28d312b764b743a2854682c702ec3d287c112a6230c0b1800b138e4c644a180cb082602ac221832504b507e66f381f917d5087e10f876f138d087e94789c70cde1fd42b8869d0c8e370a0a0c7a517b60504b018223043e2e940688d30843f02ec3d287c112a6230c0b18449088a0c94209821f04b5088eb0195a901761e943e089531186058c2248445064a104c17c821faa460154423421b8e5a14e20a0cbdb0f4a07ec0a08bea842f002409d80b701761e943e08949112e21848ee860324f5056672b8bea8277055405b800902b204ec01f968b04aa085c05d87a50f82254c46182c703f6057420a87470ee630e20fdcd59100238ca0d3cc2d1bce5c7c6ec415d98265c7c6a3413b82b2055405b80bb0f4a1f044a988c3129222a444b800910c2591c301813b2c9234a40ae81a7043e088a0d3c2c72ce234c20acc159028e0564126803f0012055405b8217049a002c05d87a50f82254c46189491152370c5ad93db064a069cb648d46834f09345ad833b12e204a432780a70f3a0d741ed9785058a00dc3da848907a2523a0acc7bf07a602e405d87a5016e1f044a4889702aa21844a988c30835055605b8d972d3a02dc05d87a50f82252444b81551762395c4308d9711e255d40ac8d6f025e21442e64159849a365c09f87451ac5055605b8d972d3a02dc6cb81550e86051c6c74155801202dc6cb80bb0f4a1f044a4889710c205546c7874523ba09e46b18123279a35ba0aac0b7274d04eeb938c2c81a304bc2e440b78f4a002405d80d10f8225244328159016e04ec3d2873b0e82544c55c8b6f2b7607c40978c37034e19040fd413b82b2055205bc0b7027609543538159801202dc09d80bb0f4a1f044a488f102b2002c068821b0e761cb412a958922ea1e4424b83e5024617340f58bc28437056405b80bb0f4a04ec06887c1129223c439691750e76125c5d989fd1ae1056605b813b12e2002400582550436132c25b85d307b904ee06880b70012056405d87a50f82252444b813b01761e943e08949112e1cec3a0873f04722ffa0acc15901761e943e08949112e034405b800904a2002c125873b0f4a0c248ee81eb170d092e05d80b701a2056400482510e76180400587a50f82252444b873f04722e1c1498ef30b92048c9e64239a3ba048c9e6812d1771056605d87a50f82252444b80d10e7631e477b91dc81a3002405b815901a200fc0a38255042e1cec16380bb0d621d0421a8c14842f1ed43249319251e1fd43378217138d087e2e0964682771d04a89873b2e4e2ffa068c0d10f4a02dc09d872312ba544c39d85d10e3504ee068815901761e943e089531186252444b80090276544c10f82238c924c6494789c7082615c4afa854e843f0b1c39d9727056d04ee06880b700121804163813b1571056605b8159028e055210bc5710cca153c22f918882b303440aac73b0e82307a09dc5af0f321d449e684c7098a04f4ad784cd06da585a068c7bf07a602e405bd68b0e7a559c00480b70c0e456c4a88853129221943d282f70ea61cec5f189991c5902de068824d0e7a559c8ad89531186))) (q (ReplayFast.packedGroup 6 0x55c46e380fd05e91f7606388608f9318bc4b247b98ba65e423abc0212081145e3ab85168f531d942c4418b9a3a062c68744dba60a136c89a86e521f91e863da95e68f3b10243cc87f722d51dd609a955d046916be47888970b5d1d9e09681f32f891bde38286f701ad1c5e3ca8227844e20922b2c5650e2d0e0e1c197908ebf1f54ae342cf858e0b3a130c225018e09823a9c7fd10fd1d2629d917b04c51c6e064843c8e33037c341471781ca0bfc7f747158aae14bc4ab404d81da487495282d30a5a0132211c2ef08451c4e543962c8e1f0cc40a483d91171078e0f185ac8e1b22141fa47098f6e10c427346d185660f1c3684707a9be0fd2346c03102d10ace15983c70d19130e282800285670acc30a86a309420f1c3db84312052139c13b8acf09861f54351846906ee0e044c58c228e0743fc2b29104880b1014b2546fd8f1e566416c46e98c825812355c7bd0d550f3e3cb87f322dd015e054801f00ae0f3a373c7f90f611b762218dc68db730043a38cbe8da31edca9884310d461184447975c8d9f015cb37405f84c2017cb3d41cda44250c40e646c588025a8a360d1c903591afea289282870b12e4a47975b0afe0e12359c40709851ac62f692fe8d570d9cbd7428b86c610a41fe828a8d530cc425946a783620bd2350c6a30cf240a234ed7612da90eb60a183ac8af3015c10843858a22486214ac2950af10a4e325838505250e0e1ad933307051a3626187d304b31ff41eb84310d46206412c80d68ca3016c130464d858a4b12221c7b70885147632397b10a3a035a322c03106ca09ccbbe463b8c9e028cace45ff8bf200222fdd285155517e6063818a8bef165c907418b8176062a2eec5b1077719d4bdc41efac1222920c5c1ef0776193c0c5879b2326311a1bfc2bd06fd16ae33a875f21e5062e0f783bb0b56311c204864f2e7e029c1a095ab1f7e08cc1278241056a1f1c4a4873d10c21c3c09181d102fe17740c5871f07a200a22eec8a90e7a21843879389026a34c22edc0d707a25b7a2d5c1ef0776193c62380a7040e1024bc995aa87771ae46e1436ba6a2059c1b58e88839f0eec0e741ef801202ec063873d0b5607bc4d788610d721d0c2e4d57f2c76379a0f7c5c90b761d2c2d587f70f36192c88b87432cbe07bc5368c0e8ba32db42638c2c8b9316ec3a58743185e131c5b745bb8e861d2c5ff45ab8d72031c2d545b3806606522d5cc830e920f3411985ab0e3249d467245ab8b56320a0f7c34f1351002e0058410815702ac0f745af826e0de436291f88b571f1c4a488970e921d0c2d543cd87ea370a12cc4310f6e16bc1e38277079a09622d7c3c704f6220cbae81688b57339472b8bb8867f0d1c19f8b4301ad16a63fe8b430bf611ba068c63f01a101ae010806a86e70d9c1b9458b8afa1d9a27bc13d09ed090e06288428047008c121458581d6448a035c02d00d50ba60cd82e88a170754285456f843e58b22a8c7b50cee579a0e9cd3b03a5153ea3b973e8a8f58fcaf342d18d46101c798926f05860cf416882f886a32b24324835101ad14e6b388dde8a6f0c8c2374527ac362a1a043c087011618da275c4032d410ffe227887c87eb0ffc275433986c60ce41fa44eb818e13aa055c055015514063a28d9c896f1af43f284c7096e2aa205bc78f016e49c2275c8ff0d790eee45283bb0615073e10386490812073a273d75d2da9139633990288617081c324830b0e250f361e387890f2210c41e687fe898710c43db858a8963130c2588456872b103c1ca44cd818e2fd2265c4e5192d131e09b90312ba21f02260c6732c7912de39d8745176d0d5e617913716dd0b463fb842d08de463c1c040ab86ae02ac06482d0895f2df419d44a9ad621c2224cc6eb267e143a231c3d10aa5091e3db91e3048e0efa22fc79504620b62221c68b082e10eca8d44358ae215bc3f744259eaa1dd20b2c75f02c9108e2fb940085db015c1764191a8a60642210c7f708665f4220ec7b50b6e19cc95787ed06461d8c28085772705106e09181268447088c67e87a71a2d088e3d487ab1c11049e0938222883351eca8943df8c9e0f7a063d71b018d103620b9180824316dcb0b40c78242031caac440b950e154213fd3370fdd0486090827e880b55bc3b143ff897e55f21bfc5770fd109fe6e180c706fe37120f6c27f0fb607b21f2d169244a1faa1eec503000d0eb62608006848f16ec2fc92670fd9031e12380c7075a0022063c0c72d150f6eb078055042202a42a580cb2bd50f363db843b04ee0eda1c2c2110a950bde18c866d042e18f421d93790391026617b80992cbe07dc1c243c18972256a036c1fd00d90e3e0049558871b346c39d8d1c86270e3c60842bf86260afc74543858e961d0c61d436d801237121b0c023006a022c2ee852686af578417842b38e5e3e1212ac5050a060ac2123c2b304aa091a159c357079a10148c48361056631d415542b38a1a0aca1b0c3cd1e823e041b0968a85670f347a088b31f020d84202835705660aa4394915128c50d662b8944886af0f347a08f8106c2228219dc4f90bfd0cb685b816f1f710c4e642817502e63dea172d0db1dd205cc82842bfafe23a8215bc26b08d10a4e325855084f34fac2d680db1eb109d613a86dd0dc244ea13ad0ff0db64422012c2d7004909ae064820c84d30b94ad3425f8c7a) (q (ReplayFast.packedGroup 6 0x440c882867d21560e047a180272202045c06480cb01ea440c33e90ab07023d0c07e90f910e2032406580f5220619f485583811e8603dc76380758bf624c2013c0f5220619f485580fd21f2032406583811e8603dc763855b08fa14cc0138c7b105a20a492788c508f6195428a4027819221c2009d105004e43fc0098f4300ea42ac07b817982d6215c880416b81ee3b1c01d80f52206156c9de811781ea440c065852d0a7605aa03ac07d00d203d4881855b01b2032c03a801111ca161c29685330a7605ac880407580ea03d4881855b016a3b1c07c90f906020bf487d90f5022e23a4473924f11ba20ac0bc910108fa14cc23d85fd0a2a177c840861720320fbc910417981ea440c06c80c902f2536c8738225270e435416983ef09e2025a0bcc52d0a76273424290fc822f03d488180d9019639942c38e7b0a5a14cc8838361220102d607a91030ab6036405a88e90a7a161a05ac07303d203d488180c51cca493c3fd817510323ecc08794310bae1ef42f68adf02f243f423a805d0ba617141c1407580d203d4881855b01b2442403a90f901fa03e48558ec7022e440423e85330b0e02d447488e7036a237428b4117a21201d487c80f91d8e03f4855806901ea440c08b822912aa239448681f50ff605d42eb883e845301d487c80fd2156076c07c8ec701ea440c2ad80d901961d543a490fd036a23a448785870cc614b430b8dc0836b493c2b38b190bae40640ba883e822f42ac0ed910900fa03d4881855b01b216149288765249e441c28184da80eb01f403480f52206156c06c80cb1cca0c0c3b485490b0a23a447388e521562084415891f036a268c07b852303ca43ec8408ec710ae406401d9101022e2104296853b02ce3bac87e83b1265a08a426c4013804e43fc034910501ea440c07980f121f242ac0099101010601d488483030ed2161203ad10101de3b1c07a9103220a0a9403a90fc854b156c020974480eb440407890ab03b603cc87c80ef1d8e03d488180cb019201d487a82fd054a203a03ac059220203cc0778ec701ea440c03a852305d61b2c13045239d8e3cec873407581ea440c06580c9103a233c1529248802703cc87c80f52206156c06c8013103a209c46788ed00ea161c2a484750a5a2734884401381e242ac0ed80f321f201a407a91030ab603640658e650026161c73d85490a5a441c884836121ea1a0c291924f00e90d8668189cd2a3e1bbc1b04523819611dc0b5d6b321f901d607a910301e643e42a491090ab603642c3852d1a0603c485581db01de3b1c0658e6509aa24d42eb85df0dae4064a8f90f515fa244433186172efe148c3ca80330f6e05aa009c0f1215603bc03480f52206156c06c88e911ca493c03a80111346004c3fd908109aa04862eb8eea80eb03cc87c80cb1cca0c0418190fb221201d42928d030fc60d8203ac0ef1d8e03d42a19102804f03d488191050ab601d40139101091621147a180ef01e63b1c87c83030242442447489cd1042150e2a186f0908b441403a8027220203d4881855b108a20cc476812121f203f407c90ab10a23b1a422d10500ea009c880848b018a211476380f901ee43e4855830305fa442487a89cd0a5a4684a6d94e30c82439c7d99277044a25a2422c027220203d4881855b108a43e407e90ab10a313bc0ba8fb2908b0484474871590422aaa278c19f210113be03984f0804f03d4881855b09de23a4473882111ba20ac01390f901e603f407c8f43215614cca718fb309e31fec2f99430804f03d4881830105fa43ec87a87151e86009c87e8aab09e23b1a013d50525f6185c30c819b004e420238ad0f501ea440c0778ec71e76439c17591ac8de30a1487e44ef81ea440c06c85870a6614bc7a190fd01e621f487c407581ea440c882855b00ea3d0c07780f301e23b1c87c86f11cf60484883910109de1c5487e46f19d8e018c07a91030ab6036447289a30ff6553c840412181ea440c06c85870a5a45dc07a91031cca152473d9109220e1bc468181211cf101d607a9103220a156c06c807d00ea406403281e5123e214203ac0f5220644142ad80d9019603240628845215603dc7378ec721f200ec03a93bd104e14ec47690fd10fb39ec277910690af3b1c01d80f52206156ca60484580fa03d488191050ab6215c422801090e30b4c16e82d721ce4e1c87a485781ea440c06c885191ca161c426c53b108f13b487e484580c601e4763471980ca406207dcfb301f64402358c0f52206032c29685332d6644021d9d4db053e439a07dc19b033e420408894ec81eb03ec763806301ea3d0c01d807d01fe42ac08090f9018a39943fd817510323ecca18810f0bae17cc2f890ff0e0644140ed83b3103a208446784950e324c1426a90fb21ea43f423a86b1045e017401b48438ff605d42f8883e89b73b1c85587fb02ea3ecca1885d70be6136c87f4841812a024c16b819b287243d241fd4311f652096a718fb2903342ac76387fb02ea48b47d948178f2e1fcc90641d183a20ad4afe481184a20fd2402cb5b11763efa005c7d1001619ccb32463b872202245c1453f86121cec5c243d1abee0f4429f888a87a312ecbad402987a218ec014480387a23c3a360c12d1cae07cc36048019c8a1cec72347dfa32217fc5e2451d8cda191c3fa87850fa61e0431a808f0fda0c8c28e84170142) (ReplayFast.packedGroup 6 0x19f42ad80d900fa06d42c388e711ca23ac415886f00b607740498001008a00ec00890e71d8e0a5c87c8327012d016e02e8fb3004e42ac02d819b033e045a02ec0f52206006c8828027215619f42ad80d90086068c07c90fd0d6249fc04940278036441400980cb01920e0407e8f4321f201747d9802710b6018c16982d701f643d484081e1045a0b240d0810925d5018e013882d0192032c1c08f4301ee3b1c01d805b01ea440c06c934718f6025487e91010a5a3702013c05d1f66032406583811e8603dc763801b220a004c9278171203204640b481790bae43fc013847b0181017602d801b220a2a7c84081e10026032406583811e8601f407b8ec7007603f487c80f52206006c882855b04f20c0417e90fb07d643d202dc61700c6017484080ab1e86067c0d090ab1f6603dc07e80b100b60aa2058c0130c2e018c02e908101563d0c0d08fb30226006c1a981508157006c00987930c2e017431a86410faa0d4c8408063033603c4855819d1f66044c05889eb06f60d741af80aa80bb018c0cd8013023a064c1b1805d1e8603bc078881880bb004c031819b023a064c1f890f501020fb487d8307003644140f380b51d8e03dc85581a300ba3eca05ac0f52206006c882855b00764faa031c0f52206006c882801301b204847a1807d016a42ac07b80fd1d8e43e4031803b0296009c87f816b02f240641009017210203ec0f1809121f6123441442018e2a216a0f1c0f71d8e004c1f681af03b305c47d9417982324a620b5c01b004e43fc882801303c207940f39081203243ec1d593fa829702d485580f702423d0c00d8179220903060b59100816b04847a180f52206006c882855b0026036433e80b521f6030480c80f9045243f207cc53b24fe4bea05ac01b220a03d4881867d03d204847a180130296077422090f901f23b1c3fd811902d217cc05a90fe8297006c88281db01ea440c33e855b10da2434331412181ea440c00d91050ab6004c06c80ef01e603c476390f92156018c33e81db00ea030487d844106020774436890d134619840909080818304641d5816680eb03c407787fa8037052c0ec80752156004c0778f430036067c0d190811f6626e402ec04f0181006e0f190fd01ea440c0778f430a7603e487c92fb106623b42f091090fce03e487c81d90026017403a90ab0f221e3473290fb08d211045d5801b09ce40640af8b8c83b3078c87e8075215603d4881819b03b242040a580f901de43e47a180470a764bec907883311da178488487e721f611a42208301151e48dc2ac81f589f643fa0ecc14b0336078c87e801300ba01d485581d90f221e3407a910301b2399407c80ef21f23d0c023853b25f603ec4178831106621bc44888ed0bc244243f390fb08820c0410083350b02006c38c924483c7078c2828ec683b307640eb90fb09fa40620f1c073029701d402e80130f221e34732801b0ff501d602e80130f221e3473280f71d8e01d487e801b203205c43478fb30ba6185428194b880eb032406583811e8603dc76380c5072e43e402e80130f221e34732801b203205c43478fb300ea0b4c16e82d721ce43d416791a480eb03d4881853b00e903ee00987910f1a1e4c0648e6505a60b5c0a5405d83c601742f790fe80bb017487e80ef1e86011c07a91030a76175c56f88d111ba20ac07d41e38bae017487e80f522063b1c2f782cd21fd017607a910300ba156427690fe8297329487a405d83c617c480c801300ba03dc11490aa80bb004c0648ec7023e05c47d9811300ba174c0a5814f04060d741ad843c82a3066c063815083c743ec06280cb0192098c855839721f20c040fa8f4301ee3b1c01d807d01b217c40f1901884c7004c2f89019045305bc7d980c702261ee20fac0ef01e23b1c0fa90aa836b03d429e910281f703bc7a180f72156538c7d980d9012603ec0cd819f0c2e045e2b490808027004c07a910301b2045c87f80690ab208a47a181b501f243e419290fd0a760d8487d850d220e1dc43ad88e9249e098c3f3827486c303dc85580f921f201f407a910301b20c040ec8495254a20a43b883b3220d0c9628281b584523d0c07a9103022e43fc2ac8013019603240628ec7064a42ac1cb90f906c206d41c183b78a0643f21c1c0f52206156406c8477155600ec40f8827119223b425387430b110d8600982291e8603d4881853b21fa031406580c9064a42ac1cb8254864b07a408f40fb81b2538c0498ae901f50a963a385888453004c07780f1023d07d62f881732031047e85588431d8d045e27c81171e8603bc07982b0822f3994065801309f2441c27690fd0bde03d488180d90a76045c87c80fd01f242ac76381f502c2442408f87e12e2505862ae87a8823f43f407a91030a760234883801301b2399499f86ff023e44042a685570b0e19ecb5f94b90fce185c31680bb076e42046d7970719ce142c0b0901883eb42ac473882b09de209208fc62b0aea45f4b5f4117802613b487e80f5220614ec0468e65019613e488385ef064a1dc427d8ec7020606d43478679023e157488091091cf218ac99f401381ea440c06580c9220a156c009867d215603dc1c080fd1d8e3d0c87c802721fe045c27c81b581ea440c06c910715561dc494f41178026009c87f80c9019603d488191050cfa42ac1c0884d1e85009e06480cb01ea))))) (q (q (q (ReplayFast.packedGroup 6 0x14b488281e100e5005e27d800f003242ac00b8fb30ac6486c0de84ed0afe0004732801b0a8a53e200dc5631272152a00bcec709da43f40738171203217cc0b48eeb0066420427c9107002e4c7473c9393220a440488486190a5e5414b9b8160802f00648558ec702e240642f9816d02d213e40078085000213841b983870561003e00b90fd003a003c80c80192156000473285051d8e05c47d9801b041606fc411401b9cca000400c90ab002e43f400e800f003640642828ec702e23ecc01785d300860a340134043803a00648558467001e40647328001002e43f400d85051d8e05c47d9802f03820832017c4552866082cba388228037406473297ed018e1edc3d785050f72076476340139cca4b92007c01721fa14147638013003242ac0078f43003a05a4015804502da005c87e80010a06441c038801b2202016c13a870b1002184c9a1869c803714cc00d4013802e211a007c5f31e860064855800f245a3ecc02193512102068400e8167005601142eb80e121fe01a400994b32201004e00c90ab245a3ecc0219351210206840b381050066007c0188001005e43ec0ef880d21ea0c44009836b0b32082a017c16700560c541c393430f6a1fd41bf400f8bae007400b90fd1e86006485587bd0d56012c7d98043001e066c0289107005e01c40318387268618242f990ff00a61ad4a598801220215dc13a406380a23d0c00b90fd003a012c007819b1f66010c35585d7077a0d940bc8053a20e00bc00090ff2966440422780531d8e0e6c13a805b862e15dc9894051802e0eda007cfb3003242ac0008e6511a6082c3048601001e2f14038910705321b7c1e6404b802e43f4063810f0f71007600b825521f9006e01d8f2d103e20ac0708093277a066c33d820c802f3d0c29d8047092e15fc00b801b0096014404591010a9a11e425280c70b8600ac00e8a01029e04d47d940519d8e14ec070801921560114142881f104e20ac47682a51261012e00b8ec71e86004646680108037005c76390f91e861c5429d882d11d224c4a6d85e105a60b5c873910912b243d200bcf430a76011c00d801d003e0144873850d220e1b0c02590f929b621d441680171f41012e0fa853b008e006485584cf08ee31642538275118e1194467910515be177c2eb81692031006e286910700363d0c14b90e70a76012c465950308ee07d2025c53b008e038441682e3012901162ae855b22121194882401ba20e031c7a1853b092e038400c90ab000243e4155877100364204022858911ce20ac97d819b041a1834ab683091f6501162bf8019215600042ac85570ab643fc880910509161f2449c855280371dc4017853b01c20064855800100363e1c2f0858d0b124404884867b0aaa156c0c4910521f60af4135831d03360aec87a401b8a76011c07088e911ce232c41592fb012a066c0d082d305ae3ecc87a814d04c2170c35c84aa8033006c7638045203205bc7d984fb0a0a013c28490ff21fa440c23b85590a1a031c075910700c6420408680191e86067c29d80f925f6016c28580750cfa20cc30d90f911da3e1a00cc045203205bc7d9801b1d8e013c28290fd0a12440c27d90ff08ee031c07580632102043403f850d0ab2075c032801900ea01cc025929c80eb006c763850521fa142488184fb21fe11dc075850d220e156414b90e72a06232c474876b0b11006688380010a5a02b4169804b052e50ec00c90e721ea127424f82191df5012e88390f905561dc402682eb0e69006614b943b21ce43d402586c304320062039c07f220e43e41558771009a162418082fd11ce43ec87a8859044a0bac97591be80c704440a4814f033606dc2e18f4300b714ec3ac404580363b1c022850d220d0116022801b1d8e016c02ec5092205016e0758eeb0bae553c2828f6f21fe43f4882870315be19f492788e91cf625542c390f90eca14bc884847f2201011600d8ec7210201147d9819d0212141487e805d0056142428684fb2206441c87f80eb0ab211dc039910500b6018a039d0ff00d2156400092f100e201cc18d808921f6203487a4073a1fe442413a93fd0eca4c52031c05d003e13ec87f80690a12440c2ac80eb0a1a441c08d8033005600c428290fd21023ecc084819d03aa01fc0f48e65220a19f407c8f4300c643ec0b683b125fe1b4403990f905561dc402682fd060643d488482eb238501ce000850d220e031c28290fd1f660a5c87386c300e64d4ca7a8885232101ce2869271266e120c3e786490f961852031c07f082645e440690f921ea0c4417395d508ae0b2202ec50521fa4a34882850909f6440c87f870302d2016e33e80eb0bae2b7c92788e92675011600d8ec7021e031c74e860302d1006e0f4807302ea1fec7d9810f2532006a013c0c70299006e03981e9023e1c0c87f81751f661fec08780e302d2175c06387b921fa01049219304802701f416490d505a64424048830f10ed00464138aaa80030314009878d004e42ac0008f4301de3b1c008819b02ea20647d9835b00aa1c3a008c01300023d0c0778ec701e643e407a9103003644142ad80272156076c008886f15fa43d41168075023203240ba88191f660d8c1ad8055059202740a4401180023d0c03a80f321f203bc00d9105004e42ac07a91030026077422090fb07562062000c01b220a009c85580f52206) (q (ReplayFast.packedGroup 6 0xcc054852500ea5a2c25d917c80eb1a64028c0511b8e014c037866d0c7a02ac497807504bd02ae0288dc700a619b403789ad0c7a126c3c58a910b2a01d2028cdc70cda1fd405588392a361fbc18b810100a1010669e815f199500ee01d80411eb902ae6e3800100a6166c3934053800219b4814806f0fea18f406a80cb0156371c2b58591086a15c402981c881571fd406580d50cda01bc31e8207039215dc1bf87ef0f02112a000c66d205201bc4d687f50c7a101c9cd80ad015602bc05a934f0c6602c42b585ab0aee15cc29096d10326054c6e387ef018e00c400f845313a61154bc087db2606183417980c1053e030c2fc919100020012061cbc500ca00060008e831fa60a1c7e540c1884a003c05bc0bb100102c605589ad016a02c2055c66d135a54dc0558433060902d6037863d0a3a464a058c63d0cda01bc05680af0c66087c29240af8b7e064a056c4070cda1fd431e8a910c6e151c2de9165139902ae3fa8839086a0cf2052c24b2e29025e3968438812b5c0cb7a4093a7860fd2048c7f7293102162d88635000e59f4ac540758ade4d12039c6d50d9a1abc3dd406988020be411580a5058a00da032cbc50b25018e097812d189d014e63281cf00a31e2c1a8404d81ba037c860404b817621840258c6900a2325c0298ca90b463bcc02d804d170e060c03187c3129222a448293770c3a1ccc398865307c21d74209962918b5018e0258c6900a632a40288c970a6a0f8c657405d87a22042025c86100c6012c44381548097014405d87c7129224140258c9700a632a42d185132425012e02e80bb001231e46578ef300b62e1c3db804d009501760aa840100c61e644468ef280a7018c029805d07e9014e029800910c21904031879923260552029c0bb10c21904031879900b62e1c0aa8053195e01343db9193009631e2029c86101761f1c02d815512a6230c32080630f3241a463c831900a64e32031d555196d01761288bf480a31f94aab805b00ba2184325879b02aa41a4028405d824e048c26280bb170e192c65786a903e61f1c49d89490ca62194b4981ad02fe02341a9960e80b31e8c05d91b92c2a15fc28891ba80a3014463c405383e22e1a028cb8703e2014465780530c0232843c587890f6e316c2ff8cb7098a5ea4a7a87110b9d014e0288caf0c02328429a8b87009a14b45108a250f8a57c44a48953120a230c222841306021fb4329866d1952169c8a6861d0d2e157c23e818303021dec634840117fe0554195883680a32e1c0fb8051087e01348af837112a6194c4618445082658a4004404d8a5a288451287cf0fea1fdc6578c7900b2014c1c480710f8e25244a8895310ca2474461804d170e07dc8fa86690d0e11240f383010ab603b441e80c3251222dc488882b084e017432a8ca90b62051c20d955680bb07dc333920b030604ac9bf82e101290136026805980b2016e430955707a2055202cc7f50fee31e4657852d144228945c381f700b232843d1915f06e257c44a889530cb6197448e88c3299e11140768301254901663e787f70fea32bc02c8b8718f216dc05d87c712922544432891d0612051a02ccc79170e07dc5108a25195200241c480710f8e19a44a4895112a62194478891d1186132ca6791f50892125c2bf855b01da19641808553107a023445b81a70351014e3fb800880a3180c650404d944e2184ae584c5016e5ada025c1f70cd21f1c209865712a1011602a8111036e0522021c5a302b900f601e873b0fb900f639d87430a7100be327840f014e07440944027886e0ce200ec01906f9006e332843b0fd90066336808f0646546a00bd2e91555004e1e287a0801f00043bf8248801b18340134001801e440c00c90ab00021a64106819b003242ac00791030d3200347a180171d8e00ec06d84ff21fa141c2798aab220e0ac487f881d103e11dc467882b27fa024c884852d06b100360079103001a1424763400d801e440c00e8541220214b400980192156006c0d89081037a3ecc08481c5033639940b890192482010c022844b2656441487d90f90ac2186418080e50019007600b800f2206141c00e82ed055d00760079103003242ac00d81bd1f66005c76384f321fe13fc87e84770a0e441c0b8901900264904022870303624204021803d00fe042404290f901ca13a42d691cf05f611c413a4013803242ac009801b801e440c00c90ab000220ea00bc05d001f003c00d80192156000434a820c801f007433d801b002e43fc2ac800f003242ac0008e65005e3b1c073804b243602bcb378fb30a5a007c02c81710b0e43f480c88e908ee05a492785d709a9012e7328001003242ac00d94f8805f53e4409401d8036006485580010419006e00b90ff0ab2003c00c90ab000206f40d881c51f66420400d8ec702e200f480c801d0426010c01740458be21c249784043803242ac000821303c2077c88290fb08624bc2017cec700fe3994225932b21f643e418093ea803b003c00c90ab0027070c0e280128037003c00c90ab0386071473292e5000200648558213001e006485581c5002e3994286932b220e42ac21f90ff0ab201a487c80ed0ee2006c8848275066e224c49580bb0e39006e87c81b1210201fc0e181c5037a1c443b8801b08b243ec0ef83010099006e15590f901da3ecc84081090336399423584232a1a) (ReplayFast.packedGroup 6 0x4ce20487f7047100fe3fb80c707fa10b447184c1161e04cc4d8818f07164ee41fb87eb011200fc46d4133945601fc03e929b27ba2bc200bc0c7002e04ac4db86e913fe1d14512412b818e04863a38a24802f1eb4063807f0106005c16981ff024204ac0998139029a04ec14595ed2c8a018c31386251f1504ee063808114623a9c27283c90e12459c7de41398f2e1fdc03d86050c7e445c3688a308267005c0ff812100fe0472095c12100fa1b02090c7ad0e963fd44cf40178f2e1fdc829801712de1ba408fc9890e8a26aa00bc07f002e18fcb02964513820476b118024802f01fc03e811d0356005c433411d826e272c3748abd0e8a2bb200bc8f3238e01ec8ee83750efa171c51f80171395046e063807b00fe01f459a800d03fe266c08d89d5002e5504525411b818e00340ff899b0f5a046c08e807f00fa5b6409b8b4f2b9e219a08ec0c7001a01fc040863f2c8a477c138411b846e3fd45934119954200045534117818e3172089c42b04d6525a086c42f056d037606e800c81ff029c6e140e99292225c074402d830e16cc1fb402b805a00ac07f41099c5624ec5f040e986f203f201bc03706d24d02071c0e301d23b62080c191086e1faa07fc0372d86052207ecef100c903ee32682c681f355646e283d1189103de3fb8347160d03d65ad968a81e7202469a96d880c7018c5c8813516e103ae22e868881cf1d1c5fc40e58e863272070c7b72a35037e61a82f281bb466413840db8d520f6a062c37510c1030e37a8d32818349cc13840b58e763892059c42d077202443f580c9007e0832058c0c707a502be20f91dc815b1e8cb0a40ab8ffa090a002c7510009023e32085dc80eb19041dd406f92ce088a035c03100d501960258cbe80a7197c0cb4051af66118a021c793048d00fe103858a806703544d94025825a5a4a00ec0710f8d0066128888707e9005e1e486b2801f23c44828042801b3bc4657400b9de2012a002c64b02c50006306801d018e14fc4d6800d000219b43fa803300121bdc01286dd01ee1c1409d8761070258ac1c4807100321a44002800b1522003c912827b0e52005a007c00d0e0a04ec3b089ad004a1b741c087b31dae0a9c2ec84ed0a061ad2005c033000219b43fa800d001201c43e38949112e248c063801d135a009436e870502761d841c086f7001e58ac58a863d0392110c1fc80190f6618c49a79571276a5a2c28e82f505e61bb43ca86eb267e002c11984970d3e072c1bc86c7193900ce0068613004a576caac4025803a184c000821b06d9007600689ad08a204ec3b08304803318f43369277018e003409d80190f72009401983f902920534027879b0b62007424c4033804a006400687b308a200743c287930b2a1c4a012c0190c7a19b493b80c7001a1ecc0008aa30c6e05340c78158803b031c006813b0ec219b43fa87b3000226b433284172e7a007200cc00d02761d8433687f5135a58ac18280c70cda00346e3845126920d4c0a6400f81fa04046e3400d8cda003c0068dc7004a1012007c00d1b8e26b400787b700320c12007c033001e0c840068dc7004a1d8a019c00d1b8e141c007800d1b8e26b403380c700020f4c006899d1b8d003e336964b018e085c00083d30fea1fbc047878b251e18f43198e79001a371c4d6800910020c14283831f001d0096336863d0ad615c4132401d866258b2006c9ad0cda1fd431e8025001a08140d78a910c6e1e2c00c837f003900360068025804a085c33687f50f6e26b431e8033003a15dc31b863303661e14a4940179f823ee400b8e8a8067009433687f52c560bda012c025006619b4b008001071d00ce01980010cda18f401f80c90196036410280ff01ee03c438d963102ce10140008763011e1e2c54893f5251e18f4336808f0f1618cc73c92e70002031c1e9867b0c2e277cbf4800900ca2f1403e8fcd1f7a3f0c7b68fcf1f963f4c2ae82fd03ca02ca01fc001135a19b40288189064615dc01f843c80a30004047878b1522082c0d987f5157e023a019c001135a03f40199433070e0144047838b04150146000866d0aee00feaa5820a806703f433687f50c7a546c3f7878b062e18cc2bb803e804b000433687f50c7a009407e803327361004a1987ef062e257c3b7803e80674c5c13f40258f32000433687f50c7a009431b86330f161fb433283e70785009633680332c9600043fa87ef011e1e2c548800910024a3c73c80c707a6014401280f70bca0c7c396800e804b000433687f50066023c3c58a9100a2014c34c802480a706c409940258cda00cc3fa8001011e1e2c5488051004a5ad4003405181aa1dbc0c7848e804b000433680332c96031c1e987f50fde023c3c58a9127ea002494793f91cf200940c7848f01aa2a94acb40258ede2f140328aa51f9a3ef47e18f6d1f9e3f2c0128fc8806715dc0198762807f26b433685e5031200fc5484033aa3e15dc3fa863d00320c8c3c5878d152201444af83f3032600cc443852480a315dc06480190f162a4400087890f1a0c84a8f80510a4a00cc029818f0415014e3cc87f5032606cca494051818e00044d6866d0c7a147c4a181b3082258c402980511ec21eec36940538d9e04e43694051935a19b431e917d09920ffc12291ae800326b4336863d00de00040298051040e121c10481c92a361e2c5488193003e))) (q (ReplayFast.packedGroup 6 0x2d5c3a089e3058a04cc119825d000a26ac45a818f08ae1abcb7f86a0800b01fc03e8b4f06f22bb40918005024104ce1fe801507ea0f443a982d082572a1406389491152551c025801482331a9439c410180fe020c080401782b2005c08c411f920a047c58d86410275047e03f808326ee18842d38ae70c062c1208cc73b002a17e459d81190e761f744a4886500fe01f43a2811b134a2d3c0d5812315ce0014563411b87a22b1a08cc73b0e8e2772080ca0526ee284200bc01702b100fe01f8860802f031c39d8861129222a4aa38016807f551c53e401794fa01ec45f4015802e00540808160802b040408c8015018e26da00ac1190272040401f8015002e01f41b7811b13aa07dc107812d0d8226f41e5807f00fa3cdc83880451f29046e08c8101007e005430786090266272a08cc747018e289409c81f1023201fc03e812d034a219c43491c711820de459982df2d9104660958139007e01fc03e81f1025a1d1c3a581a510ce471c72b8a5b0dce2d02080c03f002a020c08c80c70fe604dc08086050236265c4cd89751326453c48588b12a8e25fc200877b023d046e01f81010c0a04dc3f980c70232005c08d814716262a849c08863114e551c53984010ef62b043a28b20828f005c09b803f0202181403f807d028e2a9c54d86550b4e07cc88c4147826e00fc080860500fe020c03e814b15f6169c0a3414b80fe020c9c081f710c621a48ea88c10f06187a08dc07f010601f450889f9001a282c0fb85a71015040609b80c70232005400b807f010601f40808a1113f225d4006814b0b4607dc4054101826e00fc3f987ad018e04643cb8015002e01fc041807d0102046c107814d029e2b6cb6c8a95270207dc360812d0ece218c4058f7d1f223e7451f8a6b23aa167c1f497190201053eb0f8b130eea2a8208dc119002a046c4cb4137807e183c01f807f0106053c4338863238e4754453813726ee18842d3860915ad04de01f80c7023200544cb8a1115b6551c09b8a7323ba100452283cb1111053e0638119002a01fc03e8151029e265c5088b4f15b5054600a801700fe01f44c289f9169e2a520a7c01500fe01f40a781f10351053e06389750237046c4c6414783e2202a09cc0150271047658d873b1641046608c803f002a005c063800112ea27e408e800c8233046401f801700fe01f40a381510fe6053c532840125362a545a7813719e5053e0a3814f007e04769c081f710d621a449088c1088a104c08e414f82a2051c03f807d02a6226c434814f0355054e0a791dc82a3046401f879700021fcc0a98271149610040a8939882a700fc3f987ad028e04643cb801702a618fc9cc8a652702219411a4153807e1fcc3d68119002e054c532877514d5054e01f87f30f2e10049cc864102a228ec3a28a5a828f046401f801512fe1fcc200929b028d0546b5186272c55051e00b8015130a00044cd803f0fe61eb43ba898c827358944d24119802a046409c80c712ea551c4548001133600fc3f987ad046904e609c80c7000200340a3814f8002031c096800c8273046401f807f01024e0443188a707c2104c09c414b818e281209cd38110d6248408ec5312c01046630b8015002e01fc08c8985018e04744fc41218e7e2b3200ac03f002e048400a40ef826a5b6200ac01502720b1a00ac13900f61eb43f9814b2da2053c00a96012c9655bc1f280ef0e360622077c07b01ae01fc0408a9d21120e0407783a317ad00560a7814b2da204e43f987ad0f2e01fc0408151002a42b4845815302b905864e28747156d0576063852700fe020454e807b2dda178c04f906d01ae0c5c843844102b32adc39d8ab082a70f2c8444015829e04e40a58151153a5b443d680c70f2e01ec00a86732da62c2c8c2809f0652586a00ac07f0102053c09c814b02a22a7400a90910fce4254b6887ad00f619e432181530926027c06b8315210e1da40aac9e30e822d5a0a9cb6b0f2e01fc040879502a60e748444153810201fc84a86f320fe1c945a48e790dca42320a8c7f30f5a0f920a7c7f30f5a04e41f2814b029e5b440a8862f03dd054603e80812c0255bc21e83cb1e95052e09c87f30f5a01fc041808102960f94847414b8272052c0a7c7f30f2e06e40dd87d682971fcc3d6808300fa02041f28f5082730f3c09c413b8e8a2b1a09cc1390e8a1cfc5ab4139959a1cec5634121afa6005c06387f90c1e1824a098403024204e45024121827604844db413b826a051c4e08747150904e603f8081152a2b5c4e58a6b2a8e477c455823711462b8c49387b1147d005e00b8613007d04ce03f807d12de4f744e840178266005c01f80c70276052c0a781510c22182c09c4151921622c4aa380830c22182c5358ad70516025451f414f8c2228120a5d3af023604bc4ba8409029627fc32793e48297020c03f91d71436182c4038a0b012a27ba09dc13b0c162bda0a3d3c12a8d04ee508813b0c222b6a09dd47128e623dc539889d05165c9c522413980fe020c9bb914f15ad04ce00b8b351626182c57d85a700fe020c0638621001a242c458954704e20a2c52587ad2bda194cb36411b826a4eba01fcb630e762d7200bc07f00fa031c08d8017145600fc5459547115e21a409989b1169e06ac5788123000e04e43cd863f232627a209cc74b168e1d342628ad2826704cc5a3873d16b9) (q (ReplayFast.packedGroup 6 0x1c09191b501b903463fb8675018e102408982030922035c0f4833f0ca6000424b814716b6052c0688643269206c417982c101020f7406f414b8d020034a5796d8828f190c0a395b90fd5051e12782410bb2190c33a8089100a5acc35386388227190c2a74087881202fc23689a7094101d6059811300ea03a46e140758fee19048c980870f0a1e0403a86350fda579c248834527fe2014ab8411381d25a2a059c7f707fa10b405981132a7a1fbc18e9387079a190434241138002130405d80e9085a25ec1fe81570bf226fc3fb80c70ca619d425094970f8207a44a48897022502ce05d842d0fee0d04a4b81e912f60ff40ab85f90002130407480c7137e1f044a4889701661fbc3298113a536051a059c42d0fee0d04a4b897b07fa055c47184c101d20004063814b0166053c9dc8113231e1d8a0a7c5f9137e1f044a4889703d2194c0a340b3898200043fb863f0d0a1f84059414b81d2031c21687f712f60ff40ab85f9000213044df87c11292225c1a0949703d220d43298815028f46d400696d92e4e341209fc0c7026d04ae3df89670f8225244a38897027e125c09b951301fa19ac0a38233174604aa0a3c7410e760d5cb58412b830a04ac618413f8f822524478813b8f7e544c07e813b2fee1d04b4d413b8f7e544c07e97f70ba21cec5b741378f7e03f493a84a881d31fdc3cc9053026e03a400087bf0c2a139426086730b6e04ec26087f70d5a107209dc13b0f6a1e6406386cd0f2a089c4bc413b8f6a1e6406386c90e2e0cea09ccb77025e31f209bc3f509761e641fa86410fee445c07487bf0f3a1b54369878f0f12000430a8673095d03a63df80c7097e1c3405d800704661f1c09180e882673aac0cf8e7682571e9c25e40c181820032090c1f303061afa08fcee11ae104763d5815f113e473458896f90bcd046e32a9704823316ec5fd87470095041e13d8eeb28a904063a28c7e81f73c8c4eb4005800a16b2071c005251101ee39086ad2c6e13b47a44043808630dc3b688871639010e61b8043003201ea03ec7f50f3201f41fa87910f121abc4a2971911ad038615184010fea1edc21b962b0672217c338888e817b032406583d480f71d0c03d40b98f1a1ddc53c87b3085a1d8cb8440b587520f3203dc73b1c35010e02180b4809b1edc1b184372f5a256427595d707f5010e30887f30f5a031ca9c860b2c72010c09f8c731ae635a46689675069a51e44778653113e2404b0040438c26010c03d87f32c72182c02696d91bd634d467f404d8f5a010c03d87f30eea013203dc0c70e86329a021c7ad0c261fccb1c860b02da54e40638043193632340068c5302be07f437a8c632d3201ec0a6820f05aa3d8a03dc00d14265aa405e8c810962160c209806c80871eb430987f30c1654e40638043017201ec3f987ad0eea51cc6f540b984e21dd469640438c2658e430595392d3202e409180e12d5202f4bab84b1082604d402196d881c30ba403180e11a6a2f1a05cc0b901c2038c24b888b186d038eb35873b069a3402070cceb177603cc6e440b9ad521d1405c4043808601b205ec88b058d02e66d48cdd1a6a367a042c2d3238642ec86e90bd05ae340c2a08f38810700c4117822d0bea05a2040c077098501fe93a8c0680fb56941fa407b8e5e28b46b4861319d610540638c8d069e5b640fe8899088a08cc45e889711520dd497e82b505b630a41748bbb0252367c3a28dd2809b1d0c6e84043adb2367c2c18dd2807f10b43f78067012100b60cb8195003e00b2012c26b06ed005e071804d1e7d005626286d50d9a10e425a808507b50016002873d16ae1d0c002c015000a10fc004807f0102031c00b8949115200942098437007e1cec1f08a84804b010c0128b49002e252449688a910ca031c00a8005087e0024041803f0e7601ec3a787410e7e217c4f18acd0fea01f2041c0430f32005c4a489051152219400280830e8e1cec4ee8401023e4b7459793810e8a046c4d24083818e00145ab87410242278c200873f020e2b3403ec3d1017101ee04180810231009600b8949004a010eb108b3a804b0054002843f001204ac0998363276a04dc012813906c61edcb5180bd13ea1f441df80430d19009600a8005087e00241b193b50b3e241403f8083004a194c31686230239009600a8005087e00241b193b500f624144548865018e0384012818f058e03ec37e812100fa0402012c00500fe02e439d8861134a0094597413986c65a8427583fb0fa24d343484133802a02ec002843f0012020c0408133276a5aac54c872304ae091486a9125142e424a09bc6ad04fa1c84197413382661c8c2264133802a001421f800906ce02ec03d8083010204cc1cf8a990e461eeca94848b224904ce00a80bb01021c8c890412b802a001421f8009087610dc09583a10d5a005405d808301021c849ef81652bbe50bc892412b802a02ec04087212bbe448203ec9051152219400a8005087e002403f808300fa551c39d8ae714fa4ddc5a794591636063c4d24121802a001421f800900fe020c03e8aed16ae28943a09377169e551c4f18b2113562a140c79458800b001400bc0150f8e02ec00a400582b2005cb0c80c70256252444b8865000a289452d8155002a01fc03e964723ba08cc09183f507a2537c4d58b4f15d900163cc807b06c649bcb218429144a) (ReplayFast.packedGroup 6 0xf52026c6492e7d00fe063801b09ea016c5fa401b80a61fd401680090026006c063803f10fe104421b87eb0002013403e4053801200744a480c7003600f408c804b2cbe1d2c2d78c2e80971efc025403f807e006c266403f818e006c1e68233007e00744a4889709ba0de201fc01b007e0f3200dc013018e0024038801b096e4c6421d866f0fea191c0308057082e15b44e3401b8032370c032802d00260024030805700ce1fd4425832101aa093400080530036146c064863b0ca610ec0218647018e065c00e8949120a01c41c484e7010e01d4282829b0a960bc428895eb16d61f4c993807f0f29021e3fa800900c2015c016801300ce212c1908053003610ec27380c901aa0934000863b0ca6010c32380c7003a2524482829d0a060bc42a587d30a225c64993807f8696225c089853f0e7a031203ac2ad05de39a472f8e6b10f6399a033c6470fea019c338856c80cf1fd4000876301ae21243f440658012110c030c6470b2a033a02bc7050fea088400086f7082e02849b4840c80a700243fa8001005a1004151843706c61b143ec87eb020e4362025c03d17a900fe119807e8067473444f834d0282057c1cc86e30bd100b63db802d0013004c004402d8f5a1e24019802d007e1cecb718e3e807f1d0c016c7ad1bd200b43d687b310021a94724402d8f5a3924016803f069a1eb43da879f0f121d0470695591896563c030403f8f5a1edc1c640338f5a3712016c7ad018e01941998789005a1cb4ac4402d8f5a031c36d4013805a006400940318f7e13d407e4013805a2ae401980310fee00fc00980c9019612ecaed872d00f21d8c140850e80272ae4016879d007e01d401889e50066004c3cc84bb2dc61cb43c880570bd500fe0168ab9006627943ce80310f3201d43fb803f002615c4393849b09761c34396873700ce15e42bd87d525ae03ac068403f8b2e2ae2019c033005a2ae43ce8075007e012c119813e8097031c0258086807f00c401687990fee10c403d803f00a5021e05d80c70256170409f405380ea1a82025c0930c961c1c26280da806700b455c879d006500fe3ff80cd04b100ce01887f7085a1facaf6879907fa01d40298a5c8063031c03a87b701761e7c3e0894911e21e240168137186e00c4119812301261062018c94911e202ec3db8789005a031c09b8ab904661e74a6f86d3092e04ea016d68b006600c42fc802d00ea1fdc063803f0176021c0f4820300965c2404887ed0d26194c04486031d3e2ca404e85a51f7d02760068e0f1b6e38ac1a496d8812301d4019802d0062021c06381e9017617e43df87f70121012e0168031006600fc04380c703d202ec2fc80750f7e1fdc02580918f021ed43e3916f128e25448e6891d04a602440c58e1d2dea3802048c9810b723382043c03f005a1fdc1a080be80971fb42be87ea807f00fc2168031286600b410184330812031c043839109220e04831804b2e7d021e0168031006600fc2169433009618a42a888051b85012e016840910b900fe01680ff005a01d4216803f068210b4219840920c648c417c403f8812074c8094033805a102403a87f71592081c02580332a6e19c419e80910df211ba019c02d0062012c1038ac900ea1fdc345803f017a021c3f680330935021e01687f70c921024adc404b984600b410380750fee012c04e87ef0ce2021a04ecac9086610b420b830b2a6e027c4a5404b8fee081c20480d11592105ca9b86710fce03dc06b4031803a254448e90290ca600b421884090fee2b3c1e3815708da0a349f480fa805b00b401886a32a6209343fb87b708621ffc02583c70219012e01887f700961edc21883d70ffe0334159404b818e17e405d80b2806300c4218802d8bf200b406380bb0fee5a2c20388152aae056c3d2925b0f82012c4a4873b112e319c5f097cd1bbd00c6b4584070f661fdc3f58691084200b403a8341168611bc09880f106ee049405a402d813a031c1fe842d2c9e055c2fc807514ba02ec016819500620b2c53c80b38c1a03a204ec3fd00ea1fdc04e87b50fb20ee404e963d0cee10b4b27833d07fa1fdc23780750f6a1f6439b80f1261e02cc05a81e901b2194c0638603029a5cec2e585d701761efc27180b92c161ca43e687c70bf21f7c4a881091fb63f7c7ee891d0d021cfca9240b9aa5a0a0c39496d6813b01d405c87b3013a1a6a05cc7f707fa10b403a8147079a040c3c68777058609a423795b901721a548c740b9885a0ff42d480b8828f1fdc1fe842d00ea040c1a0851908de463c05c4113874e3782081c7f70fb20ee2074c03d00972f8c02584c71bc1034618b853681671fdc216845a81571224205409d8e0a1084216964f0156035a03ac0e900ea51bcb4540758166027407487bf0fee031c03a8407159e4a6c3ef4075818e027403a80b3024619cc07487bf05661f7c0fc8c22816703a459e809d00ea19cc32980b301d2000406382b30bf226fc3e2894912a2225c48e80dd198a48445c0409d81d25a2c03a8673017603a406384090226055c2fc89bf0f82252444b8675067e190c32980b300021fdc06880bf08e61244517812301ba2be44df809d0536087408140d1818e1024089807503d219cc05d80e902ae17e44df87c112a224744a488f1112e194c059800101a2051c340800d2db204d406e414783d202ec3e08949112e)))) (q (q (ReplayFast.packedGroup 6 0x24003800b000a010c3a18d5d17de38dc0908e0c802300345c48c6b0242328a004c003001203e2005c0050016183400a81450021005625c864b09660052008c00b0c1a0044005864b09721834bd98005002e050c09e83c10a0e15ec163802908061c7c094951905e9005e25c864b006a0056b078011814e0b1a005c0030c1a002400580c7000612e4301800711163122002c003000a576c0104007997234447178e0310122f92002c4b90046222c3968097000a204c00f4005806212e401180971116221412b82930a22001ca3b872d00e6044408280c70c96005403296e30f1201ac35c800300122004047860d0c0605b42d886170b8614b4bc6805300a2165c01292e705f6009c3fb9117067e12440f681910fd6299c008825b0056134c268800505ca005c25188c901c500ae015904d1e3a142c7f5402b82e6057c0998b9a800b00fc269800502e63b24752850b1ce100165de8e911e2a40740238004802300448038ff3007e3ffa008c02b008241ac016803f05ca004479f402d810a0c4c868402b9d7a3adc01f8eac804f183400180b1127a0182008c03b0021008e00180218012556200fc4b9000e01542d894770a520194088850f0a824db200ec4b90a0e1b5200dcca317a21d9c69e40038c1a006c09180030c06192c25c97b3009a1b4400e8949112e219430880c7003e222c010808d008a008c02186c501ba03f41a1919904de06b45d040238006008402b801e804300c400f80c700061aa4301864b09725ecc1e0960f0b2e163c010859d0f6e0ca402e939900d208fc2008289004d00861e084b90c96163c2cb857f018e000c354960f003e013400d81230c065ecc368801d12a224744a48897052a49dc06e86531376352c5d9873b1761007e00f80210a0e0f02010c0310006192c25c97b3003e1cb439480c700361d5c02a89870f6e135a00fc01f0036031c00186a90c9612e4bd986030042019c02a88130422143c024968100c90086301864b09725ecc02680710da2000c107801b024600744a88853018e170c29683c109e600842308149013200e40be90db1e7e004487140218972192c00f801b06ce043c3db83bf04ee014200fc64b09725ecc011801f0782165c2c78328803f031c00184b90c96008400f801b022a1d5c409968d0422143c49b806500f6017a011c031018e000c25c864b0042007c00d81152f661d5c354872d0e52143428386510d6e0f0481383a52d1a0eba010c003018e006c3ab86030c9612e4bd986d108c2052432880770136015499b83c10a0e24da00dc0c700061aa4301864b09725ecc02680710da200744a488a90c1a001c2ea8127041e010cb07878b0f1e1e4c2da801b0a1a141c2a585110a56032c024915d29520a4414e83bf0826008416c80232d1500860108231015200dc15a802d015a1dcc069401b8c9612e42ea85b50006180cbd9804d00e21b44306820f003614240b482be8037192c25c85d50f16180cbd986d10006183410780070a964684287802b0c8a0202001c0970c1a180c32584b92f660134368801d129222a444b804f0c965ecc063800d003603740608271024608cc00385d5096600bc3c5878f0f26583c051800304e608c49128049077d006e0188363058e029c3db818d0035013e03a804f008501d60268603003a254448e84b92d16523c1c2857f2752034a033c79307b20154a7a40658972192c30184f303d5018625c90c50b8614b41e08f370a1213cc0238eb1218e0046008826c80bb015c1e085070b2e12e4029808f000e1edc32597b30c0650c42ed877904ee10ec06f91a5077d015e01884b91116001c3db864b2f66031c3018055014207ec1da943104f6515421d85da809f1edc25c85f70c965ecc3018007075a01242ed827708760efc3c8836507b212b428f84f309ed013625c804d11161844aac404d8c223122015c3cb0536221425c864b00565562024d43102d216d42ea402b806214b41e380710f6e00ac00385d50966142427d850d0f1e1e4c03b82a1051e152c0458b6b0a560b6422f80d50aaa0854041805d0aee0ad43db8071009a578c3f886d90332104c169804f009243ac878876905fe1202024c04900ad0176196902480af01c41c4805722524524833909901da0bfc9ab4057803a2524454807107120c34a6b8879110221cc476823d0476178439e92fd29e2348a027cfd71f723f6c7d782671fc500ae06388850f6e0a8401580f50062013c46a83b4805700c41e380c700f20a8402788850f6e00acbd98053038e04c41da402b806201e4027860d018e22143db802b01ea0ed2015c0c72e6600ac09840538a120f02026d147222a45148a5826721dd012e3208042807f1b8405b40318f2e00c43cc955880631e6c000401b81560f7a009c7430225002e35c95588003031c00d80010d7200c2000c01b018e012c004801d12a6230c00d80010026002cb6c811f007e1cec5e081f710360064616403f9bce1d0400c8c2e8017031cb38800a807b1d0c08540318f7e1d0c39e85c901f900b600692fd04e1006e063803100ba031c3df80fd007a59c435d4001805a031c00087f50036192401f840f12be0134004805300ae1e1c07080bd00c210ec06b86710fd215dc4018dc280c3103c32486070fea000401687ed12521a3c0e6405780360e5401f40538fea0004110870501c2) (q (ReplayFast.packedGroup 5 0x7f401c80a51b9e1dd46504039804200cc063806700ca316c3ba8cf08037007c01c800b006a00cc063804900360032024c0210b4e016c01a80332cea23bc47891cd12320124a9f8043069a0002024c033006a0174b7a80588073008401a8033018e00e4b6c800d00461d140578cde8073012400f80210066031c0fe80752e2a246448d892111e223f446196f5103600e45f8817b189d00e6010803303fa5c5448d88fd2dea2484461881b00ce01943ba8745007101d601080c700ce019408087750a01012600f87430091006e005804d00fa006a024c0351b72008408980c700ce0194024865500161dd464e40498042044c01980c70092315c64e8079009d01260108113006601d40059479009101d601080750225020637a8c68804f07f422393a8803b0074013407f9a1234d46fc407d80ae160c028407b8e7637da03cc5a1294247ca03bcce918a201d603280670ee9000608e8000804b009408b4073902e0002038c3cf000101be012866480d70094b604069ac020002033c7f3000101963d6800080c300945c6405f804a335a02ec0251999002e012800a80b7009408f4059804a357a02bc02518d901560128b7480a700941074051804a31e2027c02518ed01360128c4c8093009466a4047804a3362022c02517e5010e0128cd2808300946c4403f804a330201ec02518b900460088dde807300e4015c02b172100ee3a187450e8e33b401cccdb07a2302201bc12f0df6018a017cb79005700cc0178025018e00dc64b8035023e5b640fb80330056175c107816d029a057c7b187470e8a283409c8743110e044a01bc03501e600aa01ac613000100ce00087f32c7100c6012811f2e1e5b62015c001007a00ac00f8dcb19d21cac516402f99e200b639d8cee80570094000811f003e031c6458e57112e1eb43f98613046a5b62014c72f0001009ea458000804b52c4000402381de0032010c6110001007e3058000803b4d4c14d875e8037169c08d4019831e010a00bc6430085005602d87e48003000400a8c49110e371200ac0012ab1000ebaa804280030054000800300322ae200ac0010006370a008c3d10d79002e6bc873b1aed0026018916e800f00c49cc40059d4e2e7c09a8b72800718440018603000a010c00580090c1a001c06380232bb602ec03787c11292225c093812301ba016407e94c31662330a003c0c7000e576c4008603000601bc0028043001600243068011002a2f746858dfb1cae169c0198894802b001c30180050086002c004860d0022000c325801b0caa005428889410afe141c00e867f191e08cca9d8918802b025415c81f31735001e30180030c1a) (ReplayFast.packedGroup 4 0x137c2b28392802b008403380c7002e006c00a800b00b600942d08355000223bc015800912be015c65a804e8057031c0224015804200cc063806700ca005462f8c6100f2194c0374015818e019c37a841500da160c02e800918fd004e0108011018e00cc00a8062802300840638033026a0044678803b00c50046010813500b600d406380230246003c00f80110612373c00d80c28023008409a805b006a031c011806700ca08d444b9647046604b43a28011176a1c04009401180421cec11987430e8e044c00888851841006e00b80350032100c035400f803600cc033801f006a031c0328041001e01240fe802b014a01643ba805d110e039202ec0c701cd0166010873b1b9900ae01081fd0066031c03b97151232248447888c31036016401580711811016601980c700ce01943ba8f4d17e200245b8404980425b640068023015e010e39d8d06801f008401a8033018e002c02d85a7001e00340219675069a00fe00088ee801f00842d3805b0066031c32a800f009a59d4a3988f1007e2464039921100c1003e010865500b65bd4a3c948311f6015400780458e8e0112020c021006600d4063804080370084019801f006a031c00d80418092002c02d8051008e57240204049804200d401980c700925b6403f800c80930084063806700ca))) (q (ReplayFast.packedGroup 3 0x168447788f70002473442a835522da05dc01e865303d207cc02a80170006006420197108013031c01a800d03fa0024008c8f711e2230c48c91f30ca64e3403440098042031c033801f006a002464585cd092e017444580e48013008400681fd02be05dc427885510a623c449088c1240600c440d8bf7005e002463e40078042325c650965100a10016010800f003e00d4063812300460044009800506123284028801b010100160108013002200d406380230246003c0198067003e05b400a8053005e00dc097805516f607f437a8079200e0014329806908261d1c50680070096007409c8e8f0b062604013891b1146) (q (ReplayFast.packedGroup 2 0x225c47a82352db201fca38807a800f00841a6800b00b651c42d0803e800700cc00180470e76017a001c0350066000c0218d0880070084019806700ca1dd4016803880030084002801f006a00cc063800d000201346288c4f03fa004490140018042031c01a800d000a003c00f80070012002c02d815f2406) (ReplayFast.packedGroup 0 0x5200840328067006a00cc00f80050002000c00391dd1136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39548 : (runProg 6 (evenMask 217) (s39548,get4 s39548 0) p39548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h100 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39548 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z7196,(R u1 Z3 1)⟩,⟨Z782,Z4272,Z782,Z782⟩,⟨(R u126 Z1535 126),Z5206,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2269 108),(R Z5804 u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3506,(R Z7322 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),(R Z4409 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1675 1),Z5365,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6737,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z3724,(R Z7591 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),Z4598,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z1857 100),(R Z5484 u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2657,Z6893,Z2657,Z2657⟩⟩,⟨⟨Z603,Z4068,Z603,Z603⟩,⟨Z1337,Z4946,Z1337,Z1337⟩,⟨Z2038,Z5630,Z2038,Z2038⟩,⟨(R u121 Z2949 121),Z7056,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3353,Z7222,(R u65 Z22 65)⟩,⟨(R u1 Z830 1),(R Z4301 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1574,Z5258,Z1574,Z1574⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5829 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z289,Z3574,Z7404,Z289⟩,⟨(R u84 Z1013 84),Z4439,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1732,(R Z5387 u120 120),Z1732,Z1732⟩,⟨(R u57 Z2509 57),Z6762,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z436,Z3764,(R Z7650 u28 28),Z436⟩,⟨(R u71 Z1174 71),(R Z4639 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1908,Z5516,Z1908,Z1908⟩,⟨(R u100 Z2695 100),Z6915,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z657,Z4102,Z657,Z657⟩,⟨Z1372,Z4970,Z1372,Z1372⟩,⟨(R u57 Z2086 57),Z5710,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z7079,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,(R Z7254 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),Z4334,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1614,(R Z5300 u120 120),Z1614,Z1614⟩,⟨(R u126 Z2382 126),(R Z5860 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3618,Z7442,(R u7 Z316 7)⟩,⟨Z1050,Z4523,Z1050,Z1050⟩,⟨(R u100 Z1753 100),Z5418,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u54 Z2573 54),Z6794,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z483,Z3839,(R Z7766 u28 28),Z483⟩,⟨(R u84 Z1219 84),(R Z4683 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1954,(R Z5562 u117 117),Z1954,Z1954⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6959,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z691,Z4199,Z691,Z691⟩,⟨Z1421,(R Z5017 u117 117),Z1421,Z1421⟩,⟨Z2131,(R Z5744 u120 120),Z2131,Z2131⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7116,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3449,Z7285,Z88⟩,⟨Z915,Z4364,Z915,Z915⟩,⟨Z1649,Z5331,Z1649,Z1649⟩,⟨Z2423,Z6298,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z338 7),Z3666,Z7471,(R u7 Z338 7)⟩,⟨(R u54 Z1092 54),Z4566,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u100 Z1797 100),Z5458,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2623,(R Z6843 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z509,Z3915,Z509,Z509⟩,⟨(R u121 Z1271 121),(R Z4722 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1992 7),Z5602,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2869 127),Z7037,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4242 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5043 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2208,(R Z5776 u120 120),Z2208,Z2208⟩,⟨(R u127 Z3254 127),Z7170,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3322,Z7201,(R u1 Z7 1)⟩,⟨Z804,Z4278,Z804,Z804⟩,⟨(R u126 Z1542 126),Z5212,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2274 108),Z5809,(R u108 Z2274 108),(R u108 Z2274 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3524,(R Z7333 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1001 84),Z4414,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1695 65),Z5371,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2484,Z6745,Z2484,Z2484⟩⟩,⟨⟨(R u1 Z392 1),Z3739,(R Z7596 u28 28),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R Z4610 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5491 u120 120),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2661,Z6898,Z2661,Z2661⟩⟩,⟨⟨Z625,Z4079,Z625,Z625⟩,⟨Z1341,Z4950,Z1341,Z1341⟩,⟨(R Z2053 u36 36),(R Z5635 u120 120),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2955 121),Z7061,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3372,Z7227,(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z4306,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1580,Z5269,Z1580,Z1580⟩,⟨Z2330,Z5838,Z2330,Z2330⟩⟩,⟨⟨Z294,Z3591,Z7412,Z294⟩,⟨(R u84 Z1017 84),Z4444,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1736 u36 36),(R Z5394 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2522 57),(R Z6769 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u12 Z444 12),Z3799,Z7732,(R u12 Z444 12)⟩,⟨Z1191,Z4652,Z1191,Z1191⟩,⟨(R Z1922 u117 117),(R Z5539 u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6920,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4110 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1376,Z4981,Z1376,Z1376⟩,⟨(R u57 Z2097 57),Z5717,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),Z7084,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,Z7263,(R u1 Z43 1)⟩,⟨Z897,Z4342,Z897,Z897⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5308 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2390 126),(R (R Z5869 u117 117) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3633,(R Z7448 u28 28),(R u71 Z321 71)⟩,⟨Z1070,(R Z4540 u117 117),Z1070,Z1070⟩,⟨Z1757,(R Z5428 u120 120),Z1757,Z1757⟩,⟨Z2590,Z6810,Z2590,Z2590⟩⟩,⟨⟨(R Z487 u76 76),Z3859,Z7832,(R Z487 u76 76)⟩,⟨(R Z1232 u120 120),(R Z4695 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1968,(R Z5569 u120 120),Z1968,Z1968⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6971,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z699,Z4214,Z699,Z699⟩,⟨Z1427,Z5023,Z1427,Z1427⟩,⟨(R (R Z2160 u44 44) u58 58),Z5753,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u108 Z3117 108),(R Z7129 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3456,Z7293,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),Z4382,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1653,(R Z5337 u120 120),Z1653,Z1653⟩,⟨Z2428,Z6486,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z342 7),Z3691,(R Z7502 u28 28),(R u7 Z342 7)⟩,⟨Z1107,(R Z4576 u117 117),Z1107,Z1107⟩,⟨Z1817,Z5464,Z1817,Z1817⟩,⟨Z2635,Z6861,Z2635,Z2635⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z3939,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u121 Z1279 121),Z4924,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1997 7),Z5609,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,Z7041,Z2888,Z2888⟩⟩,⟨⟨Z758,Z4247,Z758,Z758⟩,⟨Z1479,(R Z5048 u120 120),Z1479,Z1479⟩,⟨(R Z2213 u44 44),(R Z5786 u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7179,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3327,Z7210,(R u1 Z13 1)⟩,⟨(R Z808 u79 79),Z4283,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1547,Z5220,Z1547,Z1547⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5818,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩⟩,⟨⟨Z268,Z3550,Z7338,Z268⟩,⟨(R u84 Z1005 84),Z4426,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u65 Z1703 65),Z5376,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z6751,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z418 65),Z3754,Z7620,(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z4616,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨Z2666,Z6902,Z2666,Z2666⟩⟩,⟨⟨Z644,Z4086,Z644,Z644⟩,⟨Z1361,Z4956,Z1361,Z1361⟩,⟨Z2058,(R Z5640 u120 120),Z2058,Z2058⟩,⟨(R u121 Z2962 121),Z7070,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,Z7235,(R u65 Z31 65)⟩,⟨Z859,Z4315,Z859,Z859⟩,⟨(R u127 Z1586 127),(R Z5281 u117 117),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2339,(R Z5844 u120 120),Z2339,Z2339⟩⟩,⟨⟨Z298,Z3596,Z7416,Z298⟩,⟨(R u84 Z1021 84),(R Z4455 u117 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u100 Z1741 100),Z5401,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2542 121),(R Z6783 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u12 Z454 12),Z3818,(R Z7739 u28 28),(R u12 Z454 12)⟩,⟨(R Z1203 u20 20),(R Z4662 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u54 Z1927 54),(R Z5547 u117 117),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 Z2725 54),Z6925,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z680,Z4115,Z680,Z680⟩,⟨Z1386,(R Z4987 u117 117),Z1386,Z1386⟩,⟨(R u121 Z2115 121),Z5726,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z7095,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,Z7270,(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R Z4353 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1637,Z5318,Z1637,Z1637⟩,⟨Z2396,Z5994,Z2396,Z2396⟩⟩,⟨⟨(R u71 Z328 71),Z3644,Z7454,(R u71 Z328 71)⟩,⟨(R Z1075 u117 117),Z4546,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1779,Z5435,Z1779,Z1779⟩,⟨Z2610,Z6816,Z2610,Z2610⟩⟩,⟨⟨Z491,Z3863,Z491,Z491⟩,⟨(R u57 Z1244 57),Z4702,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z1975 u118 118),(R Z5574 u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2826,Z6976,Z2826,Z2826⟩⟩,⟨⟨Z703,Z4219,Z703,Z703⟩,⟨(R u84 Z1438 84),Z5027,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2175 108),Z5762,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3203 126),(R Z7135 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3488,(R Z7297 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,Z4390,Z943,Z943⟩,⟨Z1657,Z5343,Z1657,Z1657⟩,⟨(R u127 Z2435 127),Z6718,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z362 71),Z3708,Z7566,(R u71 Z362 71)⟩,⟨(R Z1124 u118 118),Z4583,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u100 Z1848 100),(R Z5470 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2645,Z6885,Z2645,Z2645⟩⟩,⟨⟨(R u12 Z548 12),Z4056,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1296,Z4937,Z1296,Z1296⟩,⟨(R u71 Z2013 71),(R Z5614 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2897,Z7045,Z2897,Z2897⟩⟩,⟨⟨(R u12 Z770 12),Z4256,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1490,Z5193,Z1490,Z1490⟩,⟨(R u108 Z2222 108),(R Z5792 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7188,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3339,(R Z7217 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4290,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1556,Z5240,Z1556,Z1556⟩,⟨Z2310,Z5823,Z2310,Z2310⟩⟩,⟨⟨Z284,Z3566,Z7397,Z284⟩,⟨(R u84 Z1009 84),Z4434,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1717,Z5380,Z1717,Z1717⟩,⟨(R u108 Z2498 108),Z6755,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u65 Z427 65),Z3759,Z7636,(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R Z4634 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1897,(R (R Z5503 u117 117) u120 120),Z1897,Z1897⟩,⟨Z2677,Z6906,Z2677,Z2677⟩⟩,⟨⟨(R Z651 u79 79),Z4092,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1365 u28 28),(R Z4963 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2071,(R Z5648 u117 117),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7074,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3385,(R Z7248 u28 28),Z35⟩,⟨Z884,Z4326,Z884,Z884⟩,⟨(R u127 Z1594 127),(R Z5294 u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2346 u125 125),(R Z5853 u117 117),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z3613,(R Z7424 u28 28),(R u7 Z306 7)⟩,⟨Z1038,(R Z4460 u120 120),Z1038,Z1038⟩,⟨(R u100 Z1749 100),Z5406,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2560,Z6788,Z2560,Z2560⟩⟩,⟨⟨Z465,Z3825,(R Z7752 u28 28),Z465⟩,⟨(R Z1208 u20 20),(R Z4678 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u54 Z1934 54),(R Z5555 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2745 u61 61),Z6939,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z686,Z4192,Z686,Z686⟩,⟨Z1390,(R Z5009 u120 120),Z1390,Z1390⟩,⟨(R u121 Z2123 121),(R Z5734 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),Z7105,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3443,Z7276,(R u65 Z68 65)⟩,⟨Z907,(R Z4358 u120 120),Z907,Z907⟩,⟨Z1642,Z5322,Z1642,Z1642⟩,⟨Z2405,Z6134,Z2405,Z2405⟩⟩,⟨⟨Z334,Z3651,Z7465,Z334⟩,⟨Z1082,Z4558,Z1082,Z1082⟩,⟨(R Z1789 u36 36),(R Z5440 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2617,Z6837,Z2617,Z2617⟩⟩,⟨⟨(R u12 Z497 12),Z3875,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u57 Z1251 57),(R (R Z4712 u117 117) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u7 Z1984 7),(R (R Z5581 u117 117) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2847 u63 63),(R Z6996 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z713 7),Z4234,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1459,Z5036,Z1459,Z1459⟩,⟨Z2200,(R Z5770 u117 117),Z2200,Z2200⟩,⟨(R u127 Z3243 127),Z7153,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3500,Z7308,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z950 84),Z4400,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u1 Z1666 1),(R Z5349 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u79 79),Z6731,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u71 Z366 71),Z3716,(R Z7578 u28 28),(R u71 Z366 71)⟩,⟨(R Z1128 u118 118),Z4594,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5477 u117 117),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2651,Z6889,Z2651,Z2651⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4062,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4942,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2021 71),(R Z5622 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z7050,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z775 12),Z4263,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1498 u125 125),Z5199,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2228,(R Z5799 u120 120),Z2228,Z2228⟩,⟨(R u126 Z3302 126),(R Z7192 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,Z7197,(R u1 Z4 1)⟩,⟨Z798,Z4274,Z798,Z798⟩,⟨(R u126 Z1536 126),Z5208,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5805,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3517,Z7325,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z998 84),(R Z4410 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1689 65),Z5367,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6738 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z386,Z3733,(R Z7592 u28 28),Z386⟩,⟨(R u7 Z1139 7),Z4602,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5485 u120 120),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2658,Z6894,Z2658,Z2658⟩⟩,⟨⟨Z609,Z4070,Z609,Z609⟩,⟨Z1338,Z4947,Z1338,Z1338⟩,⟨Z2044,Z5632,Z2044,Z2044⟩,⟨(R u121 Z2951 121),Z7057,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3355,Z7224,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4302 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1577 u63 63),Z5262,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2321 u61 61),(R (R Z5832 u117 117) u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z291,Z3575,Z7406,Z291⟩,⟨(R u84 Z1014 84),Z4440,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1733 u36 36),Z5388,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u57 Z2512 57),Z6763,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z440,Z3776,Z7672,Z440⟩,⟨(R u71 Z1175 71),Z4642,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1919,(R Z5517 u117 117),Z1919,Z1919⟩,⟨(R u84 Z2696 84),Z6917,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z663,(R Z4106 u117 117),Z663,Z663⟩,⟨Z1373,Z4972,Z1373,Z1373⟩,⟨(R u57 Z2089 57),Z5711,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z7080,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3422,(R Z7255 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),Z4338,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5303 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2384 126),(R (R Z5863 u117 117) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3619,(R Z7444 u28 28),(R u7 Z317 7)⟩,⟨Z1051,Z4530,Z1051,Z1051⟩,⟨(R u100 Z1754 100),Z5422,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2576,Z6795,Z2576,Z2576⟩⟩,⟨⟨Z484,Z3840,(R Z7768 u28 28),Z484⟩,⟨(R u84 Z1220 84),(R Z4684 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1957,(R Z5563 u120 120),Z1957,Z1957⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6961 u28 28),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z692,Z4200,Z692,Z692⟩,⟨(R u84 Z1422 84),(R Z5018 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2136,(R (R Z5747 u117 117) u120 120),Z2136,Z2136⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7118 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3451,Z7286,(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4370,Z917,Z917⟩,⟨Z1650,Z5332,Z1650,Z1650⟩,⟨(R Z2425 u63 63),Z6314,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z3670,Z7472,(R u7 Z339 7)⟩,⟨(R u54 Z1095 54),Z4567,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u100 Z1799 100),(R Z5460 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2629,(R Z6845 u28 28),Z2629,Z2629⟩⟩,⟨⟨Z519,Z3919,Z519,Z519⟩,⟨(R u121 Z1274 121),(R Z4723 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1993 7),(R Z5604 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7038,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4243 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5044 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2209,(R Z5779 u117 117),Z2209,Z2209⟩,⟨(R u127 Z3255 127),Z7172,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3323,Z7202,(R u1 Z10 1)⟩,⟨(R (R Z805 u76 76) u79 79),Z4279,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u126 Z1544 126),Z5217,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5811 u117 117) u120 120),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3545,Z7334,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1002 84),Z4415,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1698 65),Z5373,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2485 108),Z6746,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u1 Z395 1),Z3741,Z7612,(R u1 Z395 1)⟩,⟨(R u7 Z1146 7),(R Z4612 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z1863 100),Z5492,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2662,Z6899,Z2662,Z2662⟩⟩,⟨⟨Z631,Z4082,Z631,Z631⟩,⟨Z1352,Z4952,Z1352,Z1352⟩,⟨(R Z2055 u36 36),Z5636,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2956 121),Z7062,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,(R Z7228 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4307,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1581,Z5271,Z1581,Z1581⟩,⟨Z2332,(R Z5839 u117 117),Z2332,Z2332⟩⟩,⟨⟨Z295,Z3593,(R Z7413 u28 28),Z295⟩,⟨(R u84 Z1018 84),Z4446,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1738 u36 36),Z5395,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2524 57),Z6772,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u12 Z451 12),Z3800,(R Z7733 u28 28),(R u12 Z451 12)⟩,⟨Z1196,Z4654,Z1196,Z1196⟩,⟨(R Z1923 u117 117),Z5540,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u84 Z2707 84),Z6921,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4111 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1379,Z4982,Z1379,Z1379⟩,⟨(R u57 Z2099 57),Z5719,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),Z7088,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3428,Z7264,(R u1 Z45 1)⟩,⟨Z899,Z4343,Z899,Z899⟩,⟨Z1633,(R Z5310 u120 120),Z1633,Z1633⟩,⟨(R u126 Z2391 126),Z5958,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3635,(R Z7450 u28 28),(R u71 Z322 71)⟩,⟨(R Z1072 u117 117),(R Z4542 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1758,Z5429,Z1758,Z1758⟩,⟨Z2602,Z6811,Z2602,Z2602⟩⟩,⟨⟨(R Z488 u76 76),Z3860,Z7848,(R Z488 u76 76)⟩,⟨Z1235,(R Z4696 u117 117),Z1235,Z1235⟩,⟨(R Z1971 u118 118),Z5570,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6972 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z700,Z4215,Z700,Z700⟩,⟨(R u84 Z1429 84),Z5024,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5755,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3119,(R Z7130 u28 28),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3458,Z7294,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),Z4383,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1654,Z5338,Z1654,Z1654⟩,⟨Z2429,Z6594,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z343 7),Z3692,Z7520,(R u7 Z343 7)⟩,⟨Z1108,(R Z4578 u120 120),Z1108,Z1108⟩,⟨(R u100 Z1845 100),Z5465,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2640,Z6866,Z2640,Z2640⟩⟩,⟨⟨(R Z543 u76 76),Z3967,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1280 121),Z4927,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2007 71),Z5610,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u54 Z2890 54),Z7042,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u12 Z764 12),Z4248,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1484,(R (R Z5051 u117 117) u120 120),Z1484,Z1484⟩,⟨(R Z2214 u44 44),Z5789,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7181,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3328,Z7212,(R u1 Z14 1)⟩,⟨(R (R Z809 u76 76) u79 79),Z4284,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1553,(R Z5231 u117 117),Z1553,Z1553⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5819 u117 117),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩⟩,⟨⟨Z269,Z3551,Z7341,Z269⟩,⟨(R u84 Z1006 84),Z4430,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u65 Z1704 65),Z5377,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2491 108),Z6752,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u65 Z421 65),Z3756,Z7624,(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z4623,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1879,(R Z5499 u117 117),Z1879,Z1879⟩,⟨Z2667,Z6903,Z2667,Z2667⟩⟩,⟨⟨(R Z646 u79 79),Z4087,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1362 u28 28),Z4959,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u100 Z2061 100),(R Z5643 u117 117),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2963 121),Z7071,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,Z7241,(R u65 Z32 65)⟩,⟨Z864,Z4316,Z864,Z864⟩,⟨(R u127 Z1588 127),(R Z5282 u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2342 u125 125),(R (R Z5847 u117 117) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z3609,Z7418,(R u7 Z302 7)⟩,⟨(R u84 Z1022 84),(R Z4456 u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1743,Z5403,Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6784,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u12 Z455 12),Z3821,(R Z7746 u28 28),(R u12 Z455 12)⟩,⟨(R Z1205 u20 20),(R Z4663 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1928,(R Z5548 u120 120),Z1928,Z1928⟩,⟨(R u54 Z2729 54),Z6933,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z681,Z4116,Z681,Z681⟩,⟨Z1387,(R Z4988 u120 120),Z1387,Z1387⟩,⟨(R u121 Z2117 121),(R Z5728 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7097 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,Z7271,(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R Z4354 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1638,Z5319,Z1638,Z1638⟩,⟨Z2401,Z6030,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z329 71),Z3645,Z7459,(R u71 Z329 71)⟩,⟨Z1076,Z4547,Z1076,Z1076⟩,⟨Z1782,Z5436,Z1782,Z1782⟩,⟨(R Z2611 u118 118),Z6818,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z492 u76 76),Z3864,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u57 Z1245 57),Z4704,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1976 u118 118),Z5575,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2828,Z6980,Z2828,Z2828⟩⟩,⟨⟨Z704,Z4224,Z704,Z704⟩,⟨(R Z1443 u76 76),Z5029,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 Z2177 108),(R Z5765 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3206 126),(R Z7136 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨Z141,Z3489,Z7298,Z141⟩,⟨(R u84 Z945 84),Z4391,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1658,Z5344,Z1658,Z1658⟩,⟨(R u127 Z2439 127),Z6719,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z363 71),Z3710,Z7567,(R u71 Z363 71)⟩,⟨(R Z1125 u118 118),Z4584,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5473,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2646,Z6886,Z2646,Z2646⟩⟩,⟨⟨(R u12 Z551 12),Z4058,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4938,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2016 71),Z5617,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z7046,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z771 12),Z4258,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1495 u125 125),Z5195,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2224 108),(R Z5793 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7189,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,Z7218,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4291,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1558,Z5241,Z1558,Z1558⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5824 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z286,Z3569,Z7398,Z286⟩,⟨(R u84 Z1010 84),Z4435,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1720,Z5382,Z1720,Z1720⟩,⟨(R u108 Z2499 108),Z6757,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u65 Z428 65),Z3760,Z7637,(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R Z4635 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1898,(R Z5504 u117 117),Z1898,Z1898⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6907 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z652,Z4095,Z652,Z652⟩,⟨(R Z1366 u28 28),Z4964,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u100 Z2074 100),(R Z5650 u120 120),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7075,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3386,(R Z7249 u28 28),(R u1 Z36 1)⟩,⟨(R Z885 u20 20),Z4327,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u127 Z1597 127),(R Z5295 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2347 u125 125),(R Z5854 u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z3614,Z7427,(R u7 Z309 7)⟩,⟨Z1044,Z4462,Z1044,Z1044⟩,⟨(R u100 Z1750 100),(R Z5409 u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u54 Z2561 54),Z6790,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨Z472,Z3830,(R Z7753 u28 28),Z472⟩,⟨(R u84 Z1209 84),(R Z4679 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1937,(R Z5556 u120 120),Z1937,Z1937⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6940,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z687,Z4194,Z687,Z687⟩,⟨Z1391,Z5013,Z1391,Z1391⟩,⟨(R u121 Z2125 121),(R Z5739 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),Z7107,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3445,Z7277,(R u65 Z69 65)⟩,⟨Z908,(R Z4359 u120 120),Z908,Z908⟩,⟨Z1643,(R Z5324 u120 120),Z1643,Z1643⟩,⟨Z2406,Z6174,Z2406,Z2406⟩⟩,⟨⟨(R u7 Z335 7),Z3661,Z7466,(R u7 Z335 7)⟩,⟨(R u54 Z1083 54),Z4559,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1790 u36 36),Z5454,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2619,(R Z6839 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u12 Z499 12),Z3881,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u121 Z1265 121),(R Z4714 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1986 7),(R Z5582 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2848,(R Z6999 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z714 7),(R Z4238 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1461,(R Z5038 u117 117),Z1461,Z1461⟩,⟨Z2204,(R Z5771 u120 120),Z2204,Z2204⟩,⟨(R u127 Z3245 127),Z7156,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨Z194,Z3501,Z7309,Z194⟩,⟨(R u84 Z952 84),Z4402,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u1 Z1669 1),Z5350,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2454,Z6732,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z367 71),Z3718,(R Z7588 u28 28),(R u71 Z367 71)⟩,⟨Z1129,Z4595,Z1129,Z1129⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5478 u120 120),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2652,Z6890,Z2652,Z2652⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4064,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1322,Z4943,Z1322,Z1322⟩,⟨(R u71 Z2022 71),Z5625,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z7051,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z776 12),Z4264,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1499 u125 125),Z5202,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2230,Z5800,Z2230,Z2230⟩,⟨(R u126 Z3303 126),Z7193,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,Z7199,(R u1 Z5 1)⟩,⟨Z799,Z4275,Z799,Z799⟩,⟨(R u126 Z1539 126),Z5209,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2271 108),(R Z5807 u117 117),(R u108 Z2271 108),(R u108 Z2271 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3519,Z7329,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z999 84),(R Z4411 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1692 65),(R Z5369 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6739,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z387,Z3735,(R Z7594 u28 28),Z387⟩,⟨(R u7 Z1141 7),(R Z4607 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5488,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2659,Z6895,Z2659,Z2659⟩⟩,⟨⟨Z620,Z4071,Z620,Z620⟩,⟨Z1339,(R Z4948 u117 117),Z1339,Z1339⟩,⟨Z2050,Z5633,Z2050,Z2050⟩,⟨(R u121 Z2952 121),(R Z7058 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3357,Z7225,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z4303 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1578 u63 63),(R Z5264 u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2323,(R Z5833 u117 117),Z2323,Z2323⟩⟩,⟨⟨Z292,Z3579,Z7409,Z292⟩,⟨(R u84 Z1015 84),Z4441,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1734 u36 36),Z5390,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2518 57),Z6766,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u12 Z441 12),Z3789,Z7676,(R u12 Z441 12)⟩,⟨Z1182,Z4644,Z1182,Z1182⟩,⟨(R Z1920 u117 117),(R Z5518 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u100 Z2700 100),Z6918,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4107 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1374,(R Z4975 u117 117),Z1374,Z1374⟩,⟨(R u57 Z2091 57),(R Z5713 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),Z7081,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3424,(R Z7256 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),Z4339,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5304 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2386 126),(R Z5864 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3620,(R Z7445 u28 28),(R u71 Z318 71)⟩,⟨Z1054,Z4536,Z1054,Z1054⟩,⟨Z1755,Z5425,Z1755,Z1755⟩,⟨(R u54 Z2579 54),(R Z6796 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z485,Z3854,Z7810,Z485⟩,⟨Z1222,Z4686,Z1222,Z1222⟩,⟨Z1959,Z5564,Z1959,Z1959⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6964,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z693,Z4203,Z693,Z693⟩,⟨Z1424,Z5019,Z1424,Z1424⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5748 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7119,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3452,Z7290,(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,Z4371,Z932,Z932⟩,⟨Z1651,Z5333,Z1651,Z1651⟩,⟨(R Z2426 u63 63),(R Z6410 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z3689,Z7474,(R u7 Z340 7)⟩,⟨Z1103,Z4570,Z1103,Z1103⟩,⟨Z1805,(R Z5461 u120 120),Z1805,Z1805⟩,⟨Z2632,(R Z6846 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z535,Z3923,Z535,Z535⟩,⟨(R u121 Z1276 121),(R Z4724 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1995 7),(R Z5605 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2884,Z7039,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z723 7),(R Z4244 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1475,Z5045,Z1475,Z1475⟩,⟨(R Z2210 u44 44),(R Z5780 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3256 127),Z7173,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3324,(R Z7205 u28 28),(R u1 Z11 1)⟩,⟨(R (R Z806 u76 76) u79 79),Z4280,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u126 Z1545 126),(R Z5218 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5814 u120 120),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩⟩,⟨⟨Z247,Z3546,Z7336,Z247⟩,⟨(R u84 Z1003 84),Z4416,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u65 Z1700 65),Z5374,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2486 108),Z6747,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u1 Z398 1),Z3750,Z7613,(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),Z4614,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5495 u117 117),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2663,Z6900,Z2663,Z2663⟩⟩,⟨⟨Z632,Z4083,Z632,Z632⟩,⟨Z1355,Z4953,Z1355,Z1355⟩,⟨(R Z2056 u36 36),Z5638,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2957 121),Z7067,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,Z7231,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4308,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1583 127),(R Z5273 u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2334,(R Z5840 u120 120),Z2334,Z2334⟩⟩,⟨⟨Z296,Z3594,Z7414,Z296⟩,⟨(R u84 Z1019 84),Z4450,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z1739 100),Z5397,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2535 121),Z6780,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u12 Z452 12),Z3803,(R Z7734 u28 28),(R u12 Z452 12)⟩,⟨Z1197,(R Z4658 u117 117),Z1197,Z1197⟩,⟨Z1924,Z5543,Z1924,Z1924⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z6922 u28 28),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4112 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1384,Z4984,Z1384,Z1384⟩,⟨(R u57 Z2102 57),(R Z5722 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7092,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3430,Z7265,(R u65 Z62 65)⟩,⟨(R u84 Z901 84),Z4346,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1634,Z5314,Z1634,Z1634⟩,⟨(R u126 Z2393 126),Z5962,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z325 71),Z3641,(R Z7451 u28 28),(R u71 Z325 71)⟩,⟨(R Z1073 u117 117),(R Z4543 u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1763,Z5432,Z1763,Z1763⟩,⟨(R Z2607 u118 118),Z6813,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R Z489 u76 76),Z3861,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u57 Z1239 57),(R Z4698 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1973 u118 118),Z5572,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6973,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z701,Z4216,Z701,Z701⟩,⟨(R u84 Z1431 84),(R Z5025 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5757 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3200 126),(R Z7132 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3469,Z7295,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z941 u20 20),Z4384,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1655,Z5341,Z1655,Z1655⟩,⟨(R u127 Z2430 127),Z6713,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z344 7),Z3696,(R Z7522 u28 28),(R u7 Z344 7)⟩,⟨Z1114,(R Z4579 u120 120),Z1114,Z1114⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5467,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2642,Z6882,Z2642,Z2642⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4054,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1282,(R Z4933 u117 117),Z1282,Z1282⟩,⟨(R u71 Z2010 71),Z5611,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u54 Z2891 54),(R Z7043 u28 28),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u12 Z765 12),Z4254,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1485,(R Z5052 u117 117),Z1485,Z1485⟩,⟨(R u108 Z2219 108),Z5790,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7183,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3333,Z7213,(R u1 Z15 1)⟩,⟨Z811,Z4286,Z811,Z811⟩,⟨Z1554,(R Z5232 u120 120),Z1554,Z1554⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5820 u120 120),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩⟩,⟨⟨Z270,Z3563,Z7342,Z270⟩,⟨(R u84 Z1007 84),Z4431,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1706,(R Z5378 u117 117),Z1706,Z1706⟩,⟨(R u108 Z2493 108),Z6753,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u65 Z422 65),Z3757,Z7625,(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),Z4624,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1893,(R Z5500 u120 120),Z1893,Z1893⟩,⟨Z2668,Z6904,Z2668,Z2668⟩⟩,⟨⟨(R Z647 u79 79),Z4088,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R Z1363 u28 28),Z4960,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z2067 100),(R Z5644 u120 120),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7072 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,Z7243,(R u65 Z33 65)⟩,⟨Z873,Z4318,Z873,Z873⟩,⟨Z1590,(R Z5288 u117 117),Z1590,Z1590⟩,⟨(R Z2344 u125 125),(R Z5848 u117 117),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z3610,Z7420,(R u7 Z304 7)⟩,⟨Z1023,(R Z4458 u120 120),Z1023,Z1023⟩,⟨Z1744,(R Z5404 u117 117),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6785,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u12 Z456 12),Z3823,(R Z7747 u28 28),(R u12 Z456 12)⟩,⟨Z1206,Z4667,Z1206,Z1206⟩,⟨(R u54 Z1930 54),Z5549,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2735,Z6934,Z2735,Z2735⟩⟩,⟨⟨Z682,Z4190,Z682,Z682⟩,⟨Z1388,Z5002,Z1388,Z1388⟩,⟨(R u121 Z2119 121),(R Z5729 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7100,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3439,Z7273,(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R Z4355 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1640,Z5320,Z1640,Z1640⟩,⟨Z2402,Z6102,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z332 71),Z3647,Z7461,(R u71 Z332 71)⟩,⟨Z1077,Z4554,Z1077,Z1077⟩,⟨(R Z1787 u36 36),Z5437,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2612 u118 118),(R Z6819 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,⟨(R u57 Z1248 57),(R (R Z4710 u117 117) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1977,(R Z5577 u117 117),Z1977,Z1977⟩,⟨Z2832,Z6981,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z707 7),Z4227,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,Z5031,Z1447,Z1447⟩,⟨Z2187,Z5766,Z2187,Z2187⟩,⟨(R u126 Z3209 126),Z7145,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3491,Z7300,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z947 84),Z4396,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1659,Z5345,Z1659,Z1659⟩,⟨(R u127 Z2441 127),Z6720,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z364 71),Z3713,(R Z7568 u28 28),(R u71 Z364 71)⟩,⟨(R Z1126 u118 118),Z4590,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u100 Z1850 100),Z5475,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2647,Z6887,Z2647,Z2647⟩⟩,⟨⟨(R u12 Z557 12),Z4059,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4939,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2018 71),Z5619,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z7047,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z773,Z4260,Z773,Z773⟩,⟨(R Z1496 u125 125),Z5197,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2225 108),Z5796,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7190,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,Z7219,(R u65 Z20 65)⟩,⟨(R u1 Z825 1),Z4294,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1559,(R Z5243 u117 117),Z1559,Z1559⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5825 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z287,Z3570,(R Z7401 u28 28),Z287⟩,⟨(R u84 Z1011 84),Z4436,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1729,Z5384,Z1729,Z1729⟩,⟨Z2504,Z6759,Z2504,Z2504⟩⟩,⟨⟨(R u65 Z430 65),Z3762,Z7642,(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z4636 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1899,(R Z5506 u120 120),Z1899,Z1899⟩,⟨(R (R Z2691 u20 20) u36 36),Z6910,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z653,Z4098,Z653,Z653⟩,⟨Z1368,Z4966,Z1368,Z1368⟩,⟨(R Z2080 u120 120),Z5708,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7076,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,(R Z7250 u28 28),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z4330,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1600 u79 79),Z5298,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u126 Z2377 126),(R (R Z5857 u117 117) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 Z312 7),Z3615,Z7437,(R u7 Z312 7)⟩,⟨Z1046,Z4515,Z1046,Z1046⟩,⟨(R u100 Z1751 100),(R (R Z5412 u117 117) u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2564,Z6791,Z2564,Z2564⟩⟩,⟨⟨Z473,Z3833,(R Z7761 u28 28),Z473⟩,⟨Z1210,(R Z4680 u117 117),Z1210,Z1210⟩,⟨(R u54 Z1940 54),Z5557,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6941,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z689,Z4195,Z689,Z689⟩,⟨Z1392,Z5014,Z1392,Z1392⟩,⟨(R u121 Z2126 121),(R Z5740 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3060 121),(R Z7108 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3446,Z7282,(R u65 Z70 65)⟩,⟨Z909,(R Z4360 u120 120),Z909,Z909⟩,⟨Z1644,Z5327,Z1644,Z1644⟩,⟨Z2408,(R Z6194 u28 28),Z2408,Z2408⟩⟩,⟨⟨(R u7 Z336 7),Z3663,Z7468,(R u7 Z336 7)⟩,⟨Z1088,Z4562,Z1088,Z1088⟩,⟨Z1791,Z5456,Z1791,Z1791⟩,⟨Z2620,(R Z6840 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u12 Z500 12),Z3899,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u121 Z1268 121),(R Z4715 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1987 7),(R Z5584 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2850 u63 63),Z7014,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4239 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5040,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2206,Z5774,Z2206,Z2206⟩,⟨(R u127 Z3246 127),Z7161,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3503,(R Z7310 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z961,(R Z4407 u117 117),Z961,Z961⟩,⟨(R u1 Z1672 1),Z5363,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z6733,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z368 71),Z3719,(R Z7589 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z4596,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z1854 100),Z5479,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2655,(R Z6891 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4066,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1328,Z4944,Z1328,Z1328⟩,⟨(R u71 Z2023 71),(R Z5628 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z7053,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z777 12),Z4270,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u126 Z1530 126),(R Z5204 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2233,Z5802,Z2233,Z2233⟩,⟨(R u126 Z3306 126),Z7194,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,Z7200,(R u1 Z6 1)⟩,⟨Z800,Z4276,Z800,Z800⟩,⟨(R u126 Z1541 126),Z5211,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5808 u120 120),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3522,Z7332,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1000 84),(R Z4412 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u65 Z1694 65),(R Z5370 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6741,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3737,(R Z7595 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R Z4608 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5490 u117 117),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2660,Z6896,Z2660,Z2660⟩⟩,⟨⟨Z621,Z4078,Z621,Z621⟩,⟨Z1340,(R Z4949 u120 120),Z1340,Z1340⟩,⟨(R Z2052 u36 36),(R Z5634 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2953 121),Z7059,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3359,Z7226,(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z4304 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1579 u63 63),(R Z5265 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2325,(R Z5835 u120 120),Z2325,Z2325⟩⟩,⟨⟨Z293,Z3589,Z7411,Z293⟩,⟨(R u84 Z1016 84),Z4443,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1735 u36 36),Z5391,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2521 57),Z6767,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u12 Z443 12),Z3795,(R Z7695 u28 28),(R u12 Z443 12)⟩,⟨Z1184,Z4651,Z1184,Z1184⟩,⟨(R Z1921 u117 117),(R Z5538 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u84 Z2701 84),Z6919,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4108 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1375,(R Z4976 u120 120),Z1375,Z1375⟩,⟨(R u57 Z2095 57),(R Z5714 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z7083,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3425,Z7258,(R u1 Z42 1)⟩,⟨Z895,Z4340,Z895,Z895⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5307 u117 117) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),(R Z5866 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z319 71),Z3632,(R Z7446 u28 28),(R u71 Z319 71)⟩,⟨Z1060,(R Z4539 u117 117),Z1060,Z1060⟩,⟨Z1756,(R Z5427 u117 117),Z1756,Z1756⟩,⟨(R Z2584 u58 58),(R Z6808 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z486,Z3858,Z7825,Z486⟩,⟨(R u84 Z1225 84),Z4687,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1963,(R Z5568 u117 117),Z1963,Z1963⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6968,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z695,Z4204,Z695,Z695⟩,⟨(R u84 Z1425 84),Z5021,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5750 u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7125,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3454,Z7292,(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z4372,Z935,Z935⟩,⟨Z1652,(R Z5336 u117 117),Z1652,Z1652⟩,⟨(R Z2427 u63 63),Z6442,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z341 7),Z3690,(R Z7491 u28 28),(R u7 Z341 7)⟩,⟨Z1105,(R Z4575 u117 117),Z1105,Z1105⟩,⟨Z1808,Z5462,Z1808,Z1808⟩,⟨Z2634,(R Z6847 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z3935,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u121 Z1277 121),Z4921,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1996 7),Z5608,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2885,Z7040,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z725 7),Z4246,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1476,(R Z5047 u117 117),Z1476,Z1476⟩,⟨(R Z2212 u44 44),(R (R Z5783 u117 117) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3257 127),Z7176,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,Z7208,(R u1 Z12 1)⟩,⟨(R (R Z807 u76 76) u79 79),Z4282,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u126 Z1546 126),(R Z5219 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2280 108),Z5817,(R u108 Z2280 108),(R u108 Z2280 108)⟩⟩,⟨⟨Z267,Z3547,Z7337,Z267⟩,⟨(R u84 Z1004 84),Z4425,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1701 65),Z5375,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2487 108),Z6749,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u65 Z415 65),Z3753,Z7615,(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),Z4615,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z1867 100),(R Z5496 u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2664,Z6901,Z2664,Z2664⟩⟩,⟨⟨Z635,Z4084,Z635,Z635⟩,⟨Z1358,Z4955,Z1358,Z1358⟩,⟨(R u100 Z2057 100),(R Z5639 u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2961 121),Z7069,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,Z7232,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4314,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1584,(R Z5274 u120 120),Z1584,Z1584⟩,⟨Z2336,Z5841,Z2336,Z2336⟩⟩,⟨⟨Z297,Z3595,Z7415,Z297⟩,⟨(R u84 Z1020 84),(R Z4454 u117 117),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u100 Z1740 100),(R Z5400 u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2541 121),Z6782,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u12 Z453 12),Z3806,(R Z7736 u28 28),(R u12 Z453 12)⟩,⟨Z1202,(R Z4659 u117 117),Z1202,Z1202⟩,⟨Z1925,Z5545,Z1925,Z1925⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6923,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z679,Z4114,Z679,Z679⟩,⟨Z1385,Z4985,Z1385,Z1385⟩,⟨(R u121 Z2112 121),Z5723,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z7093,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,Z7267,(R u65 Z63 65)⟩,⟨(R u84 Z902 84),Z4350,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1635,Z5317,Z1635,Z1635⟩,⟨(R u126 Z2394 126),Z5978,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z326 71),Z3642,(R Z7452 u28 28),(R u71 Z326 71)⟩,⟨(R Z1074 u117 117),(R Z4544 u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1765,Z5433,Z1765,Z1765⟩,⟨(R Z2608 u118 118),Z6815,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R Z490 u76 76),Z3862,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u57 Z1242 57),(R Z4699 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1974 u118 118),(R Z5573 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2825,Z6975,Z2825,Z2825⟩⟩,⟨⟨Z702,Z4218,Z702,Z702⟩,⟨(R u84 Z1435 84),(R Z5026 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2166 108),(R Z5758 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3202 126),(R Z7134 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3472,Z7296,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u20 20),Z4386,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1656,Z5342,Z1656,Z1656⟩,⟨(R u127 Z2433 127),Z6717,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 Z361 71),Z3707,Z7559,(R u71 Z361 71)⟩,⟨Z1119,Z4582,Z1119,Z1119⟩,⟨(R u100 Z1847 100),(R Z5469 u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2644,Z6884,Z2644,Z2644⟩⟩,⟨⟨(R u12 Z547 12),Z4055,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1288,(R Z4934 u120 120),Z1288,Z1288⟩,⟨(R u71 Z2012 71),(R Z5613 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u54 Z2894 54),Z7044,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u12 Z769 12),Z4255,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1487,(R Z5054 u120 120),Z1487,Z1487⟩,⟨(R u108 Z2220 108),Z5791,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7187,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3337,Z7214,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4288,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1555,Z5238,Z1555,Z1555⟩,⟨Z2295,Z5821,Z2295,Z2295⟩⟩,⟨⟨Z271,Z3564,(R Z7360 u28 28),Z271⟩,⟨(R u84 Z1008 84),Z4432,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1712,(R Z5379 u120 120),Z1712,Z1712⟩,⟨(R u108 Z2497 108),(R Z6754 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u65 Z424 65),Z3758,Z7634,(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),Z4630,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1894,Z5501,Z1894,Z1894⟩,⟨Z2671,Z6905,Z2671,Z2671⟩⟩,⟨⟨(R Z649 u79 79),Z4091,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R Z1364 u28 28),(R Z4962 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u100 Z2069 100),(R (R Z5647 u117 117) u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7073,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,Z7247,(R u65 Z34 65)⟩,⟨Z882,Z4320,Z882,Z882⟩,⟨(R u127 Z1592 127),(R Z5289 u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2345 u125 125),(R Z5850 u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z3611,Z7421,(R u7 Z305 7)⟩,⟨Z1032,(R Z4459 u120 120),Z1032,Z1032⟩,⟨Z1746,(R Z5405 u120 120),Z1746,Z1746⟩,⟨(R Z2556 u117 117),Z6786,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z459,Z3824,(R Z7749 u28 28),Z459⟩,⟨(R Z1207 u20 20),Z4674,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1931,Z5553,Z1931,Z1931⟩,⟨Z2738,(R Z6936 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z683,Z4191,Z683,Z683⟩,⟨Z1389,(R Z5008 u117 117),Z1389,Z1389⟩,⟨(R u121 Z2121 121),Z5732,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7104,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3441,Z7275,(R u65 Z67 65)⟩,⟨(R u84 Z906 84),(R Z4356 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1641,Z5321,Z1641,Z1641⟩,⟨Z2403,Z6122,Z2403,Z2403⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3649,Z7463,(R (R u71 Z333 71) u79 79)⟩,⟨Z1079,Z4555,Z1079,Z1079⟩,⟨(R Z1788 u36 36),(R Z5439 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2613,Z6828,Z2613,Z2613⟩⟩,⟨⟨(R u12 Z496 12),Z3868,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u57 Z1250 57),(R (R Z4711 u117 117) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1981 7),(R Z5578 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,Z6983,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z710 7),Z4228,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1458,(R Z5032 u117 117),Z1458,Z1458⟩,⟨Z2189,Z5768,Z2189,Z2189⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7150,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3498,Z7302,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z948 84),Z4399,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1663 1),Z5346,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2444 127),Z6724,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z365 71),Z3715,Z7577,(R u71 Z365 71)⟩,⟨(R Z1127 u118 118),Z4591,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u100 Z1851 100),Z5476,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2649,Z6888,Z2649,Z2649⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4060,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R (R Z1312 u28 28) u58 58),Z4941,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u71 Z2019 71),(R Z5621 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z7048,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z774,Z4262,Z774,Z774⟩,⟨(R Z1497 u125 125),Z5198,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2226,(R Z5798 u117 117),Z2226,Z2226⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7191,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,Z7220,(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R Z4300 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1564,(R Z5244 u120 120),Z1564,Z1564⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5828 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z288,Z3572,Z7403,Z288⟩,⟨(R u84 Z1012 84),Z4438,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1730,Z5385,Z1730,Z1730⟩,⟨Z2507,Z6761,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z431 65),Z3763,(R Z7643 u28 28),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z4638 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1902,Z5515,Z1902,Z1902⟩,⟨Z2694,Z6912,Z2694,Z2694⟩⟩,⟨⟨Z654,Z4099,Z654,Z654⟩,⟨Z1369,Z4969,Z1369,Z1369⟩,⟨Z2083,Z5709,Z2083,Z2083⟩,⟨Z3018,Z7077,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,(R Z7252 u28 28),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),Z4331,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1606,(R Z5299 u117 117),Z1606,Z1606⟩,⟨(R u126 Z2380 126),(R Z5858 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3616,Z7439,(R u7 Z315 7)⟩,⟨Z1049,Z4518,Z1049,Z1049⟩,⟨(R u100 Z1752 100),(R Z5415 u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u54 Z2572 54),Z6792,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z476,Z3835,(R Z7762 u28 28),Z476⟩,⟨(R u84 Z1213 84),(R Z4682 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1951,Z5560,Z1951,Z1951⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6944,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z690,Z4196,Z690,Z690⟩,⟨Z1393,Z5015,Z1393,Z1393⟩,⟨(R u121 Z2128 121),(R Z5743 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7109,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3447,Z7284,(R u65 Z71 65)⟩,⟨Z910,Z4362,Z910,Z910⟩,⟨Z1646,Z5330,Z1646,Z1646⟩,⟨Z2412,Z6286,Z2412,Z2412⟩⟩,⟨⟨(R u7 Z337 7),Z3665,Z7469,(R u7 Z337 7)⟩,⟨(R u54 Z1089 54),Z4564,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u100 Z1794 100),Z5457,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2621,(R Z6841 u28 28),Z2621,Z2621⟩⟩,⟨⟨(R u12 Z503 12),Z3911,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u121 Z1270 121),(R Z4716 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1990 7),Z5601,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2868 127),Z7024,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4240 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5042,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2207,(R Z5775 u117 117),Z2207,Z2207⟩,⟨(R u127 Z3247 127),Z7165,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3505,Z7320,(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,(R Z4408 u117 117),Z969,Z969⟩,⟨(R u1 Z1674 1),Z5364,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6735,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z3722,(R Z7590 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z4597,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5481,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2656,Z6892,Z2656,Z2656⟩⟩,⟨⟨Z599,Z4067,Z599,Z599⟩,⟨Z1336,Z4945,Z1336,Z1336⟩,⟨Z2030,(R Z5629 u120 120),Z2030,Z2030⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7054,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z778,Z4271,Z778,Z778⟩,⟨(R u126 Z1533 126),(R Z5205 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2241,(R Z5803 u117 117),Z2241,Z2241⟩,⟨Z3317,Z7195,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39548 ok39548)
