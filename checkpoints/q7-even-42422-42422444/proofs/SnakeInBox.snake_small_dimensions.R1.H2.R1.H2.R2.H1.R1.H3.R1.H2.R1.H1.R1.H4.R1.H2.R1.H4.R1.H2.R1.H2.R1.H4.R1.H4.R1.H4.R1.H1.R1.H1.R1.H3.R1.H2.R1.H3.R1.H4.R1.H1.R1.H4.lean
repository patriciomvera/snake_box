import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s27613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008905281906409524) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 981879283478380588) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 981902374564741206) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 6494019617145101828134) (lf 2007219) (lf 2007219))) (node (node (lf 684626317392527492) (lf 9060532296) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719403) (lf 98964503035956) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502259728) (lf 134702523793446) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3326221) (lf 1071967769371279434) (lf 3326221) (lf 3326221))) (node (node (lf 10134659219) (lf 7084360455804573614104) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 1008918473160097850) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348761) (lf 999900281473581064) (lf 53332287348761) (lf 53332287348761)) (lf 3260741)) (node (node (lf 10404368998033136959498) (lf 810742494819418156) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953559225) (lf 981901273039798344) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 8191029990041315360788) (lf 1843297) (lf 1843297)) (lf 3219847))) (node (node (node (lf 1597573) (lf 1008906381149601846) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 98960878813236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 119855223980122) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 999890383050309670) (lf 8523800663) (lf 8523800663))) (node (node (lf 13758505101) (lf 116555078336523) (lf 13758505101) (lf 13758505101)) (node (lf 16040452267) (lf 954863182198407222) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1103490773510832196) (lf 14295916691) (lf 14295916691)) (lf 3293463)) (node (node (lf 12147925139) (lf 819738703118647320) (lf 12147925139) (lf 12147925139)) (node (lf 12953526455) (lf 123153356161082) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 936823495189987336) (lf 1794139) (lf 1794139)) (lf 3342667)) (node (node (lf 1810573) (lf 819749698637578284) (lf 1810573) (lf 1810573)) (node (lf 14161633475) (lf 123152013983816) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 1071957876316946452) (lf 1859747) (lf 1859747)) (lf 83572212318232))) (node (node (node (lf 2483134469) (lf 119852807700491) (lf 2483134469) (lf 2483134469)) (node (lf 1515685) (lf 954862082686779444) (lf 1515685) (lf 1515685)) (node (lf 990904631520952460) (lf 1103472077786349576) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1810621) (lf 891817192172601406) (lf 1810621) (lf 1810621))) (node (node (lf 1433739) (lf 123154362826848) (lf 1433739) (lf 1433739)) (node (lf 1581233) (lf 8265105215404137693238) (lf 1581233) (lf 1581233)) (node (lf 1098999269653364932) (lf 6124985639985762959368) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244331)) (node (node (lf 84022336846697872777953286) (lf 864774699795087384) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685058221) (lf 8043699256020504772672) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 7674512144379207122956) (lf 14832853205) (lf 14832853205)) (lf 3440987)) (node (node (lf 14966579355) (lf 8265006130714777223212) (lf 14966579355) (lf 14966579355)) (node (lf 116561924366530) (lf 963882478899740748) (lf 116561924366530) (lf 116561924366530)) (node (lf 15973564586) (lf 6494019608349008805910) (lf 15973564586) (lf 15973564586)) (lf 94561892663307))) (node (node (node (lf 188423) (lf 954868683179196480) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 954862085505450036) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 134702523645972) (lf 16040730831) (lf 16040730831)) (node (lf 3326211) (lf 7305793463174249873470) (lf 3326211) (lf 3326211))) (node (node (lf 9731940489) (lf 9329115238) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 954868679756480570) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653068487) (lf 693629115311538184) (lf 135804653068487) (lf 135804653068487)) (lf 3359035)) (node (node (lf 48929945346069) (lf 954846691940007960) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691372703) (lf 981890278594658368) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451407) (lf 7010555458514021908492) (lf 69825364451407) (lf 69825364451407)) (lf 3285391)) (node (node (lf 15101075601) (lf 8043699245025388494892) (lf 15101075601) (lf 15101075601)) (node (lf 117661100425350) (lf 963886876543598676) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040730801) (lf 6493992588950267789338) (lf 16040730801) (lf 16040730801)) (lf 94566456066055)))) (node (node (node (node (lf 548871) (lf 98965107179572) (lf 548871) (lf 548871)) (node (lf 55528894275619) (lf 1008900881376870444) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175256455500754599946) (lf 1008923972329013334) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859795) (lf 882806693175001126) (lf 1859795) (lf 1859795))) (node (node (lf 614411) (lf 9060728904) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 100060390441014) (lf 3154468903) (lf 3154468903)) (node (lf 14027432081) (lf 134702523875376) (lf 14027432081) (lf 14027432081)) (lf 3260687)) (node (node (lf 14161207443) (lf 8043591147639215128600) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 112158642372666) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 7674701293364533772296) (lf 53332287332425) (lf 53332287332425)) (lf 3227975)) (node (node (lf 120407194820755) (lf 810742497637990444) (lf 120407194820755) (lf 120407194820755)) (node (lf 1597507) (lf 116556688949320) (lf 1597507) (lf 1597507)) (node (lf 193520556818512) (lf 7010510426915794632724) (lf 193520556818512) (lf 193520556818512)) (lf 3408255))) (node (node (node (lf 1204363) (lf 100064887242806) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 1008905279020417076) (lf 12282355879) (lf 12282355879)) (node (lf 5436448781) (lf 123153758847072) (lf 5436448781) (lf 5436448781)) (node (lf 7986667575) (lf 855785096081817648) (lf 7986667575) (lf 7986667575))) (node (node (lf 13758734477) (lf 116557293273172) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715651750) (lf 100062269603894) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1103512763743715396) (lf 14698569923) (lf 14698569923)) (lf 3244315)) (node (node (lf 12147957909) (lf 918817891968040984) (lf 12147957909) (lf 12147957909)) (node (lf 12416622745) (lf 8053899322) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224275482) (lf 8781650052977196253192) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342673)) (node (node (lf 2080595991) (lf 954857684640153644) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692867) (lf 8053882952) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808365607) (lf 8781532965983954173972) (lf 61029808365607) (lf 61029808365607)) (lf 954846692946640920))) (node (node (node (lf 9463472261) (lf 6711361547) (lf 9463472261) (lf 9463472261)) (node (lf 1515657) (lf 98962757976116) (lf 1515657) (lf 1515657)) (node (lf 5436465223) (lf 1103486371437723656) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563640382) (lf 891820490707484740) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695879) (lf 123154362990688) (lf 1695879) (lf 1695879)) (node (lf 3557187619) (lf 981884782378696758) (lf 3557187619) (lf 3557187619)) (node (lf 1098999269653250196) (lf 7674512142180183867400) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3211569)) (node (node (lf 84023517546408279781031942) (lf 1008889885857742872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 918839885153534016) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 6272568601973985820684) (lf 15101305037) (lf 15101305037)) (lf 3318163)) (node (node (lf 1302681) (lf 864785694911365164) (lf 1302681) (lf 1302681)) (node (lf 954875284410613892) (lf 981896877409255500) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 630829) (lf 101165136805910) (lf 630829) (lf 630829)) (lf 918828891312324652))) (node (node (node (lf 1237127) (lf 105559961894923) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 963869284760207412) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 1103472078725873686) (lf 14966972615) (lf 14966972615)) (node (lf 3383707) (lf 936853182003937342) (lf 3383707) (lf 3383707))) (node (node (lf 1187977) (lf 6641602569237720039448) (lf 1187977) (lf 1187977)) (node (lf 9002857885867424759972) (lf 105561169854522) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 7305658325498614562824) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3277119)) (node (node (lf 84122774184073) (lf 963853891194765336) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935485086) (lf 1008911877701107776) (lf 105565935485086) (lf 105565935485086)) (node (lf 105785658223678075989245982) (lf 936849886958714892) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391859)) (node (node (lf 2885984291) (lf 8043735273822407524396) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 981901275455766612) (lf 48933166964805) (lf 48933166964805)) (node (lf 17248690353) (lf 891797394520850458) (lf 17248690353) (lf 17248690353)) (lf 98959939239947)))) (node (node (node (node (lf 286739) (lf 98964502642699) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 94566456524844) (lf 11611185315) (lf 11611185315)) (node (lf 13893198019) (lf 117656200872022) (lf 13893198019) (lf 13893198019)) (node (lf 2007253) (lf 101166210547750) (lf 2007253) (lf 2007253))) (node (node (lf 1663115) (lf 112157031759883) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 100063611666486) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1103503966308384816) (lf 5839167571) (lf 5839167571)) (lf 3195157)) (node (node (lf 29138736029715) (lf 810731504266543128) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925158) (lf 116556286296122) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 7674728314962298044424) (lf 48933972287513) (lf 48933972287513)) (lf 3408201)) (node (node (lf 1548443) (lf 7084369473998944649260) (lf 1548443) (lf 1548443)) (node (lf 5570617411) (lf 117654589980744) (lf 5570617411) (lf 5570617411)) (node (lf 15101321425) (lf 7231916391796985692180) (lf 15101321425) (lf 15101321425)) (lf 83571943604235))) (node (node (node (lf 1597587) (lf 4832313355) (lf 1597587) (lf 1597587)) (node (lf 1368229) (lf 7527136372163099492404) (lf 1368229) (lf 1368229)) (node (lf 114912724082829) (lf 8053899364) (lf 114912724082829) (lf 114912724082829)) (node (lf 25233924214) (lf 101166881636400) (lf 25233924214) (lf 25233924214))) (node (node (lf 647199) (lf 117654589980683) (lf 647199) (lf 647199)) (node (lf 1369129474381430800) (lf 7896125297933001785398) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 46734814781461) (lf 134703731114058) (lf 46734814781461) (lf 46734814781461)) (lf 3162407)) (node (node (lf 12147925125) (lf 83569595072536) (lf 12147925125) (lf 12147925125)) (node (lf 34638576050203) (lf 963875879145504832) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 6124985642184786214924) (lf 122610245066955) (lf 122610245066955)) (lf 3490133)) (node (node (lf 6375596055) (lf 94564711350316) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 8456699976) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219142) (lf 936830092259754004) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 83571944243224))) (node (node (node (lf 10000375941) (lf 8053538827) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 8043699249423435006004) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 134699301928968) (lf 6375989323) (lf 6375989323)) (node (lf 17248821441) (lf 936857586492899398) (lf 17248821441) (lf 17248821441))) (node (node (lf 7600842271574581133446) (lf 9060532324) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170915) (lf 1008906380545622070) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 828744803935240200) (lf 52232775720983) (lf 52232775720983)) (lf 3391797)) (node (node (lf 118209782210711) (lf 83571340017688) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356211759) (lf 8265096213702441074752) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810637) (lf 6493947545257412608012) (lf 1810637) (lf 1810637)) (lf 3490145)) (node (node (lf 1253521) (lf 981879282807144492) (lf 1253521) (lf 1253521)) (node (lf 56630687899719) (lf 112158239916108) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503584176538181550126) (lf 882787996242837526) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 981879286095626284))) (node (node (node (lf 40133852209157) (lf 105562176995392) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390243469) (lf 981883682867068980) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 134702523695130) (lf 53331750412365) (lf 53331750412365)) (node (lf 3260681) (lf 8191246189211708604484) (lf 3260681) (lf 3260681))) (node (node (lf 1712273) (lf 7527046284777389129752) (lf 1712273) (lf 1712273)) (node (lf 1499191) (lf 119852807815226) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 7305703361494888349704) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3408193)) (node (node (lf 101715094462601) (lf 981868290106933272) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028272) (lf 105561170165824) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245099727) (lf 882782498684698636) (lf 122610245099727) (lf 122610245099727)) (lf 3375481)) (node (node (lf 6644097059) (lf 954857687458938924) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964745) (lf 1008922873220038740) (lf 48933166964745) (lf 48933166964745)) (node (lf 974899) (lf 7010528450110397169700) (lf 974899) (lf 974899)) (lf 918833285130780683)))) (node (node (node (node (lf 1106053) (lf 100064886849590) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 819754093060210740) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 1008926171754922074) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 882796792335859750) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 963886877550231636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 8265006136212335362102) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 134704134553680) (lf 6107619411) (lf 6107619411)) (lf 3162391)) (node (node (lf 46732801122309) (lf 7527091320773662916632) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653868811560468630) (lf 119853479051322) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769369) (lf 7674737322161552801800) (lf 66526963769369) (lf 66526963769369)) (lf 3162443)) (node (node (lf 1220749) (lf 8043600165833586163756) (lf 1220749) (lf 1220749)) (node (lf 15235326147) (lf 119853479051336) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564942032) (lf 891813891221798932) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 117656804573195))) (node (node (node (lf 1409359877) (lf 116553870163979) (lf 1409359877) (lf 1409359877)) (node (lf 1368201) (lf 8265006135112823734324) (lf 1368201) (lf 1368201)) (node (lf 114912724033677) (lf 1103458883646619656) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105565) (lf 891809489148756016) (lf 2105565) (lf 2105565))) (node (node (lf 1302673) (lf 119854821228555) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 918834387998048310) (lf 12953460909) (lf 12953460909)) (node (lf 1531270608053633044) (lf 5460866824533992112136) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309863)) (node (node (lf 1237015) (lf 7822284261949826400280) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 105561169920064) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253801626) (lf 7010429357724455305228) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277145)) (node (node (lf 1564831) (lf 7527136367765052981292) (lf 1564831) (lf 1564831)) (node (lf 97926681115941660810297348) (lf 954875279644983372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040878251) (lf 7305649325995941199894) (lf 16040878251) (lf 16040878251)) (lf 83571944439832))) (node (node (node (lf 13221666949) (lf 8456192011) (lf 13221666949) (lf 13221666949)) (node (lf 11745452195) (lf 918833288486420532) (lf 11745452195) (lf 11745452195)) (node (lf 7449862223) (lf 1103492968776024076) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 111063023157322) (lf 3227907) (lf 3227907))) (node (node (lf 5435957261) (lf 9329115236) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 100064014680118) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 675614716802023432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3359031)) (node (node (lf 7896026205551489900678) (lf 7896161310237346398232) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638576148527) (lf 8265105220901695832128) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 828753600296828940) (lf 69825498701915) (lf 69825498701915)) (lf 3359079)) (node (node (lf 1843345) (lf 94566053642284) (lf 1843345) (lf 1843345)) (node (lf 98531217821732469624815622) (lf 112158642733132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2105583) (lf 936831191771381782) (lf 2105583) (lf 2105583)) (lf 94564845453323))) (node (node (node (lf 9740205138888510980100) (lf 119855827861576) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846773498580123788) (lf 1008905280631341108) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750363153) (lf 1103490771363348516) (lf 53331750363153) (lf 53331750363153)) (node (lf 3195149) (lf 936857580050448454) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 774702705502683160) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 8456306746) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 891813890416492552) (lf 66526426882133) (lf 66526426882133)) (lf 3547567)) (node (node (lf 828746454143238280) (lf 83570937593880) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691389105) (lf 112156897542216) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708973726) (lf 6272568606372032331796) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3473785)) (node (node (lf 15235063971) (lf 963864885103083564) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 116556689096788) (lf 48933703852041) (lf 48933703852041)) (node (lf 1666396739890462770) (lf 7674737337554715590692) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 963869285364187188))))) (node (node (node (node (node (lf 155653) (lf 98962757812235) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 981879284820557868) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 981902374967394390) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 828755801064947750) (lf 2023651) (lf 2023651))) (node (node (lf 106507) (lf 6845693963) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 98964100399156) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 1103490771497566246) (lf 14027448525) (lf 14027448525)) (node (lf 3162383) (lf 999913472794493008) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 810731500642664472) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 112156897542202) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 1071957875511640072) (lf 66526426882121) (lf 66526426882121)) (lf 3342661)) (node (node (lf 85232590957989897410068490) (lf 7084360466799689891884) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526449) (lf 1008922871206674504) (lf 12953526449) (lf 12953526449)) (node (lf 53332690018385) (lf 7305649324896429572116) (lf 53332690018385) (lf 53332690018385)) (lf 3416479))) (node (node (node (lf 1204359) (lf 100064887078966) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 918833285130829876) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5167996941) (lf 119855224127578) (lf 5167996941) (lf 5167996941)) (node (lf 8523800631) (lf 7010555475006696325162) (lf 8523800631) (lf 8523800631))) (node (node (lf 112711552868493) (lf 116557293224020) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 963870381587365942) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 1103496271069052996) (lf 14698602707) (lf 14698602707)) (lf 3326231)) (node (node (lf 14295408787) (lf 819738703521300504) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719513) (lf 123153758814266) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909905947) (lf 8191291192222633558024) (lf 52232909905947) (lf 52232909905947)) (lf 3178833)) (node (node (lf 12684796045) (lf 864785690750566444) (lf 12684796045) (lf 12684796045)) (node (lf 15235375299) (lf 123152148201544) (lf 15235375299) (lf 15235375299)) (node (lf 6778806341) (lf 7305766418486741418004) (lf 6778806341) (lf 6778806341)) (lf 864774700399067160))) (node (node (node (lf 4630618117) (lf 119856096297018) (lf 4630618117) (lf 4630618117)) (node (lf 1351817) (lf 963869282075738164) (lf 1351817) (lf 1351817)) (node (lf 990906280989720716) (lf 1103473177297993736) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140753864720572) (lf 909831590682116158) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1695883) (lf 123154631262304) (lf 1695883) (lf 1695883)) (node (lf 1450129) (lf 963870382527004726) (lf 1450129) (lf 1450129)) (node (lf 1098999269653364884) (lf 828743704423596040) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260715)) (node (node (lf 84023517438318590189256710) (lf 918817891968155672) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548469) (lf 8265060184905422045248) (lf 1548469) (lf 1548469)) (node (lf 14832853197) (lf 666609716570521612) (lf 14832853197) (lf 14832853197)) (lf 3539291)) (node (node (lf 12819095703) (lf 864785693166534700) (lf 12819095703) (lf 12819095703)) (node (lf 954875284410613892) (lf 8265123241897275113548) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15168258218) (lf 792716003695263766) (lf 15168258218) (lf 15168258218)) (lf 94567328596012))) (node (node (node (lf 319495) (lf 954868683447631936) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 8043744285419708792884) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1103489670777962516) (lf 13893198023) (lf 13893198023)) (node (lf 3449251) (lf 7674728344649111994430) (lf 3449251) (lf 3449251))) (node (node (lf 1187981) (lf 8456552459) (lf 1187981) (lf 1187981)) (node (lf 169328347742228) (lf 963875879145439290) (lf 169328347742228) (lf 169328347742228)) (node (lf 122609976533143) (lf 7305649318299359805448) (lf 122609976533143) (lf 122609976533143)) (lf 3391803)) (node (node (lf 48929945346057) (lf 954846692342661144) (lf 48929945346057) (lf 48929945346057)) (node (lf 864796144030826654) (lf 981890279936835648) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364418591) (lf 7305703363693911605260) (lf 69825364418591) (lf 69825364418591)) (lf 3309935)) (node (node (lf 1008911880251703440) (lf 8265060173910305767468) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 117661570228358) (lf 963886876946251860) (lf 117661570228358) (lf 117661570228358)) (node (lf 2105553) (lf 828753601236353050) (lf 2105553) (lf 2105553)) (lf 94567329153068)))) (node (node (node (node (lf 155659) (lf 98964099989515) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 1008900882584829996) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893214411) (lf 117655798054998) (lf 13893214411) (lf 13893214411)) (node (lf 1859763) (lf 891813892429758502) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 963882479503720524) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 918834384642457654) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 1103489672657010736) (lf 15101206673) (lf 15101206673)) (lf 3293455)) (node (node (lf 12013756563) (lf 8264952076524132401176) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 981901273039798330) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 855758701897170952) (lf 66526963769429) (lf 66526963769429)) (lf 3260743)) (node (node (lf 981871590588432522) (lf 810742498980167724) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4765294659) (lf 981902372551442504) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 7231871355800711905300) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3441023))) (node (node (node (lf 1335435) (lf 100064618856502) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 98962757861428) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5167947789) (lf 123153356210272) (lf 5167947789) (lf 5167947789)) (node (lf 16577650871) (lf 882806693846089776) (lf 16577650871) (lf 16577650871))) (node (node (lf 7527046280383705464964) (lf 981902375571374166) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 100063611781174) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1103496271203270726) (lf 14698569875) (lf 14698569875)) (lf 3277083)) (node (node (lf 14295441557) (lf 954846689523875864) (lf 14295441557) (lf 14295441557)) (node (lf 12953526425) (lf 8456699962) (lf 12953526425) (lf 12953526425)) (node (lf 1558297154224209946) (lf 5534689831825006821388) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375445)) (node (node (lf 4228112411) (lf 963864884029112364) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 8456536136) (lf 55531042021443) (lf 55531042021443)) (node (lf 56631493189671) (lf 7674737328758622568468) (lf 56631493189671) (lf 56631493189671)) (lf 963853892201398296))) (node (node (node (lf 10000343173) (lf 9328951354) (lf 10000343173) (lf 10000343173)) (node (lf 828759099600830600) (lf 98964100153396) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376005711) (lf 1103489669972656136) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563509310) (lf 936856486981271620) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1433759) (lf 123153356161035) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 981884782781349942) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 666607517547266056) (lf 1761367) (lf 1761367)) (lf 3244337)) (node (node (lf 118208171548823) (lf 83569595187224) (lf 118208171548823) (lf 118208171548823)) (node (lf 35738356244527) (lf 918839885556187200) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843421) (lf 7305586270103599759372) (lf 1843421) (lf 1843421)) (lf 3342687)) (node (node (lf 1581215) (lf 918828887084433452) (lf 1581215) (lf 1581215)) (node (lf 116561924366468) (lf 1008918473562914892) (lf 116561924366468) (lf 116561924366468)) (node (lf 1957999) (lf 999900282413105174) (lf 1957999) (lf 1957999)) (lf 954857688331354156))) (node (node (node (lf 1368199) (lf 105562176946240) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 8265123228703135580212) (lf 3288703013) (lf 3288703013)) (node (lf 16040714439) (lf 134702523662358) (lf 16040714439) (lf 16040714439)) (node (lf 3178761) (lf 999903577189843006) (lf 3178761) (lf 3178761))) (node (node (lf 11879456905) (lf 774702702684110872) (lf 11879456905) (lf 11879456905)) (node (lf 9002857885867424759956) (lf 112155286896698) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 747672310840082440) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309887)) (node (node (lf 101715094462613) (lf 963853891597418520) (lf 101715094462613) (lf 101715094462613)) (node (lf 864796144030826654) (lf 1008911878103760960) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195735) (lf 101164465717260) (lf 123710025195735) (lf 123710025195735)) (lf 3424627)) (node (node (lf 6644080675) (lf 8265096202707324796972) (lf 6644080675) (lf 6644080675)) (node (lf 40136939708425) (lf 1008922871475208276) (lf 40136939708425) (lf 40136939708425)) (node (lf 140753461969072) (lf 6272640672762163413028) (lf 140753461969072) (lf 140753461969072)) (lf 98965375107124)))) (node (node (node (node (lf 548883) (lf 100064618299446) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 94566053888044) (lf 12148056227) (lf 12148056227)) (node (lf 14698537163) (lf 1008926170010091610) (lf 14698537163) (lf 14698537163)) (node (lf 2007221) (lf 999900283486847014) (lf 2007221) (lf 2007221))) (node (node (lf 1155085) (lf 112159246712908) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 100064014319670) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 134702926594110) (lf 6107603027) (lf 6107603027)) (lf 3227925)) (node (node (lf 46732801122323) (lf 819738698957897752) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925142) (lf 1008923970718318650) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865689) (lf 882780299661443080) (lf 66526426865689) (lf 66526426865689)) (lf 3424585)) (node (node (lf 1810587) (lf 819749695013699628) (lf 1810587) (lf 1810587)) (node (lf 13356277955) (lf 117655797940296) (lf 13356277955) (lf 13356277955)) (node (lf 17248821471) (lf 7305703368091958116372) (lf 17248821471) (lf 17248821471)) (lf 100064618266635))) (node (node (node (lf 1597603) (lf 112155286781959) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 7822284277342989189172) (lf 12416589991) (lf 12416589991)) (node (lf 121509793849541) (lf 8456552548) (lf 121509793849541) (lf 121509793849541)) (node (lf 206716307161176) (lf 7305793455477668479024) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81605370723245044590002182) (lf 117656804851798) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369129474381414416) (lf 8265060179407863906358) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 48933972254741) (lf 134704133767248) (lf 48933972254741) (lf 48933972254741)) (lf 3211559)) (node (node (lf 14295408773) (lf 83570937249816) (lf 14295408773) (lf 14295408773)) (node (lf 1414164371814629418) (lf 981890277923422272) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 6272559594774731063308) (lf 122610245001371) (lf 122610245001371)) (lf 3539285)) (node (node (lf 6375858207) (lf 94566053527596) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 8265096220299510841420) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219110) (lf 999880487445659668) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 83569729011723))) (node (node (node (lf 11074117765) (lf 9329115194) (lf 11074117765) (lf 11074117765)) (node (lf 10994520702000933650442) (lf 8265060178308352278580) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731147) (lf 1103503963624030216) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 108863999901766) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 6845923339) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 100063612010550) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 7231799291609604079624) (lf 48934106488855) (lf 48934106488855)) (lf 3424565)) (node (node (lf 6715326495144419672198) (lf 7822338305145354944536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356211743) (lf 954868680830386240) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826911) (lf 7010501415318493364236) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 1581209) (lf 1008900880974020652) (lf 1581209) (lf 1581209)) (node (lf 56630687883331) (lf 112158642569292) (lf 56630687883331) (lf 56630687883331)) (node (lf 13503584176538181550126) (lf 7674737329858134196246) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1008900883591462956))) (node (node (node (lf 40133852274697) (lf 112159246352456) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511117) (lf 981883683269722164) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412361) (lf 134700509888538) (lf 53331750412361) (lf 53331750412361)) (node (lf 3293449) (lf 936856480538820676) (lf 3293449) (lf 3293449))) (node (node (lf 14027202705) (lf 7822194189957278826520) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680295) (lf 123151745351738) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798001593970114710) (lf 792708307113869320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440961)) (node (node (lf 10268876937) (lf 1008889886126374936) (lf 10268876937) (lf 10268876937)) (node (lf 21475369022) (lf 105561572966464) (lf 21475369022) (lf 21475369022)) (node (lf 122610245099679) (lf 891789697939456012) (lf 122610245099679) (lf 122610245099679)) (lf 3408249)) (node (node (lf 11208532131) (lf 8043744281021662281772) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 116556286427220) (lf 48933703852101) (lf 48933703852101)) (node (lf 811091) (lf 7010555471708161441828) (lf 811091) (lf 811091)) (lf 918833289358835764)))) (node (node (node (node (lf 1138821) (lf 954863185621057590) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 7822239241346715402292) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 119854821310554) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 7674737338654227218470) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887797121270329483274) (lf 1008922873824018516) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16040468655) (lf 864791190724673590) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 16443179096) (lf 14430150867) (lf 14430150867)) (lf 3211543)) (node (node (lf 10182981044251920580612) (lf 7822239225953552613400) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115288719541) (lf 119854821228602) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426767385) (lf 891787498916200456) (lf 66526426767385) (lf 66526426767385)) (lf 3195211)) (node (node (lf 1548437) (lf 8264961094718503436332) (lf 1548437) (lf 1548437)) (node (lf 13624729795) (lf 119853613269064) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 909828289731313684) (lf 1859683) (lf 1859683)) (lf 774702708119928856))) (node (node (node (lf 2483101701) (lf 116557561364538) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 864790091213045812) (lf 12416589989) (lf 12416589989)) (node (lf 990906280989769924) (lf 1103463281693196296) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2105533) (lf 936845485422542896) (lf 2105533) (lf 2105533))) (node (node (lf 1433745) (lf 119856096542810) (lf 1433745) (lf 1433745)) (node (lf 1450157) (lf 8265096208204882935862) (lf 1450157) (lf 1450157)) (node (lf 1531272257522401300) (lf 7305541231908302716936) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326247)) (node (node (lf 30238247673875) (lf 8265006119719660945432) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953559221) (lf 105561572573248) (lf 12953559221) (lf 12953559221)) (node (lf 990912328639266970) (lf 7231790286609372577804) (lf 990912328639266970) (lf 990912328639266970)) (lf 3342681)) (node (node (lf 1826975) (lf 7822284272944942678060) (lf 1826975) (lf 1826975)) (node (lf 97926681115943860034904068) (lf 8043744298613848326220) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040681643) (lf 738672808166719510) (lf 16040681643) (lf 16040681643)) (lf 810742494416699403))) (node (node (node (lf 13221798021) (lf 105562176553024) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 8265096207105371308084) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 134699570364428) (lf 14027448523) (lf 14027448523)) (node (lf 3260675) (lf 114361558040656) (lf 3260675) (lf 3260675))) (node (node (lf 3288473609) (lf 8456536071) (lf 3288473609) (lf 3288473609)) (node (lf 29140480991253) (lf 100064014827574) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 8191029983444245594120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408183)) (node (node (lf 7896026205551422750854) (lf 8265096191712208519192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216705591) (lf 963875880085143616) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 7305658327697637818380) (lf 69825498701911) (lf 69825498701911)) (lf 3424615)) (node (node (lf 1843393) (lf 94566456295468) (lf 1843393) (lf 1843393)) (node (lf 98531217821735768159698950) (lf 8043744303011894837332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958097) (lf 999881586957287446) (lf 1958097) (lf 1958097)) (lf 94567060668460))) (node (node (node (lf 9740205143286557491204) (lf 123154362794056) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 846771849111306380) (lf 1008905281033994292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553310987325458780586000) (lf 1103496268921569316) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 8191291226307494019142) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 774702706844860440) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 954875276826345530) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603545) (lf 909828288926007304) (lf 48934106603545) (lf 48934106603545)) (lf 3178821)) (node (node (lf 1269787) (lf 83571340247064) (lf 1269787) (lf 1269787)) (node (lf 12953575609) (lf 112158239719496) (lf 12953575609) (lf 12953575609)) (node (lf 1008928926708908190) (lf 828744804740546580) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506553)) (node (node (lf 11476983971) (lf 963864886311043116) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473106039095364) (lf 116556689244244) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2023669) (lf 891802892078989348) (lf 2023669) (lf 2023669)) (lf 981883680853491723))))) (node (node (node (node (node (lf 286725) (lf 98965107032116) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 981879285223211052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175202411205714526218) (lf 1008923970986836054) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023635) (lf 828759099599880230) (lf 2023635) (lf 2023635))) (node (node (lf 221195) (lf 9060679752) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 98964503052340) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 134701315194918) (lf 15101206735) (lf 15101206735)) (node (lf 3211535) (lf 1071971067906162768) (lf 3211535) (lf 3211535))) (node (node (lf 10403111059) (lf 7527082313574408159256) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 112157031759930) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106505241) (lf 7231979435594699227144) (lf 48934106505241) (lf 48934106505241)) (lf 3162439)) (node (node (lf 14698143899) (lf 810742495758942252) (lf 14698143899) (lf 14698143899)) (node (lf 17248559289) (lf 116554944118856) (lf 17248559289) (lf 17248559289)) (node (lf 1585320401457315920) (lf 738671708655091732) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359103))) (node (node (node (lf 1335431) (lf 100064618659894) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 954862082686664756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436448837) (lf 123152148234336) (lf 5436448837) (lf 5436448837)) (node (lf 7986798679) (lf 855785095679164458) (lf 7986798679) (lf 7986798679))) (node (node (lf 11610988677) (lf 116557561659476) (lf 11610988677) (lf 11610988677)) (node (lf 16040452263) (lf 981884780365283382) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 134703328460868) (lf 14430134467) (lf 14430134467)) (lf 3162395)) (node (node (lf 117110136283283) (lf 864774695634288664) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639129) (lf 8053882938) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 999873890375893000) (lf 52232909840411) (lf 52232909840411)) (lf 3211601)) (node (node (lf 990895282450497676) (lf 94562832302124) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8338874188302428700867) (lf 123153356161096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778560549) (lf 7305793440084505690132) (lf 6778560549) (lf 6778560549)) (lf 83571943997464))) (node (node (node (lf 2483200005) (lf 123154362794042) (lf 2483200005) (lf 2483200005)) (node (lf 1515697) (lf 981883680853655604) (lf 1515697) (lf 1515697)) (node (lf 1695823) (lf 1103478674856214536) (lf 1695823) (lf 1695823)) (node (lf 69826438225983) (lf 936853188446388286) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302663) (lf 123154362843232) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 963870383869182006) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 7231790284410349322248) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3309867)) (node (node (lf 84023517546404981246148614) (lf 954846689523990552) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548461) (lf 918839883811356736) (lf 1548461) (lf 1548461)) (node (lf 1810651) (lf 8191020978444014092300) (lf 1810651) (lf 1810651)) (lf 3244383)) (node (node (lf 14966579351) (lf 864785693300752428) (lf 14966579351) (lf 14966579351)) (node (lf 112163408068740) (lf 981896875664425036) (lf 112163408068740) (lf 112163408068740)) (node (lf 827469) (lf 855785094336987158) (lf 827469) (lf 827469)) (lf 864785695783780396))) (node (node (node (lf 581639) (lf 963875882433953856) (lf 581639) (lf 581639)) (node (lf 3020251173) (lf 8265105214304626065460) (lf 3020251173) (lf 3020251173)) (node (lf 14966972619) (lf 1103490770289606676) (lf 14966972619) (lf 14966972619)) (node (lf 3514795) (lf 7674737351848366751806) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 9060728952) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 1008911876090232890) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 738665111585325064) (lf 135804653068439) (lf 135804653068439)) (lf 3440955)) (node (node (lf 48929945329673) (lf 8043744270026546003992) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935550638) (lf 981890280339488832) (lf 105565935550638) (lf 105565935550638)) (node (lf 105784551419033653416149022) (lf 855785093665898508) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3482023)) (node (node (lf 1335331) (lf 918828890037256236) (lf 1335331) (lf 1335331)) (node (lf 963883583311200390) (lf 8265123246295321624660) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2105521) (lf 101165405241370) (lf 2105521) (lf 2105521)) (lf 819754097288069172)))) (node (node (node (node (lf 286731) (lf 98965375615028) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 1008900882987483180) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758980291) (lf 117656200708182) (lf 13758980291) (lf 13758980291)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 112156897542151) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 1008906378532044854) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 1103490772168654896) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326223)) (node (node (lf 7748434236364146507923) (lf 810731502521712664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 1008922871206674490) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332377) (lf 8191210127429340741640) (lf 53332287332377) (lf 53332287332377)) (lf 3293511)) (node (node (lf 1269909) (lf 810742499382820908) (lf 1269909) (lf 1269909)) (node (lf 5033730115) (lf 1008923970718318664) (lf 5033730115) (lf 5033730115)) (node (lf 193520556769360) (lf 7305658332095684329492) (lf 193520556769360) (lf 193520556769360)) (lf 3506559))) (node (node (node (lf 1597579) (lf 105557411708939) (lf 1597579) (lf 1597579)) (node (lf 12416508069) (lf 98964100038708) (lf 12416508069) (lf 12416508069)) (node (lf 114912724082885) (lf 123153758863456) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577642678) (lf 891813893100847152) (lf 16577642678) (lf 16577642678))) (node (node (lf 253969) (lf 1008923973335646294) (lf 253969) (lf 253969)) (node (lf 11215908654132681342992) (lf 100064014434358) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 134703462678598) (lf 1744981) (lf 1744981)) (lf 3227941)) (node (node (lf 117108257235077) (lf 981868287690752024) (lf 117108257235077) (lf 117108257235077)) (node (lf 864792845495992472) (lf 918839882200711232) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1558295504352788506) (lf 5682263784414951669772) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391829)) (node (node (lf 6375596059) (lf 981879282807029804) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 8053899336) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 891794095985967124) (lf 61029808136231) (lf 61029808136231)) (lf 981868290979348504))) (node (node (node (lf 11074084997) (lf 6845579275) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 98964502806580) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1103490769484300296) (lf 7449747535) (lf 7449747535)) (node (lf 2105569) (lf 107764488273988) (lf 2105569) (lf 2105569))) (node (node (lf 1695903) (lf 123154631426144) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 1008906378800791606) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587207) (lf 8191020976244990836744) (lf 48934106587207) (lf 48934106587207)) (lf 3309873)) (node (node (lf 118209782161559) (lf 83569729404952) (lf 118209782161559) (lf 118209782161559)) (node (lf 35738356244511) (lf 7896161332227578953792) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 675616915825278988) (lf 14832804045) (lf 14832804045)) (lf 3408225)) (node (node (lf 1843359) (lf 954857684640268332) (lf 1843359) (lf 1843359)) (node (lf 1630279) (lf 1008918474770874444) (lf 1630279) (lf 1630279)) (node (lf 1648378493358686254) (lf 7305766419586253045782) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 963864887317676076))) (node (node (node (lf 1630343) (lf 105561169854475) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 981883681524891700) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1103490770423824406) (lf 16040845519) (lf 16040845519)) (node (lf 3211529) (lf 7674737355146901635140) (lf 3211529) (lf 3211529))) (node (node (lf 14026940553) (lf 7084324427007554584600) (lf 14026940553) (lf 14026940553)) (node (lf 9002857884217955877012) (lf 116553870278714) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 7305676339897124077576) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3350935)) (node (node (lf 10268893321) (lf 8265123213309972791320) (lf 10268893321) (lf 10268893321)) (node (lf 105015575691422) (lf 105561170149440) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025162959) (lf 7305766414088694906892) (lf 123710025162959) (lf 123710025162959)) (lf 3506547)) (node (node (lf 2886000675) (lf 954857685714108460) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 1008922871609426004) (lf 48933703852103) (lf 48933703852103)) (node (lf 974947) (lf 828753601907441700) (lf 974947) (lf 974947)) (lf 864790088797028363)))) (node (node (node (node (lf 548899) (lf 100064886734902) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 94566456541228) (lf 12148121765) (lf 12148121765)) (node (lf 14698504387) (lf 1008926170144309338) (lf 14698504387) (lf 14698504387)) (node (lf 2023543) (lf 1071957877524906022) (lf 2023543) (lf 2023543))) (node (node (lf 9887652990688889487364) (lf 112158239719435) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 864791188845625398) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 134703329247300) (lf 5704933443) (lf 5704933443)) (lf 3277077)) (node (node (lf 29138736029701) (lf 7084369463003828371480) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076626847213796245654) (lf 117654455763002) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 8191237149027105013768) (lf 66526963769417) (lf 66526963769417)) (lf 3457353)) (node (node (lf 10403094669) (lf 7527091331768779194412) (lf 10403094669) (lf 10403094669)) (node (lf 13624713411) (lf 117656200593480) (lf 13624713411) (lf 13624713411)) (node (lf 15101305041) (lf 792714904183635988) (lf 15101305041) (lf 15101305041)) (lf 9060171787))) (node (node (node (lf 7158066364012550996100) (lf 112155286781963) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450151) (lf 7896071253637961613364) (lf 1450151) (lf 1450151)) (node (lf 112713566560397) (lf 8456700004) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924184) (lf 882802289893998640) (lf 25233924184) (lf 25233924184))) (node (node (lf 1187979) (lf 117656804900950) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 918834386387435574) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522516036) (lf 134705073340504) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227943)) (node (node (lf 14295670933) (lf 83571339903000) (lf 14295670933) (lf 14295670933)) (node (lf 1414164371814629402) (lf 1008911876090298432) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999920078253867210) (lf 6493920523659648335884) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359063)) (node (node (lf 1302683) (lf 94566456180780) (lf 1302683) (lf 1302683)) (node (lf 55531042021381) (lf 954875277900152908) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400238163494748198) (lf 693636811892932630) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 83571944390680))) (node (node (node (lf 13221601413) (lf 8456192007) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 918833286741590068) (lf 11745468587) (lf 11745468587)) (node (lf 6375989319) (lf 1103463281961631756) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 999907981276201030) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 9060679780) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 100064014663734) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 7305586267904576503816) (lf 47834326425623) (lf 47834326425623)) (lf 3506485)) (node (node (lf 7895918115861830975622) (lf 918817893578801176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 69823350956087) (lf 954868682172563520) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034775) (lf 7305649320498383061004) (lf 53332690034775) (lf 53332690034775)) (lf 3539297)) (node (node (lf 1843353) (lf 94564711465004) (lf 1843353) (lf 1843353)) (node (lf 98530627489893313900199942) (lf 112158239932492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958095) (lf 891795195497594902) (lf 1958095) (lf 1958095)) (lf 1008900883859898412))) (node (node (node (lf 9739988966106397196292) (lf 116557292929096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 846773498580123812) (lf 1008905279289163828) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750395977) (lf 1103478676735262756) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326217) (lf 999906875724726340) (lf 3326217) (lf 3326217))) (node (node (lf 1204243) (lf 8043555118842196099096) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 6711476282) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 855785093397463048) (lf 53332287348821) (lf 53332287348821)) (lf 3506497)) (node (node (lf 12416393365) (lf 1008889887468552216) (lf 12416393365) (lf 12416393365)) (node (lf 21475369008) (lf 954875276826345544) (lf 21475369008) (lf 21475369008)) (node (lf 1008928926708973774) (lf 999876089399148556) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3424633)) (node (node (lf 11476967587) (lf 8265105209906579554348) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 116556689080404) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 855785095276511268) (lf 811059) (lf 811059)) (lf 954862086109429812)))) (node (node (node (node (lf 1204357) (lf 954863185889493046) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 8043600170231632674868) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436448843) (lf 119855223963738) (lf 5436448843) (lf 5436448843)) (node (lf 8121147447) (lf 891803991590617126) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797121270128132100) (lf 116557561495636) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11745452199) (lf 864791192066850870) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 134706147819630) (lf 14698586323) (lf 14698586323)) (lf 3227927)) (node (node (lf 10268876947) (lf 8264961083723387158552) (lf 10268876947) (lf 10268876947)) (node (lf 12416639157) (lf 119855223881786) (lf 12416639157) (lf 12416639157)) (node (lf 103971162662587912732344344) (lf 8191246156226359771144) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3244363)) (node (node (lf 1810581) (lf 819749696892747820) (lf 1810581) (lf 1810581)) (node (lf 14161600707) (lf 119854821228616) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 936849887495585812) (lf 6913040483) (lf 6913040483)) (lf 810731505138958360))) (node (node (node (lf 4630585349) (lf 117656804573242) (lf 4630585349) (lf 4630585349)) (node (lf 1450149) (lf 864790092555223092) (lf 1450149) (lf 1450149)) (node (lf 936861435992506508) (lf 1103464381204840456) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007261) (lf 999895880608448560) (lf 2007261) (lf 2007261))) (node (node (lf 1695889) (lf 119855828156506) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 954863183272247350) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 630578720528236552) (lf 117112149942421) (lf 117112149942421)) (lf 3162411)) (node (node (lf 30238650343447) (lf 864774698050256920) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559213) (lf 7822338327135587500096) (lf 12953559213) (lf 12953559213)) (node (lf 999919527894007962) (lf 7305577262904345001996) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359067)) (node (node (lf 10671579287) (lf 7896071249239915102252) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 8265105227498765598796) (lf 117111747289283) (lf 117111747289283)) (node (lf 15973761226) (lf 828753600967917590) (lf 15973761226) (lf 15973761226)) (lf 810742500255236140))) (node (node (node (lf 1105927) (lf 105562444988480) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 954862083760619572) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1103503963892465676) (lf 14027448519) (lf 14027448519)) (node (lf 3293443) (lf 122058139484248) (lf 3293443) (lf 3293443))) (node (node (lf 5435957257) (lf 9060679782) (lf 5435957257) (lf 5435957257)) (node (lf 169328347856932) (lf 105557948629050) (lf 169328347856932) (lf 169328347856932)) (node (lf 122609976631495) (lf 828747002958528520) (lf 122609976631495) (lf 122609976631495)) (lf 3424567)) (node (node (lf 1253401) (lf 954846690597830680) (lf 1253401) (lf 1253401)) (node (lf 96114251522628260181950494) (lf 963875881427320896) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232909938767) (lf 7010528436916257636364) (lf 52232909938767) (lf 52232909938767)) (lf 3457383)) (node (node (lf 12953264273) (lf 7822338316140471222316) (lf 12953264273) (lf 12953264273)) (node (lf 963883583311200390) (lf 8265105231896812109908) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 17248936145) (lf 1071939182068957206) (lf 17248936145) (lf 17248936145)) (lf 94566053412875))) (node (node (node (lf 9740205143287027277830) (lf 9060515912) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 846773498580074636) (lf 98962892423220) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396576851988690042896) (lf 134701180977188) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260685) (lf 999907975236354118) (lf 3260685) (lf 3260685))) (node (node (lf 3422740499) (lf 774702707247513624) (lf 3422740499) (lf 3422740499)) (node (lf 11437512784544503578646) (lf 963882476215304250) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 936849886690279432) (lf 53332287348809) (lf 53332287348809)) (lf 3195205)) (node (node (lf 50031738740763) (lf 83570937610264) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575601) (lf 112158642372680) (lf 12953575601) (lf 12953575601)) (node (lf 1008928926440472734) (lf 7305586274501646270484) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3539321)) (node (node (lf 12013854883) (lf 963864886713696300) (lf 12013854883) (lf 12013854883)) (node (lf 12101460469257547055112) (lf 981902373222563926) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2007267) (lf 936838888352776228) (lf 2007267) (lf 2007267)) (lf 981883684142137396))))) (node (node (node (node (node (lf 548869) (lf 98962892029963) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1008900881242652716) (lf 1351717) (lf 1351717)) (node (lf 12175256455500821782538) (lf 1008923971121053782) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2023603) (lf 855785095410728998) (lf 2023603) (lf 2023603))) (node (node (lf 352267) (lf 9329115208) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 98964503199796) (lf 7449485359) (lf 7449485359)) (node (lf 15101206733) (lf 134701583630378) (lf 15101206733) (lf 15101206733)) (node (lf 3244303) (lf 1071978764487606360) (lf 3244303) (lf 3244303))) (node (node (lf 12013723795) (lf 7822230218754297856024) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 112158239719482) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882073) (lf 7305766411889671651336) (lf 66526426882073) (lf 66526426882073)) (lf 3211591)) (node (node (lf 14698111123) (lf 8264952087519248678956) (lf 14698111123) (lf 14698111123)) (node (lf 9445602264933595545776) (lf 116556286296136) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 193520556818520) (lf 828753600833699860) (lf 193520556818520) (lf 193520556818520)) (lf 3383707))) (node (node (node (lf 1597575) (lf 100064618807350) (lf 1597575) (lf 1597575)) (node (lf 12282290339) (lf 981883680853540916) (lf 12282290339) (lf 12282290339)) (node (lf 44535388872717) (lf 123153356193888) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 101166478983210) (lf 7986798647) (lf 7986798647))) (node (node (lf 13758472325) (lf 116556688949255) (lf 13758472325) (lf 13758472325)) (node (lf 16040583343) (lf 1008906378532159542) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1103503967650562116) (lf 14430134419) (lf 14430134419)) (lf 3195163)) (node (node (lf 10268876933) (lf 83567716024344) (lf 10268876933) (lf 10268876933)) (node (lf 12953526453) (lf 8456536122) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224275530) (lf 1071931485487562760) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244369)) (node (node (lf 1302559) (lf 918828887084318764) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 123153758814280) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 7453367392674450538516) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 83572212432920))) (node (node (node (lf 4630683653) (lf 123154631229498) (lf 4630683653) (lf 4630683653)) (node (lf 1450121) (lf 1008905279020531764) (lf 1450121) (lf 1450121)) (node (lf 5436465227) (lf 134702523547656) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640414) (lf 104465953390654) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1433735) (lf 123152148201483) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 963870384271835190) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 7305577260705321746440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178801)) (node (node (lf 84023517546408279848181766) (lf 963853888912949272) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564735) (lf 918839883945574464) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 8781316788803793485836) (lf 15101305045) (lf 15101305045)) (lf 3277151)) (node (node (lf 14966841503) (lf 864785694508711980) (lf 14966841503) (lf 14966841503)) (node (lf 116561454579844) (lf 981896877006602316) (lf 116561454579844) (lf 116561454579844)) (node (lf 827437) (lf 891813891356016662) (lf 827437) (lf 827437)) (lf 94567060275244))) (node (node (node (lf 1122439) (lf 105559827677191) (lf 1122439) (lf 1122439)) (node (lf 3020251149) (lf 963869284357554228) (lf 3020251149) (lf 3020251149)) (node (lf 16040714443) (lf 134700107235348) (lf 16040714443) (lf 16040714443)) (node (lf 3547567) (lf 891817185730150462) (lf 3547567) (lf 3547567))) (node (node (lf 14026940557) (lf 8456699915) (lf 14026940557) (lf 14026940557)) (node (lf 103915996881045) (lf 105559827677242) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 828753600028393480) (lf 135804116066455) (lf 135804116066455)) (lf 3522875)) (node (node (lf 10268893333) (lf 8265105198911463276568) (lf 10268893333) (lf 10268893333)) (node (lf 105565935550622) (lf 1008911876358930496) (lf 105565935550622) (lf 105565935550622)) (node (lf 105785658228184424395685918) (lf 909828289194442764) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3359091)) (node (node (lf 2617548835) (lf 918828890439909420) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 981901273710936148) (lf 44535120453701) (lf 44535120453701)) (node (lf 1712305) (lf 7305793443383040573466) (lf 1712305) (lf 1712305)) (lf 98965106671668)))) (node (node (node (node (lf 548875) (lf 98965107228724) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 94566053871660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698520779) (lf 117656200724566) (lf 14698520779) (lf 14698520779)) (node (lf 1108019663920054450) (lf 936849888703545382) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1400971) (lf 112159514984524) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 100062269489206) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 134701986283568) (lf 1728595) (lf 1728595)) (lf 3178773)) (node (node (lf 1220629) (lf 810731503863889944) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 116554944118842) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 7305793433487435923464) (lf 66526426865737) (lf 66526426865737)) (lf 3342663)) (node (node (lf 1269901) (lf 819749694074175532) (lf 1269901) (lf 1269901)) (node (lf 5033746499) (lf 117654455763016) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 7231889370199221420052) (lf 123710025212113) (lf 123710025212113)) (lf 3539327))) (node (node (node (lf 1335443) (lf 9060286522) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 864790089333997620) (lf 11208532105) (lf 11208532105)) (node (lf 121510062301387) (lf 123153759010912) (lf 121510062301387) (lf 121510062301387)) (node (lf 206716307161176) (lf 936849889374634032) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 385055) (lf 117656804704342) (lf 385055) (lf 385055)) (node (lf 1369121227842879504) (lf 7822338321638029361206) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48933972369429) (lf 1103503967784779846) (lf 48933972369429) (lf 48933972369429)) (lf 3309861)) (node (node (lf 117110136316053) (lf 1008889885857628184) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576115739) (lf 954868679756546112) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610379350219) (lf 6051198665889813790732) (lf 122610379350219) (lf 122610379350219)) (lf 3424597)) (node (node (lf 4228112407) (lf 1008900880973905964) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 8456552520) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427854647335) (lf 8191246162823429537812) (lf 65427854647335) (lf 65427854647335)) (lf 1008889888475185176))) (node (node (node (lf 13221568645) (lf 9060679738) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 7822338320538517733428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 1103496267042521096) (lf 5302214727) (lf 5302214727)) (node (lf 2105537) (lf 1071964475802632260) (lf 2105537) (lf 2105537))) (node (node (lf 1695919) (lf 123154363039840) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 1008906380142968886) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 8781316786604770230280) (lf 52232775721031) (lf 52232775721031)) (lf 3375413)) (node (node (lf 118209782145171) (lf 83570937364504) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956091) (lf 8043735284817523802176) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810645) (lf 6051225687487578062860) (lf 1810645) (lf 1810645)) (lf 3440993)) (node (node (lf 15101075615) (lf 963864884029227052) (lf 15101075615) (lf 15101075615)) (node (lf 56629748359235) (lf 1008918475173527628) (lf 56629748359235) (lf 56629748359235)) (node (lf 1648386740299874350) (lf 7305793441184017317910) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 963864887586111532))) (node (node (node (lf 1122313) (lf 105562445381696) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 981883681659109428) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 134700241453078) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 891820484265033796) (lf 3227913) (lf 3227913))) (node (node (lf 1450129) (lf 774702703623634968) (lf 1450129) (lf 1450129)) (node (lf 9002857885867424645268) (lf 117653516124218) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 765686709349597192) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3375425)) (node (node (lf 12416393367) (lf 981868288362102808) (lf 12416393367) (lf 12416393367)) (node (lf 1581121) (lf 105561572802624) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 7305793435686459179020) (lf 123710025162911) (lf 123710025162911)) (lf 3252619)) (node (node (lf 3422871587) (lf 954857687056285740) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 1008922872817385556) (lf 44535120453641) (lf 44535120453641)) (node (lf 974931) (lf 7305658340891777351716) (lf 974931) (lf 974931)) (lf 98965106786356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618414134) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 94566456688684) (lf 11611185285) (lf 11611185285)) (node (lf 8043708269824413548682) (lf 1008926171352268890) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523817079) (lf 7305793449980110340134) (lf 8523817079) (lf 8523817079))) (node (node (lf 9887797105876965343236) (lf 112159515148364) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702695) (lf 7527136373262611120182) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 134703463465030) (lf 5704933395) (lf 5704933395)) (lf 3326229)) (node (node (lf 46732801155093) (lf 819738699897421848) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 117655797940282) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 7453376393276635529224) (lf 53332287234073) (lf 53332287234073)) (lf 3490121)) (node (node (lf 12684845205) (lf 7822239236948668891180) (lf 12684845205) (lf 12684845205)) (node (lf 14161584323) (lf 1008926169741606984) (lf 14161584323) (lf 14161584323)) (node (lf 17248821457) (lf 882806691967041556) (lf 17248821457) (lf 17248821457)) (lf 9060286475))) (node (node (node (lf 872488965) (lf 112159514787898) (lf 872488965) (lf 872488965)) (node (lf 1515687) (lf 8043645206227906461748) (lf 1515687) (lf 1515687)) (node (lf 121510062301381) (lf 8456700006) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105589) (lf 7674737344151785357360) (lf 2105589) (lf 2105589))) (node (node (lf 1187975) (lf 119853613269003) (lf 1187975) (lf 1187975)) (node (lf 1450159) (lf 918834387595395126) (lf 1450159) (lf 1450159)) (node (lf 1531272257522515988) (lf 134706147213400) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260711)) (node (node (lf 7822230218758660702340) (lf 864774696171208728) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1414164371814563866) (lf 105559827742784) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 999920078253867162) (lf 828743704692031500) (lf 999920078253867162) (lf 999920078253867162)) (lf 3490135)) (node (node (lf 1302679) (lf 864785691287486508) (lf 1302679) (lf 1302679)) (node (lf 97926090784102505085681668) (lf 954875279242330188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040878283) (lf 6272631657866327261206) (lf 16040878283) (lf 16040878283)) (lf 83572212826136))) (node (node (node (lf 11074183301) (lf 9060728890) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 918833288083767348) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 134702523580428) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 1071965575314260038) (lf 3195139) (lf 3195139))) (node (node (lf 3288473613) (lf 8053882891) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 100063612026934) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 7674521149379438624776) (lf 52232641372183) (lf 52232641372183)) (lf 3522869)) (node (node (lf 7896026202252887867526) (lf 918817894920978456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823350956079) (lf 954868682575216704) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690034767) (lf 6272640659568023879692) (lf 53332690034767) (lf 53332690034767)) (lf 3391845)) (node (node (lf 1581201) (lf 94564845682732) (lf 1581201) (lf 1581201)) (node (lf 98531217785703672605851654) (lf 112158642585676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958063) (lf 909809594007109654) (lf 1958063) (lf 1958063)) (lf 94567328940076))) (node (node (node (lf 79791760533807327459983364) (lf 117656804573256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 792728653582860428) (lf 1008905279423381556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395921) (lf 134702523777060) (lf 53331750395921) (lf 53331750395921)) (node (lf 3178765) (lf 1071964470836396100) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 8264916047727113371672) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 8053653562) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 882806691161735176) (lf 48934106603593) (lf 48934106603593)) (lf 3522881)) (node (node (lf 12416393353) (lf 1008889887871205400) (lf 12416393353) (lf 12416393353)) (node (lf 12953575613) (lf 1008918473160097864) (lf 12953575613) (lf 12953575613)) (node (lf 8265145767599913156766) (lf 5682272796012252938260) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3449251)) (node (node (lf 12013838499) (lf 963864884968865836) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 116556286443604) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 101166076330020) (lf 679987) (lf 679987)) (lf 954862082686615563)))) (node (node (node (node (lf 1335429) (lf 963870384875814966) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 819754094939258932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 119854821326938) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 936839987864404006) (lf 8523800679) (lf 8523800679))) (node (node (lf 11611021453) (lf 116557293076564) (lf 11611021453) (lf 11611021453)) (node (lf 12819226795) (lf 918834384642572342) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 134702925807678) (lf 14295916739) (lf 14295916739)) (lf 3277079)) (node (node (lf 117108257235091) (lf 819738701776470040) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107974297) (lf 123152013983802) (lf 101717107974297) (lf 101717107974297)) (node (lf 103972048106303450790821912) (lf 909801897425715208) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3293515)) (node (node (lf 1548429) (lf 819749698234925100) (lf 1548429) (lf 1548429)) (node (lf 15235342531) (lf 119855223881800) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 101165002588180) (lf 1859779) (lf 1859779)) (lf 819738704125280280))) (node (node (node (lf 1409392645) (lf 117653516009483) (lf 1409392645) (lf 1409392645)) (node (lf 12416491657) (lf 918833285130944564) (lf 12416491657) (lf 12416491657)) (node (lf 990906280989769868) (lf 1103466580228128776) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007229) (lf 882809992917844030) (lf 2007229) (lf 2007229))) (node (node (lf 1302667) (lf 119856096591962) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 954863184614424630) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 5534689829625983565832) (lf 121510330671253) (lf 121510330671253)) (lf 3195179)) (node (node (lf 47832447000599) (lf 864774699392434200) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581245) (lf 7896125303430559924288) (lf 1581245) (lf 1581245)) (node (lf 15101305051) (lf 7453151215494289850380) (lf 15101305051) (lf 15101305051)) (lf 3391835)) (node (node (lf 12819095707) (lf 8043645201829859950636) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 963882478497087564) (lf 117111747289221) (lf 117111747289221)) (node (lf 15973761194) (lf 747680007421476886) (lf 15973761194) (lf 15973761194)) (lf 819749699509993516))) (node (node (node (lf 73735) (lf 918839886428602432) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 954862085102796852) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1103472078591655956) (lf 14966989007) (lf 14966989007)) (node (lf 3318163) (lf 130854232637528) (lf 3318163) (lf 3318163))) (node (node (lf 5436219409) (lf 8053899275) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856916) (lf 918839882200645690) (lf 169328347856916) (lf 169328347856916)) (node (lf 122609976631447) (lf 7305604282303086018568) (lf 122609976631447) (lf 122609976631447)) (lf 3522871)) (node (node (lf 13745439023113) (lf 954846690732048408) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691372719) (lf 8265123235300205346880) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451415) (lf 828759097855049740) (lf 69825364451415) (lf 69825364451415)) (lf 3162479)) (node (node (lf 15101075609) (lf 7896125292435443646508) (lf 15101075609) (lf 15101075609)) (node (lf 113263053914246) (lf 963886875201421396) (lf 113263053914246) (lf 113263053914246)) (node (lf 17248936113) (lf 6272631660065350516762) (lf 17248936113) (lf 17248936113)) (lf 94567329103916))) (node (node (node (lf 10268778629) (lf 9328951368) (lf 10268778629) (lf 10268778629)) (node (lf 1433647) (lf 98964100382772) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 1103503965503078436) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3293453) (lf 999910174259609674) (lf 3293453) (lf 3293453))) (node (node (lf 5570224147) (lf 810731499703140376) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 981896874993221690) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 101164197281800) (lf 66526963769431) (lf 66526963769431)) (lf 3227973)) (node (node (lf 10404224882845061103626) (lf 83571340410904) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 17248559295) (lf 963886874261880904) (lf 17248559295) (lf 17248559295)) (node (lf 1004422578034032798) (lf 675621313871790100) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3187075)) (node (node (lf 15235080355) (lf 8265123224305089069100) (lf 15235080355) (lf 15235080355)) (node (lf 12101460473106039078920) (lf 981902373356781654) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2007251) (lf 999889283538681892) (lf 2007251) (lf 2007251)) (lf 1008905281637974068))))))
set_option maxRecDepth 524288 in
private def p27613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c79886b89feb00c41e44ff3811a07047f54ff180d606dc18381529fdf06dc0684f939f26094a7f6c04f1d5d1a260548a8a8443018c110408180ce0202059c68901653fae0798fe988be034234ac7610d293f9e0438f8c9fcb1c143354fe3856e03427f0c32506213f7e1c784088447088c0594f3785123cda7eec7070e371e0438d4fd7811e0a540684f5f857e0342384c6450ad11a1e0598f5f02851a0e05986830d0e1dfc3b7866b0e123f5c1ea4fdb80d60a5c0684fd987ea11ea7e7c1ab010a3f3a7ebc00700f13f5607180d09fa703bc0684fd185ee3d227e7c0fb1f9b0bdc7c64fcb806e02627e4c44700be0e3c1f783d69eb33d6404a4f419e8202ca346c68d01653f1e05986830efe19ac03c4fc59f1e1c9a7e0c68301653cf679e82208f073f0405947698f061da42fc4fad9f5a1ae27b5c05f1ed53f0e7c786ca80fb017c03e4f6b807601d27aec05f1e693d2602f8f5d0e921ae410f8011000a3d227aec05f0ce61a847b542239eba088a7e0c6890dd31d843744fbf8d3a1aa27a7c01701663d3c32b46c58e921b1237fc76f0dfd07d60fa82788e1f1bb43874f599eb202ca342c68501653d4619880b31ea205fa7decfab06e93eee02f80d5012a01dc7dccf8f0cf53ede2aa8c28849f021c1274fb5869e0dc27d9c7890dc71e0c37146c38ec21b0a7d8c7290dda1a027d7c6c51f5b1d2433f4fab8eea1bca798c7490cb93c1e24985131e61199633287309dcb3b942c3473f8f061cfa370cf070dc11dd63bb87748d171a2c059472d8f061cb27d4c2c705bd3b66120827c8d7b1af476c82ac9e1f3c3c3704fa79e3e0b727d2c4870bd53e8e310855b0c953e8616382dc9f3f06fc1b64f9d85820e1a7cdc2cd06b60cd23c2c7870f0a3c8a348c6910f0219b27ccc6e10f0e1dc43184f9788c203427cac06903860c140a94f8b858e3e2a7c9c0b31e9e1afa7c8c77f0d791ad63b786b49f1f1dbc3374f7f80c63dfa7c6c06101663d7c0a4465581661a0c32a86c705613e2e16e81ff06693e263c386e09f0f03341b64f8585ba3e0678f86308cf33e0433c4f838d7e3e067b282ae9eff00e403a4f219e4218c27bec7810cf119a633487850c953dee3c086be9ebb3d7435a4f7180c63dc27acc6830efe19da358c0d704d20aba32fc6b10d72195432f866b0e1a3d627bcc68701653d667ac80789eef1dbc3844f758d9a0aba7b9c4650afd3dc60f682209edf0e3c26b83da9da3012c7684f6d81661a0c32a86c7055d3dae03a800302813da604a82ad1ecf19e47b2c7810d913d8e0488f6188b603427adcf5b01651a763b7869c9ebf1a747aec76f0d0d3d6e3448ecd02811b3632f86cc9eb3001c1eb46998efe1a6279ac07501663cd43354f578ec21aaa7a2cf450d613d560d481409ea71dfc35846a78f021a9a382c77f0e093d463538f4f8f021a127a6c2991e970df41b44f419e821a2a35bc10102a51a7e34f87610d6d3d260a080751e8f1a647a2c77f0cd53d0e3c086909e83087c79fc65f0d713cf635c80b30cbe1a2a79dc3051e730dec1b2418b811a062a79bc1ed043d062e082818a9e6b1dfc3414f33817202ec1b64efd8c2e3c743244e99811a062a36fc6171d310d9e30b863086cb0d9c06583648ccf199c36f41ff9dfa1b820fec1fd03fe183a798c4b71e5f1cc431986658cca1dea796cf091e3b3c743c24f2b829a0c52794c0a108853c9e1d384429e4b18643174f238c2e192a77acef50dc13c8616f8f1f8ee61b463c186d09e33184c78c46638eea198c37983709e3b19a43b886329e3718941e884d89e330b3c1754f17821e0b7a78ac5f705bd3c4e30b86329e2307e401a4f0f8cd21bba786c72f096d3c2e3a886650dea0dca294c4930a513c26311864a9e0f19a4782c6ef06e53c0e1b982fd0dde1b663c386d89e03184424d854f0256130a369c6d306e6198c3794eff8f0a3bf63c386ce9df7153c3214ef9858a0b7a77bc5430c851dae3b585f88e5f1ddc397473d8e561e1c39e4ef58f0e1dc2779c6630dba0bf239ac7870e693bc63bb86d289b704fc26d4ea18bfa3a82777c33f0c853bb614f825a9dd7150c207843a9dd318bc773c5851dcb1dd43bb874e9dc7188c1aa82fa9dc313dc24884b49dbf138c26e810c89e30e6c2784edd855e3b6e3588ed98efe1b1a76bc469038a138c2bb4ed5867a190a769c06d07bd3b4603380e902e60202000c0070006000422483ed09a60f540a18ecf8e163b363b0869e9d9706ec2bd4ec98186032401a41f983ee07e430743dd80da118c1ee4ec788da0342762c549087d3b0e301860909d93b0622f8ebe9b0336cc6c084d31b5d3afe0dd85768b1315642c44ebd8a92110a278c09108c6105a275c4f10c0a13aa75dc5970b2a190a75cceb709d53ab604883951d593ade22e857980da0e4c1ef45758af203342ba4eb583761644759c45f0af53ac6033845d07bd3abe03380ed01013ab6216845b082d3aae22e83dc9d53187428c86329d4f1544752c3450c853a8e2ff8ea1867e3a7e2a886429d3b07ec12d47578f061d5a74dc5490c853a6631886490ee23a5e3c387849d2b186c28386329d2718743194e91893e128401a4e8f859a0d241994e8d83f60a741154b5996b213fc2818b3496b32cc428a8b5895833a34551851515813a3627f8503154d3a2e5ae8b6909fa2ce2744c3d107f5) (q (ReplayFast.packedGroup 6 0x185c2a9856b116242dc3c4864b109a0d3c43486511dde021404386130c22201c45082c709f2124419c84b70e5e1b9285cc40f112142de37190b5909a42ce4718085010e0cdc1a781db10d142c62a1840f0a6942be315814d09d942a68548515110542a685488a1021e238c30b862f0ee61b4409a88071f522132856c54f098142ae45b852b8ab214aa840d0810e9d3c36042808920fa124c7868740a153142c0878085010e42a43b986e30e5a12dc2fb8339109942a62858f1311c5429e14f8368a14b1bf439250a38c9e190a84fd09f05bd428609984c6a13f17c4319509d88de161284dc50b096a0e9c221909988de163284bc49d0a6942260428087068242227afc2b51ebd42567d58372a12707640e680d0a123121c2cc508f826a0bb2846c12b0985422e04280890a7e151c45b907d114142264268807210f0b1c19c508585720e1a841c5450c8542063ba8632a0ff04d4261507d892614b27cfc29f1f3d41ee031870d1eee3cfc7bc800d044141e604484530ea53f560458fd4a0ef150c29d50759efa1c1a839c3d71fca01e27f4c1bb01e23fa23b3c06109ae1d9c7678148a0e3035c2108043013138ce8378e3907ee38ca837c3eb07e238d27b2c1051ec941b62b884a30a6941ae0d782f7028141a61e485410985419e251853f0ad614d2832c39309c640ba831c0d90086109c04c4f41810a018c14781ab1e8141860cf86429fef16847fb505f873e0e74307505d8e1e0f527a8c08705163d42174c34305d13e4e043828b06623e4a82dc549087541663a38566a0af06840cf9042a0ab1174769505389a2050a7a2c1e71ed63d1410f5051859e0ba2827c06903860342826c59103c5412e01b83f5084e412603b90479f72025a822c1c502a5177e2ef864286f30de41b15013851207b404380631ef21ad48094fef80d23fba821c5e90c85410606a803700e940fe067848ca07b1534321503b86620a2c3528f9120760044129503b866206ac0bf5039868a09ea7f5c299038e3faa763c1c71d8d3eee0f482511f76083a81bc38b07a940d62ea80d0a0673f7c1e34ec7854e3b1a818c46909c60f8a817c46907c93a0674084591cfd40b635281809f5f098c7d7502b858e0cca814cfa103fe0cca813c427012d409634f82248cb7050c766865aa047117424650218bc6190a80fc033078940760a186990d1d406e26b8148a03312cc08d4fbf82863efc0c050178b86168410e501587260f92809c21f20230bc41b1500f83f20872806cf8f00f1402e23585789f9f036c1fc8fcea0130e2c1eb50078202054a802c2a706d53e0e1408f82a0071cdc2fc500186de0d8a7ffcf8f00e93ff6073843901553fee1c983c69eeb3dd433946bd84c20a04043877f000a1af27d7c04103d202547d782509fe31bdc1b94fdf87320e5c3074fd9835a1d4a7e7c44d08f93f2e36c86ce9f830a0412f81e91f073e0c1284fbb8d5a1b027b7c7510b093da61418f3d81ae0104134877e9d1703c42464679806e035c33c4b5989260eb425a478381ae0a0c3c147879efa025233cc67901291e0619081e2862f18ac188430f861e181c18b455d8366157235ec2810d791dfe0418f688eef018c79e422380c6088a32fc0650cbd1dbe06e8fd88edb02247ef470988b21c223b5c28f1f9d1d9e2288f6e8ecb020c7dd476396b23a2a3b0c0831f9501e602f807880eb017c03a407b80be01ea03bc05f00ed05fe042817e843f018c10f40998106026204ec083013909460438250830302140c04183810a060a1ecc06507b10f5e03283d6812b020c04a4405811210121eac06507a90f6e03283da844b018c112414980c205220a1c061028505160308144828f01840a3414180c20502201c0890805101e0448406812f020c04b409b8106026a129c08704a5102604484088ebf05bc7f8475d8eee1daa3adc7770eb51c4e3bb87128dbb1ddc36e46598ede1962356c76f0d591a4e3b786928ea71dfc7e046538efe194a38cc77f0ebd1be63bf87188def1be437b46e78df21b9a36bc6f90dad1d463a987508e6f1d4c39b47318ea61cc238bc7530e2d1d663b2875c8e2b1d9438a46618f0e19823a5c7870eb11bb6376874a8e771bb439d47298dda1ca2381c6ed0e051d263a487628d5f1d2435747478ec21d1a39cc7610e71195e3c086568dfb1e0437e45f98eda17e2330c7670bf1005e33080168cbb197400b465b8cb6005a32cc659002d195e32b80168ca7194c00b4f3780c63cda7aac0fb00c23d52776c08f1dd93aae0368eaa882f024420b40ab811602aa176c61305d908ae035822a84b7023c12d4e9d811e3a72261c6110985054e034815282b301a40ac415b80d2056a0abc06902ad055603481548993184426444c58c221312260c6110981131e30884c685d7184c17542ef8c260bba174c61305d10f8603683e087c701b41f143dd87360f72746c06b1d191af635e82509ff301a40db816f02a51ade0db806902ce1ada7fbc59f006919be337876f0d960ac27bfc0db1efd3d9603481b702da054a760c3850c851afe7b286be8f07018c0f382691dba087a2b0c5911d810f7e011803107bd15762ae8f8d0292158435086eb06b915762af855d0f060d721f2c06d07c93cc60dd857e8d8715ec2be84a30a751aae36186aa8dd71d2437549f38ab627ca390c6ed0e411a963bf86a48d73) (ReplayFast.packedGroup 6 0x223e31c840b087d21be01a8e910246130a41dc5590a4d20a61a280a904f10286050843e903300747fa481586aa0dca3eace4f1a060fac72b46298c5220ec3e146298c521f7c2e388d88f3715246bb46298c521e6c3ea47d78122022c016801b1a9d17e62fc873109691f560ed85c711851e6e314879b0f9f153c19f8d488f371f3c285879a8f9f171c44e479b8122022c3cd87510b1a11bc2e4888f0f93154421f47bf8b92223a3dec5cb0c911e6e3bd8e93103118a631487bf0f361f2c30e833f03b61f543de84931aa215143e847bd8a160244045808d0c661dcc3bd872d0ea212dc25a810f0b1a06942a887c9084e106c6b3479b8f7e1f3c3eb879b0116023419f81db034a1f5408781351d521ef43f5c7730da23ea23ebc7cf0116023419f812b03491f3e2a686d78fae1f22314c26710521fac40a885d0f7e0cac1938d570a9e1ef43cd82cd0052006c047808d0f9604dc289811705be1b3c36a86d70db21cc43be8629096e3aa43e7849310dd355e19387bd06561e6c166861d1aae1f2c6aec513022e23326abc6111aa70cfc7604d518122023424784930a761f426a7c3c70881352630890a2919b0b7c425c6d70efa18ca3ebc5c50fad20563f5885d0f851fae41488cd0fd6205241dc5c710951fae19583270fd60b143d0808b011a0cfc0ed88471d521dcc36882df021e045c0d2854f107523361338819064e0e0c1bd8d4f0116023c4668d51046e354c1348d4905ee355a6a9cdc105ee38026a8c08b011e388c1348d5c919b0c9c1c1837b1a9e023c6a882371199354612e801b005608726a7c25d0116006c0158d4f0662358410e8d529a9f097400d802b1aa208746a74d6184c6097c6b04d798ee61b447d04d5181160234131825f1aa1354e6a982611be535de048808b090e10fa447c5c7111d23366f88db705ee37aa452c50d10a7124c25b4629859a18a409f82fd1af20cc46bb482990a620a4166833f011600a400d808d06560c9c3db880d070a076c46688a5034a04dc45dc6110c8522962a78545114a22ec6f2c4930a1a045c6f0c4b71bbf0b7c399c6d70e65353e045808f011a353c6ef82611bc13596045808f04f1225e19f808b011e09ea41bc341106d217619e885c8ccf0bf4333863090bb022c047885c90df02443e890670fa9217615c8278906f085413d48239de61e2a40ec2fd0ccf199c3be48078c26201a40cc5c71045108e01b80771f721d82133c267005202fc0a9815b027205bc2118819005202fc0a980c103a60d8a40cc1d310de3c0440c883710c6143c42e48199e022074287881890df023c0468de51c4e0cc472348378c3a0b341a48f02884700a405f815302de099c0608423068a0cfc1a183630122022c00d808f105221bc3ef83491c4a359413190171be9108e01480bf02a6099c0608091011602340e986b71ff20d8c0d28551112e20a443783491aca108c72142678d6e00a405f815302b63c0441d808b011e3fe40ea8847106e0d143e188530a1635ac1338e26906f022c04681a50aa220dc42980910116142c6b584231cb143de3ae878aa1eb3d1c0a050f380aa02aa100c2010406183a878c08705021a2a073c34501cd43be227838f07b63f7420450ed80c6079c32950eb88a60e3c2d683daa1d302242288752841b079c10650e78b06159a872c61f0c91438e07790e18372034286fc0ef21bb06ec06850db9c9a0fd472d50d988d60f8a1e9c0fb035201843428f791f1a195c35a83d30449435e02680808f0b1e143b850cf80d2433a83fc54b093641fa86ad0951d25434e6a181631a5543460af81651b85433e03684eaa19b03c40718d40a19700dc20f8096a0f314942014f9180ae04da0bfc1a901f605fa004c453051a036420f80970cee3e4437c8405080e002400a907902fa094a864cfc508f93ffe7ff867aa18f3df404b5019808e4062855c08f053e0342845c0db00e941860d090608d230fdc25980770d22046a3c3c0750f0e19b2343c0610d0d1afe02d8034849f0a0415686bf049d422614081e904be0942796c46907c5220e23188829de30b3c1a182ea9ddf06fc14f836298b33bc437948e386b63cb246fce970c8d234e24884f5096d231e2ad8fa30b0e1d443c648b782520baa458c5470c8522862a384c09123128c29b43398672237a441c39b1da51f6607881e2879702a413e43c1878200841e540e781ce02aa3d9c055086a0e541e1433986721f6445087b31122130c24d88830a0622c2448c7d91142234c2a685c5112121a62ac8586909b150424e84c28fb31ecc28788828f67238c3d987731e251ece39f88d311c6021404485c511221ecc84585432156231a3d9c6e311a6171c3ec90890b8a224439f808901061ecc45b8eef109a190c0548c58909b1b8c4718085010e193c42688688f67238c042808920fa14ac45087b3118d43162f984b4a187124439684b4a1831274263484d909a42fe1a78336a17b176c2de50bb8c5613ca85cc49b098942d62ad84ff0b0d42ce162835505f942a62a38f0d8936130a403c33b0c850ce608790a9118e0ce4403884d21661b947788fa88f67184485b4339867222dc0878135025222843d985131e190ce685488c7021e0ce4247849d0946228445884f9096e1cac7c490b4a16f19343214339a152231c29f810f067214d44698eef8b8a42e219cc53f11c6))) (q (q (ReplayFast.packedGroup 6 0x333e21c80e72041330607f85ab08de019c0368cc7019202dc464848d1182231466083f70a1e140c6d2889b115a10dc7864cc19192186431787790ee21c5439a83fb074e0ec444d854d098e123c24d8f1b115916ae2d583eb198233346c5871e999b0fc41f78db0998316ac1f883ef1b6616446d845ab81fe019c66685ab07fe019c0358cc10bb6333c664c5ad118916ae03385aa83e307c40f786608e2719843b845ab8b220ffe66583ed199103fe03385810e260ffc07f8cca88e71c2c7bb8ecd1ef2002c0a140ff87fe1604389806d00ce03fc68d43ff8a2a142428b84fd11461ed478088b281ff36641ff80ff0e26019c1208ce487ff019c3898cfe8277182430184ee81ff032405b871301fe178c24684730b563644308854d204204ec1d38135068a0ffc8954d918046006409b87178c2643f22d5c71301fe176c239812b0b56145428488a28b5701ac0338d2719d616b46c843ff8a2a18d41ff85778e2e1dea09dc0c9018a019c260849b093a15dc69283e91a2903fe23980671b32348207ec28300ba1a1434590f90cae3cfc2d785ab01fa03fc10f866102761dc431787b48e2711cc6ce83f11dce1c4a6d4c28f1fa136861228e3a9b2f08841788e848e2736741f883eb0e26365c2398027003223741e88da11166369c1e3911711ca18547b786469b4f39cc2ed8e769b430fc41f580c9016e01ac2d68c851c3e386424685e3086e190c0ba910c9b3b1c4c6ce85150a12145c27e88a30f6a22cc09791171012239431588271df21b3c74b8f0906b6213a6cecd970e2611cc0368e79195a05d4886819d2041366e88681e3086e428a6ccc5150a12145c451812b0f69364677388dc9b1f1b4417147139b2e11cc06480b700da363c6d5848d0e26145428484fd114622cc6c1c54d1e191c4e6c18ee711aa16143a787130b4a0fea6c1c06d1b05363e23983eb07e2362c38f8db09b17009c00c8611078e318a38fc0c9016e12342ed8d9900d6362c6d485ad0522115c20c8d8f1b4e0e3c38f4d8f80d6362c2f38d9101b636a41488419018e00942178431204234ec1a2825b1b1e09847b88fad0ec13666216843720420d14063802504b617026cbc473019202dc036806b1d9636746cc8d87091a0fac20c8d97085a176c6cd8da1089e0e3c14885ad0e3d3b2e23980c9016e01b47658c9b1ca6396c1f5848d1c9a178c21b913d8336190a765d13f227a14542848ecaa27b11cc3da8515227944fe239815d0a2e44f664d91091cb53b9e773863491770fac725447380da019c23988bb19f20fe47294d838482360a89dc577109a0f1a896c643033e44ea770c6350cca3b8288fc02700320f12765c12b114522ee44983f507f211cc765815d225a031405b910d03c606741c288bb223d44b6765889307f211cc0368069225a057c6ea512d88e6224c1fc806d1b59447e03680270032447a765c89307ea0fe4239806d004e00648968ecb223f0f1c7374ecb8192447c4268ecaa277025c6b951398c2e191a89ac40f0b7944b644983f902ea44dc3da489388ea44b428a85090a2e13f444988b311461ed42a681751e1944b6239806700da346a7eec0a9088534a624e85769a1b0dec0f1482583ce43e2239c3ef07da0324062806708e611e62be8d2488e711d423983ed07de44b432785d9226a11e4412806b00ce33aa412c4a30996148403388250a66349c7ee8d1e904b031c062806d00d2019c69484f30b5a18ac1b58d0d104944de77286349fbb0e3c8758fdd08051dae1a78f2288f311e423983ed07de44b432780671a4a0314064857d0996031c035806900ce3364675911119c218ac3b5836b1a1544d606480c500ce15ec692512d87ce0fbc1f68067225a344a899c38f080544c606280231d3144be0138019078d44b60138019078e0fbc1f68067223e33fc30880c9018a44442be857b0c5621342a0864305ca0cfc095832ca2571f6c404820b11a944a636882dc8fd71fac31a51279c9233e2839c015000a41ca892c33f1df504ee09e813b1e9d39261f783f51c91448e335870507a941d683a8096a243045c25d511f80da019c69283ef1cf94476036806b00ce0fb41fc8ce8a237446c27a850910ed446e43d84f71159446603680671a4e16b468d4e85818a01b40348dd91cf20bdc2d68e69200a3a12888c0c9018a01b4034857d222215ea88bc06d00d2445624d84eea22701b403480671a4a336c2698d1ca223128c277510f844a1a7c0a4510d818a02dc885c33f03c5442606280b703c60cfc0649107891a15448104d0d80d2019c66d82f71a1944163258f6f9ede1e32881c3551e120dc4880c6f70f1d43fe321854f0aa20f0a87ec3431d3d400e0358069059e0c52312c62520063c6a87dc6710e160fbc1ea800700ed43e614187768cbf197c110506787160fa41ea501783ce403614882209feb42b409b4f0388f63bce80687269d93012407080808dff111c20d8403076e1bfc38e4ec19d923b4a72bc46b1da5393e21a8e43872a105a38fc4050b9a1d2438f4e238a4a060a700c1a901f605226f9c06103621a2a1d1c4a50746183a6f8c16702a937ae14482249bc306bc0a44dc1a12a18d26dbc17b066935de0348155005203426b0c49b1aaf18ac3074d518ca23b526a7c62b09d935262f785f11bc10c7e18f8ef09a0706e485548c3881e110244ec62b09d1) (ReplayFast.packedGroup 6 0x46c0c080471a1e393c68b8525198a3472665c54f1e193316033806d189a032406281a1033e190c2c9857a9983019c036806919aa03dc8988cdf035240746654c8380da01a4426889909d615ac636c89b0a2a228a3e6c0fd00ce01b40348cd501ee01ac6748cf90f9a31b468c8d1b02c2134427b83f31a3a343c2c98c831982341c835869b1e863312665c03f02353316033806d00d2335407b819f023600fc65d4cc18702031c0628368990732fc0368067190532fe01380190a8e362a641cc4d0c8531b63e6806700da01a466a85911a3a134468d47cd80ce01b46628d1a8aef18bc2bb83fc84c7098c678823b19c51c7e13480988e230bc4111466583ce087a1ffc6650c690dae29c8525115503fe1f883e919ed03f607e854b01fd0be630d863281ff03fc07e80c9016e0bd62a8848c81ff03f40ce83fe81fb03fc2a990cf00d601a40338ee705ea34a41ff80fd0e22115417c8cf31a42336467580df0506135c3cc82411be6339479f81e7043e0bc417b8d0b0e3e0dac2cc471f818a02dc0ba8d0c85f31c442a984cf219e0be2388c06d00ce154c86780691a36335426882f982ea22cc28d87aa81fb34a42a990cf00da01a407e82f907f2374c0b184d102ea1eaa17cc06d1b3201a473c8e391baa0374225828303620904660803b00da01740cc8d73010609a47ac40fd9a52154c867806b00d211541f883ef1c3e376471d82410362135c06d80031bfa1e640ae807103ce43e41e780fc85eb01a438882f507d60fc46fc82f9199635fa17cc0ff05ea135c7738711197e1c7c1f583f11bf2154c86782f91b2a09046c28ebb068a067c3e682691a850be61f883eb1bf2332a17ac06d00d60bd46c68c8319950bd6036806905ea31b46658d7c85eb3b9c03682f51b26323466542f581fe1c4438f806d05ea058c6d68cad03363aea17ac2830e22036c07f81b1197e1c7c2a990cf1e923f4417882f905ea364426887ab065222cc79087f89b2301b46d68cad1cce066c321836b818e0314328836a8e3f154c867806d198e1c7c6d68cad1997066c810471f8aa6433c66383eb1bf240840cd871e8007115402e81b109ae1e6406d82830ea61a1c335800300e9331e6668cc589fa140c4644cbf8e2203fc2a990cf00da01a465f85db198a0fc46e384d1199933162a990cf00da01ac0348e531b92384472f84d70b5a22ba65fc71100da3b9c07f8553219e01ac034806700ba009c00c8cbf1b3e394c6e48e111c6211541f58dfb0362135c14180db1c9a1e643a9824b0cee067c70d83c51ad6097420c8760997f01b407f8553219e031c062806b00d20fc47168dc71c16036c0d8816309a20a0c7a48fd10f560bc472081df06c51c4607f8553219e01b4033871119f233fc26783e91b2233da388ccbf033605d43889020997f03fc2a990cf00da01a40338cc7197e332c26b83e9198a36466d78ccd915a145445943ff80da0ffc6668d9087ff01b403383ff198d3b9e1228ecb8bce34a26fdcd2907d60fc46fc8eba9a5301b4694884b90960fc4462c3ef1cb5212e72985ab87f239422c7ccad07ee328207fc5ab01fe212c46283ef07d60fc42c78dfa9b3b0914726458f9b3a39d42c78e729bf716ac07f884b118a066c6fd4e8583da1dda70dc019004a0b9c10e4dfb87d60fc485b8df991be3292462c5ab01fe212c326806d118a37ec1fb83f91cda32ac6fc4dfb80da39e465683f51cde37e66ce913c9bdf0a247b84daf890e447a462c84b01fe16ac2c888c49ab7036c036806b1bde356c01d82691ffe1d82462c64d00da39f465783f707f239c473d88c52279348e72e82451c79212e07f85ab00da019c691884b1a3634641f98d0f0c9a019c0368d9d189a44f2425c0671096314469083e71a263674326913c9097019c42583ed07d234442c98dae9b631e141b34daf9b3a019c627913c9b3b009c00c84bf1b1715241e14d2980da019c67c8cff07da33f2691c5ab01fe16444254d1584d23db2664cf811df1237e01380190c220f1a425c06d00ce349468e83ed07d2348c68a88c50c9a212a462c027003210dc25f83c29097019c629913c8e23008c00c86130c2204da172c84b1f5103fe17280ff0e2233241f783f107f6231406480b700d60f4446f88ad1c3e445c246842d0bb6180c2de4cc98e220b9407f806b00ce36bc67588c511bf23242d785ad0c5e1dc446f88ce8e2303fc46480671136143c664912f0e22344a664c0ff1192226c28782e507d6226c6c5863487f70fac1f7806b1c3233246d342e581fe232403682e507f6226c2878e6f0e230ec446043fb80da019c1fd8daf1a350fee17280c9018a02dc0368daf1cfa39bc1fa8e79091a1534260849b1a510b962d5806d00ce0b94237912f1b3236bc68d8e53048233041228e39018a02dc036817503c606641b78f691ae50b960138019078e03fc2d588c9223e367421b83a700da18446d78e5307f61c4438a90210da21de4172862f0ffe17c416f4daf81fe23242d5851b0a061ebc456812f222e1ffc467862b06ce20846d5c7731b4b1b4477c4d9d9192031c062806d00d601a47288e1b1ba639e428d850f0a061ebc44d88ad222e18ac195882106d60bdc7324d9980da01ac70e911d1c3533066fd83f91bf116ae2d5806d00ce331c6608d919b560fe46d64d8b8ee61cb425d4cc180da16ac6d785911981)) (q (ReplayFast.packedGroup 6 0x1ac2f3831920de38646d38f7f0506115c2d6866b0d321c643e6906b1b62174218cc09d05ea0fc431a877b0ea2032405b8383091a03f41f7810f086e44bc786831909ae162a1c1c0fd05ea02741f783eb07e2043c7398383225e0f4e034806d09d6032406283d28707027417a83ef07e20fac73980fd021e0324062802700320c6426b913b1d050c6617a809d07de0fc445686350ef61d442c642f5813a03f4087806705ea0fb41f484d3063234441c18ccd070b0324062806d00d2009c00c84eb070a0f0c1e9c84d0af50e0e17a80fd02c20e0c0ea87b48707027417a80fd02c2134c087850f06d642a40ea87a8863303f417a8161013a134c087806b00d20e0c1e985950b22077c86788651166143c44c84c30c0a183423c8373068e0c6440f8355116911e637987750c62186445743d3819202dc2468ccd070b360c63685090a1e23221c1c06d00d21eac27585910f5e14543da42f581fe03f407b82f500ce0e14690809d08920e0c23c83e71a2632fc1e9447981fe02741c280fd01ee0bd40338d2108920e0c06380c50f22342c80884788b1f064c321447981fe02741c280671a4203f407b82f508920e0c2f080c5016e11e40f1858f00ba3d6c0d88893064a20822c7c06b00ce33ac141858e8bc3019c2f0479180ce11e40358ceb00ba0a3c17b81af1eb6178606f858f848a33ca23cc083010a32f40c78ce0870701ac0338ceb00ba0e0c1bd8cf31a160a0c06f82f7035e3d6c3c883230f250e1617a806718a203fc04e87d508f2193c1c0838488f3032405b80fd013a0bd43ea848d083201ac0338ceb01ee03fc2a8888b197a00fc23c84cb0b1e1a6c3508f7d1e7e025c06b8cf30bc2349c88c823b202e33922c7c06700d633ac06380c520d6163c0a2447980ce027406280b705ea1f54064848d0aa2222c65e841908de11e407e803f01ee027426b87cd115a219434d8f7d012e035c1ba858d0ea21bd2445c06718a2212e0cf90208fab019c2c890cf1a4a135c1b5c1d50f550bd60338c5101fe027407e810f018a02dc0ae836b1a260f9c69082f503c6165c2ca85910992433c69284d711320eb408b888b21fa1fe21c2c0c9016e3a7c246436b80ce057462880ff018a02dc013801906d6078c886838521fd0dae07f806718a232fc6a98cbf013a019c07e810f02ba0dac69083d387a6019c62890b687a71124035806719d603dc06380c500ba00940cf8191068a32f4670825b010600fc06c81a919de0a240f68f5107a6163e8088d0a86d7019c6288ce91a3e163c65f85911d76433c69284d703220dac670458f8192031405b858e81ff03f403380ff0faa057c0b08cfe8fab0274034806719a20fc46e4458f9b36123207fcd2900ce163c04e87d501fe33fa3eac06700d2163c6688c47013a1f5420c842d086e33ec227838f11be1a6c42581a919ba064481048df8e361012425c58f00ce03f40348cd1013a03dc0a184d319fd1f562c7809d01fa043c06480b700d2019c0138019091a0f0c854859119fe05e468084cf0f55163e2c780db01aa02741f783eb1d9638bc7158cc51abd1abe357820e8b1f03f401c80751a52163c04e83f100d2372446f809d07e2019c04e80fd021e01a40bc91090b22433c72e84d70f551f360d884d70285163e04e83eb00d638241f78e4b0cd61c6403680670bb6179c3ea8e2b08ae16b414385cc813b027407e806900da163c6e3815f192e019c087884b1ca605e48848591219e1f3472a458f813a03f40368069004e0064122858f1976434471c83f91c6e0f140368cc51ac6035401c8419199e19b403a4ccf81aa00e48634cbb8b1e03f404e8039004e0064667815f01ee33546628d991efe19b47a18cbb078d33a6013801919c710b47568cdf909a0f0a66acccf004e00641e2841901ee057c06d803900da031c06280750cd619b434c8f7d0482356c141906b012e35b46aa837b20223d12667c0db007201b40348dd507f205946e980750cda3df46628d4b223e106404c8269048236e2662c8df198300640d08cce841b09a40f382831e7a33041b7867b0d5a1ad4106821f05b20bc41964cc184d202522c7c09d01fa01b4660806d0b1e331417ac5e30702032405b86431d760bd2662c245007201b406380c500d601a471980db0b1e33146ea8e1d02be03dc7bf866b0cda1a647be906b1cce335475d81911bd240447aa4cd580da032405b848d083215442f1912c998b036c01c806d019202dc035806902ca0fdc6e78e1701ee3dfc335866d0d323df4662848d083215442f18643012e067c6b74cc580da01a46e78ebb0b2206447388de7035a414a660ccc107f20fdc7364cc19cde0fd473c4cbb895a046a641c543087d1f3626887aa813b01b403380fd19f21f3404e8d1a84c7433c459409d990612b4013801900da019c2598d0f07861064287850900d233540b080f7021e031c0128551198232ec01f8cc519be06940d483450286096c34d8ced1efa025c04e80d704c53316033806d189a06443218cc50aa6433c3d581d52235331603680671a3a164c4644cc1804e00641e1806b00da019c674806919aa1ecc21c8d171a320224223824519e20a0c06f86870352338a641c06700da01a466a8161021e320c6608cbb198a338e0c78cde998b043c641806700da01a466a816101ee06a40a1869b1e861a9c6608cbb0192) (ReplayFast.packedGroup 6 0x298a78ac51909fe14544a34f07816a02fc0f14f039e06141c28d8b8c9e07252428189669dcf023404581a49d97069407181e29d3b123c2fb8e9c9d3f11ac1f248cd821e233274ecf17098d39fe0bd852c8e7b124c39e4dab9b560b8a6cec5591b3939d62af8559181139c62a680a7077e110a727c55f1809392e2818c048eb71d6c2d84e378a821274260884d1c670e54717c059078938b624e85410981198e33186309c57172c15585ea9c470aac1ba4e1f8b8a293a70ec5511e51386e08b84b69c2f152c2cc4dfd8a120ec425a4dfb80b60f1a6fcc11719b9377e6ef84ba9be3156c3234deb87a2140c6f586328e971d2c3b84deb8ef21d642d84de9858a189c330473796a6171c4dd44d98ea21cdc39886210922156c26c4de7841636be6d78e929bbb0b0438942c385863f8a6ecc6190c61375e23785cb0bd5374e1058dd1858a0b726e7c2bb04e9370e15582749a93142c66ecd4919b936ee22d84670bd536e678a84b89b6b3fc43c74daf858a3e9a3ffc7ff09d5347e19e8d1e9b5b024474884c109860e5409180349b573c7c31a4da79b4e2e8428d89729b4f145428c894a9b4342042c34d9d8ab62ff26cdc54d077e42826ccc321061d365e1a490d49b2b000c442485b8006216a6c9c35521a906fe0df83689b2305ec8434d8d8062008409b4d7f815235fa170c2c505c1362e7de86329b0b045c7834d7f8a16358c31a4d7d857609f26b9c62306aa19226b7c1c901a135b6087817b0349358e2a887730ef61cb43a8909a9ac3152432690909abf0d3c1b38ef520553406680878a99bb18cc3b986d10e5a33726adcfa70c692f6e2ac855b17b533862868ce09aab13fc28a8b7e89b312d426c83e70b09354e253860e8e7b20ec39e84b4980f157c6034d4da1b633fa6a5c05704f934a606581e283ff421c0ff8fa08f0b1e143194d278ab6161a691c34f1649347e15c827c9a2f0cf48514d0d9b563a4a680c77506cd33ee0da80d099e30af43894cef80061fba676c5090a162ea2675c50b09ea098a674c00310e93396284850b09ea2e4a670c50909ea251a66ecf15096d336e284850b14953366285850d121d335e06e8f0299ab14646e048e38c46238a669c05b20d1333e0d58f50999b06ac7c9477f81ae1dfa663c0dd21f51bfe1c686fe998b112c873476783621d9a35ec0d70d791c7e020871e998306b471148c38a86230a65fc6111ac132f606c902699770a648714c6d81b2412a460c44f0ed91c260d987088ecb00dc3b246a3888e1a8a2f0c1c10bc122de1a188b687a742a41e948af8aa23f72456c1b71be1226e1aa8f089127071c802476181aa1d8218fc129063d222e14e8e9c90932084424465f8b5a197a410c085010e421a402c46d054203423ffc89d0d6d1f5630683148fa70e2c1ec465fa0e6197a3d7c1ed1bd51e662a384c28f2718ac1f0479197ee0ecc5ea45e3806e178a3c3c1e7051e087a3aac49d0a6d0e0e30b83828e330e4c75547138c9e17aa351c38d0836100a2f1c0d50f0d178623285330af517460828f948b2b167c20685bc8acf152c1a290b68abb00e484543a380420e541d182cf1fe90e160f9822a86d70fcc213804301b211241c5836b20ce1c1c7bb86fd0e4e0edc286847a86d70fcc213804301b213ec28083b7214a11ea18cc08501f606a47a742f5809e020207fc0ff113613fc44c40ff8a1613e445640fd8b3a1c4c318409d8b5a4032001c0c9016e01ac03480fd013a03fc001831907e200e41f583ef1b7e37446ec8cc5048a35346e180d505ea12342ed84191bba16b41208dbb0e3e3eb480b42f580d2000c04e80fd01fe0c641f883ef1bb20bd42c88dda85eb0c641f8806907de37641f58dd100d636fc1228dc3198a353406a8039048236ec106806900d60c641f88dbf07d637441208dbb03ce154c86783ef1bb209146e18283198a353406a810f19d2375c1c7844f011200e402e815d1efe19ac3a982f5035a21348988db4863301a4033810f19b20fb41f48cd719a60c642c890cf19b6133c459806900ce336428d836a86330e1466342f580ba3d4c11083d106321e64329832902260bd223cc54d098d0fee24984b487073c7432343578d66087a18cc89907a2227a17ac7f907a22012001c09d05ea0fbc1f8800301fa03fc6d0806b1c3e057c07b80db1efe0a0c33586991ea609048358dfd1cd23d140f3837b1b2d000e18c809d05ea0fc41f58df901fa057c07b810f0b22433c0018ce919820d5c3d584d707f5000e18c8591219e03f417a815f013a0fac1f8806b1c3239d46ce800320dd0d5e07e810f0632077c2c890cf0b02027417a83f107d637e40af80f700ba33a466083fb0362115426b87cd07061e6443286a30dda18d42b285670efa1bdc1b9837506aa0d5c1a780db0ab90fee04e80fd00720fc407f806b1c4235d473f8d2301060e3c7bf866b21da09046ff438389ae22ca18cc09d06320e0c2a984d704c50e0e04e831911920bd41f880fd02be0fbc07b80ff00d61ed42c587550dee0e0c1fd8e1f065621ac1228e3b1efe19ac34c906b06e50fee1f883eb1bf2032405b910687070e044358373109e0d2419288268633027417a83f107d637e406480b70706123418c83fb086e178c81090fd068a18d43ff87d3108a1dcc16386d105ba082c4604319870603f417a815f013a0fbc1f583f101ee)))) (q (q (q (ReplayFast.packedGroup 6 0x345c3e347a98c5621ec86785530f521f94404880f0fea142c3c2835b0fcd1ea643d8d8921ca433c2a9861503a61ea48dcc50b1b41439643d8d89219e154c30a85191b41362631588dd1146368c0e987b5022e36226d1c0230032074c09b4d89904e239406380c500da01ac427836d1f520d6c3678d891b463a5c2d690e4a00718ac80151b78aa61e12801c31d200546d6305860306291986163866090f7000c43d51b38a82190a8d8c2cd06920bea8b8c207049a09d2861d0c30ee5232626580ff114613d446446b983ce1ae43c34cc78892331a89ec54522e1446e054911aa1f30d0c89e471f81ae1c7a2b5c53f0ad522b62a290f88747040445643a187420e8a106c0d5041911ce0308472a35f0fd401e8076a35b012c04051ab87a2394a8d4c3410c85469e02c83c2a34b0b4c1754f9781e23e5a8d1d0950c61468614d90de8e5f1cbc8ae519f9b3e33fc0af8dc8a33b1564784519b811602442205199811a024429d51979106415421d4d539f7a354a8cac6050c0e04328c9c0e1015544662a291188627182c3018312a323089c102508d8a9e42324acc9590a362dfa489c34f1225463e315814d09dd071e0e38368a233446429d906d038203427acc45b09190b8e36882e29e533ca47ac518d8a9e3b9c0958f06a31702ec6945189836a3a6260bc059026d2f6e73a8bdb182d457e8af8b72911f120c4475187816e032424644a58c5612928c2cce90006142c43d516f8bae45bc2f5456b8ad622428c1c3d1182146061fd89bea2ff097c1b845f18be2192a8bec25f205545ee0dc9179a29a078a8b4c09122d1263e1aa834f131d45de1a783349aaf3ef46ab517588be15f28b9c12903c545c61a18121030e069287cc18721f1355e2518d56a2df0a5414d85bea2db0a5412d4fad81723eb20dec1bd02a932f60218cbca2d706f40828152a2d30e5401a5155a2aa2bcc2878b0ca2ab142c8aa516781ee050a802cf5b15b20d9c7948771058a40128b2c3a1082d458e18a831103860552794cf290a2a3002369c6d305b933863258f0919c1148e37187690a460cd278ecf1d0a7545862348ed2a2bf2cac1a48adaa2bb0d3c1b9515b859e355a7e5cdd11f9642ca8acc1850a6d30065508aa70a162aaa40ec617103a3c4a548ca911801455e1a78a889e2b0e4c1684f039e2a3c0a8aac51515d9454e5aa834f1621454618a914f8212183a8a6c0bb01720da26a9c62b1aa5452e2e185d704b545260908034a28f274c28589cc85a30b4416980349f7b0b547de50fb80d6031c87d4ffd80aa3ff28a2c9d9141614244f75143894644628a0ca0d140a15544fe4fbd85ae00d27b4c45f09193d167a289450a322e0a7a2c5130a162522600cae906b62a725edc55b1801259e5ed896697c715545f14f219ed23c847de8bee919f0a4406e8f44917b16b441248b5919e22f42aa88b4915322a4472850b119d21be2a7886ea263152c85b512d8aa634027add131225a3d6a795c62b1e5544fe05487c8a27b04a4177513b913a18ac30683109eb33d6455f4f3d9e7a2ce45aa850916d13cf679e850f0a162cd2898cbb117f61424617512d8a1e142c5d34ce18c3e2b5a5f2c34f066525b61a4893492cf2f742af8be492cb25944b6855f12cd1d06670874092d725c42aa896a95230d541a78a90a25715140c2853aa23b2d8c2ac8b68819b02f406681e29adf07446b7511b8aa2110288cc5450a692116422855b107944366bc8366999b07b466650fb80d203141b4830ea1f312ac29b4a858c620d9c5424d019a0244e227dd0fb21f2144427d8b92a213241c883c51b148143fe87f850f0a2623ba87fc9cd0a3623ca87ec50f0a36256287dcbe112c214145c350f9929e13dc4b450ed89de411427450e780061f1a2f1c2690bc5438e103824aa1b70e4c1f044db8abe136a868c35506e1136e24c84daa1370ecc84d50c7858217aa852d1010c9142861aa8db51ae5426e1d88b7a8fb7171c3ed50918a9e130a845c5c513c129462e28a50a10317144f347858c2e1e12839c3211f3b193c7ce506f8ab636c2835c213043200d2834c6f90ced414e1b98fab1d2912e639984b8a09702cc3a38564a04f0ec45dc49f38ab227ca80ec89b1dfe37424b2c5590ab62592093c127014e0692808c50907620fea806c3730e5f316416f45298e5e14a2802c6d905f93ffe82f83e48af713b427784690af53fc602881369fc70b146f247418e822dfc28089449f4f3e9c5c684fb12913f7605e857c9f7b145c5c34fad819a1232252c4a50c1d3d0e7a187069f4f13dc28889668e8313f428b89588e5f1d0439783fa9f2701540d24b918c3e2e42171c11705c516ce3bc87590b653dfe23785530b09229608b88a49bf3144c6fc4f71822e253a7b4cf691e413dbe285850f0a2625227b4c50d0a222e927adcbf10a2a2e227accacf0a122aaa7a8c2c50c3a0bea7a7c6b71d713cf679e8b50950b18645424cdb99b6292c53c850914bd336e7a78cdb0a2a29027a7ca470a1e296a79ec515165d3ca655d850f154d3c864ba8f1f929e14244b04f1d88ca15f26aac0030f49339678f8ce51aaa3c7278fcf291e423c7a794cbdd17de140c5c14f2189f2143c5c64f1f974a13dc6044f1d97c213f45c34ad98c2e187430c8ad89e3714544814f178a36291a534c4ff1485298e5318a730aaa29a2531c55b0ab2) (ReplayFast.packedGroup 6 0x208a6d2c61119ca0534794861319b604e431f8f5b200a0d1c1aa8da51e79052e3088ce50296099c8e591e301a2175c8f385791106478c3088ce504ce052c8e580d1056e053479481390c26336c31e86370bd612347ad844103a63cf441e8355200a02a48f048238c22208c79451e78c22479c0e98f3ca3cf17fc3088ce50bf613a42a9814d1e5204e41b788238c223cf43098cdb058a208c7ad42678bf617fc01680c31da613bc0a68266a3cb47448e585fb0bfe207c06851e3817a02ec05b80b51add4786309861119b6451410591df97e633b461350a18c223cf48508f5aa3b7143c8ed51dd974233b45c251db8a2a2faa8ecc04f1ff5475e3088ffaa3ab17145bd51d38c26243c2888a4aa3a317ec2ff81bb036e13b28e7c90f041625e28e6c5c517a9208e1aa8822a393043c8e451cb8bf617fc034806d09dd472631e863f1dcd471e533811712d125de4be8117150525ae4b2896b12ed195606f86549b870d247478371049a370a814c09f04f93bee30883451df5407e1639028803f007c80f51c581b63daa6a9cd530069468623691a0a387128c8b242ad855a3daa8c7c49b231d46ce30891b2a273156489c51c18c8209e28c9c049232542be24d90aea37f016426051bd86b60b3419951bb84d2035c76e5051863a414282dc48720b5197e22b865ea24b035403c43e388ba0f8a889c54d099143de8808814a1cb00b41e24095806e0252871c0fb0285421e07d8180a093080412d4fc388ca390a1ccc39907890ab67e182aca04b00dc03b4fc7803a3f1a80dc2cd06693f2e0e281588cab0a1c32a424f83d2097c1274fc780620f127bace0b05ee39027b0c7030d013d2e07481b703c53ace0e28eb29dff06dc76541bd820a06f26edc00f0eef00543bb45d388b2174a6e5c33d057209d26d9cec9049536961958f9c9b13103c83b4d818202055a68bc0db1eea01e2680c54f099133ae0ed832c91cb111c23e48c980b60872459c51921a922ae09a8ef0915343dc32548a388ca105a435c86b11ee142c479487193de282c28688fa90d7146428989ea90cb36ec2ea85bc90c319042614857882a14d2427c5cb19e11e2e25384ee8eb71d6c3c5431b86363c62422c05b22d120f67948f5b1e7a336c413c6231f95208e31188231e11207e7f4845d09d1206e0da808d01e23d82409c0df08f91fe60dc8f4a8fcb017c7e347b988aa419a3d8c44909a6419a3d5c44f071e0f523d1c3f708424122101c25b040616f2348c0390d211e7e1bf83770c851e360d8901a8f03362437847558a821d52399c2ab21c5191e19f84d58c223bea191cfa90e66234a131c0db00f107c612e809481ff18844118fa2819303fc06480c50afa21ec036806b00d2098c6ca861706463c4c3b88e971146156c7d191131cfa38846ed8d8121ca0a3c26a87e501ee06bc0af814103e24092191cd171b2903fe07f82638006222207fc0c9018a15f443d8023003203fc09b82630ab623240ba8e5c84c703fc08787f9113221ec06480c50afa33ac66e88b281ff0324062857d10f601ac07f88ab04c61fe44598323103e1e04323878d1c251e060878f231b4a1e22323c323103e1ec4872851906561eaa191c617021e191c3c0883d05ca0d3c28c886506461eaa3c0c7850a3204ac3d5464780d601a418783471b61098e07f88ab04c60324062857d10f602dc034864702561ed42808ddb027e1e04413464780da01a46e58e5d09a63952131c87b09fe18846d040ff819203142be849d0a82063429b405d90f6017413185190a16191c30280ff0f3e218478087a281ff21ec28c84ff01fe42343d5479f90f6017413185190a1618ac86785530f72204c40d8f010f3d204e1aa8db08f7322a478087b88f2b3bfc7d442638c8e21ac02e860511ca1e5413188b30aa618ac413884f101f226c404d10122b91e5643d88c90a0242343da405d9b2a191c02e88570aa621ec86788650ab621c202ec85710f6185402e85551145017602e8d008c2b154c867405d8a8a215c407861510f618cc3bd87510b1a18142a9853702f61854319877d0dee0dcc1ba82850366112c06f805d0ee61b8c3ca80b30dd21b444098d931011204e4098285036618ac422835d1f423f048434845869e2112407c8571b66203a6dbc2cd1b6d36ce2a9887b00da01a42ad84eb0ff1215e43d86151b4120ae06f8374902720ac1a7881290130d2442b47e7a12a18ca3d8c86506aa207a323c7e70c8d1ea620085bc8c8f46ec89280c90f5203142be88090c8e01a40338023003204dc6d98ddb1a4a057c3d887b8a377449406487a9018a15f4404832b1cb944963d48d170c8d439603580691c420bdc6ed4d898dc623723d8c06d00d601a40338023003204dc7108ddb1a4a39f46d9815f0fca1ec268bc87b09fe228a680c00310f11e56410879491bb0b1c19a48098f5221ec00188089147000c43b47e58b5a0e0a3c6c06905ee372a323c7a90fce22cc451887b11920324062857d11ca1f94036806b1c4239f4323878d09b22212323c6150c8e16b446e48b582f63e6a455c87b116a156c2ac88aa901321dc2ad88888fcf17ec32791248fcb23942ad88b28f53365430287a90fca1f9c3fac54d09811f9e3d48003111221ec2fd80c9016e123443985c90f8e0cf43278cf10c86172c2a08d010ab221e23f2c5fb223e000c2a6887d0b8e)) (q (ReplayFast.packedGroup 6 0x3b6c900521984fe0a5c14c8d311a7207b417b82250d3e38028a7c107229d485e2718e9ea42b31542238449089634fc69e8d4503fa0f72800c1531a550ab6140825f20020ab27a0c4cb09ae3d02905d20b1971484e01782a323f608aa1bcc3791a6d484669b822d1a5d3f467e88d2ea41f05bc69b505fa0be3aaa906c39b1d551afe7ef86be9ecb07140aa4d7783ce0a0c06f846d08ce351469f8089089201949018d770e1a3ddc79f8f79043e06c40d682f11a563d94696520ba40634d406f803b00f219ac38291ed1a8e11b42338d451a7e47f43d5520981d2433465c92030076481a7a0c15b1a5535de1c7844f0f560f5c6bb8d470b5a08e46984d77899648247578d2b036e35da757c4d31a8535de074816d02aa06f40ac8d77003a34b4178829b054e0a841528eaf1a6a34e46998d311a82037c0f68f40a41311b48fe8d44a40f037403c520581be1202901c3ed1a85480612f82aea3ff0c1c69b51fd899e350a7ffcfff1a7947ee1818d369d0b021c74251f9a3e647c28fbc5ad08ae3ddc35a83d723eb005404e51f381be0a441f7865ea3e332e47e8c23f1a6d1e7e69590d31fa1062e0d3879f1a7206ac0d78d2d1a5614cc0c5479f834e31543cf8368a3df3ce469b51ed9a6a0a1c06f83ef0cbe47ae69891e9846e34da8f3cd3723c705c48e9ccb923a30fc46a14f399ff2041469681ab1e7234e27b7c09d1a793d161248d369ce716b41c5845707b534866908d1307de39ca690c3e707d63482790cf211e8a3dbc28d851512b523c647888f90b922552840c5c7210123c62e385c511e1472e289851917d5253615d894c8e9737643a585b4a2bf348c5b64f8396a60d3c587499192da26442e389a395aa2dbc1a48b269323171c4c7c98f15360d6c573498f86aa0d3c547496d89c226444d1835b139113864c789a1069226d20fec4dd09c207f24a0c0df1f05248e489896d1281244e489892295232a448af51c99d262b528d7ca9906b62b922dac59d0b69460650b8a0d0a1627c2883c573220d45be2e289e490e321ac438515989ce183a23ec44b08f9455e0a88d4ea20f15148ac4ef38aa210ea63cc0dd1de62392634cc7d18d231e48838c5e8ba31744659510789a60442211c0d50845239620d88e49887310c13d50f781ba0fe42408fc500ed3ec67d8847ca1af01548eb50c7872a0f1a859c68708e6245600983d49227244c48a50a58b8e0ec48c04a8d869e0d5454650a181da46b281cc4b307d225127f2c35522ad2e463108b909f03171c2e289ca8a5f10cc2978fc29e3f04d41a1854f1dcd33ae0948ee699533a4c77a8e8e906f022c047883698f7022c04790389887006c0158c4298eb193c4034c49a1ee226a621c2bb043930fe048808b087d257e30489588e5f0b1c39749598122023c2e14957867a42124a9c21521f125361a0821504e923ce1a790a522b9224e7dc87608f6b03a486b46b990ba18a22e8c3ef195916be3ab91290bea169a257c37b1125051607b814483df079c0f782dc85b731ec2f38c74856f18747c08dd08297169c2fa82dc822304440a591c909660b6c08b82b70a1e045c25784b30b5e143c4a645afa142252a15bc6111e3e0ada2b6c07b079f3f943d542b792d21ed42fe863712ea15b415b83cf22de424a1e7c611090e0f042ed8ca8856f172c3da856d0bfa17ec31b85ff21260adc2f5859109d2220c2de43918b8a255a16dd1d30c2604562878513120504460a586110c260444483910714bd04463088111022a04440a5861112c214544a241158a2e14645c341118c220454088814b17de256c28d8f44822b18448e588988223052c30881150222257c0a5810f0c2205840b282db17f60e447648c47187a33ac190830522a631221c8c63d0c7e184c0ed81a50ba20bc48d742db82ca05840a5810f0c22146c5c4861706ce1dc436c82db03b617448598b2e85b718445c285c7139a02a42e28b74822b18444ac8be08223052c86391c90c6e1844088895d0b8e23cc15d85c50ada254c24388290bd60a84849411185e2043c308816102ca044408a85d11d92311c61e82370482063c182856d1886310461f8c4900c60b6c04286b907123b4c62683cf072216bc5c380fd1709174631e863f034a47441248c3d187208dc12082450ba2310c6208c4518920a3c8dd8786a3a3311c62b8247048608e46448c770f063202863c14b021e18f431f86110c26431c4b0816102ca33ac76481db034a46be196916b18d533ae3098ceb188d431e0a5863f0c221864863851b15422e1416285c71f0a273410385c505760f2c5ba50c78c22186431f895d1236171c16288f31f0a0aec10385c504fa02a44a950a18b3a186431880fd0ee60b6c3ab85a6a0eb171c87f4a538b8a294a651c3f707f2328a802c7050df53f862ce8de89b4b03643d5841f20e932860d79166907b03748d74601883e335a2b6c63d0c6e15b4242859884cf099c6508c9507e20924625426787d20fdc64b82491899052e0ea91e30bf618442ff8ce52396099c0a584ed09de458444184690726474430080d0904718748d146018c2233948e884690c7a1b0c0e982b70c2218f42fd86010c6e063c22090230bd6172c15282a71fc24284794414b8c2233942fd86370c2617fc09c814d0296369441184e908ba11ac2f582bb0582478441e48238c6e154c236845f218e) (ReplayFast.packedGroup 6 0x115c0d4828f010a01843458f3f0b5a08ec80b8d2e8447173469e845702e234ac0d4828f010a47a469885ad04451d1e2e68d3d08ae47a469885ad02e234ac0d48085051e0bc411187218b9a34f40b88d2b01ea008c014878701a648b40688d4108be116c6a287671a7d1c262e68d3d02e234ac04281a901ea0a3c7578f8c8d3f0a6414f8d351a6648a474240f382e234ac01180290f0e03ca2e6c0310b9a3b4a079cfeb01e634e47ed82f71a6117360b88d2b051e03d4222846908c611746a28d3f1a8206c4044922d0b9a101c34345cd82e234ac234921d1a8916e6914807c89c3138403c44e784c61386002821e880f3d1491543df8d3e1eba182c22b07ca0bc42658e0084ef1aa435a81ed049f0bdc10f417182e20c146a382a51a620f7c1508d33053634d41538d391e6e34dc17881051a5a0cc491482411a5e09dc12f84e1049d0f7e0b883051a8e0a9469881051a5a0a9c69c82a11a660cc40f6828f080e1aca182c4e70d6605c41828d35052e34c414a8d3303da0f7c7b744e7820a34b40b883051a6a0a6469c82951a660cc414b8d3103da0a3c203cf7b04a50c161828d311e8a32e402f81051a5a05c41518d39053a34cc91480f51d56333a182d229080e05c406781051a5a021401883051a8a11642738cb90a7a3b4c69e453da45216b44128fd089cf101c03181051a5a02141478f791eee1a2c79f878707be34f42d6809d0446005400282f107b63cd4265815d02b10f7e0b880cf07bd122e3f2803d24490c1675592292446101c03181051a5a02141478f7902e2033c01883051a7a47448fb440782e2033c05d81051a5a0a3c0188023005202b40d681ab1a8a34e47638f450546351c65c8d31060a34f48e8865e860b138c1f24171860a05c41ef8d3c82e305c46a3802900461e1c18280d10ff234c414780d31e8a43341ebd2030cbe32e20b8c02900461e1c18280d101a605c469c87f91a62018c0828d2d010a0424083828f006231542738d3f07ae122c30785b906da34cc178814f03da3cdc35986b51ef61c6c7bc825302fa101a1ebc78702e20f5c69c44e78b6e0f5c307440788123a7c1c78d3c87af0c341b64305860a1fe469881051a5a042491685d31a82351c22e845f08b634f46a2853d1a7e16b42928f451972350c1f88b9a860b05c469c83d71a6e0c1479c43d7888a1fe46988063020a34b4042828f0d163de43468f3f1eee1c842738d47080e118c22d8d3d1a8216b48fa844524060f5a203c1051a5a021414784450ff234c4031868d0e42139c69f8d47088a021414780630d1a1c843458749080e14946a284691a7a16b42e64407888a00c400e8409080e0e3420c83c51a75139e222846b08da119c69e8d450e1234fa0b8c7f91a62018c0828d2d010a0a3c0d581710ba6139c222846b08da119c3468d3d1a8a34fc39087098a4a1db2273c02900461e1c06881710ba6041469687f91a62042408380310916139c3bb8d3e89cf00c40b884e7242e34f42e981051a5a021414781ab0ff234c40318107021200a4011878701a2122c3468721071e018c3c38c5508121484384860f0b721d1a384c4e50afd139e0b885d3020a34b4042828f03561fe469880630062041c084802900461e1c068848b0d1a1c843848f5701ea31546a28ccd1a7e149466083311a6616e43078409071e34f42738e9e999b34b43bbc0630b761d1e6668d32891731542458d4508aa114469e8d3f1d3e16dc8ac448b8f0e315490b8d3d08923504245844f1a7d122e24585b70c1e13942be470982e2174c0828d2d03561fe46988063010a0a3c01880b30e1235143a38449088e34f469f84e307b91d1e0b881051a5a06ac042828f0ff234c403185d3016600a40118787088a1c4686680d08e13115472b8d3c8ba7008c014878701a648b406884611a8105c60828d2d0ff234c401180290f0e351c0b880d3245a03446a0845d08be116c69e8d451a7e14948fe90eb24421c220b8cd47020a34b40d587f91a62018c042828f1d5602cc7bc87471eee05c426585d31a7a16b43bb83da8ba7132c0828d2d035600c42718d451a86191466290551a8105c60828d2d010a0a3c0d587f91a62018c755868b0e9200c40b88d450ba616b41f08d3c8ba7191414785d282e33aac018902f1a7a34dc3fc8d310b5a018c0828d2d010a0a3c0d58f791f1e3ddc3888fcb02ba05c48f1921f19711c463fc8d310b5a04146968085051e06ac3884eab820e04140188459089a115c6a28d411a7a3b7c75547f9a3fe00bc115428f84fe00bc147822b051e08cc69a828523f50a3e69882831a6a0a3c69c827f0ff148e60d98f39060a34e291bcfc5240948d62c1844b21ed48ce22682931ef111ce23983d4a4633cfc3d7522f87f2350a916c0dd244548962bc8d3aa43f01dc00383d6a06f0f9c81b4787a4461e1c0dc8d388f0f1e1c0db8d2a8f0f487c8f48d3105ee48943508f3f23d234c417b81a71b521e1c06d8d2f047a34d2915d0d3197148a606d9222a44f3a346995225836e06d46958f551a5947ee8fd8d38a4473d1465c52218e8e1c2a90fc1b721a508ce1198d36a43b13446a141c381ba1f920adc1c302b53fbe0778feea437111c1c68404a40334d4887c2451a6d08960d7806105ee443c7bc8f8d0d6a0044112510f801600348874edb81be09fc151829f1a6234cc8fc8d2f1bde))) (q (q (ReplayFast.packedGroup 6 0x34f40118787241e05542718d45089611640be8d40827b0bc4011878702ba04f480041838b5a05f2002cf45197247440028d41240247a469882831e8a32e4914865f02fb176c6a34005879a48048f48d3105063d1465c92290f0e47cc0c183ef0892351c0be8d33011e0a8406880691a5609dc3cb805f0ea63de43f286830cd61ad4002807d027e087a0bed1e91a623d1465c9201050611241f791f31a8e0f340c181ed046634e4153823b04ee34ac827808d012234b469f838f03161b0438e825302fa102213bcc55035234b42ec81910b1d08ee8f48d3103da021c2248f4519720fbc90082832452017c01187870ea63de4341866b0d6a132c03e821f02ba04fc11d4233a3d234c40f6808708923d1465c83ef24020a0c914805f00461e1c11987531ef21a0c33586b5099601f410f815d05ee08ee0aa8d2a846711247a28cb907de48048f48d31050648a40118787035e34ac119821f0d763d4c335826300fa001c0ae815509964172119c1af1a560bc48f7422b9a6e48e40d88d2a844b0fbc90341fd88920f9c80441839a7a34c40c18d2f03fa351c8f9922283070a0c032922d088a008c3c391f91a8e119c2368d3f1a8a02241c7920303061a2c3a98f791e7e19ac7bb83d51e820bc427091f08307008c3c381b11a563d148fe8cb90f561c343878f3f0cea01f4270815d030507f61558d772415051e1198d4307f211a4035805f0f0e315469a822507ca138c0fe8d2b21a616e43358f8f0d3208ac1828d2d011a051c068422ba45a0a8c14e82a51a7234cc6a381af010e48ca112c3931a7600f41cd8d3f1a860fe463c4147844a008c3c38d351a6e00bc0ae90d3060e054a017c023005e1d7c695402f8cd608ec69c8699017a31540d7802f05e20c2417f81470996134c7ff402f81a602ec017822b242a433211dc0bb045a34bc069878706063a341568d32844b4844111c03b01a601e20c5c2832452008c3c38f8f0d6a01f4273815d21a6060e178815282e334ec01e83f918f205264418d3e81eb34ac0d7879e81e70fc41fb8d3d1d6e34ea017c05f1d1a0e146998d2f010e0a2c01d8f348057008c015801b005a024469f844f1d8234f2011c5cd1a7a060c696802308aa113c2248d451a7e35042998eb48047008c01487870446351407980f51a8e11b406890cd01e603d46a383310446351413b83db005e34c42e68d3d02e234ac030828f004600a47a291a1240632e469a868302921c343878f3f0cea139c09e807c8293173469e920301ea351c1118d451e8a32e40b88d2b051e01841ed80f304ee0cc4341846d030634b401887ab07aa34fc1c58533082e34ec219818a81eb03cc1118d450046060c69680f51a6a3fcc6a085cd1a7a00bc6988277051e3d141eb40f58b9a34f40178d3104463514079802300523d147f48cb923e63502079c3db005e34c42e68d3d02e234ac147823b01e60a5c6a385ad044a34e414c829f1a6a34cc76d8def1a821aec38790eb1ce634fc7568d3a81e7033c1ed802f1a62088c6a285cd1a7a05c469580f5015a48b49148d411a6a03cc14d82950292351c69986a10b5a48c214bc3db005e34c40b88d2b051e03d415382a11a7234cc0d782f71fcd08ee1ed802f1a62088c6a281831a5a05c4695828f01ea14cc69f808904760a5c6a382a71a7206bc7e64297830634b41118d450a6634fc29083db005e34c42e68d3d0b5a43ba11dc0cf07b6088c6a281711a5603d4056922d2452350469a80f302921a6c38d81831a5a173469e85210a66230469f402f82e234ac2e68d3d1d5e3d1465c802f052e34d491481711a560a8c69c81af053a34cc043828f047500be1118d4502e234ac14780f5005e09dc1ed83791a8e0cc411582f11f1a06bc9098d3886f30de411c8cb90b9a34f411991ec87b7173469e81711d5e34aa1bcc2231a8a008c0148fe91a8109de01180290f0e034c91680d108be3502111d1eb04ee34d42e68d3d07b6351c2d683df02e234ac3c3822306f21c821efc5cd1a7a05c469580f5052a0a646998d3905ee0f7c3c642238b9a34f41ed8d470b5a05c469581b109ae0a3c11143db84ee34d40b88d2b0362173469e84d7051e03d43c3829b0ba60cc47c6837985e20de213bd223245205c469581b10b9a34f426b828f044616b46a382770663021c0448d330b7634fa13bc1711a560a3c0d885cd1a7a135c11dc0f521a61a1a111d07b1bb60f6a0c1c1830446351c01180290f0e0a6c2e98fd30446351c0b88d2b035202142e68d3d00c20a3c222846708da11843468d3f1a8a3504387838f09ae480c1ea418382e234ac8f48d3104760bdc69c82f11a6a060c3c3836c847734d40c185cd1a7a008c0148787047634d49148708847711142248710830748a41118d4723d234c40b8817b232a34ac0d485cd1a7a0a3c07a8787019e0a9c1508d391a660bdc19882770e12060c22a85211a8a1e2c2bf4223a3d234c40b88d2b0352173469e828f0b5a115c11d853d1a6a48a411182f70d3e34e229ec23b0b9a34f48f48d310b5a05c469582951a663abc90c423b8b9a34f48f48d310b5a05c469587870e8e08ec91487211a6a0de617b83791a7108ee2e68d3d08ae47a469885ad02e234ac0d4808500c20a3c345868d1e7e1c3c111823b1a6a14f404e8cb9002a00141ed813f1e6908ee0b88d2b23d234c469b85cd1a7a) (ReplayFast.packedGroup 6 0x173c1fb83f31a31173e73683f91a1d05f60be8e6e8b9b449c72845b9a2ba3eac18445b18b0a149c23784011de5166e2488d628b1f185c6d040ff827e03fa2bfcee505f114f609c84f281ff0d6c16680fe89eb11bc88244e78a1a161a270c621069e3ed4880864a895f143c5ac448b87b2228223cc64d1c2d08ee308823a88d73eac8ae44618b3a16c20bec17d1cf110ce19e864f210910261e083c700aa3b12203d1190826441c06843df87be140c87e43df87be141c2898b7e87bf251427c894687b71d047d38b8312b614145ee43d99e9e16621ebc35b1365087e1a3821e879b0b343b44399894642c21c2c4f5118d0de602183b71ec2025a198c59b0bda1ef42df431b805618246c443098a323c4a183cd791e250c1627f82f886070d3c7d1430197622e9c27f8b9485ff3fdc2e142ad8c323e12153c06d1e290a9602c8d8d078d0a8e02a9032853b0d241ad8b3a853703e4348429988a241e214bc2250892448a14ac2271e550a3e19e91b2851717242e28a0084ef2f6c61742538066096c1508594849f193474d423b8c9a22c2119c2171af908ae2eb903484470efc23c422182620bb210fc24d066507ee1a0821520a107ce048846521b9062e5ff855b1829060e8cf81831af60594668418382c60584661417d9a420fd468d4171873216f20a4c6132351051e1a1908e82831714580411b8b8a2c7a07ac693023503ce8de8f9b04a21aac0c040b181f63efa03ec35b059a04fc283881c805f171c506402b881e170a011c3bd0989005622581b30ea5004615390e0801b244c491835506b62492005c33b063500168f58d37000a0a0c1228d34800b003400280d31e8a32e40058015219a112c22680111a8a351c69880f51a6e12bc69c401580160bc400a8d3101620034695800501a63d1465c90d31e91005600290cd0023004469e8f451972112c0a38d448023001422490cc801700347a28cb921a60014069910f1a6a002c1b7866f0021002e005800501761e1c1b44011800a43340698f45197248bc03e400b800a00ac00280d31e8a32e402f800d1a5634e40d7800b1ef21ad434e87530cd602f40118d3b005e34c417b8da909ce093c00a8071002208946f08d3d09964052017c00d1a5634e40d78f451972017c00280d300161d4c33580231a7634dc11681491a5d008e0028f45197204f4866400b801a34e400280d31e8a32e400580f51a61002e0058087244d002e69c802f1a6203cc0b88d3b0046021c69981fb011234fc00280b7108a34bc00582f1001a34ac0d780d31e8a32e486981408293001405e8148828305047a38f6a82e3001401580f3010e34cc00290cd000a034c0b886730d9a0abc12e888a82e33d1409e8cb881e7003469581af000a034c7a28cb900be1d4c335801501e604f469d40f3801a34ac0d78f451972017c00280d30ea619ac05e80b7016a008c62a8d3705fe0c240798d2f029348242bc8d3c81e707cc35f402f801a34ac69c81af000a034c7a28cb91b52101c006c00501de350c7a28cb9001a0fe400ac0f31a81003600680151a7a138c6a28d431e8a32e469a802f1a620014069818b0e4e03cc6a0844b0b061202079c0f10009005669a802f1a620a0c00684cb01e619ac3828f53029205c40c18221002a0f620b8c00d099603cc3358705029234d40178d3105063d4c0118d4108920f5400a821f05e23fe469b41499e8a474a079cf451972001406980230f0e03cc0a9815d23ce01f2079cf45197234d40178d31001a132c00280d3016e02d40118c5505e218ac0798d4509be350c1f8822300f201f4697803d02fa07e435f8d3a81e70a0c7a28cb9000a11548669203044a139c003905d0d7500be0118787005e47fc0a9402f82ba34d400280d31e8a32e469b822d1a8634bc0178f6a805703bc69a400d80461e1c9078154800b001469e800d005611a41158d44805703cc6a080051a7a3d1465c8d430af205c2006c0f31a8200ac0028d3d00da48048f48d3105063d1465c922900461e1c0a48d33046634ec01e83f5027a1f943358089001a3d4c69f821f08c60bc48558d3905ee34dc7fc8d2a8467001469e8393000a34f476980051a7a0f847a28cb900be480491491e91a620a0c0028d3d08c634fc2348d4521d21b1c158836f029234cc3c384cb0466429c69c4233a40247a4698828324523d1465c805f0056001469e84631a7e022434686ed08d235140798d4108d6351c3228cc51a8505260798d410056001469e920123d234c41418f45197248a402f8787010e07b48788f790d8a1d247c7813d1a760e4c72b8ed31a8e033c32a82530b9e0dbc1a790131a7104f601e83f5240d03ce0028d3d08ba01b47a28cb9240247a469892290f0e03cc11990ab1a663adc69d803d02921c747c786b500ea04f479b4149800a34f422e8ed30712052469f80f3005631542028419204616446a281ad1a5a064475d40f3a40247a469882832452052469f80891e8a32e401580051a7a117424580f31a8508ce69c81af036634ac8188d4482fb008c3c3815d02a60c0469b4149800a220c69e402b800a34f40158d4708a60522015c2331a8a48048f48d31050648a47a28cb902fa03d469c80051a7a01b40158ec6846748048f48d31050648a47a28cb902fa03d469c80051a7a01b43c3844b08b211446a08d471a7e0a9c7b1417d800a)) (q (ReplayFast.packedGroup 6 0x2214087887b0fde20bc43a90030a1644bc43e88170c3a18bc2e2877310e61cb4775892310f120be036806710b51fbe6d180c685cb031c0018ce906560c841938d55102e1fbc289861d022e0b94417488580d2019c0bc888485e7031c03580691b320bcc1a391b711112216036806900ce060c3d2885ba25e05f21e9c11705c904be09783d285ef031c035806705720bda248c4910bf114fe29f90b69047150486046398c7217aa2c5c44907a904fe43e85c721cd031e06380031101031e6ca80c7000621f2063c8230b1604fc06347c7869245fc74740c7818e0c7442d8dd90ee23a5c00188171ae622222c5c5c51bb21dec3a887730eae16742c583a70b4e171c1038003004e00641e287c70c2b0aec1e5458b800621cc2e387c7115e11bc243887b0192146430a858a827f031c6ec88230ee23a5c44d831d0b8a216c001881710e633246748513110a04fc43b90cf0aa62262664c1352225226e2ce8dd90ee61d5c1d385a70b8e081c063831d0efa1bdc3b986e30006216c40b87c70682370c417482390463552442c06d00d601a469f8dbe9047031c19280031046221244cc89b1111208e001881710b6000c41787778692208a1e5c34507951bce2f985a68ba7017403680690192444427544cd815a01da097c12f0eed0bde10a824a85e701b403580690ba642ea063c0c7074e3654001885b018a02dc17b8d5503c61bcc26688170e6633bc17985070f2e21da399c1350686131430682ea8de7000c67485130e661bcc40b473380d601a418783471b810bde87d82f68de7000c86a8349105d031e42d8d95000601b40358069018e0c3c1a386f30e66463c43b861b23451cce3798d95004e00641e38e4d03aa4612379c85b018e365406280b7004e00646aa81e3099a33a41e385131c991336034806b061e0d1c001806d099a043c09a8cef0de6141c43b862b22291336034806b061e0d1c00190a920a621da063c003018e21f217bc003102e3654034806702f2043c17b8ce902520754677918519b90bde0878d950c3a04bc6648cee85e7187431987730da201ac03382c505ba1ccc6c540c78006226440b80c7018a0d8c00188771b2a01b403580691a820bdc6e38dbd1b920bcc26680fd11010bde6a0806d00d63dd417b8d4389a638426a0c0691a8237142698e469133000c40b8d9510b622241aa90cf0aa636c227cc4f90a1e140c44c44f990ee13e443a4d4180da01ac0348f751b9916ce2ce85b29a7f16b46ea4d3da26a182485848d580b23e4a3edc7db11a934ee2ad8da09a73019c0348178854316f42e182a1209134de2e28afe9a6b2c0c2e489b09603171c4d2411b82362c02699c41f0ec134461a2827499f7023467d4a6394c634445354d31983615646134473868a09f2007d0b3001e11ca298c53108ca45921b4c0bf06d113de30d84f69a5f151c2644d2d9d22131a252c4a51aa50ee62598047077112a625584a9006934ae22684809a4306ec2cc41ed83da0a241284d1b8b42095c2df4805811e201268cc0851fb13456268809c9a2329ec2af8a649a1f393c6144ce18ab215545ca4cd19dd6333e7bf90b0999b35e43174cc58c2240f2661c50f0a16274a660c04f079132fe25184ec92bf257c8cc4cb99d9e027263cc08705023de2280c4cb1e062e94280894e8083397c6fb8e5b1ca601047084c55863a3bc20a3c60d093e12848358146982b3c0c4b48b930a2e30225ffcbff17a217245074bff8b8e45ba5eec2570b4246423c0c17b0f01189627e84990aaa18923a3c5cb0e8d08162d082049737187c2ac864a97172c942e28b0696b30d24370878c958f126c260918f131e42ba3cac7950ee5280654d85c5152d268e38f8f670d61263e1c99160823f126c786918f023e0e4c260495b95be171457349539252171449849259fca2be2491c50b10a5244e7de80350b4232fa463c01b21c923061a787d487ff0ffc6fe48b18ab21db23c0c78106e522862338416904b0d24166900c90271bc41b947f98ade455a3eac3731f560d9a3dec60b0c1204360a7810c8f73016c7fd47af810a1494228904a8f3f084410b80348f2f126c45047958e5a214a379c3730de21bcc3688775213d17c61a785f122ed1d2e30c874a8f1b0d2480d478b9f062fd23c3c46b1e251dde02e91168ed71e543b5476d869e1e123b4c98f13451d9e1a788dc82b7041c0ad475f86b63e8a3a4c35b1e1113de30e8617158d04b65ed8c22823f047c096803489b313dc26c47478c4237c22dac6190b691d060dd904c8e4311344094711889e44ca386c41b24350a3e327828e8e13112481b46c78652254a35dc0d520491ad601b91248d6705b47a546a1899e1ee234fc541212d0e8631583a08d273c8c670469185ae4542341c61b1bd50c66030831881fb186407e44db8c42136a337c54f1b5913ee309915a87bf0f7c27d41278aa2049a32fcb8b173e156c5cb465587ba1c6421f41fd80ae3c4204ec1a921c502561308094808301040fe8d6a8083079c04e8f530cd60a44020822519fe46ec1238e3083fb079c04e86bb0e1e16b40fe8e4d0caa197c72c465583ce027435d870f0b5a19bc3598065071e3f2467f86551d9119be2d683388cbf01541ca843507891956768816d1b3e372402280f70cad17b606b8d148ba718143ea417d82fa173e69083f107da0fa4688417d82fa) (ReplayFast.packedGroup 6 0x72c0eb858d08de08ac6784507828e04a455681d318023c4c3bd87510c2e2a9c55091b910d2154c2ad8aa515460cae2a2830191222a548a142bf929601f45c7414783b604a614e876d02520afc195814706022cd48378b311e0224dc28c830911c61dc42ac8d2d16650c063c3830102563c044268db107b3197c2ac855f17190c062a780b71e1a043c09a83010e5e240a180c5b90e5e291a0a3c76d06560b3414e8129057e153c30e864d03aa051c49b807d1662126c83f90a90f2e28bc087830107b1051e326854f0a0e1e1c0a38efb0b5a126c854879707b2154c62445ad960216b447789470416209c268901c8b5b0b3403e8cfb139d051e09a8f1f028e1e62283c54f129601f45c7849b20fe42a43cb8a49021e1daa195c29d0eda04a415f8add06562bcc8378aef1e0222cc493432b95ba153c30e864d03aa249c6c9850715de126c83f90a90f2e288408783d9058a0c0616f85530cd21b3a15fcaf916760afc5d38d970a320c047808950857f2be40ea89511b2e141c5ca907f21522934087882482531db430e829d132616b4544832b02523cf459a88e30c6641bc2a985590ee62cc459986e30a8a36dc448412982522e0c8378b7f1b62154c2ac8b59170205ec2a2889082531e1c2858f210252291c49286d10dc6374c7d091bd13a6081c12683451b9d04a61a1812918921e1c28582cd0c3a249415f8ba30a8a16742918b96857f1b8c8bb817b0b8a171c5bb82bf13a524963b9892486572e1459b832b0f0d2a262d68365053a1db44c9861d151234fc5548b2f145e0f4c0ea8936955334fc1668aa903aa29041968c930ace273467dc20b0da52aa60ea8d3f065a324c2b38e470a2643fc40989030da2374a544cb8515122cda54fc553101d2a2654481d512952a2628987868b5b1db44c98aed15ba2a242d68d92952b45ac44184ea951334fc5108df903aa249a4c9caf917122cec4c98f5b1b2d264e30e8d3f149a0f4c48bc1d512a10f4e28983d28edb0a745568aa915122a543b68993154e16e483789171e022a8a4c9c29d155a2a243b6854f0c222a5432681d5197628642b38993093642a408784c10ed70f642a9876a8edb185c54a876d1a7e28640ea8aa119f60f4c48b476d98022a9c3b688b120de154c55285c51546450c2078a9e9a7f0d0c69cc613226134b61ad8e971f123c242a9901b02f61d52674c5471aa132ee78f81350a9e33a21e2c3c5015232ea681c549029133ee5508513122d0b962a882e4924b18c41b3861d15590a764928a95124a0a7456e4925924a0d247f28aac8aff13fc2bf4cef8b8e23ba674c1470985264e50c8993151233a41058d7899db12647f04ce99556245c74a8aa29993205c2614cbb8a9e213426184a1182b46240d243c58a9e213426184c90942127c8c483c49603292c481850714850f1646a83c48d3f38dc34f4aeb9c460f2a489c913149509ee1a2827a924706f477f491384162762001c0031a59201600188048953000c25444a58006129208fc003023d234e001891283fb000c0fe41478006051a3cfc0030f3d101e00184068587000c16142ff80060bfa0f9c00303e508ae001822a91a3000c7b146bf80061afa422c003108900460018010919b000c7cb481f8006207a44fc0032341226e0018d6e9133000c8b448898006355a437c00310dd0b4600182d0910b000c7de4881800641aa337c0030cdd21f60018d0290f7000c7eb48798006437a43bc003215521d60018cba90e7000c7af485b80063f5242bc003212520be0018ec69037000c7f940d18006034201ac0030069205e0018e908fdf47545d4423d847a17aa2bfc5550afd1f6e2e489d48f4b184c1a186428eeb000c05488af2236206c0d2474f86e2093415588288bc3171457545d38b3a0d246f48f048b63074c79045ada2aa2bda2d1c5c7130914065d484f98b8e2762279cb0115e90cae6768ba085ef0fec1d385b085cb0d14054911b034a100473f42e1879a168c1fd427b815209ea15fc0a9034904fe2048eea825f2e1c84d8ba88193000c25488570069031e30780c580063fda05bc501182901b61a289a480d70ef43fa4069800604c48a44067800602a41e582b5057e15440d28cfb0906102c89f405d82020552013d14f02a900961c583b68007031c1608003018e076c2e9400380060094063833b0c263aea012c0c70676000c01280c705e6461a012c0c7064e0bdc00187db10f611bc01380250b19009e28a850b10e900963a787750e9a1cb4792862f1102234444f85ef1bf900662d68e5e800720bc17280c710f600640018d9506560c841938d55102e032467785190c3a126c16288cd0006031c19088170656355428c832719de1314012911f079621f46f390e6804b031c1958d550a32000c1908817064e33bc1038dae80330b94036806b00d2019c17084f9025e126c09f805d09e6092c06280b7004e0064012910b0a9e131446483c5015244fc2f081a4827f0bdc001813e89f30b8417280c700da01a40338027003234e4064818306760bac3d2860d02fa130c2a683c485e7193c66242e19b2a0b9427c8003025e043c43d806b00ce1e941258519040e0bcc40b8e930ee61b441708cef05ee04fa27cc2e5026a0322172cd9505ca221408787ef105e21ec00184f910ea21dc30d8f2f11a520be0ed80c68fdf031c0ed8d9505ca))))) (q (q (q (ReplayFast.packedGroup 6 0xf0445d82be82fb0a7487c809105a20e5423381491d1605f214ec09105a20a7417483950292176c0bec2bf048605f214ec09105a2181c55283950e6605241ed829d1177176c45d429d86ca0a7245dc8bb02f909de8ee91db23bd062e0c58276904f209c2e285c713b91f6e7c087da874b10541d24aab95562e9c5f947bf8b3e0e4236bc7bf0dad2e9e1d683b117a12aae1d783b1176d24665558e46900f171c47d46298c12256440b457b8b8a2462252ce691a160fbc73340eb81d609f214ec29d1c8d0f4e7698e571106033c3344391a29616f21b6c39112f10cee7db8c1c825b15d4096432792b21292177c40d0b850bae78e8536825b04b472e42d392fa2fdc2868c2a854f104c836418b831630842aa8c0e84ef062c616412d97b609dc096855518210a7e56c863082930c9c0a4833b1da2090c177414982922eb4005414983b60c9c153864f02920af421981a12382072c14f836c854f0cec19381d303962e9c40386290c260c045d682eb0c1a181c16983d31e4243b42bd82a70a8a40846a643d38c9e0f4a5d6c19d18e924761d783b113b90a9e48e82a6974f1adc8d28152918b2e9c46283eb07ea39925d3ce631a0a0fbc7304ba1a1fe27bc28888fa91771ed445d480797420c9c403833b05de074c3da4ba19da2201a4baccf31c760fbc71c480798ea201c2a785510781201e327880712ea153c2a581d307b60c9c0ce8ef117420c024bac33b064e067417748c59a0e0f9c68445ab8b56231227ec97519cd02de05b8f0309f9058e70881631b79070e0e187e501aa35a2462ce53118a33fa4bace0b07de383a4b4c5bf0b82024406248bb9da20bba32fc059078d10be2178f5887b30f6432f8ce1174d001601c8037000917366058c1b0abe30d2282c5cd175a22ec67e44fd8a0a145c27e89688a0b25d42828c088b5716ac67e83ed19f116ae1f885aa97332e64726457d88da15f25d6ce4907ce33da5d1c0cf1f0d2e867268d4d04860f8c5ccccff07d6394a561c5490c9a3584243905b1a423dca49cc9390a32144c5a846f3874e081c37948539e022b0a094c72d02510b9642983fb021e0b925c6c49b0fe909e6047808b188609e25c2cc7b10e640a40684b83840e370a5bfc2bb09150b0e16185ea9277171459e49399272142c49d4b79920e142c4854b599e36242a5a2c24d23792cee4578899227d1fae08b87ea852f0e2c14b4925924a29ea599c2bb16652cd649e85c711d92cce13a827d1d1a36ca40fc0cf103d1e8e06a87a280cf0d1403347f981be34aa04ac0d50129051e3fc8146820712f40814b01890e3af23a0c0f10e81056e185815a8047127c01143a180620e82106c0370419207e061881e8f47010c3d144078946101a14bc3ef052d0a6e0b2829a95f303c48f24af1a28a2b768a38cc30a2a27aa4b1c50f0a36258a55dc3b1075e2bea438c5c710e117b604185ec86d303041b4491d8432016417742e5874e0b923ccc63b04e9055e0ab8d8109421e6248dc91d0a16146448d4aab9b8a058c67a4aa98506345a397cd9d0e5d2a9e2e28ab895470d140528232923b24742898aba8317062c2ac8c068edb472c3b642d185a208641098aa2954b183416990ec85a30d0c17482ef02620b42551c34300d20b441754aa18b8e25b22b7d08d016d051e2b78146953f0d146e145b995362b3456a891f0b722a3a54ac6cf0db23b8a544c61d058a35724aec51b0a1e2572510c1011ec9264e16782e89297028c21f4947895214d2081c103182d1fe624d87f8924b28a41a78a388907122424180d091df3c4c3be86f70ee61b8c1a7830722fa3ed23edc7db16f122ce50885c917a5209e4f685c9176920964e187758b922d123b6c9730a1625723b5c5c517ad1d7e2e38a088e5f343c60946918946441a334c2030b8117a605c8fdc898f012c26345d38afa070429d42a388760a8c21f4409890e102482d45b1a37e130a2d6c6170ab23ba2283cfa118b23ed2001c123000513e63489162897335cc71590d08917121c1e5913f115e016c863432b8aa21dd2180c2bf00fa2aac57b8301174a2ec45d4832b149613e415e8bb106b61fbc41483cb049a081c80f432b8c9e0cac5c383d38a9e1e92195c2cd06b60cac5ce85450f490cae3118559092622a42ce8bac8603076c15f42e1892612e47d442bf80fa0afc5d28bb116722bdc5558ba90602292c2e28b7b05c22e745d685d3091e2a7c858430180fa0afc5d28bb116722ea455588870b8a171c5bd89d90aa21e9405482e1173a103c89e913f0bba17a468d85950796086c01a42e18ab2312215fc2bf00fa2ec457b836515562ea41ad85c713b20b84649856685c3075419642bf80fa2ea432685c50b8e2dec68189d8828f126c2a3848b215104a624982e080fb04a43e78147025216c409486b9028e141c2d6866903a60d6c77e85cb059a207409c88e30aa63c4c3b88e97057e01f42a2855107b23b0c27584f10b7901f61ad8efd0b96238c2a98f130ef61d443b88e970c3a193c03e830106562e5c5c189491b0a1e94523432b86b646742e3858d13a211bc678407d8c3a31d403e875f128e290c1e98b7e80fb252403e8b8c857f0d6c5d082bf233a0cac5cc466982521ae40a385070b5a18745798aed1e261dec3a881d3237221a42a9855b15e20cac57745ad8c3a2eac7ad8ba70c661dec2e3875113b6) (q (ReplayFast.packedGroup 6 0x1c5c1a38ba30dbe123442747178c9e0af419f8f9d0482072c68f822b20c233c481187168823171c4d444079f02074c16081db1e420f0432781d708221c5c1d284070b8e247238bc5fd193632b44328249091a173a25ccad10a2a2ab2008c01110fa16fa18dc64f067a175a17fcefd106e1e12139c3a70b4d09be2ce868283131df437b87711d2e1dcc396818904de04945268a19097228ba137c77d0dee1dc474b8a61146612e450d41898efa1bdc3b88e9714e6287425c8a3681471e6c243864d0a92103c2eb8eeb087e0154051827304de17ac18d82ff031208aa363c6170c3a1b1a094c6310ee6171c4f89181134226d40948a048baf150c2078ef70bfe17f429a9077226a07042eb822b0906252a0e7c85d090e073c67846e19412266c4fa8ced13fd1b1e2e389a086a744e41a9883a8d1312740f0d1352162172c8964125876204920e7c1cf03c1199e00f88c88ca31e5478946299dea3762313c52109e10e7e1d8839e822b0454884432b868a0caa035c49f00d515be2b78ce48b733b9c44d43c5868a0f122d6c00d201d119e0d687ae8193119c06443ff8a160ffa2bdc49b0ffd0fae1f58ca4894b18446744477a272375c2d643b387660ebc5c444718b922952233c08d012214e2203cad90c5e1dcc396896085170a2c2e3908a874b0cfc841439f8a1e3b821c1c899128d0da600d889a86a7172c3d44351893219821a0c32108650c9e2a7801d0266305218ec5751cba394c72d8cff07de0f620e2c1c50ea90c560fd8f0116b10c4628784b485d319443898d2103c3078411541fb83f61454534428991264102109c2891f7507ee5328503148d04c64b18b890a262542092c50f07f5032e2e38994817f18741668666801b003418e812501960d0c0a4800d03f60c7418f8c5520a204c40908213017d0496092899282fb460c5d840cb82fa032c1a181fb0d8d0b9e5f08bf707a22e1a097caab025d0afe8af8c34853b2fcc2868c268197032c5ff42258b7e17042cf84168197032c0fd800c843300ec1124215860627da065c2bf001a05f4065812584620b9a065c0cb07060afc10c8213001a05f40a482150c5202fc092829c817f02fc177421581960afc10c800d059e05f430982e9042a121c7758ac2819700340be88ab02fa003415f839f01960b9e10c8213059e0524309862b064e0c54188859f029e0da444040cb870605f400682bf042608641a883a507be104417381490c2644c409080bf018a22041a980cb0b960d021d2cc5500190e7e11882be87070c7c006435389520e921a8c819079221143df434186520e0c39785c7116d0ca684088b2861308a40e342ef818a0bbc01a41c7837e071c29b42bf82fa264c00640bf817e0da44ac815506250a764308f18842b0d0c0a48551073e119a0bec31d0019027e2e289a6801b34fc0be81490652129410a82bb129a1c5c126809f152200343b482bf06120a741a483cb154d0a7614e851904ba216442a8a930c3a0d441a98ea91b161dec3a883cb1612163423b84711ed90c261aa834f0b8a1a2215fc29d001a1da415f83cb0eed0afe18487730dc602a4313409f894a25341268149013e0afc5908acf080e2da215fc09f094a25341268149057e0d04591840715a10d060a4817d065212944a6824d013e0afc3f38341080e32ec48d434182fa0ca4497851319762c3215fcb6b15ca2a6430b8f992379027e0be857b094a253412682bb042a1c5c12a83411aca052419485b90dc2027c15f84071242143465d8abe857f24cc28b82be8dc32cac56d84078dc23a3a04fc0a9013e2e2c1b986f10dde1bd43718e970ea246f418188691592101c56245b996da2a745b98ae90c4646f4373878f233a192c3248b630aa6172c69e85c5169115ee252894d049a0aec10a871702fa052419480a90eda21c428c86e112a63a3c2bd85b890e305f41948149197624e23b6c76d0fce43545538ad48fcf4254789476d8eda2dbc3bbc5c516951db678987730dc6189e50091bd12b512960a4899109490a7614e8a8d235d12962528bff094a05f40a483290c4e32ec3bb876c8c4f12940a4862711762b643f3462795b218cc3be86f706e62092252c17d02920ca443884a50c4d02862a8840f0142101a313cc3115a630d45b68c27164a189c62488f30aa615642e58d3d183521c60be8329154a12962528cbb10e1129620884a4954b05f419484111b4e12962a8834309491dde2e285c71176269c3bb8994894b05240be82bf06ca184c4c88249204212924b0c961104e171c2e283fb13c1258641383fb05170a2c5e248bb8b8a171c4dc48b78e5e27cc2e289e290d7061c06248378aa6172c69e47338b8e21aa38bc34104f91b5e4bc83b112c10b0e11582c28c73171c578441191060f4c1c8c0330f7d05f61a1817c85d340cc1e083c70c060bba168c9911c8d05f669c814902fa0b441cf85510dad05f60be81490d8e032e0108031006616543df8969082a104412d916d0176032c055848d0c7245cc60a417d829205f417483910aa20e7c16883930e2e177421d439187220b4436bc8370dad0e7e6758f06872305f41748033073e0e44363c2150d8e2cca174c09107360b420bec2e902f9119e16883db8b3e0bbe12982ee85d3176438b429d96462dac1a48ad082fb0a740be88b70c1a1b1c30586130c0e0a8214ec1491976) (ReplayFast.packedGroup 6 0x31e20c5c44708361dba0c1c6f90d4504b634c870509ae115448a87cc81db1cbc19d4057817640fa00cc0ed1e06015c7088183193607641c380190259060e1788ec9048e090c6b58e310f0637da00ccc9b03b238440c58d8d07c200642a2818283173844856854f21b6069c00cce530aea0c7472e85db0032062a0c1cc9b074606340cd830f204206e4206831c825b3c0c6cf909108161514096917b061d04b60db820481db015c1c38183021e02dc0968c9b0a8a076419b8e53034e0a941738e4d025e07145cc804b01d907165258b93174a0c8c57b41a7838a0c3c0e3914d1a51060e05b812d034e394c2a2833680af015c7818239046a38c41188227070e08a41a2827d0332367c11781830a8a102a114c0571e0608e41188df7046a38c4114822719fe036c12d8fc11c4d08be426854f1a0201ac86d831d1f5a1f6202bc38700ae0aec184822f1d9211ca184c0b7057638c412e812d0452089c67f80db0866151455183370952071c7238285055e1b2c7c78309054a39345cc803d00f10c2611384a90a8a38b4091866f06120da42de4433825a0d142a2818280af08e405b812d044e015c5ff41a7909a367c0d382e680af02dc2a183371ca601ac17381a71b3e015c1528df71732244c5d441a7852a25dc1e891c68307248c6e48183034e06bc8bc8e46881b1514175440b8aea39744b58a63022e259c5f48be317e10ece8e788fa83b318140ec41839b9233fc17881831b3e157407b90f4870f076c05b833f20e60d841af83210582075c06883b319fe3b243da8d1f070d0ece718864f19360dbc06d838704ba3bec75382b3078241846dd86c91c9a35ac72c8f7d20e10e1e32782d08707020417a84c686d30e0c895857c81830b5c06043379e5a0f741f0839d0a690c4e2a3811e861318240e28313061246d2193c78f1f450c56457913f074e100439e42d183960cfc1c381d706be0a4a161c2830efd0a567b88a4a852703441158dbb0cd107ee16a81fa84c7153c09988d5098908160de82ea84030b5411381f9040208120ecc6090c1a13e20e2c1bd038a076211ec3b1149d08762889120829f053c469406b80d621bc1df8133099108461ee8655088108261d9902683b315040ec41fb84222f720e0d0b1226a00ac6c485e9038220120bec17d186d076624e82ea83130c5428c8f1680af015c10e4177881619a2094c2d50529049e821843e804b4014012411d967617742ca40c984ae0322060c4a7021901fe08e85b880fb0294193404187620ebc59e402d805a02a41a2825d0aa2026c15d83cb06ca01042ed90210482090c64e8c89188e315c64982930cf1010601680a905760f2c108820710522a8c00683450aa222bc89f8b3b074e1004207840d0b7608f432684b91bf61dcc09187570e7e06942d3817b0be617d42ce852d225229ba016c041005a121c04d800d065a01fa020c02d00fa121c02085150c72140c78085ce8083026c016848709721dec3a887730dc60104207848708de176c89a8d3d0b8218242a9824d20ee05ec2e389910b0a0cdc4d74041805a026c1b2848709721dc40068041024e3c042ba80c11cd5049e04d802d00fa121c25c87730e5a1b1c09485c708c210cc09290a51b2e266203fc07d0dc21c5a016c02d00fe08ec061c1cd03b20b0a03fc07f20ea026c016800d00fe0cb41ed813f07a601f41b286c70c9a18bc3b981890dc61cb42e3846112da33348158e451c8208244a083ef1c52091c67a407f83aa00b6016807f01861b8403e40c3801a3c0484681fb1582123c2e382c501fa275c28189f880ff026c03f800d065a0d940208e4680ff00b409580231e0239c4308800d0aa218d41f087710c5a07240e882c30c8617642f2807f0aea03040618237049234947418e7d1d0e38f48f98e20818718d43b8800d0aea3974060ca630b8e098c8a0407f8c2215444af840f093a44ac150886b05d5010604d8aa0805b00b4399809b001a00b4196836505a100b631c81d1039200b41158551018201fc0bb824304720102060c127005b154401680c101860da48cd412783920744161876d003a029c09387c9081e3a62161c63b033e1f24048840b05851db611585950aa20f1c8cb876c8083165402083c7232d1db604d83651322231403e476b84aa20a238bc09b06ca2a84723413f881e04fa1b4c369078d085e20680348007084410b80030f3d1b8628d85150b8e23da2e7c5c713e9026e006809a8193151445680c8886727ac4cb89a911c60d6c2ac82ff13d1101e035886e8137026c203837b867e0bca076c0ed0101083640b80c68137101c2a88419067e083412e80a903ae10cc1bf837b06fa20a41e58ea710fa3e7c6448c57088a069463882430462035c041809b0d6e311c640867718d6017c14181a90ea510ce203820d015210cc68f44b986ce18d4318861d097110ce12084328a27075c0e580a90572347c414825501a2102c88d913f119a16546fd40ed81da3872158cb790a26146452d426393e61b82106c40703b6154419f90a306de0b040e986391936323c1208237049231f46428c510076083414180db18b60ac405386cb1f1e098c1ed83d3078e0fae1f58cac88c326a409289ac880f1f3c19f840704f2076c56c8aa303a60f04790862f0ef21d6403e81d70eda1c5c0408ba3091a33c42e785cb08c21daa3b6c07d03ae))) (q (q (ReplayFast.packedGroup 6 0x3854701825b0b7609746998e0c80c302e405d80bd10b6356404180e919ce00dc0778e0501e2383c0138e130896141c6f686b5038609a4336828705023df470a8e031a6616ec70640158a4203c470780271c26039407480e31ab2009c7098079015e01842be8e0b002a383203cc0f11c1e141c0138e130896038c6ac80e919ce03bc70280e100ba159426580b51b7a056c703828500f103862f28744816b009c2c28e12804f038402e860b0c0e02e464080e919ce009c05a80bd017621e470280b910b635640748ce70a0e1d9402e80bb020b097413482611bda380c0fb825a804f0574013816281c303c470784cb01c2382408580e919ce20f433587050d321c2470584e31b7a041c04e8e071bc63284082410b81d2132c0708e0901e2383c673810b1c1600f414b410b89c6058a070c0f11c1e03842248e0b089a402c70a40e181c20174303860d0216263c277410b80ba0c2c79941078996141c05e80b90176216c6ac86bb0cd61a640838dbd013a378c0eb81be820f0174185810703a24112070c4cb00ba182c303860d0a0e03c470780bd017602d46408e0701c63564074887919ce38141428e1100f206ac0d78de31b7a138c70581a70d7619ac382858b0f560e24706840d0216106407041a782ca04160c68d8680f3339c01b80830a0e034c3f2405d8b6603a46738e1100f203c470780b9020a38240d3815d02c605941b58d871c16138c02e41a7820a38240d380b5017a01e405d88791c0a03a46738e110a0e03c470786bb084619ac33a82610df21ca47018fcf1c2a16ec3868e0c820b069c05a80bd00f202ec43c8e0501d2339c708850701e2383c0de86bb084619d413087291c063f3c70a85bb020a111c70641bd834e02d405e8079017621e40748ce71c2203c470780b9190205740b181651b0e017408084e509c6137c7ef81fd01c2382a0d3c0f10852383a070ce051bda03847dc871e820b141c0788e0f01a6432435a407980f203c47078e1301cb160c70840799c2601e470580e31ab203a400a857d1c1900560748ce7006e00540788e0f0896141c66b80ef1c0a03a4673808300ca03c4707844b0a0e034c05e80b9016a320420c84270b7616dc7048e03072a390c14080e50d823dec3628f8f0d0a37cc35d80e1035a36f40ae805b1bc6041411740e584c20a040328251211207946f688450bca069c0d681b11bc604146de40159c2a13e4041806501e2383c225850701a602f405c8c81050e1fe439387250e463e3c7be8753002a346407480e10362381c6f18ce70afa36f401b86bb1c1a041404b815d0832109c0a981bd1c120c348e181f91089038667382191bd901e670985cf01c2383403c8d5901ca381414382811c2a16ec70140799c2601e40748ce680f303c4707844b0a0e01e439385e59f1e1ad2070c0f11c1e112c2f287270e4a3e3c7be80e109f303bc70240e181e2383c14380e11ab232f427c8e0881c303846738e1501e2383c805813d1c11179628380f11c1e034c23d841f1ab203949028e048b9f01842d9c0e31ab101e628380f11c1e034c240406181e2383c709844b0a0e034c04180791b7a01840d887530d1a1c8c376847b0832107c70684f10a4215942c2c4d11c2101e60788e0f1c26112c28380d3017a02ec05a80e91fde339c7028037246e01e22becce7006e03c4707844b0a0e18022aec3dd1c19141e0788e0f1c220fcc70483ed1c1613e605e857889af176c70a44b98152230c064840f226a346c2e086090c1617f430182551b1212e435f827c8993063c76541a5834a09346c84473858e18d46ad84730ef9131e0068a5c89570d241b840c9830e12ac6c440a5868a09f413a80a50191057e0af8288862f221418b44b98aa244fc40d85348017002c5944473840e1bdc575446185560934688437186e2043c7d486cf0da23e24378874f20550dc62a880a9068a1e040d2400b986e11cc0058fa10da21182005c00b16e20d3c1b8902b0dc6118637884b886e3081c1b882ab049a097c6888a1286e3002c5b8834f06e2141c37882070dc640ac1268265142609ec23044b9801645745b844a7869e02a48ae86f10da21b8c7d48d6d11b911862538bd485a7193c1d2400b88e6076c61584b9183e11843278efb17ee002c56b8fe305a512e62308c3111c20c6c8e6446188c2284a169c1d312f9002e0e9847300162ca47d486d50ea21cc43e78bf712fa076c61582d3114a386c8908c1f091e0e9c6188cd10f21002e087800b12ee1f3c5fb44a9867e428a253c5c5186111ce0068a8288c3171c618414f8936053c6a7443b8aa611447404433952200b43b4440d8a66228a205d069012d0f5e48683698b8a24121a9c6190b66376219dc5c711d10cde290857481a3075c06841898312336a191d17d0cc50c76368872d06390c264048302843f087c184431d85be17dc70d421f971e2e54577821f11822e4a187c6f7153d087e57782c7172a2e445988b93060218c488685c70ee6081c4e783210dc60cf47ce821f1b950c260068a42800b0fbc00242a58c620d9c15242e797622ce41a78af6854b18645d74005800a01da11cc55b09c108d61eb899e845f055444481528217183c0fc810b108908a60328089089e3de2102c2830cc9071e74b8b9a81db03b43978c0c838b0f741f190db087506e63b987710e7e3a5c1a941a781ae) (ReplayFast.packedGroup 6 0x112422384cb0aba382a058ce0f19ce0024335804d0d7501e60d480090d321a943a98f5502fe09fc1ac82f106c6381a025ce15050e3812021c04301aa0392021ce11074e001c2a58c8100f236f40c6804319ce012c0b4879702ae076426040438086001c00483f700ba31b43d184191c1e383422d85910d6e0e8c31591c30ad613c4274407980f2132c26984d11c16384c0c68de301f606a423480430162025c33b86a50302148479840b18842157203cc00700860024069870b0cfa01e404b8e0b0832108470684f10a42041c6f181a90161041e27880071902065c29f40d38012058203cc7b10d42383c2c88e1280bb1aec06a904680970404025816900b900962d28dec800f009470880071c123b4467383f71eb609dc01e8f2119ca043c004800d00f6336c33586730d321b3403c8f2901a6041a03cc4cb001205340c68078820f3cf41608e050b8e036c15940d3858a2a5477c4007804a001c6728e10800f132c0698e0b001238447688ce707e2041c0858e0f08920374003870f0cea058a003c41901a6382c01280090f560f5470680070f6601dc8238d588217002421c842d1ab202d4706410781a6382c0128009234e0e5470680b50215034e012802780b23fea012c009004e383c7088107004a034a05ec4cb09a20f942348e12804b0094705815b0726009c707815319ce384405e8dbd020e00242c18e1308d20f94265818d1bc60274766867102c71aec085415b82a6339c0138e0f1c22009470580bd1b7a041c25680091c1238b441e866b0d32058c09e84cb02b5058e004883d0cea1ca433887390a3a062c265855c82a70054025812b0101041e00a83f307f2382467384bd097e04ac1c140bd9c22009c7078015017a0fcc1fc8e0919ce12f425f8169070502f670880271c1e009470580bd1c26160c00480d38256252205ed0651c5a3b5a012ce11004e383c256800907da041c265849b02c604040a985831c263b440cc81670d6e13946738d590f4e009401b80b5026638240698e0d110a02f20b1c1070996009c7078dbd01ca002466381619d9a056e04e818d1bc5054e08384cb1c22009c70783ed095a00244a4851d02d21ce46638ce6820f38440138e0f07da087c0958106827b160c70984691d7d01e603c8dbc804b1c240218427004904de2c190f6820f133c2698e13144236f2013c015004e041c70490231ed2384c7058e1107d2133c2bd821e821706646ac4107804e00548118e0b1c2212fc02c800919023eb402b8f6911a2384c70684cf2042039c6ac80b501cb3b446734027804e382c75b80e4820b37b40048ce70bce3814081c2690511039664087f50c0a183424d905e816b0fc40724079813a378a013ce11004e002403c8439097a10b46ac8cc51c1a02d4768816719ce36f4077c3f109a603961e786ba816b384400480151fda339c1f8910b036a06ec0db89510eaa384c75c896480f338440048e090fea38b424d8561031a0e8c7098de31b7a134465c86a0804f153431d8c812041002600a815d0012383c0138ce71c22058c0b281b71b0e0e8c35b862b00f2078c8858f210936207c1798e8a80f30024707802719ce38440b28d870336320475d4061870e0562013c0091c1e009c2c88e1102ba3fb47048015039a076c03c8d871a5e05846de8081003a00840aa81531d6238442598e0b22760fa41a38b89165e1f545c340278012383c0ae80272142361a013c0091c1e05747f6810f1c2234047904009801206646c380610012057476440098012009c704815d002a058c17a8ce68013009c7048009074602d2070c01505e900260db815d002a00240a99007003a361c70881650102339a004c0271c12002405acd8702ba005417a806180c2339a004c4cb016a009c7048d5902ba005417a80e301c2023404780911bc6380c7068ce7006e036423790cb001219ec70a8f772016382c27e87aa81c7339c01b84cb08de0e541c98e0d1c1613f46d240e180b206dc7a6831681a7132c64083a1072638346d28e0a817b024402c8c81018d02d60138e0902ba005417a80b4817703647d88096816b009c70480b5001a356406c815d1902339c1258037240e016c3368f7d1c22058c0b28d8707461adc081862b03e216b205ac15d002a0bd4057cce7009b0fe470840279ab203640ae8015084e009c1f383f51c16339c1218081048e37b40108e0504d21c7c72b867f1c2a1b3414382ae804f35642138043074e11bc02680b5004e02bc0488e0d087a0e341db800d095a00a400d815d0fe604dc08b8d86815f339c21380d9015e432409e4027809a339c6ac8703004d02d60268ce71c0a35642f284270cf61c7439387610e42098470a8e030b76486c706404d9ab202ec010804d1bda109c1238e050e3e1a0439487211c2a395c05a40bb82ba005404040b59c220dac70540af889a112c70a889f1c250266213837880f3057400a91ac80bb003409b40278cea1ad200ac05d017a02e405d885b01de35647028105004e19ec05c80bb017a216c6ac80e919ce00dc00a80f11c1e034c8318d330132382470684191c85009e0138d87017202ec05e885b1ab203a467385071f1e1aec030c1651c21009e0138e13031a378c0d6805d00c207dc05c80bb017a216c6ac808301d2339c01b80ef1c0a03c470780271c26112c28386b5038619b414382811efa)) (q (ReplayFast.packedGroup 6 0x12012c4cb000206dc7058c8102da05640aa8029070e1acc70884cf1c26164c3a0800520c23562000ce0b1b7a350c000800f1c1a382c1c7844f004a237c34d4025801e38347058dbd00020e3c2278025000e361c07b8065011200246408145013a32841788de31c0e090c6f68045080a1c7432c81e503d2380c7778eed06fa0ddc1bf906104f900966de8e0b001e38340038d870012339c01c804b00ea00943d5407599ce382c029c3f11c21012e6de8d431c1500fe0078e0d001220f406e86750e522392012c70b0e1e3b3433a84cd22cd00066de80011c1e10647058015009635640298ce700ba384c0d8803f01ae009202ec5911ed100fe70884d3000e361c07b800f1c1a113c0448009007e1a1a029c00f1c1a00240778e10809736f40008e0f1902067c0d09020800310640038d8701ee003c7068e0b071e01940448009002a107c20d8d591c1243cc0c78de30352012c06f8e0504da09c47088e031bda134c00081e90cb5012e0d480071b0e03dc705800f1c1a012c34d869d0d4e08a40c0827f0a4a384c0dd885b08da3854143828d1c0a09b4701404b8352001c6c38e0b0012350c8b34049a046039c898403f8bce176c0254025848e3812009c71b066e1a8a008c5d30ae9003e003803f1ab2014c024800f0022382421a80128023003c1cd84630126378c0128e13035a001c6c380f9007e356470880090966406434786970d4a1cec0c08521082e10c470783f30b06147426583dc801f00947098e111c16133c02980071b0e024c6f180f9007e356400480af1c1200440698e0f001e087a029c0251c2600fc6ac84011902339c02e809901b6383c82b8e04804b001c6c38e11007e356402984351c1210c470780931bc603e400490190d2a19c441e8ce70486001c01f8d5900a610d47048d870126378c07c84190862383c0048e112032011c1f984b30d2e1c0c01283ba80a711940038d870126378c07c803f1ab2384400480150162382402980ab2326008467390190536105c34780ad0a4240b2029c0071b0e02c470480470126378c07c8085007e3564004801504ba02d4024805319ce37b402f81f304fe095470181e904a21b047c78659107a0e2c70780751c1502d60588e09000e361c0498de301f200fc6ac8e110012406434781a1068a14c42328de30122001c00a8c810c8607cc0dd859304aa380c81d8e07105e0dfc2df8969044a0bac3de8364816314c401f8d59000e01541ca852f09860f2204ccce701ba0172049c03f00b3063c6ac403f9c2202440038d87001200fc67380d51106382c1f886bb0126378c14d8059000a02d47044093807e339c0048e111106382c1f886bb0ce21ce433686fd0cd61c1420080931c26001c6c38533000a3ab42b08e09099612cc1c590670fa6147c1dc845706a500fe01f839b1d62001201fc007007e38240698004807f382c70880971b7a134c0038d8707160fa401f800520ce115c26b40979c22001c6c38009002a06dc0b68081003a013c0aa8e09217240e201fc4b3007e1c1c37e842b076d024e67380d500b901d600a8c810862118c246864d20c101767088e0d000e361c67380390012017491a8e0e80bb3844673801508b601d424680071b0e00e40048419086210b46ac8e0907ee017203ac5811c22001c6c38ce70072002403a866b0ce21c1439c805b1c120fdc25986a10162147202dcce700b637b400480150bce121c2ed8e051c2a036c14391c50ce61b3435882af1ab20974879405b800e005402d8485090e024c1e088c7003e3322049c437091a151c1e04013872a337c278400f87da220c70540059c1e03640038d87007e002470880051c120fcc2598cbd013219ec00980f4800b384470780d9000e361c01f80050726003c706841f088e025c340872908fe01862c191611c25003e44180059c22383c06c80071b0e00fc04980091c160fb422480bb0832107c7068091072a003c030852f081a14c47e18de3098614840708ce700b20012070c395198101867078e0b089238441f680091c26160c87b848119ce1c8c0968dbd08f20182007ce0f1c22382c22480071b0e00fc004800f1c2613ac2c190f719ce05b4070400f9c22382c22480071b0e00fc1f680bb083e38341ca841901b20054232852f0a623f0c0f981bb1e1a09fc6698ded1f5e380c43d800f19ce37b400485e31c0900460038ccb0f65003e3d98d5901b2038c7058449002a013c040816d0996382c0488009002a36f4275813b08ca07cc13f800f035e004470340e39c160fb47084059800e361c07c866b0cda1a947be8181002a06b40d58e131c0e119443e887500b101860db816d00c21aca069c395009e338a05ac5211d5902c670584cb241902be3508f432031025620c841f078601546ac4079801243dc7084043907a3f140c540079902001c0218d59002a014403c80431ab2001c0d18c81049d01e62b380aa80b3380c04a8e0480873b4467380370086382402c8007001206340e681db1bc601e46de86b70746132c2b580b11c1e038c057805d0832107c70680911f86053c8d340af815e383a058c1d501aa017c2c080090b223ab47098e111c1a02d423385251c1609fc3d6845d10ad01e600481a900f216447098e111a2a1a6c35390870a4214947568e0c80f303ec0d48ce701aa017c04180091c1e02c434c80790286) (ReplayFast.packedGroup 6 0x167c2d082790069036606d82831dba081206bcccb0c56048c15d8345093618446b28133018d03561d6821c80ab0f1c02a827c81a71d7c61240bd8b8a2ee205dced101d2088c040404f860210cc02740b580461454725802281633ea400140af807a2aa2056cfa10005029e006832c80b724c40068933126a00e42e388eb06ce1dcc39686d10eae016c053892b01560ec403d40ab9b72043c03382070295029e499805b126a171c475834506ce1dc474b87a10476010c001892d2272172c68d806a80f7008c67780a7126e052401c8951129e026c1b389270ee64434371820700f5029e4a789511182249a050c5170a22004a04ec61b1a7501f61a2807c80d7153c035409990ba0c6a02ec0f100b9025e0d49086812b0c94094403b80763d72049c3451709022e8e5829c80472bd40458bab1752185c18086310ee61b8c886820710fe024c59b802300f7193c6e5824d20560d1c03d409397562ea430b86310efa1bdc3b986e3221a081c1a78d5f1f6a0c8c12682ab1a222752045c00d149101ee190895680c329e403a806114e901e6396873f004101d603a8a7680ef1e1c001407594f229ec30f8a39124a468a030ca5310022a143b9872d0b8e261c327833d063633145358013024a291a011c64f06420b04168400395e62c7c08d8b2100c2000c497802322aa140c2a68ac71625008e001892f001a2c7c590811b004628a2032c61b0c5e1de43ac87150ee61d5c2ce83d10d063a242d385b5119e0ff2011c023021e074c57285c70c6a26bc3b9877d0eae1bdc5758375040e0aac6ad88290bea09542d383a70655008e6d585c7040e18544d7400395e62c7c0068a291642146c31a87730e5a01942e389af02360aec00182070795000e2a686350ee61d5c2e389af108e356c6d585f5021e169c01183a70006019a032c01307620872030c02d0281016e2e2892880b3003401cc90f121a0cec4888059120200e43ea405980b60164484405b813624441b387730e5a0d041a38db10ab2240c4858125094a241a02cc33d0c9e1e742eb836880a7230c24e8823032a3622027ce471c820fc467a404d9366285c1a789c6809720ac2c64049869e0bfa023c4930371010e24e80c90d12366c062403f8c22093a01cc34f11fd00ae064840f190644fc05080a7018a0bbc12c802a804b157c5b0402189260b9200ecdf917e900562a883450152069413d401397d62fbc004802d0b8a2eca007c34f0dbd00265f7800916a22fc44608b0c80132c345f68bef0c3218c43b9800f0dc61b4400489eb058e3e841038dcb049a0ccc1a38340801f003452d40098b8e2faa003d0c3060900161a1822080030014673801d1c1200fc009801d1c1200040078e0d000e361c00480151c2242e42598945004210640ea841b2046383a010c009000e00746c38e091c2212cc002800f1c1a0084709838d19ce00e41db86fb0e061be433a82990d7601646f1402180260074704800519ce00040038d870012138c26e81791c22131425983f71289004e000802507ca0e740098e0f0086008470985910095010e00e8e09000a339c01fc3f71c2100860038d87000a339c01c800900f6087c0078e0d08a2008400e8e09071a002433586f9080614842af891707b100860098e0f000200941f28021003a38240078e0d002a320420c842100923562009c00f1c1a0074704800519ce00241fa883d008619ac33685810df2004c3518ce11c25009600e8e09000a339c000800f1c1a002422e84691c1e384c1fa883d0086087c3358555030500760038d87000a339c01c800100120e4c00e84cb0e320f94707844508d2384c09b8e10803b0134023803f003a383c0078e0d00020e4c0028ce7001238441fc804f1c26160c5bb80251291013e00e8e0f000a339c70883f9009a011c0008393001e3834003800909c613740bc894321220252026c00519ce007470780dd001e3834000900b1c2a114c1c980071b0e00e400484191c220fe403b86750e52018423d4047803a383c0028ce7009a087a01fc581000a339c00e8e0f001e3834000900b1c2a114c0038d87007201e200ec0050002005400e805b204500766408015000200fc6ac871908ba001c20c801d0f720014082403f8872015402440259e020252002ce11000200941c98015009e02040b68dbd017a001c6c380f7001e38340028e0f088e0224004900b0486091c70a8ded1c0a0a1c06f86871f8206c40d78e031c26381c234887c804b001c6c38e09008e003c706838d000a383c20d8e1109660fcc1db87010d2a0024012894502da36f407b9018804b38240078e0d000a383c70883f3000e361c02384b30dfe148420d80012172444c697813d16ed00160008eb7000900766c190a91d1500160078001002a320400281d5204615444258440800b000400a808100424152000ce0b0002025c7058ce700a6001c6c38039000a003c7068e0b001215b2002c02519ce132c0008e0b1c220fc42678e1300ca00747b281d5000206dc00291751ab2383c02a803f1c1101967058e11099e384c0128ce7099600040db8007190201940ea815903b242441ef40659c1638441f8804b000204240038d87007206dc0078e0d1c160e3c0328089001200146ac808b031e45d46f18e0f01f2037401f80771c1219ac1cb865303ca00d2025c56f1c21001600081b722ea)))) (q (q (q (ReplayFast.packedGroup 6 0x140c0ae8089159601045f48c230b8e28140488c0300ca3082044c2f1010f308c0ea801e8083308c02080858b8a2f22020c0851832171c2858a050c6a02a43b98d630eae1b4439685ef0bee010453980ab0b4a3e12020c0850b8e281460c80a906de00b428586351ac6166c601848f0aa212b445f87a5063e0b3c27d85a10b3e0102042c4ad0b8e2dfc502408382223182037c36d00de24fc0068083040e0ecc15e83ca810725e4037893f0c9e020c308854d1daa201a041c06f127e01ec041864f1e4202141ed86d7067e15443218c7d1bf63292042c06f127e1edc289408380de24fc1b68979039e201a037c36d12fe016c1a78979001a00e41b8880680d3043c00a405380f20c543a6909c808302a41a1855100d20bb46fd84430656165c8c54035806a01043b981068083042402086e305b2208402987c10b8e03ea029c2d90dc603ec041808701ea09742a686e3104200d43bc8715005a0bc4048883f0c36014c1d388310a060ce40e283d11d121d2c2bb846f057601bc06c897480a71b8c410854d0e7e1b44042808900a63a7407340f58dc6208416c873f0da21d5c042808905ba17d42fb80fb0b4e0e9c02980e78a5a2102043c6e310420b6441a85c501f5020e08d80e70106021c07a800d01ed03d610380f50083003402040f5881e1b8c368875705b20b7407d85f504e6446a043c6e3010d020e3718083010f20d4410800d0fe1020e39f8083010e003407a408785b203da041c0890106103c05483cb048a359a020c6e30082021404387e9217e2042073c10b0b8e039c37188210f81046e2e2810b8dc6003407d4109820e00d2020c0350082041e6ec8338808301043b98107001a1b8c07d80350dc6193c1d285ff0bfa1714084882110b2078441a4109806a20440f087f0820f1dcc00687cf01ed03ee424880281ef1cfc3718085011203d407d882101ed03ee39f86e31072208407a40f7a0fa210207ac08501121fdc83e87fa81e302441c34041801a010401a40ef8972103c2ee87c880830ce4314804081cf00343dd40c59e1e3ed203ec5c7004501063f68821105900d6428804110da0034405807d0fba0214043882103fe1b8c10386f115d600d204bc6e7064d01060ed88cb008222e40428089001a202c473852b0e861b9c410885080fb171c46b404191ae171c3ee80990b8a225201ac8950b8a235a00fc5c50b8e026c016801f139626544f185151372365c4d3401f860200b4020809b068a4634019854f0b62010404d802d009e0d148c68033215a025c28a801f1f8e226406285bd0b86172c126803504de2d1c5828ca9156900d659f8afd19522ac2019c4a1093a127c019807d0069025e04d8041005a013c5de8b4301ce025c08d40e7805a2f2a020c02d008203bc2e280e7179d03be2e280fb008200b407780f116f903be07d850b00820e7c01685c701de03dc07a8ab881ef0d1428586350ee61df437b86e30da200b40068d9301ed03be07789de81f7010401685c70b8a2dd455785151d261dcc3be86f7020e081c15b80fa820f1b8c4ee8345155e370c57d4041805a026c2e38f3d020e24ec016809b0b8a26e442f8a97165a0d1430e83ff00820e7c31985f309262cfc3b98b410eae1b8c2a28691054e2d2c2d3887315be081c5a28274820f026c01685c5168504160068a32817f171459f40979bb21dc436c8e970ee6167430c802d0b8e025c55983031571025e37183491d1e1e348d883cd017e07b424c86ab012d03ee0068a4e81ef2ae452c8b0917063742078c02d0a1603c407acf130efa1bdc8ae8a8a81e3142c6c940ef93ce26544ee836706aa142c3b987850dc6154c2ac89e10a8a224445a89a681cf00b455980dd86aa1f52068d0c50b4d033e067817680af176c00680b902ba0c8432782c103ae072c35c8241046e034406e80570525037632781cb067e154424182a904a6415432386431e42323c6288cb718e6327c63e8cad190a036c04281ab08ae22f2068c64f03960cfc35c818f031a45ac0c980d10832120c13f82a904a6191c32190551e42323c62d89a318d103460eb81cb067e015c81188d10406191c3218f21191e31446438c6901b63f02060c1cb01a102e619f81cb1f3a075c0ed82c102ba02e435c822b17461c4c058887d204210bc2e040b9867e3e741af81cb0c9e191c0eb81db05820dbc0ae80b11e4241843218e311ad606740c986bd1c4e023c43b8387052621940608aa301b902c63088f21193502360588060809f332c24d90ad068a3c0404682631da204d4091809101c63bec11d80a7068a09e4062830106ca02e4717804f019a3b4a05cc395072616f42ee85aa811b0aec665812301de06540998f0101220d14075827d09aa193405380f1108a023401a839b01ce10541808e9901723eb48d6850481e3332c1a281330246023426a80c50bb216f2077c28f231103ae0fa827c81d3171460d40338066168407440e5811e0392074c25701c9038e3278efa81af18442b340918936003406b82d505ae332c07180e90122226401a839b231e3fd2074c0d70c160b5416b8ccb01c618ac24d85bd0b86023c12a803501d212fc1c9889d09de11b40a888570c1616f4236818d0d8503a6780800d01ae0b5c66580e309363fd2073c091042d038e665805101c503962df88a10b85038e1a2823281c33b24075808081bb) (ReplayFast.packedGroup 6 0xec1fb83e30bf6184430985ff099613b4088816f18c63634769403b8bb6036c02f85fb0bfe32dc143845907c6132c2768f3b193e06cc3229059015d00c607883e3013a03c405880990bb6040c09a8cb7050e028422e8ed3073610ec01885fb01b6017c31e863f0c22184c2ff84ed048231f40b78f951b1a327c0d9806d0bda00ec12e8c5b00ae06dc2644135800217ec30885ff07ee3c84672812d09da05ac6314099813a03c403e863d0c7e18441e0843907261c6420c87d70cbe37ec02a81350132316c4d1827f15f104d663e812d18bd027600080b101e211bc03e863f0c22323c1f8809d191a0f041c987b905b6121c02a8098814332d403e8c91000202c4078861107ee0fc46538caf078210e43dc8419090e31740508c7e820703c4058807d1912184464d800107ee0fc464a8c9707821ee420c8487011a31dc050c0a1020504b6308812c826309a40af40b18bf617fc6298131187a314427684d1026a04440588c3a826304c4628810180fa311431f86110c2604d42658111187604047f88f91187209f462082691742000209ac61107bd04c60b78c46825b04442658ce481e304c40788cb3000201f431b85eb026a03c42fd85ff07ea04b4652413581e201f431b85eb21b231442e8800082633144078c6370c7a17ec30885ff0b3203c409c84ed19c903c60788c4f0c6e18f42cc807d0bd617ec30885ff00023394651812da01613a2078c6370c7a16640608c3d188e05bc3088f2081830fe400040b182ea311a04ec07d188a0fdc64540998002184407d91e0811b325421c8c5680fb091c1228c470bce326400083f9193501ee2868052800b086c00240538ab2014a023c559092622a2011c1d301e100060008300804313fc04e4001813201f4011800100f6154404687d7008e03041a280b1025a0084098840f0972177489f412d9e7a3d6c46091548043026407b87730e7e1cb4010812d171104c607b87730e5a1b443ab800d148a2e045cb80ab9a9235fc25880aa825b026407b877b0ea21dcc39f872d004221a400440c1813203dc3bd87510ee61cfc39689db139a2b744e989b701822744249855905ed030604c804909e502c62a88ea502360aec2fe83cb10ca226c12080b0808f026407b864f1d423a8c023811b057a2194060404793b627344e981e1008e2742046c7cf001a02341a280eb84f203aa08dc2b50ed503ae05483450c22154408d806b208603aa08dce7103f6101a04bc12b0b71023604b809880f70264011807b000203dc3b88e970ee61b4400687db068a024413c821f078a00cc0878133215a023471985c502e21d1c5be407b8132003401185c516fa28fc5ba8df900f6178404c81d311822cb2000c0230002075403d40998046475403e89d901322ec408d8345174a2bdc0068a4b058e2e7444385510152129c59c82bd03a603ac03d8de500d62e1a08dc11b16f604b41738b39001a292c03e89d906e22bda096c00d149601f44ec8af701322e7444382bd03be12945c3829505c204bc2a4848705d1026628087ef01322ce457b8543176200345258129868a129a08dc5c5004503ee28780fa81071abc041411599521f1c10991b082170aac10380a480ab37ec02a41098ec6024479e410781ee0a7a056c0ad00c1028e06f844b0145041639b8107040e04145a94107820e004c5ab81090ab62d342ac8b4f0aa6218c05285450d220a9c4394109820e3cf45aa8b57020e163c0094105820a041c00f8b54820b2d5407b87730da22b847d08104820f2d4c39b82bb0b8a122c59e40fb8a2a004a07bc6310c32186c1b38c0f0c6218641b38c330c62186431a8367175e143c2e38bf901222852017c02f185103d62088b0e800f26944d980f50a1e0ec43e18003000e0ffc2e286351356123c24989a70ef626b43a88ccf005503d60068981134a0ec44da83670ee60754396821d00b5039e0738356806b00d432d403b806a00ea00bc035002d039e01a8656816700d434640af806a02ca051c0350d15020e01a865c80db00d47b640678106326a000c067000219340ed806d0416025c15d856718f634442fe825510ca215a04bc9db136e23044d2406d801a025c2e28a3f16fe168a033c0a30b8e019c308854b00da42da051c067012f18442a590b70b8e025a033c00102ba00340578a4d148204542e28a3f090e019c3288a450146103c1c8813e80cf003408780670b4502be0578367221a1dcc6c7811715d902be0ae8b890262045c6d54001840e000411d85c7012e01b6152806d0ee5025e0068345130901b63688fa100d90006103800d00020a943b985c7130a0b8c4e6400184ba159c15d848b078209041188243188e322464a80af000100960128b6e811302c48304087875e08f2042c097205501962e28b4080832e7c044808705e202145b28c1d008201942e28be9074e2f240959112810f02240438c1c8113039c5b280858112081c60e85c7140a0ae41e580848113308c0068a73011218d43b986d11f422c72073c0e718460034539808901ea081c31a8dab1ab61dcc08785f50eae34041d385a7183903d60448c1d0b8e18d4502877d0b8a1bdc5758bc881cf308c006897114e637e45f44095822e0c72044cc1d011225c428d8c228113021c61188bf0a1e14542818be91832300c04a831280cb01045f48acb1846171c50280911806)) (q (ReplayFast.packedGroup 6 0x3c6013853e818f009c06340eb804e0a8a074c0272105037601382a081b7009c12740d5804e42da065c0270bbd02c60138ea68157009c8304099804e44c203ec02720410196013864280bb150c01140518412000201ac027006a009400f80510ace171401680dd019501460138025005a007c2b390808077009c2b34035804e0174012801f0ace00b445d402580ba00ec01a800115360d943b48ae7004a2d6c78080a700a224f2012cb6f0a060be43c287711a5a009201dc00d006a000401d8065150201f428d850312f63c04606407d8c3a01f46d78d0d0ee61dc43be80450dc61b6437b8115164d019606e803a80a3146c723403b801a00ec01a800115aa267450f8a8f11de146c2818853123d00ee01a804f09ee468c02e8768806b0174000803b001a0574028810510ce2a6c51d8b6f0a1e0b1403e8d0d0ee61dc408981190da21b8c39686d90ed22b9c7a887851dfa207414881ef0aa606c42e5806507f6157c1d4803480cb008c0798d3d0ee9014602881d501f501463b4909500f900ee02e800112ba019401e805d00022574032803b00ba00044ae806500a200044ae8d9280cb02ac032891f1b2624f2032c07d0efa1bdc0328105102a2af2032c07d012a1dca02ec00100ba01940e987cf01360264055cad512f62a245fa409981360cfc04c88f90b922554050c551013b009c85140998c2e026c4ae807d0ef61d4404680231b0a076c4348012811b009c169407d9e264722032c05d03b6026c15c807d03a60f2c6d38207011a0c1c0018f130ee23a5c032408d813636bc56a407d800201740ed809b00fa2b546148bd30c3a145423a86331dd21dcc39681d30aa62f4c000897b01aa2fd4027869f01d901f6013805d03b6026c30b864f03a60e946d380230c661dc474b873500ca2b344b98d8509b6004c0278c0480bb052404d800100fa29f479287730e5a017203ec51b0a2a00e40ef806080cb009c19f864f057a11dc841802280bb009c19f864f2146191c841855114ba008c2578a548083145c000402380820174011806506cd017e10384608047009c011805d005a007c2b3828a80470174011805f00fa26fc46089ac80fb017407b85c700cb008c5b0846b1631017e013805d01ee1dc474b8023068a017c2a7804f00ca2d845fe90b718260c0c58c406580be0194033c345001a03aa032c02700be153c1a290b700ca017c027805d00ce17145e1406781ee1dc474b85c515fe0c0c5dd40658046019202fc02700be159c0338b19001a017407b87730e5a1b443ab8a27000602ac585406780be34dc58c405f80ba2304013834500ba03dc3b9875700462d84082856716be17145a0855101520aec6bf902108861bcc1e5402380ba00340118a6d00be076c60980e300ce35245f3405f80be0a2a011c05d0b8e008c0e9809b0642003405c88f480470234006807d00ba026c0118a50811b01f402e809b00820234103910d0b8a2bfc011c0230a250236013833f1a3e0684851407d80ba003402087fd1086171c88687d1040e225a033c00d14da074c071896f022e2f9a02ec05d01d22f1a02ec05d1835017e013855109510176013855109522c6c0208b63069e171c5018371001a29c202bc3b1000101460068a3a807b0034540403b801a287a01bcda108fa1632018c0df0b19009e01d8001007a00c4013807d0c2232746448287006e32640288c9707d2325412183c118ee10644d1808c80a300dc64c805107c6009c265817300cd00de000803d07da0fcc64b80371929014601e80270c220f7c2658ed100cd00f60138249193500c6018803b8492009a01bc0270c224762018c5db1932326c01b8031192d00de8058c9507e60002018c3ed0001009e018803b006e000401383f107f2015c2438caa806300dc0008027007600f42c88030807b01f431b8050807700dc000802707e200c403e85fb0c6e18442ff8ce5007613bc01e80518bd6402c651403d8062017401b8001004e17ec3088ce50bfe00c41f8803b09de117c09683f7007a15e4631403d806e0004013803107e200ec1fb85fb0c2233942ff84ef04ee171c578803d23ae014464a403b825a18447908ce509c631940b58c96804f00dc01d8027187a040402f8487025a30ec0b58c4680bf009c61e8037000200c430883c118960fa48188c4c804f00ec0188591006e000409c80271896311c308827701f62aac2e38af100a302a403e863f1db100f603e863f00a2352a013c03b006e17ec30885ff0782121c672812d09de009c61d403b806e000403e86370bd6313c1f683f3189a402c625403798a200c403e8611006e00ec6478ca50782435c1c990650832316c32f8dfb18de319c0988c7c807701f46478037110600c401b800107ea32cc01d85db196e32c4229838d074e18f422080db00be138c6378287007a326c120823718fa32140f38319031e31ca02fcf2d006100ee02e8030806f000430880370075015e000861100770f0401d4037800200ec656800107de1064018807d0c7a17ec2ff8cb3191e117c243842d0872036c6588c5b006e00442778eb30a42102c38840318c7a17ec30885ff01e202c400080a1006213a401d83c1085a10e420c84870a6a33946568cb118b611541c780ed0b8e1d8433b86f9080900ee13383ea806302740508001020602c4078861108ba00c42c084870782) (ReplayFast.packedGroup 6 0x16bc41982cb05920ed41d580170e5200da02cc0f70efa1bdc8ae8a2280a30114103802d0b8a03dc3b986d1149e3e8457d404580da03dc3b9872d000201140118125020a00b42e28bb911822bea022c007005a0d140788075008a000407d83c1001a03dc3b982f104ba0aec55180511c6a038402c8e4d1a2608dc0314075800e00b41a280f1000203ec1e083251c9a01460368045020a00b4000805111822aea031c0d91c310116003802d07820d1407880e9000203ec1d880f70ee61d5c3968049096a125424b84bb008a0bc472682370bb2386473b806303ce0252036c001000e03dc3b9872d0da21d5c016800d0086081c03685a700b217cc188406d810e3e8455d40598b5e387a024c3b101a1010e32782bd067a09f419081d303b60222016c007005a03dc3b980430092081c6c7810f0b5e0e9c08d832a80931854003400f81ee1df437b8fb51c56003a021c007015202c41a28551005a07ec021800d01ee1df437b87730076046c13c888f00ce0124064802300fe0ac403c810514c24574512404985760f2c55180b1023a1e7a021c02d000e0cf415c8d65064200347ce80b906c20d7c02c848303ba08ac6ee4007800e193c02180070136003419080b903a623c2021c33f0aa20192018c535004500be3aa80228057186c1a84007811a171c00387e3136a001c2e389c9006a02642e38007005e1544015803100462854006859d0c32032420785510b8e03dc3bd87510ee22634330848f020242c406e82ef0aa6182c6cd80eb15e24272018c7e101ee1df437b877b0ea2010c47e851919aa0dd42c3834d069600c42ab806c80870c7c4c682c7142a03f42478493093204044f8811f13f900ae30286030c5607044fe857f0045001e04c85c7006a03dc3bd8751000200ac00187c3000e145405189a88057003404c85c7005601d44c1818911620124011402b800202642e3803501ee1dec3a880770e5a11ac3e289c10a2a27142ce8043213200aa021c5150f8a0b1c02180af11d900ae0828125073e008c01580be80873c0402180bf0c4a008a057c7eb0e6e028e02188690045026604c808d013f121c06140958522039a046c03501ee171c45d809f08d60ca203bc773020d00562878000801300d40ea8f01002a01dc004401583aa3c0400a807781f6000200ac31f03aa018400180f70ee61b8c36881d3002a171c2e2807700d22d0c4608bce802b075400481d3011500260e481d503a23c040e9831f012a002407b877d0dee1dec3a887730e5a1b8c36882f10996163489b844b011a028c54088db16de33741ba8373021e037c14281b3016602bc37686e90ad20d741fd8fa1084a081c1358bd3002a2842051c0f70ef61d4489b8553029a18ac4348cbf0045023689b8553029a18ac65f80f70ee61cb40119011000100260828009011a03e489b80f70ef61d442c6877d0dee0bc41b98375050a06cc07f8a61114e028c375835d08e602f207fc0f70efa1bdc1ba82ab0ef61d442c6846f0f0e21a42e280231aca00ac57d40f9820a2fd406acf830fa9023607b877d0dee023400491370aa603dc3bd87510b8e1f2c4f88869104e008c1158d3c812b074c0ea8f010c820d140cf819101aa171c31c8077012a26ec07a88c113e101de50680771381025607b877b0ea21dcc396809481ab03dc3be86f7011a09dc07b877b0ea21dcc396808b012b163489b846f0aa62244011855907f63c9c194408d820a1e2c1b9408b96ce01dc6144005811600140ed8b6c811700145b680950222022c0378c27164a0b1c61a88d9011a008c6f28bf3009e302c07f838715a50256045806f184e00145b687cf024d024e7d9901a811700140e98b6c800b0444045836f186a2c9415f82c7000a302c2e6862109c2192c15587890da21b8c7d08be5040e093412f8d11141d00160458093184e2c94163836f057e008c61a8005141e002c5cd87890da21b8c7d0826517c9024e2a58093068a0352049c54b17fe121c06180d48117022c251800d14fe02340498bff186a362459282bf02f604b2049c08b011a2db461a803b0009022e61a8c0b164a18840468b6d069e022c6da864a8117003453f82c7011a2db41a785450a42154c2b1808b0da21b8c16f82dd17ca0cd407c804503d205ec0c085390d521ab4107825d081e2ffa045c08d16da0d3c409407b8f320954049400580f62f440278bf3164a042c6918c2722ba1bc437a873f0ea200140118d310926149c20e8588800b1b8c02783450c5623642a284a30d220a9c439800512f20c7c53f82c70da645c4815400597e6309c46c808b09ce02542a98a7f115a0b3c00280c680f7013c592810b1a46309c1b88a7f063e25e48ae807b0de21bbc01186e31d2e0452085cad3164a00346918c2714fe042c2ac919d220640743c4878f040e09ac371830f141d042e53f8d2306de008c40785450946154c29b817b026203147c5810b17fd04c653f817b164a04b65b680c506e23e2c1358a0e824f16040458bf3024e30d45928b6d22ba0034378809514fd049e19f80a117fd01ee03d8bf2813b0cfc04e411589463624858817b0aa617c2062c0c50ecd04460068a7e817f2d6c05f81150ee61b8c368800d146a171c08889bc822b041c5ae411195c601a67d08fa9040e01a205fc0bf16b5009e013820c8207009c7524101804e0802079c027024d))) (q (q (ReplayFast.packedGroup 6 0x1ce027803f01220184780849b1b3601bc24480810f9e029c04d83651bea33d42f380731c52092c4458fc11c490246780806106f600fc05383650136391201fc03f0a9a037a01fcf0d000a048c09980df01220f6c01f88d281bf024404f40478c3e167402340c98b8e0122029c0c900a503660068008811b00b40374061809e027a01ac061006100ce04680330aaa00d2000c3ef000103561fa800080e701cc00040d38a220002068c3d1000103262848000804714dc01140c38a76008a05ec40f004502e62098022812f0614011408b8ae2008a041c573004501b62a2802280c31504011405b8946008a02cc551025101462a78096805b003405c40178c9a3e92004c0bd00b6022c00b80050b8e1714004806d0076046c05880a9005a018402c888f0046030c028804f0612020a061c08b00a6226c66c40bd80e202b4004409580fa154c04a855b073202fa05ac0050167171403240af815a011201fc5c7007d02ae2e2806a80eb01b41058074814311d4000407183b6038c32781d300de3c8405880a1078202ac15e8e35029202e4000836f04ba347c6b8823f045a344c70c8071058502160c3802280d31b44371806880bf026c01c806d00c60194012806b00ee156c80e823900be0212056c5c70009001e2e28005800e0012037c00700dd0136003804c814b001c11a400b800e002a051c00702f90286003812e813f001c5ff409b800e2a4204cc00722a50256003911c811b001c73a408b800e2032044c0071589021e0038b168107001c533407f800e2ba203ec00716d101e60038bb680ef001c55b4075800e2792036c00714ad01ae0038bbe80cb001c5a44063800e2f3202dc007147901660038a2c80a3001c52f404b800e27ba024c0071415011600389c68087001c50b403f800e1f7a01ec00716e500e60038bd8806f001c5954035800e3042019c007185d009e0038bfa804b001c5834021800e26ca00ec0071621005e0038a86802b001c4cf400f800e27ea004c98b000f003c0048015077a00d400b86050c0618ac3c9801d000d006621690bc800f003c0e08959001200d4033908d006a003400c8237000d005e00b801d801e002404f823a802f002401a80170c1a003c00a83bf0c1225642508027044e07ec24d849d077a0f84003c007016a003c20c80010aea03b472e8e7d1c42090412282491bfe38f4692828313460fbc6ba8ffd1d05005e0048035001e00541df810100d6003c004854f011e00a461f85db12d10056004800f171a003c00a801700423bca00bc0150012003c2a78017003a1104010c401001242b424e8023091e001c01a80f70ee61cfc0768526803b003c00481a32225005e004854f00f90056004800f1602067c01f4013893a008a007c03501ee004c1a2800e8027002401a80f70a9e01940078aa3002e07ec8568fc7113217640b8400f800e003c01c832908d62092007c7cf001300240098007001e24f44bd88c11261003e00a800f1bf2004c0038024802b003c003801c802700dc19e80a1001200dc006803501ee0c8402187730172081c36880208013004c01b800f000e00d407b87730da21b8c00a803d006602a403481d30012022c2cd8b148067004c01a8001008a005401980f70ee20c94003804b075a012430b8bd280970f047264049800e0eb4581800f0232044c01b825d000e0ea41d684b1111a19840f58082808b005407b87730e5a1b44007800705ba3e842fb84b5075a2c0a01ec03b006d004e0038bf50026009606a8b528027077c0098009000e00945fa80f70ef61d4485a8bde806f00d407b8037000e00f45a98bf508d603d201ec1db006a001c01b89ed17ea2c3c0078321221a09ac16082771c6100de01a803703b600f40ea8036807b001c007803d022e03dc3be86f70ee61b4447c897b12622cd47d0826b1f6900f607b87730da2003c39682df0bee005425b4037800e00dc13b8032806f00d40038277001e045c01b8049008a23c40e9803c8093001c459404581ee11ac01c403d800e209201cc0071a6900de000800f022e001c01b897b18660c941ed83d3001246ac60640378aa202740078117000e00dc47c8b3511de016a01bc551013a03dc3b88e97000e002401b89c3136208545034037864a000407b877b001e0f6c1e980091ca600dc26c83d101a500de0038b5b11de2c52019ccdd001f00cc2a5864d0206001c019803d0a9600344c4809d147628ac01a864d001a001c007848708e100ce006803303a600e405c8321006900ce00680071456001c01e800d000e28ec00680610066142c3c34033800e131a016c0a901620d14077402b90e601ea010c05b1f420f5a00fc3990045005e24e849f0c12039401940078b8a007c00b802d000e0d1402780e316962cfc11d80211685007e015801f005a2c22015c01f005a005c003804f006e0b1c5e0803b179e041c5eb84ff0ee21dec2ce82ad0ea200ac1038023057602942a98586806f007c016800d14b1007e1b3877d0dee4574003803b000600b400b8007009e008457e4017800e005c01d801e802f003400b803b000d005e07b8773008a081c03686d1005a171400b8a311f422b7a00bc02d008a081c07b87730b8a1b4400b8a591f422c2200bc04500a2185c07b87730eae081c2e2877d0dee1dec3a8872d0da200b4056850b0096012402c8fa105ba) (ReplayFast.packedGroup 5 0x7e03487890012000c000809b00820dc401e8fa300f9006e00180050002002c06880aa802b00ec00840138006000404380d10015004600285c7001203640018001009a0114010800f00861884404864b0aa6157c3c0802e801b138406285530abe05ec01740098f9e000a003c54d0002004c05e8011017a004c01a40038006027c001801f00e200540018009000e02d2004c345011e006c0148d6512d201b40654007802a000c00380050b8a01e401c834f00da00ec081806300460e140354007801a0054001803b0012001c03c803900c601ac1a783848013001c103803900ee0d3c0138009058e1b4a013c62b00b60b3c10d80c702420214086400d801a009a011c05b0046022c041802a804701b401880230172025c015402786920bc41a2800300e20054004800504f2171401c806d0076017c081805b101e154c0188023017205ec04b8f8b10e6081c03d401580e2000c00a801f800e009200ac003002a001c01c40158006007c24980150c460d6c16680270c9200b412691bd0dca1b743ae82fb0b52002a016c35b0c4619242e587490abe154c16685bf0b820cc430486030c4e148c00286db0b8a0bf429e806a804f188c3c483cd00161674002401f8006001c03c401580060054003803b00c5005600a8009000e01941a7855900ca01dc18f806f1e16139a00ac2c7000a1714032834f008e002a001c015006e000c002800d00120b1c00f80271eb6015c6ef8345021e045c2a880b10152046c037888f0b71007e016801f001500b6001801500e200dc04c834f005a01f200fc61f001a002400a8071006e000c00f864b00d21e2200fc0590129005601b8003000a171c025804315e2012402b804f0016167430f805300ba015424885f9001e123c00f80c30aa605ec00a862b01ba182c04e80eb009a13d200ac0a5002a024c3494055858e0362029c61f092615641fd85f90a521cac19781c6809f100439e80bc806f000c00285c7006e012c02183db081202f402780d303aa01ba027c493000a015c005859d0c3e17e41638d3f001100de1a280da8007000c06d8345000a00762e38020800700142e38021006e0074001802d8aa2014c05880a9068a02f401680f3088217742ca8054808302fc2558088807f00cc19b8e7c805b017421f4001809e000401690a90f2e0034333819b01b500b6780803f005a1f3c053402d80de00b4002803f01360d9406480411c8d0006780800100e601843278381198901ce0468001807e029c006806f00e6001424d809b06ca37d40278001215219340a390071da22462000c0a7010201d406680bb19ea03540008e3f0af23902040c0a10191)) (q (ReplayFast.packedGroup 3 0x2600280090166001e06c800d0016000c00780070baa033a007c003000200341ed83e10016004419b80331caa00fc05b812b211a444c3048019049239ec0608d1c801b002c001854d002200041a280a90206084408d888f000e014419b8033016e39f2005c0050076002c2e380428017000c009801b000200ec056800f001a0aac310834f0022001400b800b0b9616743ad86488037001401d801c8027000c00980d7001202ba009c009000a004c2e380448027002403f801f00ce000a008c0090006000406c80110026005400d80690e9a007c01080bf007a01f40848d268043036400880130036000c00080590145) (ReplayFast.packedGroup 0 0x540038009000a000c00085c500d600e4012830900c5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27613 : (runProg 6 (evenMask 217) (s27613,get4 s27613 0) p27613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h78 h80 h84 h93 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4288,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R Z5286 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5794 u124 124),Z1871,Z1871⟩,⟨(R u121 Z2953 121),Z7567,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4494 u100 100) u115 115),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1132 7),(R (R Z5407 u114 114) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u56 56),(R Z6410 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3380,(R Z7839 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z415 65),Z4786,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z5535 u93 93),Z1370,Z1370⟩,⟨Z2249,(R Z6845 u28 28),Z2249,Z2249⟩,Z3637⟩,⟨⟨(R Z621 u14 14),(R Z5194 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u80 Z1644 80),(R Z5664 u100 100),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2454,Z7050,Z2454,Z2454⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4342,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R Z5328 u93 93) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,(R (R Z5831 u115 115) u127 127),Z1931,Z1931⟩,⟨(R u57 Z3030 57),(R Z7627 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4571 u115 115),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1171 71),(R Z5444 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z6602,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428⟩,⟨⟨(R u78 Z472 78),(R Z4811 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1425 84),(R (R Z5570 u93 93) u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2295,(R Z6874 u108 108),Z2295,Z2295⟩,Z3670⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z5221 u127 127),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u65 Z1703 65),(R (R Z5687 u100 100) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7136 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4391 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5353 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1975 u118 118),Z5974,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3209 126),(R Z7734 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4650 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5474,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2183 u108 108),Z6735,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3521⟩,⟨⟨Z514,(R Z4837 u127 127),Z514,Z514⟩,⟨(R u126 Z1544 126),Z5600,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2380 126),Z6896,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3737⟩,⟨⟨(R u71 Z746 71),Z5240,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5724 u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7227,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4430,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5381 u127 127),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z6130 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3327,Z7769,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4704 u115 115) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5511 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2232,(R Z6775 u108 108),Z2232,Z2232⟩,Z3589⟩,⟨⟨Z550,(R Z4866 u124 124),Z550,Z550⟩,⟨Z1585,(R Z5626 u114 114),Z1585,Z1585⟩,⟨Z2415,Z6983,Z2415,Z2415⟩,Z3823⟩,⟨⟨(R u80 Z804 80),Z5260,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5759 u124 124),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u120 Z2914 120),Z7309,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4249 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4306 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,(R Z5293 u115 115),Z873,Z873⟩,⟨(R Z1897 u53 53),(R Z5800 u124 124),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2961 121),(R Z7589 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4510 u100 100) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5419 u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2072 120),(R Z6494 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3386⟩,⟨⟨(R u65 Z428 65),Z4791,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R (R Z5541 u93 93) u127 127),Z1376,Z1376⟩,⟨Z2253,Z6851,Z2253,Z2253⟩,Z3645⟩,⟨⟨Z638,(R Z5202 u114 114),Z638,Z638⟩,⟨Z1659,(R (R Z5671 u100 100) u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7098,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4364 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R Z5333 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u54 Z1940 54),(R (R Z5842 u114 114) u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3034 57),(R Z7688 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4586 u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1177,(R (R Z5448 u100 100) u114 114),Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z6626,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3445⟩,⟨⟨(R u78 Z478 78),(R Z4815 u93 93),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u84 Z1434 84),(R (R (R Z5579 u93 93) u115 115) u124 124),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6882,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3696⟩,⟨⟨(R u7 Z716 7),(R Z5225 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1714,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1714,Z1714⟩,⟨Z2626,Z7151,Z2626,Z2626⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4399 u93 93) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5357 u100 100) u114 114),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1984 7),Z5994,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7741 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4666 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),(R Z5486 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2188 u108 108),Z6743,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3546⟩,⟨⟨Z519,(R Z4842 u100 100),Z519,Z519⟩,⟨Z1554,(R Z5606 u124 124),Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z6905,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3756⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z5246 u127 127),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R Z1763 u114 114),(R Z5731 u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z7253 u28 28) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4212⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4451 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z5389 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z6178,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3341,(R Z7787 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4768,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1336,(R (R Z5519 u93 93) u124 124),Z1336,Z1336⟩,⟨(R Z2236 u108 108),Z6811,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3610⟩,⟨⟨Z574,(R Z4874 u124 124),Z574,Z574⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5636 u124 124),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2427,(R Z6996 u28 28),Z2427,Z2427⟩,Z3835⟩,⟨⟨(R u1 Z817 1),Z5269,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,(R Z5767 u127 127),Z1820,Z1820⟩,⟨(R u120 Z2924 120),(R Z7379 u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4311 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),(R (R Z5302 u114 114) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u117 Z1909 117),(R (R Z5816 u124 124) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7593 u28 28) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4535 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5429 u93 93) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6522,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3413⟩,⟨⟨Z443,(R Z4798 u127 127),Z443,Z443⟩,⟨Z1389,(R (R Z5549 u93 93) u124 124),Z1389,Z1389⟩,⟨Z2257,Z6858,Z2257,Z2257⟩,Z3653⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z5209,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u1 Z1674 1),(R (R Z5675 u100 100) u115 115),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u80 Z2489 80),Z7120,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4375 u93 93) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5341,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1954,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1954,Z1954⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7693 u28 28) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4603 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5455,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2145,(R Z6658 u108 108),Z2145,Z2145⟩,Z3498⟩,⟨⟨(R u78 Z483 78),(R (R Z4820 u93 93) u114 114),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1461,(R Z5589 u100 100),Z1461,Z1461⟩,⟨Z2332,Z6888,Z2332,Z2332⟩,Z3713⟩,⟨⟨(R u7 Z723 7),(R (R Z5229 u93 93) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R (R (R Z5707 u100 100) u124 124) u127 127),Z1726,Z1726⟩,⟨(R Z2634 u52 52),(R Z7163 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4030 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4415 u93 93) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u53 53),Z5365,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),(R Z6014 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3306 126),(R Z7749 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4674 u114 114) u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1270 121),(R Z5493 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R Z6754 u28 28),Z2196,Z2196⟩,Z3564⟩,⟨⟨Z538,(R (R Z4848 u100 100) u127 127),Z538,Z538⟩,⟨Z1558,Z5610,Z1558,Z1558⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6921,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3762⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z5250 u100 100),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1773,(R (R Z5741 u114 114) u124 124),Z1773,Z1773⟩,⟨(R Z2850 u56 56),(R Z7268 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4224⟩⟩,⟨⟨⟨Z156,(R Z4466 u127 127),Z156,Z156⟩,⟨Z1114,(R Z5395 u124 124),Z1114,Z1114⟩,⟨Z2032,(R Z6254 u28 28),Z2032,Z2032⟩,⟨Z3355,Z7800,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4773,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1341,(R (R Z5524 u93 93) u100 100),Z1341,Z1341⟩,⟨(R Z2240 u108 108),Z6832,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3615⟩,⟨⟨Z580,(R Z4882 u127 127),Z580,Z580⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5645 u115 115) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2438,(R Z7012 u108 108),Z2438,Z2438⟩,Z3858⟩,⟨⟨(R u1 Z827 1),(R Z5276 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1827,(R Z5773 u127 127),Z1827,Z1827⟩,⟨(R u57 Z2941 57),Z7503,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4324 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R Z5315 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,(R Z5822 u127 127),Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R Z7608 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,Z4554,Z270,Z270⟩,⟨(R u71 Z1163 71),Z5436,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z6550 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3422⟩,⟨⟨Z460,Z4802,Z460,Z460⟩,⟨Z1393,(R (R Z5560 u93 93) u114 114),Z1393,Z1393⟩,⟨Z2261,Z6864,Z2261,Z2261⟩,Z3661⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z5214,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u65 Z1695 65),(R (R Z5681 u100 100) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u108 108),(R Z7130 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3939⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4383 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5345,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1963,Z5954,Z1963,Z1963⟩,⟨(R u126 Z3202 126),(R Z7714 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4643 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1219 84),(R Z5463 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6713,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3505⟩,⟨⟨Z493,Z4828,Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5596 u100 100) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),Z6892,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3729⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5236,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1736,(R Z5716 u127 127),Z1736,Z1736⟩,⟨(R u117 Z2758 117),Z7208,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4419 u93 93) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1062 117),(R Z5372 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1997 7),Z6078,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,(R (R Z7755 u28 28) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4688 u114 114) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1288,(R (R Z5502 u115 115) u127 127),Z1288,Z1288⟩,⟨Z2210,(R Z6760 u108 108),Z2210,Z2210⟩,Z3572⟩,⟨⟨Z544,Z4859,Z544,Z544⟩,⟨Z1564,Z5618,Z1564,Z1564⟩,⟨Z2404,(R Z6961 u28 28),Z2404,Z2404⟩,Z3784⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R Z5256 u100 100) u124 124),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1789,(R (R Z5752 u124 124) u127 127),Z1789,Z1789⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7283 u108 108),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R Z4235 u115 115)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4482 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1126 u118 118),(R Z5401 u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2048,Z6374,Z2048,Z2048⟩,⟨Z3373,(R Z7823 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),(R Z4778 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1361,Z1361⟩,⟨Z2245,(R Z6841 u28 28),Z2245,Z2245⟩,Z3620⟩,⟨⟨(R Z596 u108 108),(R (R Z4892 u114 114) u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1637,(R (R Z5657 u100 100) u114 114),Z1637,Z1637⟩,⟨(R Z2450 u127 127),Z7041,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3862⟩,⟨⟨(R u65 Z847 65),(R Z5280 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,(R (R Z5782 u115 115) u127 127),Z1836,Z1836⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7547,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4291 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5290 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5795 u127 127),Z1893,Z1893⟩,⟨(R u121 Z2955 121),(R Z7568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4495 u100 100) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5410 u115 115) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2059 120),Z6422,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3382,(R Z7843 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),(R Z4787 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R (R Z5536 u93 93) u114 114),Z1372,Z1372⟩,⟨Z2250,(R Z6847 u28 28),Z2250,Z2250⟩,Z3641⟩,⟨⟨Z625,Z5195,Z625,Z625⟩,⟨(R u80 Z1649 80),(R Z5665 u100 100),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2459,Z7088,Z2459,Z2459⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4348 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),(R Z5329 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u54 Z1934 54),(R (R Z5837 u124 124) u127 127),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3031 57),Z7634,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z289,(R Z4582 u124 124),Z289,Z289⟩,⟨(R u71 Z1172 71),(R Z5445 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z6610,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3430⟩,⟨⟨(R u78 Z473 78),(R Z4812 u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1426,(R (R Z5571 u93 93) u127 127),Z1426,Z1426⟩,⟨Z2308,Z6875,Z2308,Z2308⟩,Z3689⟩,⟨⟨(R u78 Z695 78),(R Z5222 u93 93),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1704 65),(R (R Z5688 u100 100) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2566 54),Z7138,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4392 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5354 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1976 u118 118),Z5978,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7735 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4652 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5475 u114 114),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2185 u108 108),(R Z6738 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3522⟩,⟨⟨Z515,(R Z4838 u100 100),Z515,Z515⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5601,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u126 Z2382 126),(R Z6897 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3741⟩,⟨⟨(R u71 Z748 71),(R Z5241 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u100 100),Z5725,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7244 u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4432,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5382,Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z6138,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3333,Z7771,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4707 u115 115) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5512 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2233,Z6799,Z2233,Z2233⟩,Z3591⟩,⟨⟨Z555,(R Z4867 u127 127),Z555,Z555⟩,⟨(R Z1600 u93 93),(R Z5630 u124 124),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2420,Z6985,Z2420,Z2420⟩,Z3824⟩,⟨⟨(R u80 Z809 80),Z5261,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5760 u127 127),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7322 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4307 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R Z5296 u124 124),Z882,Z882⟩,⟨(R u117 Z1900 117),(R (R Z5805 u114 114) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2962 121),(R Z7590 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4518,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5420 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2076 120),Z6502,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3388⟩,⟨⟨(R u65 Z430 65),Z4792,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R Z5543 u93 93),Z1379,Z1379⟩,⟨Z2254,(R Z6852 u108 108),Z2254,Z2254⟩,Z3647⟩,⟨⟨(R Z651 u93 93),(R Z5206 u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5672 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7099,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4366 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u115 115),(R (R Z5334 u93 93) u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u54 Z1943 54),(R (R Z5845 u115 115) u124 124),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z3060 121),(R Z7689 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z296,Z4590,Z296,Z296⟩,⟨Z1182,(R (R Z5452 u100 100) u124 124),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6634,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3446⟩,⟨⟨(R u78 Z479 78),(R Z4816 u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1437 84),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6884,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3707⟩,⟨⟨(R u7 Z719 7),(R Z5226 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,(R (R (R Z5697 u100 100) u114 114) u127 127),Z1720,Z1720⟩,⟨Z2629,Z7153,Z2629,Z2629⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4400 u93 93) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),(R (R Z5361 u100 100) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1986 7),Z5998,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7743 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4667 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),(R Z5487 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,(R Z6744 u108 108),Z2189,Z2189⟩,Z3547⟩,⟨⟨Z526,(R (R Z4843 u100 100) u114 114),Z526,Z526⟩,⟨Z1555,(R Z5607 u127 127),Z1555,Z1555⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6910,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3757⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5247 u100 100),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5733 u115 115),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2825,(R Z7254 u28 28),Z2825,Z2825⟩,Z4216⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4462 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u54 Z1089 54),Z5390,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2022 71),(R Z6194 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3351,(R Z7791 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z366 71),(R Z4770 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1337,(R (R Z5521 u93 93) u100 100),Z1337,Z1337⟩,⟨(R Z2237 u108 108),(R Z6814 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3611⟩,⟨⟨Z575,(R Z4875 u127 127),Z575,Z575⟩,⟨(R Z1604 u127 127),(R Z5637 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2428,(R (R Z6997 u28 28) u108 108),Z2428,Z2428⟩,Z3837⟩,⟨⟨(R u1 Z821 1),Z5270,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1822,(R Z5768 u114 114),Z1822,Z1822⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7489,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4314 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R (R Z5305 u115 115) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u117 Z1911 117),(R Z5817 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z247,(R Z4546 u124 124),Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z6534 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3415⟩,⟨⟨Z450,(R Z4799 u93 93),Z450,Z450⟩,⟨Z1390,(R Z5552 u93 93),Z1390,Z1390⟩,⟨Z2258,(R Z6859 u108 108),Z2258,Z2258⟩,Z3654⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z5210 u100 100),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R u65 Z1689 65),(R (R Z5678 u100 100) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u80 Z2490 80),Z7121,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4377 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),Z5342,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1955,(R (R (R Z5856 u114 114) u115 115) u127 127),Z1955,Z1955⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7705,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4614 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5457,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2151,(R Z6674 u108 108),Z2151,Z2151⟩,Z3500⟩,⟨⟨(R u78 Z484 78),(R (R Z4824 u93 93) u124 124),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5590 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,Z6889,Z2336,Z2336⟩,Z3715⟩,⟨⟨(R u7 Z725 7),(R (R Z5233 u93 93) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z5710,Z1729,Z1729⟩,⟨(R Z2635 u52 52),(R Z7167 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4031 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4416 u93 93) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1049 u53 53),Z5366,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1993 7),Z6018,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,(R (R Z7750 u28 28) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z334,(R (R Z4675 u114 114) u115 115),Z334,Z334⟩,⟨(R u121 Z1271 121),(R (R Z5497 u114 114) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z6756,Z2198,Z2198⟩,Z3566⟩,⟨⟨Z540,Z4849,Z540,Z540⟩,⟨Z1559,(R Z5611 u114 114),Z1559,Z1559⟩,⟨Z2401,Z6950,Z2401,Z2401⟩,Z3763⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z5251 u100 100),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1779,(R (R Z5742 u114 114) u127 127),Z1779,Z1779⟩,⟨(R Z2851 u53 53),Z7273,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4226⟩⟩,⟨⟨⟨Z159,(R Z4470 u100 100),Z159,Z159⟩,⟨Z1116,(R Z5396 u127 127),Z1116,Z1116⟩,⟨Z2035,(R Z6278 u108 108),Z2035,Z2035⟩,⟨Z3357,(R Z7808 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z370 71),Z4774,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1352,(R (R Z5525 u93 93) u100 100),Z1352,Z1352⟩,⟨Z2241,(R Z6835 u108 108),Z2241,Z2241⟩,Z3616⟩,⟨⟨(R u80 Z583 80),(R Z4883 u114 114),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5652 u124 124) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2440,(R Z7018 u108 108),Z2440,Z2440⟩,Z3859⟩,⟨⟨(R u65 Z840 65),Z5277,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,(R (R Z5777 u114 114) u124 124),Z1829,Z1829⟩,⟨(R u57 Z2945 57),Z7513,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4330,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,Z5317,Z907,Z907⟩,⟨Z1925,(R (R Z5826 u114 114) u124 124),Z1925,Z1925⟩,⟨(R u57 Z3021 57),Z7613,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z271 u14 14),Z4562,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1165 71),(R Z5437 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3424⟩,⟨⟨(R Z462 u14 14),Z4803,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1421,(R (R Z5564 u93 93) u124 124),Z1421,Z1421⟩,⟨Z2262,(R Z6865 u108 108),Z2262,Z2262⟩,Z3663⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z5215,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u65 Z1698 65),(R (R Z5682 u100 100) u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z7131 u28 28),Z2507,Z2507⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4384 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),(R Z5346 u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1971 u118 118),Z5958,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3203 126),(R Z7723 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4644 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5466,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6724,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3506⟩,⟨⟨Z496,Z4831,Z496,Z496⟩,⟨(R u126 Z1539 126),(R (R Z5597 u100 100) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2346 u125 125),Z6893,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3732⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5237,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1738,Z5717,Z1738,Z1738⟩,⟨(R u117 Z2761 117),(R Z7211 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4422 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1070 u93 93),Z5375,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2007 71),(R Z6086 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3323,(R (R Z7759 u28 28) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4689 u114 114) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1296,(R (R Z5508 u124 124) u127 127),Z1296,Z1296⟩,⟨Z2212,Z6761,Z2212,Z2212⟩,Z3574⟩,⟨⟨Z545,Z4861,Z545,Z545⟩,⟨Z1566,(R Z5619 u114 114),Z1566,Z1566⟩,⟨Z2407,Z6964,Z2407,Z2407⟩,Z3787⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z5257 u100 100) u127 127),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1791,Z5753,Z1791,Z1791⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7287 u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4486 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1127 u118 118),(R Z5402 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2052,Z6382,Z2052,Z2052⟩,⟨Z3375,Z7824,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R Z4782 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R Z5532 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2246,(R Z6842 u28 28),Z2246,Z2246⟩,Z3632⟩,⟨⟨Z599,(R (R Z4893 u114 114) u127 127),Z599,Z599⟩,⟨(R u80 Z1638 80),(R (R Z5661 u100 100) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2451 u127 127),(R Z7043 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3863⟩,⟨⟨(R u65 Z849 65),(R Z5283 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u52 52),(R (R Z5788 u124 124) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2949 121),(R Z7548 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4294 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z5291 u127 127),Z859,Z859⟩,⟨(R Z1894 u53 53),(R Z5796 u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2956 121),(R Z7578 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4506 u100 100) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5411 u115 115) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2064 120),(R Z6434 u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3384,(R Z7845 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z424 65),Z4788,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R (R Z5537 u93 93) u115 115),Z1373,Z1373⟩,⟨Z2251,Z6848,Z2251,Z2251⟩,Z3642⟩,⟨⟨(R u78 Z629 78),(R Z5196 u100 100),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u80 Z1651 80),(R (R Z5666 u100 100) u114 114),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7091 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4350 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R Z5330 u93 93),Z943,Z943⟩,⟨(R u54 Z1936 54),(R (R Z5838 u114 114) u115 115),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3032 57),(R Z7643 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4584 u124 124),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1174 71),(R Z5446 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),(R Z6614 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3441⟩,⟨⟨Z476,(R Z4813 u93 93),Z476,Z476⟩,⟨(R u84 Z1428 84),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2310,(R Z6878 u108 108),Z2310,Z2310⟩,Z3690⟩,⟨⟨(R u78 Z703 78),(R (R Z5223 u93 93) u100 100),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1706,(R (R Z5691 u100 100) u124 124),Z1706,Z1706⟩,⟨(R u54 Z2579 54),Z7145,(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4394 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5355 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1977,Z5986,Z1977,Z1977⟩,⟨Z3231,(R Z7736 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z327 71),(R Z4654 u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R Z5479 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2186 u108 108),Z6740,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3524⟩,⟨⟨Z517,(R Z4839 u100 100),Z517,Z517⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5602 u114 114),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6898,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3753⟩,⟨⟨(R u71 Z749 71),(R Z5242 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5726 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7248 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4204⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4434,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 Z1083 54),Z5383,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2018 71),Z6142,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3337,Z7777,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4730 u124 124) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1326,(R Z5514 u93 93),Z1326,Z1326⟩,⟨Z2234,(R Z6802 u108 108),Z2234,Z2234⟩,Z3593⟩,⟨⟨Z561,Z4868,Z561,Z561⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5631 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2423,(R Z6992 u28 28),Z2423,Z2423⟩,Z3830⟩,⟨⟨Z811,(R Z5266 u124 124),Z811,Z811⟩,⟨(R Z1817 u115 115),Z5761,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R (R Z7358 u28 28) u108 108),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4308 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R Z5297 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1903 117),(R (R Z5806 u114 114) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4529 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5424 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u100 100),Z6506,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3390⟩,⟨⟨Z436,(R Z4793 u114 114),Z436,Z436⟩,⟨Z1386,(R Z5544 u93 93),Z1386,Z1386⟩,⟨Z2255,Z6853,Z2255,Z2255⟩,Z3649⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5207 u127 127),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u1 Z1666 1),(R Z5673 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7100,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4371 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z998 84),(R (R Z5338 u93 93) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1951,(R (R Z5846 u115 115) u127 127),Z1951,Z1951⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z7690 u28 28),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4594,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u20 20),(R (R Z5453 u100 100) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,(R Z6638 u108 108),Z2136,Z2136⟩,Z3491⟩,⟨⟨Z481,(R Z4818 u93 93),Z481,Z481⟩,⟨(R Z1443 u124 124),(R Z5587 u100 100),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6885,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3708⟩,⟨⟨(R u7 Z720 7),(R Z5227 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R (R (R Z5700 u100 100) u115 115) u124 124),Z1723,Z1723⟩,⟨Z2632,(R Z7154 u108 108),Z2632,Z2632⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4403 u93 93) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R (R Z5362 u100 100) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6002,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7744 u28 28) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4668 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z5488 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2191,Z6745,Z2191,Z2191⟩,Z3550⟩,⟨⟨Z529,(R (R Z4844 u100 100) u115 115),Z529,Z529⟩,⟨Z1556,Z5608,Z1556,Z1556⟩,⟨(R u126 Z2391 126),(R Z6913 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3759⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z5248 u100 100),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1765,(R Z5736 u124 124),Z1765,Z1765⟩,⟨(R (R Z2848 u53 53) u56 56),Z7258,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z4218⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4463 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z5391 u114 114),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6206,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3352,Z7798,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z367 71),Z4771,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1339,(R (R Z5522 u93 93) u100 100),Z1339,Z1339⟩,⟨(R Z2238 u108 108),Z6822,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3613⟩,⟨⟨(R u80 Z577 80),Z4876,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5641 u114 114) u124 124),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2432,Z7002,Z2432,Z2432⟩,Z3840⟩,⟨⟨(R u1 Z823 1),(R Z5271 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,(R Z5769 u115 115),Z1823,Z1823⟩,⟨(R u57 Z2939 57),(R Z7491 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4316 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z901 84),(R (R Z5306 u115 115) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u117 Z1914 117),(R Z5818 u115 115),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3018,(R Z7596 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z268 u14 14),(R Z4547 u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1158 71),(R Z5431 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),(R Z6538 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3417⟩,⟨⟨Z454,Z4800,Z454,Z454⟩,⟨Z1391,(R (R Z5553 u93 93) u114 114),Z1391,Z1391⟩,⟨Z2259,Z6860,Z2259,Z2259⟩,Z3656⟩,⟨⟨(R u78 Z683 78),Z5211,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),(R (R Z5679 u100 100) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2495 80),(R Z7124 u108 108),(R u80 Z2495 80),(R u80 Z2495 80)⟩,(R Z3919 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4379 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5343,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1957,(R (R (R Z5862 u114 114) u124 124) u127 127),Z1957,Z1957⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7708 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4618 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),(R Z5459 u115 115),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6690 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R u78 Z485 78),(R (R Z4825 u93 93) u127 127),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5591 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),Z6890,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3716⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5234 u93 93) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1732,(R Z5711 u114 114),Z1732,Z1732⟩,⟨(R Z2637 u52 52),(R Z7184 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4417 u93 93) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1053 117),(R Z5367 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1995 7),Z6030,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,(R Z7751 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4686 u114 114) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R (R Z5498 u114 114) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,Z6757,Z2204,Z2204⟩,Z3569⟩,⟨⟨Z541,(R Z4853 u114 114),Z541,Z541⟩,⟨Z1560,(R Z5615 u124 124),Z1560,Z1560⟩,⟨Z2402,Z6952,Z2402,Z2402⟩,Z3764⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R Z5252 u100 100) u114 114),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1787,(R (R Z5745 u115 115) u124 124),Z1787,Z1787⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7274 u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z4228⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4474 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1124 u118 118),(R Z5397 u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2041,Z6358,Z2041,Z2041⟩,⟨Z3359,(R Z7812 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z387,Z4776,Z387,Z387⟩,⟨Z1355,(R (R (R Z5526 u93 93) u100 100) u114 114),Z1355,Z1355⟩,⟨Z2243,(R Z6839 u28 28),Z2243,Z2243⟩,Z3618⟩,⟨⟨(R u80 Z584 80),(R Z4887 u124 124),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5653 u100 100),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u127 127),(R Z7031 u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3860⟩,⟨⟨(R u65 Z843 65),Z5278,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R (R Z5778 u114 114) u127 127),Z1831,Z1831⟩,⟨(R u57 Z2946 57),(R Z7522 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4332,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u114 114),Z5319,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u54 Z1927 54),(R (R Z5827 u114 114) u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z3022 57),(R Z7614 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4568 u114 114),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u71 Z1167 71),(R Z5441 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R Z6566 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425⟩,⟨⟨(R u78 Z467 78),Z4806,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1422 84),(R (R Z5565 u93 93) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2264,Z6866,Z2264,Z2264⟩,Z3665⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z5216 u114 114),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u65 Z1700 65),(R (R Z5685 u100 100) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R Z7132 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3988⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4386 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5350 u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1973 u118 118),Z5962,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3205 126),(R Z7727 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4646 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1223 120),(R Z5467 u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2171,(R Z6727 u108 108),Z2171,Z2171⟩,Z3517⟩,⟨⟨Z499,(R Z4832 u114 114),Z499,Z499⟩,⟨(R u126 Z1541 126),Z5598,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2347 u125 125),Z6894,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3733⟩,⟨⟨(R u71 Z742 71),Z5238,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,Z5718,Z1743,Z1743⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7217 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4192⟩⟩,⟨⟨⟨Z88,(R Z4424 u100 100),Z88,Z88⟩,⟨Z1076,(R Z5376 u114 114),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6090,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3325,(R (R Z7763 u28 28) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4702 u115 115) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5509 u93 93) u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2226,(R Z6769 u28 28),Z2226,Z2226⟩,Z3575⟩,⟨⟨Z546,(R Z4862 u114 114),Z546,Z546⟩,⟨Z1579,(R Z5623 u124 124),Z1579,Z1579⟩,⟨Z2412,Z6973,Z2412,Z2412⟩,Z3789⟩,⟨⟨(R u80 Z801 80),Z5258,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1813 u100 100),Z5754,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 Z2912 120),(R Z7289 u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4490 u100 100) u114 114),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1128 u118 118),(R (R Z5403 u114 114) u115 115),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2053 u56 56),(R Z6386 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3376,(R Z7827 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z401 1),(R Z4783 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1364 u28 28),(R Z5533 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2247,(R Z6843 u28 28),Z2247,Z2247⟩,Z3633⟩,⟨⟨Z615,(R (R Z4896 u115 115) u124 124),Z615,Z615⟩,⟨(R u80 Z1640 80),(R (R Z5662 u100 100) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2452 u127 127),Z7046,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3864⟩,⟨⟨(R u65 Z851 65),(R Z5284 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1842 u52 52),(R Z5790 u114 114),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2951 121),(R Z7557 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4295 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5292 u114 114),Z864,Z864⟩,⟨(R Z1895 u53 53),(R Z5797 u115 115),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2957 121),(R Z7588 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4508 u100 100) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5417 u124 124) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2070 120),(R Z6478 u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3385,(R Z7850 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z427 65),Z4789,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,(R (R Z5540 u93 93) u124 124),Z1375,Z1375⟩,⟨Z2252,Z6849,Z2252,Z2252⟩,Z3644⟩,⟨⟨(R u78 Z632 78),Z5201,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1654,(R (R Z5670 u100 100) u124 124),Z1654,Z1654⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z7097 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4362 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z945 84),(R Z5332 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1937,(R (R Z5841 u114 114) u124 124),Z1937,Z1937⟩,⟨(R u57 Z3033 57),(R (R Z7648 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4585 u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1175 71),(R Z5447 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z6618,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3443⟩,⟨⟨(R u78 Z477 78),(R (R Z4814 u93 93) u100 100),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1431 84),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6880 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3691⟩,⟨⟨Z705,(R Z5224 u93 93),Z705,Z705⟩,⟨Z1712,(R (R Z5692 u100 100) u127 127),Z1712,Z1712⟩,⟨(R (R Z2584 u52 52) u58 58),Z7146,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4004 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4396 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5356 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1981 7),(R Z5990 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7737 u28 28) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4655 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),(R Z5480 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z6741,Z2187,Z2187⟩,Z3545⟩,⟨⟨Z518,(R Z4840 u100 100),Z518,Z518⟩,⟨Z1553,(R Z5603 u115 115),Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z6900,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3754⟩,⟨⟨(R u71 Z751 71),(R Z5245 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5730 u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7250 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4445 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u54 Z1086 54),(R Z5388 u124 124),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2019 71),(R Z6154 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3339,(R Z7778 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4731 u124 124) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1331,(R (R Z5515 u93 93) u114 114),Z1331,Z1331⟩,⟨Z2235,(R Z6808 u28 28),Z2235,Z2235⟩,Z3596⟩,⟨⟨(R u80 Z573 80),Z4869,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5632 u114 114),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2426,(R Z6995 u28 28),Z2426,Z2426⟩,Z3833⟩,⟨⟨(R u1 Z814 1),(R Z5267 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R Z5762 u114 114),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7370,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4258 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4310 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R (R Z5301 u114 114) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u117 Z1905 117),(R (R Z5810 u115 115) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7592 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4532 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5425 u93 93) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z6518 u108 108),Z2083,Z2083⟩,Z3412⟩,⟨⟨Z440,(R Z4797 u124 124),Z440,Z440⟩,⟨Z1388,(R (R Z5545 u93 93) u114 114),Z1388,Z1388⟩,⟨Z2256,Z6856,Z2256,Z2256⟩,Z3651⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5208 u93 93),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u1 Z1672 1),(R (R Z5674 u100 100) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,Z7110,Z2482,Z2482⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4374 u93 93) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),(R Z5340 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1952,(R (R Z5852 u124 124) u127 127),Z1952,Z1952⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7692 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4602 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5454,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2140,Z6642,Z2140,Z2140⟩,Z3495⟩,⟨⟨Z482,(R Z4819 u93 93),Z482,Z482⟩,⟨Z1459,(R Z5588 u100 100),Z1459,Z1459⟩,⟨Z2323,Z6887,Z2323,Z2323⟩,Z3710⟩,⟨⟨(R u7 Z722 7),(R Z5228 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,(R (R (R Z5701 u100 100) u115 115) u127 127),Z1724,Z1724⟩,⟨Z2633,Z7155,Z2633,Z2633⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4414 u93 93) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z5363,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z6010,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7747 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4670 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),(R Z5492 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,Z6747,Z2194,Z2194⟩,Z3563⟩,⟨⟨Z535,(R (R Z4847 u100 100) u124 124),Z535,Z535⟩,⟨Z1557,Z5609,Z1557,Z1557⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6918,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3760⟩,⟨⟨(R u80 Z794 80),(R Z5249 u100 100),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1768,(R Z5737 u127 127),Z1768,Z1768⟩,⟨(R (R Z2849 u53 53) u56 56),Z7265,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z4220⟩⟩,⟨⟨⟨Z141,(R Z4464 u124 124),Z141,Z141⟩,⟨Z1110,(R Z5392 u115 115),Z1110,Z1110⟩,⟨Z2030,(R Z6218 u108 108),Z2030,Z2030⟩,⟨Z3353,(R Z7799 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4772 u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1340,(R (R Z5523 u93 93) u100 100),Z1340,Z1340⟩,⟨(R Z2239 u108 108),(R Z6825 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3614⟩,⟨⟨(R u80 Z578 80),(R Z4877 u114 114),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1606,(R (R Z5642 u114 114) u127 127),Z1606,Z1606⟩,⟨Z2434,Z7009,Z2434,Z2434⟩,Z3854⟩,⟨⟨(R u1 Z825 1),(R Z5275 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,(R Z5772 u124 124),Z1825,Z1825⟩,⟨(R u57 Z2940 57),Z7494,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4322 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),(R (R Z5312 u124 124) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1919,(R Z5821 u124 124),Z1919,Z1919⟩,⟨(R u57 Z3019 57),Z7605,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4548 u124 124),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1161 71),Z5432,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),(R Z6542 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3420⟩,⟨⟨Z456,(R Z4801 u100 100),Z456,Z456⟩,⟨Z1392,(R (R Z5557 u93 93) u124 124),Z1392,Z1392⟩,⟨Z2260,Z6863,Z2260,Z2260⟩,Z3658⟩,⟨⟨(R u78 Z684 78),Z5212,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1694 65),(R Z5680 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2500 80),(R Z7129 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4380 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5344,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1961,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1961,Z1961⟩,⟨(R u126 Z3200 126),Z7713,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4631 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5462 u124 124),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6698 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3503⟩,⟨⟨Z490,(R Z4826 u100 100),Z490,Z490⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5592 u100 100) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),(R Z6891 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3722⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5235 u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1734,(R Z5715 u124 124),Z1734,Z1734⟩,⟨(R u117 Z2757 117),Z7203,(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4418 u93 93) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1056 117),(R Z5371 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1996 7),(R Z6062 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,(R Z7753 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4687 u114 114) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R Z5501 u115 115) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z6759,Z2207,Z2207⟩,Z3570⟩,⟨⟨Z543,(R Z4857 u124 124),Z543,Z543⟩,⟨Z1562,(R Z5616 u127 127),Z1562,Z1562⟩,⟨Z2403,Z6959,Z2403,Z2403⟩,Z3776⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R Z5253 u100 100) u115 115),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1788,(R (R Z5746 u115 115) u127 127),Z1788,Z1788⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7279 u108 108),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨Z163,(R Z4478 u100 100),Z163,Z163⟩,⟨(R Z1125 u118 118),(R Z5398 u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2045,(R Z6362 u28 28),Z2045,Z2045⟩,⟨Z3372,(R Z7814 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),Z4777,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1358,Z1358⟩,⟨Z2244,(R Z6840 u28 28),Z2244,Z2244⟩,Z3619⟩,⟨⟨(R u80 Z589 80),(R Z4888 u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u80 Z1635 80),(R Z5656 u100 100),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2449,Z7037,Z2449,Z2449⟩,Z3861⟩,⟨⟨(R u65 Z845 65),(R Z5279 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,(R (R Z5781 u115 115) u124 124),Z1833,Z1833⟩,⟨(R u57 Z2947 57),(R (R Z7527 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4334,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R Z5321 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,(R (R Z5830 u115 115) u124 124),Z1928,Z1928⟩,⟨(R u57 Z3029 57),(R Z7623 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4570 u115 115),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1169 71),(R Z5443 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R Z6586 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427⟩,⟨⟨Z470,(R Z4807 u114 114),Z470,Z470⟩,⟨Z1423,(R (R Z5566 u93 93) u114 114),Z1423,Z1423⟩,⟨Z2266,(R Z6870 u108 108),Z2266,Z2266⟩,Z3668⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z5220 u124 124),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u65 Z1701 65),(R (R Z5686 u100 100) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7133 u28 28) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4387 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),(R Z5352 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1974 u118 118),Z5966,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3206 126),(R Z7733 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4648 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),(R Z5471 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2180,Z6731,Z2180,Z2180⟩,Z3519⟩,⟨⟨Z503,(R Z4836 u124 124),Z503,Z503⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5599,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 Z2377 126),Z6895,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3735⟩,⟨⟨(R u71 Z745 71),Z5239,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R Z5723 u124 124),Z1756,Z1756⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7223 u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4428,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5380 u124 124),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6114,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3326,(R (R Z7765 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4703 u115 115) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5510 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2228,Z6772,Z2228,Z2228⟩,Z3579⟩,⟨⟨Z548,(R Z4863 u115 115),Z548,Z548⟩,⟨Z1584,Z5625,Z1584,Z1584⟩,⟨Z2413,(R Z6982 u28 28),Z2413,Z2413⟩,Z3818⟩,⟨⟨(R u80 Z803 80),Z5259,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5755 u114 114),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u120 Z2913 120),Z7308,(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4492 u100 100) u114 114),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1129,(R (R Z5406 u114 114) u124 124),Z1129,Z1129⟩,⟨(R Z2054 u56 56),Z6390,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3378,(R Z7837 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z402 1),(R Z4785 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1369,(R Z5534 u93 93),Z1369,Z1369⟩,⟨Z2248,(R (R Z6844 u28 28) u108 108),Z2248,Z2248⟩,Z3635⟩,⟨⟨(R Z620 u14 14),(R (R Z4903 u124 124) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u80 Z1642 80),(R Z5663 u100 100),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2453 u127 127),(R Z7049 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3866⟩,⟨⟨(R u65 Z853 65),Z5285,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1844 u52 52),(R Z5791 u115 115),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2952 121),(R Z7561 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4286⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27613 ok27613)
