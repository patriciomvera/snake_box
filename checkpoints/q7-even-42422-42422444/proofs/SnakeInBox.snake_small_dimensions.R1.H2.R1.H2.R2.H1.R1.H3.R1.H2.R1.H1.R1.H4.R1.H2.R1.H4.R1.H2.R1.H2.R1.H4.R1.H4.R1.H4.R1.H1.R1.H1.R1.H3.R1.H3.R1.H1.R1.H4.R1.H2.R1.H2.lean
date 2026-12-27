import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s25105 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618512438) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 9150485879449511854132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448523) (lf 1103486372645683226) (lf 14027448523) (lf 14027448523)) (node (lf 2023607) (lf 7674539171474529533974) (lf 2023607) (lf 2023607))) (node (node (lf 81000833945388945089052676) (lf 1026940568519524359) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 8634085132875273601078) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 882786895388639240) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162391) (lf 7453376403172240179226) (lf 3162391) (lf 3162391))) (node (node (lf 1220629) (lf 117657945423948) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 1035937872303718472) (lf 12685058221) (lf 12685058221)) (node (lf 15504007363) (lf 111056580591624) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 7453340383171314171946) (lf 3178821) (lf 3178821))) (node (node (lf 103914654638229) (lf 1026906483659014172) (lf 103914654638229) (lf 103914654638229)) (node (lf 43435608825923) (lf 1117019159478976596) (lf 43435608825923) (lf 43435608825923)) (node (lf 1080994218402152620) (lf 891789697939456012) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3449251))) (node (node (node (lf 1597573) (lf 109960223096904) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 8265105214304626065460) (lf 129205167022243) (lf 129205167022243)) (node (lf 62128917192777) (lf 134703462531108) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248936127) (lf 7453250300183650320406) (lf 17248936127) (lf 17248936127))) (node (node (lf 647215) (lf 85772108136476) (lf 647215) (lf 647215)) (node (lf 1098981675319574676) (lf 1080966172667117626) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6107521051) (lf 84664811470856) (lf 6107521051) (lf 6107521051)) (node (lf 3195173) (lf 909815090625511456) (lf 3195173) (lf 3195173))) (node (node (lf 1237015) (lf 981902376712224854) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 9150611991234194735176) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012121219142) (lf 666609716570521612) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 107758045659184) (lf 3244369) (lf 3244369))) (node (node (lf 12819112095) (lf 8043591158634331406380) (lf 12819112095) (lf 12819112095)) (node (lf 8486430125394151096454) (lf 8855491117547673960538) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192090799) (lf 693635708891643924) (lf 132507192090799) (lf 132507192090799)) (lf 100065759780918))) (node (node (node (lf 1409392645) (lf 123154631229516) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674252) (lf 8412580088802280210486) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 1103490773108179006) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 7674755344256643710998) (lf 3162371) (lf 3162371))) (node (node (lf 7600842271574581133446) (lf 98966247669812) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1581237) (lf 7896107289032050409536) (lf 1581237) (lf 1581237)) (node (lf 15101288663) (lf 108856349065224) (lf 15101288663) (lf 15101288663)) (node (lf 3375405) (lf 104459510726692) (lf 3375405) (lf 3375405))) (node (node (lf 7896026205551422750854) (lf 1117024659184746608) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5570601027) (lf 1053962166686400588) (lf 5570601027) (lf 5570601027)) (node (lf 16175112393) (lf 7674539165976971395084) (lf 16175112393) (lf 16175112393)) (node (lf 3375461) (lf 7674755366246876266558) (lf 3375461) (lf 3375461))) (node (node (lf 123705863954589) (lf 981879282807177260) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490512069) (lf 134701583253512) (lf 13490512069) (lf 13490512069)) (node (lf 16175177937) (lf 909808493555646484) (lf 16175177937) (lf 16175177937)) (lf 131951596797963))) (node (node (node (lf 1188959098322862084) (lf 123154362794068) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040583343) (lf 1008906378532257846) (lf 16040583343) (lf 16040583343)) (node (lf 5704933445) (lf 675616911396012040) (lf 5704933445) (lf 5704933445)) (node (lf 3293449) (lf 1071941381091803162) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 1080966175351767098) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 1116998268757901376) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288929) (lf 111055640854536) (lf 6510288929) (lf 6510288929)) (node (lf 3522871) (lf 130849266073638) (lf 3522871) (lf 3522871))) (node (node (lf 120409073885339) (lf 837755298235498524) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734143692867) (lf 1080981565829988436) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407546245291) (lf 7453250294686092181516) (lf 131407546245291) (lf 131407546245291)) (lf 3342703)) (node (node (lf 2885984291) (lf 8412697176895033917484) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173398212746) (lf 1103469879568367636) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1728691) (lf 7305793440084505690132) (lf 1728691) (lf 1728691)) (lf 94567060373548)))) (node (node (node (node (lf 548871) (lf 102263641767994) (lf 548871) (lf 548871)) (node (lf 58827831877675) (lf 1008905279020564532) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 134700509888538) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 82465922514966) (lf 25233924214) (lf 25233924214))) (node (node (lf 95118293082253) (lf 1035951068658057312) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 864793388674187322) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 81369766199304) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293463) (lf 8781559990880253329434) (lf 3293463) (lf 3293463))) (node (node (lf 46732801187861) (lf 126454038577228) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 1008916274136907848) (lf 35738356244535) (lf 35738356244535)) (node (lf 8634112179769926238370) (lf 5534689831825006821388) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162439) (lf 7453376411968333201450) (lf 3162439) (lf 3162439))) (node (node (lf 846764701413228684) (lf 8265105201110486532124) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 56630687899719) (lf 8634058128869695373398) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929839) (lf 8781559983183671934988) (lf 62129856929839) (lf 62129856929839)) (lf 3187075))) (node (node (node (lf 1204363) (lf 963880280480464968) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 8265123228703135580212) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553901350691461298454544) (lf 134702925594662) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023615) (lf 882787994900496406) (lf 2023615) (lf 2023615))) (node (node (lf 1302673) (lf 1080949682677350428) (lf 1302673) (lf 1302673)) (node (lf 65424633159703) (lf 1053944574500307002) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410617757850) (lf 882790193923571720) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162407) (lf 7305793446681575456800) (lf 3162407) (lf 3162407))) (node (node (lf 10256632915856606773254) (lf 1053959970750283862) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 125351037141068) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 675616913140924428) (lf 16040911047) (lf 16040911047)) (node (lf 3359063) (lf 936859778536783920) (lf 3359063) (lf 3359063))) (node (node (lf 1302683) (lf 8264961094718503436332) (lf 1302683) (lf 1302683)) (node (lf 44535120453701) (lf 9150612004428334268512) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943847) (lf 7231817312605183361044) (lf 16040943847) (lf 16040943847)) (lf 109961364430920))) (node (node (node (lf 4630683653) (lf 126450682920971) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 8265042165009354391606) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 1103490773510832196) (lf 5839151171) (lf 5839151171)) (node (lf 3260675) (lf 7453205266386399789082) (lf 3260675) (lf 3260675))) (node (node (lf 3288473613) (lf 1035926880543096884) (lf 3288473613) (lf 3288473613)) (node (lf 2040001) (lf 981890277923455040) (lf 2040001) (lf 2040001)) (node (lf 15101255839) (lf 107756703236104) (lf 15101255839) (lf 15101255839)) (node (lf 3178801) (lf 909835981346619428) (lf 3178801) (lf 3178801))) (node (node (lf 10805780629) (lf 8486276978811053899804) (lf 10805780629) (lf 10805780629)) (node (lf 97322144410151951708749891) (lf 1035951066443415628) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 2040049) (lf 7453205258689818394636) (lf 2040049) (lf 2040049)) (node (lf 3539301) (lf 891820484265033796) (lf 3539301) (lf 3539301))) (node (node (lf 123705863938201) (lf 1080958476085723180) (lf 123705863938201) (lf 123705863938201)) (node (lf 50033081294923) (lf 134703462531080) (lf 50033081294923) (lf 50033081294923)) (node (lf 974899) (lf 936830091722539028) (lf 974899) (lf 974899)) (lf 85767007469579))) (node (node (node (lf 1188989885118226438) (lf 125351037141003) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 62126769446929) (lf 1080963973643927606) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972254741) (lf 765688905285599240) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 7674611231267590848538) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 963875883574804544) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221098) (lf 8855401031261475225664) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 17248821457) (lf 891817184522125320) (lf 17248821457) (lf 17248821457)) (node (lf 3473723) (lf 107758045659174) (lf 3473723) (lf 3473723))) (node (node (lf 8043618172539877081226) (lf 8265006121918684200988) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530505183301) (lf 1035947767908483156) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407411765419) (lf 882782497342357516) (lf 131407411765419) (lf 131407411765419)) (lf 3457393)) (node (node (lf 15235113123) (lf 8412724198492798189612) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 1103486372243030036) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007221) (lf 7453376399873705295892) (lf 2007221) (lf 2007221)) (lf 1026915279751708683)))) (node (node (node (node (lf 286739) (lf 1116994971229945914) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 981883680853753908) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714439) (lf 134700912214048) (lf 16040714439) (lf 16040714439)) (node (lf 2105581) (lf 936831191234150422) (lf 2105581) (lf 2105581))) (node (node (lf 774698310208405636) (lf 1117015860944044043) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 8855337977568157040698) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 765694402843820040) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 891800691847495712) (lf 3244315) (lf 3244315))) (node (node (lf 10182981059645083369476) (lf 117657945423956) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638576148511) (lf 1117002666804412488) (lf 34638576148511) (lf 34638576148511)) (node (lf 195719848542244) (lf 666609713215078412) (lf 195719848542244) (lf 195719848542244)) (node (lf 3293511) (lf 8781559999676346351658) (lf 3293511) (lf 3293511))) (node (node (lf 2214846491) (lf 9150548916650155622428) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 8634085150467459645526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833839) (lf 675621310516346900) (lf 61030076833839) (lf 61030076833839)) (lf 10201653259))) (node (node (node (lf 1597587) (lf 9060384844) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 9150566944242804670516) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353681) (lf 134701583630378) (lf 132506252353681) (lf 132506252353681)) (node (lf 2105585) (lf 82469278056470) (lf 2105585) (lf 2105585))) (node (node (lf 1433739) (lf 94568201158700) (lf 1433739) (lf 1433739)) (node (lf 12819292311) (lf 8412697184591615311930) (lf 12819292311) (lf 12819292311)) (node (lf 745501) (lf 84668301131784) (lf 745501) (lf 745501)) (node (lf 3309863) (lf 936836689329520672) (lf 3309863) (lf 3309863))) (node (node (lf 84023517546408279781031942) (lf 1053962169773539418) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926222913568) (lf 136347495596108) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720846534) (lf 8781325796003048243212) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3277145) (lf 1071971067906097200) (lf 3277145) (lf 3277145))) (node (node (lf 1318945) (lf 8633913990591875072044) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 9150639028225121796196) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 693635712381304852) (lf 16040911023) (lf 16040911023)) (lf 10201686100))) (node (node (node (lf 13221666949) (lf 136348502523980) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 100061195894838) (lf 3154468903) (lf 3154468903)) (node (lf 102157552558725185994768402) (lf 1103512763743715396) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3449251) (lf 909811792090529818) (lf 3449251) (lf 3449251))) (node (node (lf 5435957257) (lf 1008906382290452534) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 1116998268757835840) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794263) (lf 93461709930504) (lf 1794263) (lf 1794263)) (node (lf 3309873) (lf 114355115524132) (lf 3309873) (lf 3309873))) (node (node (lf 85231410240267290920763402) (lf 810733700471226396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 1053967664244621388) (lf 15235326147) (lf 15235326147)) (node (lf 1925227) (lf 76971719819276) (lf 1925227) (lf 1925227)) (node (lf 3359083) (lf 7674755370644922777670) (lf 3359083) (lf 3359083))) (node (node (lf 123705863905425) (lf 1026915279752036396) (lf 123705863905425) (lf 123705863905425)) (node (lf 99739700883462732043010058) (lf 134706147213320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 7674611227969055965204) (lf 2007267) (lf 2007267)) (lf 85771235786780))) (node (node (node (lf 614411) (lf 128649974677515) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 8486466144289054965814) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 909804095508938760) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 909811792090628122) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 1080969473886650432) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 8855419045659984740416) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181475939) (lf 909834881834975240) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 936859778536783910) (lf 3309887) (lf 3309887))) (node (node (lf 2214830107) (lf 1008892084881031196) (lf 2214830107) (lf 2214830107)) (node (lf 97926090784102505085681668) (lf 1026943867054456916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062978719843958954) (lf 76971719917580) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3391859)) (node (node (lf 29140078338053) (lf 8634103141776224976940) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535388872717) (lf 1103489670912180246) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 8781559987581718446100) (lf 8121147447) (lf 8121147447)) (lf 98961147199499)))) (node (node (node (node (lf 1106053) (lf 105558753935371) (lf 1106053) (lf 1106053)) (node (lf 102815948431523) (lf 1053941275965423668) (lf 102815948431523) (lf 102815948431523)) (node (lf 62127843434569) (lf 134700912541728) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941693) (lf 82469277974550) (lf 1941693) (lf 1941693))) (node (node (lf 647185) (lf 1117019160485757030) (lf 647185) (lf 647185)) (node (lf 1387137825643986964) (lf 981886979388571706) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691900407449987498056) (lf 909809593067159560) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211553) (lf 87966836113440) (lf 3211553) (lf 3211553))) (node (node (lf 6641530511650192507012) (lf 126454038577236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953575611) (lf 9150548940839411433544) (lf 12953575611) (lf 12953575611)) (node (lf 1099008066820260036) (lf 7231790286609372577804) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162443) (lf 104459510726704) (lf 3162443) (lf 3162443))) (node (node (lf 4228112411) (lf 8855446047466539712540) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 9150593986731289870426) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503516619794991923246) (lf 7453160227091591118868) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85772108619804))) (node (node (node (lf 872488965) (lf 119856096297036) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 864791189114060854) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898670224) (lf 134703730999344) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17249018081) (lf 7305793441184017317910) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695879) (lf 1008900884732313644) (lf 1695879) (lf 1695879)) (node (lf 1581239) (lf 8855446063959214129210) (lf 1581239) (lf 1581239)) (node (lf 696397) (lf 909815090625380360) (lf 696397) (lf 696397)) (node (lf 3244331) (lf 93464394285092) (lf 3244331) (lf 3244331))) (node (node (lf 118209782161559) (lf 1117015863091724384) (lf 118209782161559) (lf 118209782161559)) (node (lf 1153027620231151776) (lf 1080981565829988428) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892581) (lf 693631311650439180) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 882809986475393086) (lf 3318163) (lf 3318163))) (node (node (lf 87046201075363972919820304) (lf 7896107278036934131756) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166948361) (lf 134700509380616) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723713616) (lf 7305631310497920057364) (lf 202317723713616) (lf 202317723713616)) (lf 125354526933003))) (node (node (node (lf 319495) (lf 117653516222475) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 1035927976699068470) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 134703731114058) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 882790193923670042) (lf 3178761) (lf 3178761))) (node (node (lf 10805715085) (lf 963872585039921210) (lf 10805715085) (lf 10805715085)) (node (lf 1414162721943142426) (lf 1026926274868314176) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1761439) (lf 936842186350477320) (lf 1761439) (lf 1761439)) (node (lf 3473717) (lf 107756703318054) (lf 3473717) (lf 3473717))) (node (node (lf 102815008792731) (lf 819740899725983772) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 1008923970718318676) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 936825693676027916) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3162479) (lf 1071971067906162768) (lf 3162479) (lf 3162479))) (node (node (lf 8265006124671624773776) (lf 1116987273641623596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129206509461699) (lf 1103489670241091596) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023635) (lf 81369766428692) (lf 2023635) (lf 2023635)) (lf 981870490002604060))) (node (node (node (lf 1663115) (lf 981902372551442443) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 8634058111277509328950) (lf 3959873587) (lf 3959873587)) (node (lf 14430134471) (lf 675621309442588680) (lf 14430134471) (lf 14430134471)) (node (lf 3178773) (lf 7453340374375221149722) (lf 3178773) (lf 3178773))) (node (node (lf 14161207443) (lf 963880281621315656) (lf 14161207443) (lf 14161207443)) (node (lf 12685107357) (lf 9150593972437638709312) (lf 12685107357) (lf 12685107357)) (node (lf 15772459235) (lf 909835981346619400) (lf 15772459235) (lf 15772459235)) (node (lf 3440961) (lf 891806189405732906) (lf 3440961) (lf 3440961))) (node (node (lf 88521223397525) (lf 1116978477548535836) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026930679425286276) (lf 1117015860944044116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726061) (lf 7305793435686459179020) (lf 15906726061) (lf 15906726061)) (lf 3252619)) (node (node (lf 10773348923200854310916) (lf 8043645206227906461748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449747535) (lf 1103469879971020826) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 6272586621870053474326) (lf 2040055) (lf 2040055)) (lf 963869282075574283))))) (node (node (node (node (node (lf 155653) (lf 1008906381149601846) (lf 155653) (lf 155653)) (node (lf 10847144912193109417990) (lf 98961684267060) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448519) (lf 1103489671180615706) (lf 14027448519) (lf 14027448519)) (node (lf 16577781975) (lf 8781343815899115896854) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000834017446539126980612) (lf 1053962166686400523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 8855446061760190873654) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 891794094777597960) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211543) (lf 7674737332057157451802) (lf 3211543) (lf 3211543))) (node (node (lf 29139004465171) (lf 119856968712268) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685058205) (lf 1080973869248512072) (lf 12685058205) (lf 12685058205)) (node (lf 15504007331) (lf 1071967769371164680) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 7305793452179133595690) (lf 3195205) (lf 3195205))) (node (node (lf 103914654638221) (lf 1053928081825890332) (lf 103914654638221) (lf 103914654638221)) (node (lf 56629748359235) (lf 1080992560946430036) (lf 56629748359235) (lf 56629748359235)) (node (lf 1957999) (lf 8781541968785162420236) (lf 1957999) (lf 1957999)) (lf 3473785))) (node (node (node (lf 1204359) (lf 109956263641099) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 8412679166894570913844) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843385361) (lf 134703730999332) (lf 62127843385361) (lf 62127843385361)) (node (lf 2105535) (lf 7674611229068567592982) (lf 2105535) (lf 2105535))) (node (node (lf 81605370723245044590002182) (lf 85772108202012) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 981886979388637242) (lf 1499191) (lf 1499191)) (node (lf 14698569931) (lf 84664945688584) (lf 14698569931) (lf 14698569931)) (node (lf 3227941) (lf 87966836195360) (lf 3227941) (lf 3227941))) (node (node (lf 30238650327059) (lf 1008923974476496982) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819325087) (lf 117653516222540) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012121219110) (lf 8781316788803793485836) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342673) (lf 909835981346619440) (lf 3342673) (lf 3342673))) (node (node (lf 1319071) (lf 819749695282135084) (lf 1319071) (lf 1319071)) (node (lf 8486466157489772093574) (lf 9150639022727563657306) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175194343) (lf 693635709025861652) (lf 16175194343) (lf 16175194343)) (lf 102264783036474))) (node (node (node (lf 2483134469) (lf 125353386082380) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674252) (lf 8486367065097252634678) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6107603027) (lf 1103492972131467326) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 909809594007109654) (lf 3187075) (lf 3187075))) (node (node (lf 1187857) (lf 98966247735348) (lf 1187857) (lf 1187857)) (node (lf 1482905) (lf 8265042170506912530496) (lf 1482905) (lf 1482905)) (node (lf 1843419) (lf 111055640756232) (lf 1843419) (lf 1843419)) (node (lf 3391789) (lf 891820483057057828) (lf 3391789) (lf 3391789))) (node (node (lf 88520954929301) (lf 774704902915325980) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033746499) (lf 1080983764853276748) (lf 5033746499) (lf 5033746499)) (node (lf 1974501) (lf 693631314334793740) (lf 1974501) (lf 1974501)) (node (lf 3391845) (lf 936853182003937342) (lf 3391845) (lf 3391845))) (node (node (lf 123705863954585) (lf 1008900880974053420) (lf 123705863954585) (lf 123705863954585)) (node (lf 14027399367) (lf 16442064904) (lf 14027399367) (lf 14027399367)) (node (lf 17248952529) (lf 936830091722522644) (lf 17248952529) (lf 17248952529)) (lf 136349643497592))) (node (node (node (lf 9740205138888510980100) (lf 123151745449995) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446959) (lf 1026920777310175286) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933397) (lf 693631310173929480) (lf 5704933397) (lf 5704933397)) (node (lf 3326217) (lf 765696602269892634) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 900825488791502912) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 8043744292016778559552) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510223393) (lf 114354578391048) (lf 6510223393) (lf 6510223393)) (node (lf 3359035) (lf 909831583300042790) (lf 3359035) (lf 3359035))) (node (node (lf 120409073868947) (lf 8264979100320919928860) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530236715075) (lf 1117010363385823316) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307900334283) (lf 7674611223571009454092) (lf 130307900334283) (lf 130307900334283)) (lf 3375473)) (node (node (lf 2886000675) (lf 8634058105779951190060) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 134700106809364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1108019663920054450) (lf 7453367392674450538516) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 94563637493771)))) (node (node (node (node (lf 155659) (lf 102260219002891) (lf 155659) (lf 155659)) (node (lf 58827831894059) (lf 1053941275965358132) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695947) (lf 1103512760925143066) (lf 1695947) (lf 1695947)) (node (lf 206716307161176) (lf 765694402843934742) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 95118293049477) (lf 1053965465221333003) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824099) (lf 900822185156345914) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 1071938082556772360) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326231) (lf 936833390794637338) (lf 3326231) (lf 3326231))) (node (node (lf 46732801122309) (lf 128653061865548) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738356244527) (lf 1026930672914825288) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 5682263784414951669772) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 7674737340853250474026) (lf 3211591) (lf 3211591))) (node (node (lf 846763051944411276) (lf 8412679153700431380508) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630151012419) (lf 9150566962934502342742) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129856897103) (lf 936825694213242892) (lf 62129856897103) (lf 62129856897103)) (lf 3219847))) (node (node (node (lf 1335435) (lf 981894675969933323) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 8486484157588052852788) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 134703328296998) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958079) (lf 891795194289455126) (lf 1958079) (lf 1958079))) (node (node (lf 1433745) (lf 1116978479696379932) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 1080966172667183162) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794715) (lf 891797393312530440) (lf 794715) (lf 794715)) (node (lf 3211559) (lf 882793493800976416) (lf 3211559) (lf 3211559))) (node (node (lf 10256777031044682629126) (lf 1080981568514555990) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356162593) (lf 126450682986572) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577781959) (lf 7305586270103599759372) (lf 16577781959) (lf 16577781959)) (node (lf 3178841) (lf 111056580591664) (lf 3178841) (lf 3178841))) (node (node (lf 12819095703) (lf 837764093791649836) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 9150621011627589025888) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943823) (lf 7305604288900155785236) (lf 16040943823) (lf 16040943823)) (lf 10201169927))) (node (node (node (lf 4630814725) (lf 128649974611979) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 8486403093894271664182) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 1103492972534120516) (lf 5839151123) (lf 5839151123)) (node (lf 3293443) (lf 765696601867190298) (lf 3293443) (lf 3293443))) (node (node (lf 5435957261) (lf 100065759297590) (lf 5435957261) (lf 5435957261)) (node (lf 2039961) (lf 1008911876090331200) (lf 2039961) (lf 2039961)) (node (lf 1843407) (lf 108856349081608) (lf 1843407) (lf 1843407)) (node (lf 3211569) (lf 108857557303332) (lf 3211569) (lf 3211569))) (node (node (lf 87971199107220) (lf 8633850931400998748188) (lf 87971199107220) (lf 87971199107220)) (node (lf 13356277955) (lf 1053965465221333068) (lf 13356277955) (lf 13356277955)) (node (lf 1974473) (lf 720652912099065868) (lf 1974473) (lf 1974473)) (node (lf 3359079) (lf 8781541999571487998020) (lf 3359079) (lf 3359079))) (node (node (lf 106113677893777) (lf 963864884029325356) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979623499) (lf 134703730999304) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 81369766346772) (lf 811059) (lf 811059)) (lf 85771235721244))) (node (node (node (lf 106507) (lf 126452897726548) (lf 106507) (lf 106507)) (node (lf 11215908654132681342992) (lf 1116992771199762486) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704818709) (lf 76969035268104) (lf 5704818709) (lf 5704818709)) (node (lf 3260685) (lf 765696604954247194) (lf 3260685) (lf 3260685))) (node (node (lf 5570224147) (lf 1008911879848591424) (lf 5570224147) (lf 5570224147)) (node (lf 855787295844221082) (lf 8412697187890150195264) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101206689) (lf 909831583300042760) (lf 15101206689) (lf 15101206689)) (node (lf 3211583) (lf 1071964470836232230) (lf 3211583) (lf 3211583))) (node (node (lf 1286173) (lf 85767544733724) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 1053962166686400596) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071986469458690250) (lf 891789696731316236) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3482023)) (node (node (lf 124256760709283) (lf 8634085127377715462188) (lf 124256760709283) (lf 124256760709283)) (node (lf 5167996997) (lf 1103469879702585366) (lf 5167996997) (lf 5167996997)) (node (lf 2023543) (lf 7674737328758622568468) (lf 2023543) (lf 2023543)) (lf 1053936877918584843)))) (node (node (node (node (lf 548883) (lf 105562176585792) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 1008905279020630068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1958095) (lf 1103486373048336416) (lf 1958095) (lf 1958095)) (node (lf 2105533) (lf 82466593619990) (lf 2105533) (lf 2105533))) (node (node (lf 774704907479523466) (lf 1053967664244621323) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 29140480991253) (lf 9150485882748046737466) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 82466593488904) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 909815090625413152) (lf 3277083) (lf 3277083))) (node (node (lf 99516339626131) (lf 119856968712276) (lf 99516339626131) (lf 99516339626131)) (node (lf 96111964126363120197550110) (lf 8265105225299742343240) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603336999258325028) (lf 6272559594774731063308) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 936842186887659562) (lf 3342663) (lf 3342663))) (node (node (lf 2214846487) (lf 8265123215508996046876) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 9150593984532266614870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 6272568606372032331796) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 109960223064075))) (node (node (node (lf 1597603) (lf 5637767179) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 9150593965840568942644) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898670280) (lf 134702925594672) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2105569) (lf 1071939182068629526) (lf 2105569) (lf 2105569))) (node (node (lf 1695883) (lf 94568201224236) (lf 1695883) (lf 1695883)) (node (lf 1107989974220161174) (lf 8855419042361449857082) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794709) (lf 1071941381091704840) (lf 794709) (lf 794709)) (node (lf 3326247) (lf 111055640772644) (lf 3326247) (lf 3326247))) (node (node (lf 100615582834835) (lf 1026943870544150624) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953575613) (lf 981902372551442508) (lf 12953575613) (lf 12953575613)) (node (lf 16175128805) (lf 693631310845132812) (lf 16175128805) (lf 16175128805)) (node (lf 3342681) (lf 130849266401328) (lf 3342681) (lf 3342681))) (node (node (lf 53330676293661) (lf 864785692092792876) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964745) (lf 134699569741832) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855513644349823500462) (lf 8781343814799604269076) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 117657945825366))) (node (node (node (lf 1105927) (lf 136347495530507) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 981884780365316150) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 1103496271203270726) (lf 14698602707) (lf 14698602707)) (node (lf 3482023) (lf 84668301213722) (lf 3482023) (lf 3482023))) (node (node (lf 3288604689) (lf 1116992773347541046) (lf 3288604689) (lf 3288604689)) (node (lf 32439015923739) (lf 963875879145603136) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794255) (lf 882798990016725000) (lf 1794255) (lf 1794255)) (node (lf 3375413) (lf 909820588183601190) (lf 3375413) (lf 3375413))) (node (node (lf 85232590831888008332066826) (lf 8264952078723155656732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 1117018059967332428) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801067) (lf 765688905285812236) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391851) (lf 909835982286176326) (lf 3391851) (lf 3391851))) (node (node (lf 7084274890716363292816) (lf 1035922479140995116) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 99740291179273090748661770) (lf 1103463281961631756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 8781415872393642328084) (lf 2007251) (lf 2007251)) (lf 963856091224653852))) (node (node (node (lf 1155211) (lf 131950455947348) (lf 1155211) (lf 1155211)) (node (lf 3691421747) (lf 8855401025763917086774) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 936825693675814920) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 936833390257504282) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 1116998270905679936) (lf 14161191059) (lf 14161191059)) (node (lf 12953559227) (lf 8412724209487914467392) (lf 12953559227) (lf 12953559227)) (node (lf 7181492323) (lf 936856480001851400) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 111056580591654) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 1026906483658948636) (lf 15944730714125) (lf 15944730714125)) (node (lf 125357748953282) (lf 1035951066443415636) (lf 125357748953282) (lf 125357748953282)) (node (lf 1071985919098699946) (lf 1071933684510490636) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3424627)) (node (node (lf 55528894341157) (lf 8634112148975479734316) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695823) (lf 1103490770423824406) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 936830092259754004) (lf 7986798679) (lf 7986798679)) (lf 98965106884660)))) (node (node (node (node (lf 1138821) (lf 963875879145439239) (lf 1138821) (lf 1138821)) (node (lf 129204227498147) (lf 1080962874132299828) (lf 129204227498147) (lf 129204227498147)) (node (lf 53331750395977) (lf 16442064932) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753864851644) (lf 1071939182068547606) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 253963) (lf 1080992560946429963) (lf 253963) (lf 253963)) (node (lf 169328347742228) (lf 1008908577555447866) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794139) (lf 936831191234035720) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 7305676353091263610912) (lf 3244321) (lf 3244321))) (node (node (lf 702645114753925252) (lf 128653061865556) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953575599) (lf 8412724213885960978504) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 7305577262904345001996) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 891820483057057840) (lf 3195211) (lf 3195211))) (node (node (lf 4228112407) (lf 8486529180390187106332) (lf 4228112407) (lf 4228112407)) (node (lf 127008023060679) (lf 8634103167064992415834) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192090855) (lf 7674521155976508391444) (lf 132507192090855) (lf 132507192090855)) (lf 94568201642028))) (node (node (node (lf 1409359877) (lf 123151745384455) (lf 1409359877) (lf 1409359877)) (node (lf 103365704237196) (lf 864791189650931766) (lf 103365704237196) (lf 103365704237196)) (node (lf 8855446076609906933904) (lf 16442392624) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17248952545) (lf 882787996242837526) (lf 17248952545) (lf 17248952545))) (node (node (lf 1433759) (lf 1026915283241828396) (lf 1433759) (lf 1433759)) (node (lf 12953510041) (lf 9150593969139103825978) (lf 12953510041) (lf 12953510041)) (node (lf 696349) (lf 87966836064264) (lf 696349) (lf 696349)) (node (lf 3260715) (lf 111055640854564) (lf 3260715) (lf 3260715))) (node (node (lf 6715326495144419672198) (lf 1035953268822163556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1597507) (lf 1008926169741606988) (lf 1597507) (lf 1597507)) (node (lf 1974503) (lf 7231817308207136849932) (lf 1974503) (lf 1974503)) (node (lf 3490145) (lf 7453376422963449479230) (lf 3490145) (lf 3490145))) (node (node (lf 10625756967207516225552) (lf 9150485875051465343020) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852041) (lf 134700912082952) (lf 48933703852041) (lf 48933703852041)) (node (lf 202317723713584) (lf 7453205263087864905748) (lf 202317723713584) (lf 202317723713584)) (lf 126454038847590))) (node (node (node (lf 581639) (lf 117657073008724) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 1080963973643862070) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 134704133767248) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 909811792090546202) (lf 3211529) (lf 3211529))) (node (node (lf 14026940557) (lf 981886983549435962) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559987) (lf 1035933474257272896) (lf 105016045559987) (lf 105016045559987)) (node (lf 1008926177661403294) (lf 93464394285064) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3522869) (lf 111055640854566) (lf 3522869) (lf 3522869))) (node (node (lf 120407194837147) (lf 7896026204447548293148) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 1026938369496236116) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 76971719835660) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3211631)) (node (node (lf 8265006124671624741008) (lf 8043744281021662281772) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 129207314768067) (lf 1103490769752735756) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023603) (lf 1071938082557001748) (lf 2023603) (lf 2023603)) (lf 1008892084880637963))) (node (node (node (lf 1155085) (lf 1026938369496236043) (lf 1155085) (lf 1155085)) (node (lf 3691405347) (lf 8855419040162426601526) (lf 3691405347) (lf 3691405347)) (node (lf 16577650887) (lf 693635708220506120) (lf 16577650887) (lf 16577650887)) (node (lf 3195157) (lf 855768597501820954) (lf 3195157) (lf 3195157))) (node (node (lf 12013756563) (lf 1008916277895102536) (lf 12013756563) (lf 12013756563)) (node (lf 12953559221) (lf 109956800544840) (lf 12953559221) (lf 12953559221)) (node (lf 15369789635) (lf 936857579513495560) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 909820588183650346) (lf 3522881) (lf 3522881))) (node (node (lf 88521223397517) (lf 963856087936303132) (lf 88521223397517) (lf 88521223397517)) (node (lf 125357547602052) (lf 1053967664244621396) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177957) (lf 882782498684698636) (lf 16175177957) (lf 16175177957)) (lf 3375481)) (node (node (lf 10773348927598900822020) (lf 900818887158333492) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302214727) (lf 134700509462554) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 693636809208578070) (lf 16712130743) (lf 16712130743)) (lf 1026919677798285323))))) (node (node (node (node (node (lf 286725) (lf 1116992772206690358) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 963869282075770932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712335) (lf 1103490770692259866) (lf 1712335) (lf 1712335)) (node (lf 2039929) (lf 7305631311597431685142) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017453136398098442) (lf 1080983764853276683) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12550856883) (lf 9150593966940080570422) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 909808493555515400) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 7674755346455666966554) (lf 3227927) (lf 3227927))) (node (node (lf 46732801122323) (lf 123155503644748) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992669) (lf 963880277192114248) (lf 12684992669) (lf 12684992669)) (node (lf 15772442819) (lf 114355115524104) (lf 15772442819) (lf 15772442819)) (node (lf 3227973) (lf 7453367404769078444074) (lf 3227973) (lf 3227973))) (node (node (lf 720662262378037388) (lf 1080949679992766492) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47834058006599) (lf 1117024657037197396) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856929895) (lf 7674755338759085572108) (lf 62129856929895) (lf 62129856929895)) (lf 3506553))) (node (node (node (lf 1335431) (lf 109960223162440) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 8486466143189543338036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101553310987325458780586000) (lf 16442392612) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023663) (lf 765694405930991638) (lf 2023663) (lf 2023663))) (node (node (lf 1187979) (lf 1026906487148806172) (lf 1187979) (lf 1187979)) (node (lf 30239992635415) (lf 1008908577555513402) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569883) (lf 765696601867108360) (lf 14698569883) (lf 14698569883)) (node (lf 3260709) (lf 7305766425083811184672) (lf 3260709) (lf 3260709))) (node (node (lf 47832446984211) (lf 1026938372986011734) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819292335) (lf 119852807913548) (lf 12819292335) (lf 12819292335)) (node (lf 13208400238163494748198) (lf 675616912469835788) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3277139) (lf 936857579513495600) (lf 3277139) (lf 3277139))) (node (node (lf 10671579287) (lf 819749695819005996) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489704943750) (lf 9150666044325327929434) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 6272586620770541846548) (lf 16175194319) (lf 16175194319)) (lf 102264782405643))) (node (node (node (lf 4630618117) (lf 125351037075467) (lf 4630618117) (lf 4630618117)) (node (lf 129754989961356) (lf 8855301946572114755638) (lf 129754989961356) (lf 129754989961356)) (node (lf 5704933443) (lf 134702925807678) (lf 5704933443) (lf 5704933443)) (node (lf 3195139) (lf 936831191771381782) (lf 3195139) (lf 3195139))) (node (node (lf 1140957193) (lf 963869286505037876) (lf 1140957193) (lf 1140957193)) (node (lf 2039989) (lf 9150485886046581620800) (lf 2039989) (lf 2039989)) (node (lf 15101255887) (lf 5905874952) (lf 15101255887) (lf 15101255887)) (node (lf 3457325) (lf 909834881834975268) (lf 3457325) (lf 3457325))) (node (node (lf 10268893333) (lf 774704903452196892) (lf 10268893333) (lf 10268893333)) (node (lf 5570650179) (lf 1117012562409111628) (lf 5570650179) (lf 5570650179)) (node (lf 2040037) (lf 8781343810401557757964) (lf 2040037) (lf 2040037)) (node (lf 3424613) (lf 7453376426261984362564) (lf 3424613) (lf 3424613))) (node (node (lf 88521223381137) (lf 1026915279751970860) (lf 88521223381137) (lf 88521223381137)) (node (lf 14027399365) (lf 134702925594632) (lf 14027399365) (lf 14027399365)) (node (lf 1153054011731837136) (lf 1071938082556903444) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 810733703893778460))) (node (node (node (lf 9740205138888510980100) (lf 123154631229524) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446957) (lf 1035927976699134006) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973385285) (lf 720652908340805640) (lf 5973385285) (lf 5973385285)) (node (lf 3178765) (lf 7231889373497756303386) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 105563317436480) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 8412679173491640680512) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 5905973256) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 104459510726694) (lf 3391803) (lf 3391803))) (node (node (lf 6862900449933387776138) (lf 864776895462899740) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042021443) (lf 1008926169741606996) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407411962059) (lf 765688908372852748) (lf 131407411962059) (lf 131407411962059)) (lf 3408241)) (node (node (lf 6644097059) (lf 8855419034664868462636) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921925) (lf 134700106825748) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 7674728321559367811092) (lf 2040053) (lf 2040053)) (lf 963864884028997643)))) (node (node (node (node (lf 286731) (lf 1026922976333217803) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 1080962874132234292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 134700912115744) (lf 16040714443) (lf 16040714443)) (node (lf 25233924184) (lf 82466593603606) (lf 25233924184) (lf 25233924184))) (node (node (lf 6346382602072256233604) (lf 1117015860944044039) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 900822185693216826) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 693636807732150280) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162395) (lf 8781587012478017601562) (lf 3162395) (lf 3162395))) (node (node (lf 10182836931262867980292) (lf 131951596798028) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738356211759) (lf 1053952271081701448) (lf 35738356211759) (lf 35738356211759)) (node (lf 55531981545509) (lf 5903624713299868942348) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227975) (lf 891806190613872682) (lf 3227975) (lf 3227975))) (node (node (lf 846764701413179532) (lf 8486466129995403804700) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 56630687883331) (lf 8412724221582542372950) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856897071) (lf 5682272796012252938260) (lf 62129856897071) (lf 62129856897071)) (lf 3416479))) (node (node (node (lf 1597579) (lf 1026930675263766600) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 8634058110177997701172) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353737) (lf 134703462531110) (lf 132506252353737) (lf 132506252353737)) (node (lf 140753999085758) (lf 909809593067372566) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1695889) (lf 837764098891923500) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 1116994970223018042) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 745557) (lf 909811792090447880) (lf 745557) (lf 745557)) (node (lf 3227943) (lf 7453376406470775062560) (lf 3227943) (lf 3227943))) (node (node (lf 10256777044238822162438) (lf 1117010365533585494) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028272) (lf 128649974677580) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526599) (lf 7453160222693544607756) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211609) (lf 1071967769371164720) (lf 3211609) (lf 3211609))) (node (node (lf 1302679) (lf 837764094328520748) (lf 1302679) (lf 1302679)) (node (lf 40136939708425) (lf 8855491120846208843872) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 7453178241490100633620) (lf 16040943791) (lf 16040943791)) (lf 10201653324))) (node (node (node (lf 10000375941) (lf 131950455947340) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 8855337975369133785142) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 1103496271069052996) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 84665616859162) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 100065759363126) (lf 2214731785) (lf 2214731785)) (node (lf 1116998272919437464) (lf 1035933474257207360) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1843359) (lf 111055640772616) (lf 1843359) (lf 1843359)) (node (lf 3244337) (lf 936859778536783908) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1080987063388209228) (lf 13624713411) (lf 13624713411)) (node (lf 2040009) (lf 76969035464716) (lf 2040009) (lf 2040009)) (node (lf 3408231) (lf 936856480538820676) (lf 3408231) (lf 3408231))) (node (node (lf 123705863938193) (lf 981879282807242796) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829174300739) (lf 134704133701640) (lf 58829174300739) (lf 58829174300739)) (node (lf 1666396739890462770) (lf 765693303735009300) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 85770967351324))) (node (node (node (lf 221195) (lf 126450682986507) (lf 221195) (lf 221195)) (node (lf 11216124826914795126800) (lf 8043744286519220420662) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544182333624451366932) (lf 882782497342062600) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293453) (lf 8781415875692177211418) (lf 3293453) (lf 3293453))) (node (node (lf 5570256915) (lf 1026926278358106176) (lf 5570256915) (lf 5570256915)) (node (lf 855787295844155546) (lf 8486484164185122619456) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140752589553824) (lf 104459510726664) (lf 140752589553824) (lf 140752589553824)) (node (lf 3244351) (lf 936857579513495590) (lf 3244351) (lf 3244351))) (node (node (lf 18143888236565) (lf 963856087936237596) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 1080983764853276756) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071986469458690218) (lf 909804095509233676) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3539313)) (node (node (lf 29140078338083) (lf 8855446056262632734764) (lf 29140078338083) (lf 29140078338083)) (node (lf 42336231399437) (lf 134700241125398) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 891794095985967124) (lf 8121147495) (lf 8121147495)) (lf 1116987274648551468)))) (node (node (node (node (lf 548899) (lf 105558217064459) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 1026919677798547508) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 1103489671583268896) (lf 1712209) (lf 1712209)) (node (lf 2007277) (lf 909809593067290646) (lf 2007277) (lf 2007277))) (node (node (lf 774704907278172292) (lf 1080989262411497483) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 169328347856932) (lf 102260219150394) (lf 169328347856932) (lf 169328347856932)) (node (lf 12691792317210438565960) (lf 882787994900283400) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293467) (lf 891800691847512096) (lf 3293467) (lf 3293467))) (node (node (lf 99516339658901) (lf 123155503644756) (lf 99516339658901) (lf 99516339658901)) (node (lf 11732417495893935505438) (lf 8634040106774604464200) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 195719848296484) (lf 666609713886167052) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408201) (lf 891817184522125360) (lf 3408201) (lf 3408201))) (node (node (lf 4228128799) (lf 8412697168098940895260) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 8412724223781565628506) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503521126143666798638) (lf 675621311187435540) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 9060319243))) (node (node (node (lf 7158066364012550996100) (lf 9328820300) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351106279510458380) (lf 8043618185729653817398) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1008921229322158224) (lf 134703328297008) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105537) (lf 7453340372176197894166) (lf 2105537) (lf 2105537))) (node (node (lf 1302663) (lf 963864888458526764) (lf 1302663) (lf 1302663)) (node (lf 1499317) (lf 9150566947541339553850) (lf 1499317) (lf 1499317)) (node (lf 794701) (lf 882793492458504200) (lf 794701) (lf 794701)) (node (lf 3162411) (lf 5905891364) (lf 3162411) (lf 3162411))) (node (node (lf 100615985504407) (lf 1053965468308422752) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953575585) (lf 1008923970718318668) (lf 12953575585) (lf 12953575585)) (node (lf 16711999717) (lf 693631310979350540) (lf 16711999717) (lf 16711999717)) (node (lf 3178845) (lf 7305793463174249873470) (lf 3178845) (lf 3178845))) (node (node (lf 10625612834976808796176) (lf 8043645201829859950636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852101) (lf 134700106678280) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974385) (lf 720657306790133780) (lf 1974385) (lf 1974385)) (lf 119856969080922))) (node (node (node (lf 73735) (lf 117653516222471) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 1008906378532192310) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 134703462678598) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 765696601867206682) (lf 3514795) (lf 3514795))) (node (node (lf 5436088337) (lf 102264782553146) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371814629418) (lf 981890277923520576) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794207) (lf 891806189405683720) (lf 1794207) (lf 1794207)) (node (lf 3391797) (lf 93464394285094) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957988797898440714) (lf 8486313007608072929308) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14161600707) (lf 1117019159478976588) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 891789696731234316) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 936857580050448454) (lf 3441003) (lf 3441003))) (node (node (lf 8264866511433774596240) (lf 1053936877918912556) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 99740291233317385855918090) (lf 1103466580496564236) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007219) (lf 909808493555744788) (lf 2007219) (lf 2007219)) (lf 963856091493089308))) (node (node (node (lf 1269899) (lf 136348502523988) (lf 1269899) (lf 1269899)) (node (lf 3959857203) (lf 8265123229802647207990) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788998) (lf 76971719622664) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260687) (lf 84668301312026) (lf 3260687) (lf 3260687))) (node (node (lf 10403111059) (lf 109961363947592) (lf 10403111059) (lf 10403111059)) (node (lf 12685107381) (lf 8486511185782886891584) (lf 12685107381) (lf 12685107381)) (node (lf 6913024067) (lf 107758045659144) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 114355115524134) (lf 3375425) (lf 3375425))) (node (node (lf 18143888187405) (lf 1053928081825824796) (lf 18143888187405) (lf 18143888187405)) (node (lf 109964384813188) (lf 1053965465221333076) (lf 109964384813188) (lf 109964384813188)) (node (lf 16175177963) (lf 7305766414088694906892) (lf 16175177963) (lf 16175177963)) (lf 3473779)) (node (node (lf 55528894275589) (lf 8043600170231632674868) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436465227) (lf 1103496267982045206) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 8781587009179482718228) (lf 7986798647) (lf 7986798647)) (lf 98961684070411)))) (node (node (node (node (lf 1204357) (lf 963875879145439243) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 1116991671688134708) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418185) (lf 134702925594660) (lf 62127843418185) (lf 62127843418185)) (node (lf 2105591) (lf 765694403246637078) (lf 2105591) (lf 2105591))) (node (node (lf 385055) (lf 1117021359509012586) (lf 385055) (lf 385055)) (node (lf 12148170901) (lf 1026922976333365306) (lf 12148170901) (lf 12148170901)) (node (lf 6107586635) (lf 82469277843464) (lf 6107586635) (lf 6107586635)) (node (lf 3277089) (lf 7453250305681208459296) (lf 3277089) (lf 3277089))) (node (node (lf 810731505810817156) (lf 131951596798036) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575583) (lf 8634085142770878251080) (lf 12953575583) (lf 12953575583)) (node (lf 61029808365607) (lf 7453151215494289850380) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 909834881834975280) (lf 3244363) (lf 3244363))) (node (node (lf 10805829787) (lf 8634103132980131954716) (lf 10805829787) (lf 10805829787)) (node (lf 127008023044291) (lf 8855464095949909688410) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194347) (lf 675621313871790100) (lf 16175194347) (lf 16175194347)) (lf 94568200896523))) (node (node (node (lf 2483101701) (lf 123154362794060) (lf 2483101701) (lf 2483101701)) (node (lf 129754989961386) (lf 7896071254737473241142) (lf 129754989961386) (lf 129754989961386)) (node (lf 1080987069898621072) (lf 134706147213360) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17248952513) (lf 7674737329858134196246) (lf 17248952513) (lf 17248952513))) (node (node (lf 1695903) (lf 1080958478770372652) (lf 1695903) (lf 1695903)) (node (lf 1499289) (lf 8634103149472806371386) (lf 1499289) (lf 1499289)) (node (lf 630813) (lf 3221520392) (lf 630813) (lf 630813)) (node (lf 3309867) (lf 5905973284) (lf 3309867) (lf 3309867))) (node (node (lf 7895918115861830975622) (lf 1080989265095950436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4765294659) (lf 1026940568519524428) (lf 4765294659) (lf 4765294659)) (node (lf 2040039) (lf 7305604284502109274124) (lf 2040039) (lf 2040039)) (node (lf 3514795) (lf 7674737351848366751806) (lf 3514795) (lf 3514795))) (node (node (lf 88521357631641) (lf 94563637755948) (lf 88521357631641) (lf 88521357631641)) (node (lf 12101460473106039095364) (lf 16441966600) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 202317723467824) (lf 720657310145576980) (lf 202317723467824) (lf 202317723467824)) (lf 128653062103146))) (node (node (node (lf 1237127) (lf 119852807913483) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 963870381587464246) (lf 12819226795) (lf 12819226795)) (node (lf 981902380672499858) (lf 134706147213400) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3227913) (lf 936833390257422362) (lf 3227913) (lf 3227913))) (node (node (lf 14027071633) (lf 1008908581313708090) (lf 14027071633) (lf 14027071633)) (node (lf 105016045559979) (lf 1053947873035190336) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843297) (lf 107756703318024) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 114354578391078) (lf 3359031) (lf 3359031))) (node (node (lf 102814874558611) (lf 8264961085922410414108) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 1035945568885194836) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 765688905688498188) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3285391)) (node (node (lf 8265006124671490523280) (lf 8265105209906579554348) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 981897982089117834) (lf 1103492968776024076) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 7453340371076686266388) (lf 1859795) (lf 1859795)) (lf 94567060308012))) (node (node (node (lf 42334217707533) (lf 1117010364661170262) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691405331) (lf 9150566945342316298294) (lf 3691405331) (lf 3691405331)) (node (lf 14430036119) (lf 765693303332175880) (lf 14430036119) (lf 14430036119)) (node (lf 3227925) (lf 882790195266093082) (lf 3227925) (lf 3227925))) (node (node (lf 14161240211) (lf 1117002668952191048) (lf 14161240211) (lf 14161240211)) (node (lf 12953559213) (lf 981894675969966152) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 108857557303304) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 936842186350526506) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 981870486714220572) (lf 86322065875085) (lf 86322065875085)) (node (lf 125357748953220) (lf 1080989262411497556) (lf 125357748953220) (lf 125357748953220)) (node (lf 16175177901) (lf 7453376395475658784780) (lf 16175177901) (lf 16175177901)) (lf 3408249)) (node (node (lf 56628540203047) (lf 7896107282434980642868) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731147) (lf 134700509478938) (lf 7449731147) (lf 7449731147)) (node (lf 2023655) (lf 7305604289999667413014) (lf 2023655) (lf 2023655)) (lf 1116991672695062580))))) (node (node (node (node (node (lf 548869) (lf 102259682131979) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 981883680853688372) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 1103492969715548186) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161176) (lf 7453205264187376533526) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81000834017453136196747268) (lf 1026943869403299936) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12282388643) (lf 864793388137316410) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 936830091722391560) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 909811793030365210) (lf 3277079) (lf 3277079))) (node (node (lf 29139004465157) (lf 125354526933068) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564735) (lf 981894675970031688) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 130849266401288) (lf 15772442787) (lf 15772442787)) (node (lf 3342661) (lf 882798991359115306) (lf 3342661) (lf 3342661))) (node (node (lf 846764701413228692) (lf 8043744272225569259548) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 56630151028807) (lf 8265123247394833252438) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856929871) (lf 909804096448970764) (lf 62129856929871) (lf 62129856929871)) (lf 3539321))) (node (node (node (lf 1597575) (lf 109956800512011) (lf 1597575) (lf 1597575)) (node (lf 8633913991695816810634) (lf 9150548929844295155764) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 101553901283135817486237712) (lf 16442064934) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577847487) (lf 8781415873493153955862) (lf 16577847487) (lf 16577847487))) (node (node (lf 1187975) (lf 1035913686403563548) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 1026922976333430842) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698504347) (lf 84665616777224) (lf 14698504347) (lf 14698504347)) (node (lf 3309861) (lf 7453340377673756033056) (lf 3309861) (lf 3309861))) (node (node (lf 47832447049751) (lf 1035945572240769110) (lf 47832447049751) (lf 47832447049751)) (node (lf 7084410014100092207262) (lf 123151745450060) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007367) (lf 6272568601973985820684) (lf 15504007367) (lf 15504007367)) (node (lf 3490133) (lf 108857557303344) (lf 3490133) (lf 3490133))) (node (node (lf 12819095707) (lf 8043600165833586163756) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 8634103170363527299168) (lf 1646665) (lf 1646665)) (node (lf 16175194287) (lf 693635709696950292) (lf 16175194287) (lf 16175194287)) (lf 105563317338123))) (node (node (node (lf 2483200005) (lf 126452897726540) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 900819986669961270) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1103512763341062206) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 7305631313796454940698) (lf 3227907) (lf 3227907))) (node (node (lf 2214731789) (lf 1008905282778824756) (lf 2214731789) (lf 2214731789)) (node (lf 1581209) (lf 105558754033728) (lf 1581209) (lf 1581209)) (node (lf 1843415) (lf 3221536776) (lf 1843415) (lf 1843415)) (node (lf 3522861) (lf 107758045659172) (lf 3522861) (lf 3522861))) (node (node (lf 10805780631) (lf 8412490002516081475612) (lf 10805780631) (lf 10805780631)) (node (lf 6644392003) (lf 1026943867054456908) (lf 6644392003) (lf 6644392003)) (node (lf 1876169) (lf 7305631306099873546252) (lf 1876169) (lf 1876169)) (node (lf 3457381) (lf 7674737355146901635140) (lf 3457381) (lf 3457381))) (node (node (lf 106113677893785) (lf 1053936877918847020) (lf 106113677893785) (lf 106113677893785)) (node (lf 114362699792580) (lf 134703328296968) (lf 114362699792580) (lf 114362699792580)) (node (lf 974947) (lf 909808493555662868) (lf 974947) (lf 974947)) (lf 837755301658050588))) (node (node (node (lf 1188989884648439812) (lf 125353386082388) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 62125695672337) (lf 1053942375477051446) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973385237) (lf 76968364179464) (lf 5973385237) (lf 5973385237)) (node (lf 3195149) (lf 7453250302382673575962) (lf 3195149) (lf 3195149))) (node (node (lf 5570207763) (lf 105563317502016) (lf 5570207763) (lf 5570207763)) (node (lf 105015911211163) (lf 8486466149786613104704) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401054597152) (lf 130849266073608) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440955) (lf 891820483057057830) (lf 3440955) (lf 3440955))) (node (node (lf 8043492070650799079562) (lf 864776895999770652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 1026940568519524436) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411962027) (lf 8781415867995595816972) (lf 131407411962027) (lf 131407411962027)) (lf 3441009)) (node (node (lf 12013887651) (lf 9150566939844758159404) (lf 12013887651) (lf 12013887651)) (node (lf 5436448843) (lf 134700106907668) (lf 5436448843) (lf 5436448843)) (node (lf 2007269) (lf 882786896731209748) (lf 2007269) (lf 2007269)) (lf 1008900880973791243)))) (node (node (node (node (lf 548875) (lf 1053944574500093963) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 963869282075836468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695943) (lf 134700912132128) (lf 1695943) (lf 1695943)) (node (lf 2105589) (lf 909809593067274262) (lf 2105589) (lf 2105589))) (node (node (lf 702640716170477700) (lf 1117015861950873696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 6863008549520194945170) (lf 8265042167208377647162) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769429) (lf 82465788182536) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 1071941381092212762) (lf 3195163) (lf 3195163))) (node (node (lf 10182981046450943836164) (lf 136349643374668) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356211743) (lf 1080973869248577608) (lf 35738356211743) (lf 35738356211743)) (node (lf 195719848542276) (lf 666609713080860684) (lf 195719848542276) (lf 195719848542276)) (node (lf 3260743) (lf 7674755355251759988778) (lf 3260743) (lf 3260743))) (node (node (lf 1302559) (lf 8855401011470265925660) (lf 1302559) (lf 1302559)) (node (lf 56630687948871) (lf 8486511197877514797142) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076833871) (lf 675621310382129172) (lf 61030076833871) (lf 61030076833871)) (lf 3383707))) (node (node (node (lf 1335443) (lf 5637767175) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 8855419039062914973748) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085524113) (lf 16442392614) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105593) (lf 936831191234248726) (lf 2105593) (lf 2105593))) (node (node (lf 1302667) (lf 900814493675225132) (lf 1302667) (lf 1302667)) (node (lf 11437512780695877238806) (lf 8265123232001670463546) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 745549) (lf 936833390257324040) (lf 745549) (lf 745549)) (node (lf 3260711) (lf 891800693055733792) (lf 3260711) (lf 3260711))) (node (node (lf 10256777044239291965446) (lf 1026940572009267290) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 175926223028256) (lf 131948912214092) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726941383) (lf 7674521151578461880332) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227993) (lf 114355115524144) (lf 3227993) (lf 3227993))) (node (node (lf 1564831) (lf 8043618180232095678508) (lf 1564831) (lf 1564831)) (node (lf 48933703852103) (lf 9150639026026098540640) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911055) (lf 7674539170375017906196) (lf 16040911055) (lf 16040911055)) (lf 10201653332))) (node (node (node (lf 13221601413) (lf 131948912148491) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 9150485880549023481910) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 134703328460868) (lf 6107586579) (lf 6107586579)) (node (lf 3326211) (lf 882790193923653658) (lf 3326211) (lf 3326211))) (node (node (lf 3288473609) (lf 963870386016665654) (lf 3288473609) (lf 3288473609)) (node (lf 1531963) (lf 1053947873035124800) (lf 1531963) (lf 1531963)) (node (lf 14698602703) (lf 5905891336) (lf 14698602703) (lf 14698602703)) (node (lf 3260721) (lf 111056580591652) (lf 3260721) (lf 3260721))) (node (node (lf 50031738740763) (lf 810733699934355484) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 1117015860944044108) (lf 14161584323) (lf 14161584323)) (node (lf 1117024664420122824) (lf 909804095509135372) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3457383) (lf 1071964470836396100) (lf 3457383) (lf 3457383))) (node (node (lf 123708011454621) (lf 1008900880974118956) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979639883) (lf 16442392584) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 7453250299084138692628) (lf 2023669) (lf 2023669)) (lf 85767544340491))) (node (node (node (lf 352267) (lf 128651921014868) (lf 352267) (lf 352267)) (node (lf 11216124835161333678096) (lf 8265105215404137693238) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1761367) (lf 891789696731021320) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 882790193923751962) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 1035933477612863552) (lf 10134659219) (lf 10134659219)) (node (lf 846779546229620890) (lf 8634058116775067467840) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6913040483) (lf 891820483057057800) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 108857557303334) (lf 3277119) (lf 3277119))) (node (node (lf 18143888236557) (lf 981870486714155036) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021381) (lf 1117012562409111636) (lf 55531042021381) (lf 55531042021381)) (node (lf 1071986469458493610) (lf 936825693676109836) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359091)) (node (node (lf 55528894275619) (lf 9150593961442522431532) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436448837) (lf 1103486372377247766) (lf 5436448837) (lf 5436448837)) (node (lf 8121147479) (lf 7674755343157132083220) (lf 8121147479) (lf 8121147479)) (lf 98965106819124)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176651328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 1035926877187506228) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535523156041) (lf 1103490771094913056) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007229) (lf 936831191234166806) (lf 2007229) (lf 2007229))) (node (node (lf 253969) (lf 1117018060974129252) (lf 253969) (lf 253969)) (node (lf 169328347856916) (lf 963872580610654266) (lf 169328347856916) (lf 169328347856916)) (node (lf 12691900403601495457864) (lf 891795194289242120) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3178785) (lf 909815090625429536) (lf 3178785) (lf 3178785))) (node (node (lf 99516339626117) (lf 125354526933076) (lf 99516339626117) (lf 99516339626117)) (node (lf 11732412989545260630046) (lf 8855401035659521736776) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15906676933) (lf 7010429357724455305228) (lf 15906676933) (lf 15906676933)) (node (lf 3457353) (lf 909831583300042800) (lf 3457353) (lf 3457353))) (node (node (lf 2080595991) (lf 8412724189696705167388) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 8634085152666482901082) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503521126143398363182) (lf 7231799298206673846292) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 136348502523915))) (node (node (node (lf 1089541) (lf 119852807847947) (lf 1089541) (lf 1089541)) (node (lf 1351104630041640972) (lf 7379562420672666271798) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080978823360086160) (lf 134703462531120) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17249018097) (lf 855766398478565398) (lf 17249018097) (lf 17249018097))) (node (node (lf 1433735) (lf 981879286968041516) (lf 1433735) (lf 1433735)) (node (lf 12282405017) (lf 8412724206189379584058) (lf 12282405017) (lf 12282405017)) (node (lf 794653) (lf 891800691847462920) (lf 794653) (lf 794653)) (node (lf 3195179) (lf 909820588183601188) (lf 3195179) (lf 3195179))) (node (node (lf 118208171548823) (lf 1080987066072694880) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559201) (lf 1035945568885194828) (lf 12953559201) (lf 12953559201)) (node (lf 15504023753) (lf 6272586616372495335436) (lf 15504023753) (lf 15504023753)) (node (lf 3277149) (lf 7453367415764194721854) (lf 3277149) (lf 3277149))) (node (node (lf 10625756950164884652048) (lf 900814489111822380) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120437257) (lf 134700240912392) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856716849) (lf 7231844334202947633172) (lf 62129856716849) (lf 62129856716849)) (lf 123155503964256))) (node (node (node (lf 188423) (lf 117656804573268) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 1026920777310109750) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 1103496271471706186) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 84665616875546) (lf 3547567) (lf 3547567))) (node (node (lf 5436219409) (lf 102264782618682) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629402) (lf 1008911876090396736) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1761487) (lf 909820588183601160) (lf 1761487) (lf 1761487)) (node (lf 3424565) (lf 1071950177184858150) (lf 3424565) (lf 3424565))) (node (node (lf 85232590957989897410068490) (lf 819740899189112860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 981902372551442516) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 909804095509151756) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457387) (lf 1071965570348023878) (lf 3457387) (lf 3457387))) (node (node (lf 8265006124671624773784) (lf 1080958476085788716) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 99740291233317385788735498) (lf 1103469879031496716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 936830091722620948) (lf 2023651) (lf 2023651)) (lf 981870486713761803))) (node (node (node (lf 1400971) (lf 136347495596043) (lf 1400971) (lf 1400971)) (node (lf 3557187603) (lf 8412697182392592056374) (lf 3557187603) (lf 3557187603)) (node (lf 103367511405016791359471638) (lf 1071933684510195720) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293455) (lf 1071941381091885082) (lf 3293455) (lf 3293455))) (node (node (lf 12013723795) (lf 109961364013128) (lf 12013723795) (lf 12013723795)) (node (lf 12685107373) (lf 8855446067257749012544) (lf 12685107373) (lf 12685107373)) (node (lf 7181459523) (lf 1071964470836232200) (lf 7181459523) (lf 7181459523)) (node (lf 3408193) (lf 130849266401318) (lf 3408193) (lf 3408193))) (node (node (lf 2214830101) (lf 1080949679992700956) (lf 2214830101) (lf 2214830101)) (node (lf 1026930679425286276) (lf 1080987063388209236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726117) (lf 7453340366678639755276) (lf 15906726117) (lf 15906726117)) (lf 3539315)) (node (node (lf 10773132750418740527108) (lf 864790090139303988) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436465223) (lf 134700241453078) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 693636808537489430) (lf 7986667575) (lf 7986667575)) (lf 963869285364187188)))) (node (node (node (node (lf 1335429) (lf 1116998269764829248) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 8043744285419708792884) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192781) (lf 134703328296996) (lf 62128917192781) (lf 62128917192781)) (node (lf 2105583) (lf 7231889371298733047830) (lf 2105583) (lf 2105583))) (node (node (lf 647199) (lf 900805697582202908) (lf 647199) (lf 647199)) (node (lf 12685058197) (lf 1053944574500241466) (lf 12685058197) (lf 12685058197)) (node (lf 6107586587) (lf 1071939182068416520) (lf 6107586587) (lf 6107586587)) (node (lf 3326241) (lf 891800691847594016) (lf 3326241) (lf 3326241))) (node (node (lf 810733704834072708) (lf 136349643374676) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819325111) (lf 9150593976835685220424) (lf 12819325111) (lf 12819325111)) (node (lf 61029808136231) (lf 7674512144379207122956) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260747) (lf 936856480001851440) (lf 3260747) (lf 3260747))) (node (node (lf 10805829783) (lf 810742496564248620) (lf 10805829783) (lf 10805829783)) (node (lf 7896134315035445444742) (lf 9150612001129799385178) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192090831) (lf 8781325800401094754324) (lf 132507192090831) (lf 132507192090831)) (lf 98966248153140))) (node (node (node (lf 4630585349) (lf 123151745384459) (lf 4630585349) (lf 4630585349)) (node (lf 129753983303820) (lf 8043645207327418089526) (lf 129753983303820) (lf 129753983303820)) (node (lf 1728595) (lf 1103489673596534846) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 891795195497594902) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695919) (lf 1116987275789402156) (lf 1695919) (lf 1695919)) (node (lf 2039991) (lf 900825484228100160) (lf 2039991) (lf 2039991)) (node (lf 12839366270349736509468) (lf 107756703219720) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3326251) (lf 909831583300042788) (lf 3326251) (lf 3326251))) (node (node (lf 7896026205551489900678) (lf 1117019161626607718) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 5033730115) (lf 1035947767908483148) (lf 5033730115) (lf 5033730115)) (node (lf 1892553) (lf 7453178237092054122508) (lf 1892553) (lf 1892553)) (node (lf 3539297) (lf 891817185730150462) (lf 3539297) (lf 3539297))) (node (node (lf 106113677910173) (lf 963864884029259820) (lf 106113677910173) (lf 106113677910173)) (node (lf 114912455614661) (lf 16441982984) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194321) (lf 8781370836397368541204) (lf 16175194321) (lf 16175194321)) (lf 131951596986480))) (node (node (node (lf 1630343) (lf 119856096297044) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 981884780365381686) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 666609712007053320) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260681) (lf 84668301230106) (lf 3260681) (lf 3260681))) (node (node (lf 114359947894924) (lf 1026922979823222842) (lf 114359947894924) (lf 114359947894924)) (node (lf 105016045559963) (lf 1080969471202066496) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288977) (lf 108856349163528) (lf 6510288977) (lf 6510288977)) (node (lf 3408183) (lf 5905973286) (lf 3408183) (lf 3408183))) (node (node (lf 120407060603027) (lf 837755297698627612) (lf 120407060603027) (lf 120407060603027)) (node (lf 42336097181763) (lf 1053959967663112276) (lf 42336097181763) (lf 42336097181763)) (node (lf 13355938164155175485482) (lf 7305676342096147333132) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3309935)) (node (node (lf 2617548835) (lf 8265123224305089069100) (lf 2617548835) (lf 2617548835)) (node (lf 1053955576127045770) (lf 134699570364428) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1859763) (lf 855765298966937620) (lf 1859763) (lf 1859763)) (lf 94563100622859))) (node (node (node (lf 80999653353768227677749252) (lf 1008926172627337306) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550840499) (lf 8412724203990356328502) (lf 12550840499) (lf 12550840499)) (node (lf 1108003719927611542) (lf 81367081844744) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277077) (lf 8781532969282489057306) (lf 3277077) (lf 3277077))) (node (node (lf 7748434236364146507923) (lf 10201235532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559197) (lf 1008916274136842312) (lf 12953559197) (lf 12953559197)) (node (lf 15772475619) (lf 936859778536783880) (lf 15772475619) (lf 15772475619)) (node (lf 3457347) (lf 93464394334250) (lf 3457347) (lf 3457347))) (node (node (lf 88521223348365) (lf 1008892084881096732) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 1117018059967332436) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 7674737324360576057356) (lf 15906676909) (lf 15906676909)) (lf 3424633)) (node (node (lf 10846928735012479320070) (lf 8265042163909842763828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731143) (lf 134700509560858) (lf 7449731143) (lf 7449731143)) (node (lf 2023639) (lf 7453178242589612261398) (lf 2023639) (lf 2023639)) (lf 100064618446902))))))
set_option maxRecDepth 524288 in
private def p25105 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c39c865d0dd619b403f816b02de05cc74b8dc702923f8c19481d709d63bcc77883bb00c53f8e12683149e770a9c83d8dfe8d0b0d7c7f1835f00da066479d8edb1da6333470a8d57049a0b4402a822f04221ae43bc868520513cee0cc806d00b2095c79d8ce11df638b46b682d103c603a4062803904261ae435b87790f16191c34286ad0ce2005c09882050146420619d838b08de146c1f9907d9e460e9602f83a49e77095c02c806d1e763d0616881e304261ae43bc86ad1f653cee12b8199070341f4710435f9dc63c5c73c8f0119d638d46bb8059049601b40f180cf032e03a401c822f041e3fec35c86b70d7a146c3bc878b0e72191c32e86710d9619b400b8065014609b4041835f07023cde20c8f371e763dbc7a04fe39cb639c469f8e6700b2095c035822f1fc541fe8138212a0fb335c0678fc0a04f409c349507b80da016412b82a71c5a32647108d2d019e0b440f1803904261ae4819c7790cba0182358d0330d6141e612b819905a23ecc376c3170d5a1de4376507783363f0283ac66520e71e24346507180d60324119804300fd407600b901d0d6141be0cf80c081ff04cc07f500da01a084a7b4c0771ed1080602c82008ceb19d4051506d880a0302835c03106f519fe3ae867ea0d301bc80150678e1219623b6c76d0dfa1bec198506582d6074a831c5b5086d41861e28436a0bf14843b8874ca0bb05ac047505b800a01824cdc99b014541661288fb28e171c2c38dc78b0e3519be02a80a30cde1e2432c8065000a3ed27f2c0a31fca04aa1f1c07907c50f8603c840b07c1415e1538fc0a0ab0a9c8015053842600440a850518072020a827d0050d7141361fa805506860ec41c9504b80aa04aa823c04d208d41260a884b102ad411e05480af011d41168028720a08719bc0514fb59f6a08023b8c78d0ee2173281ec0552079410680286cca07f0154034503d807a018281dc0cd04963f0602a8ff10e721ac40ff8011000a3f027f8c0550cc21a247f8499b9336080a377c75d0ddd3f160518fc5037540e67f386909f8f005c0518fc70c8940de39c86bca06b066403690348e0b1de4382500f81de403a389c6f30e2540d618981510de31bc4819c7390d2940c633880a29f93028c7e48150a05f401c0da502d80aa031403f806320574014334502981d204a2106c06f04191b963c686e4a04f1d7435d502580fe408e35e87390cd940863bf86f8a03f1af400b901d8e72192a7d8c75b0b311c9e0518fb100c5195632a8726a0370f0c21b477f8f021dfa33bc6770145406613a82968d931ad4364826a9fc7078c7f18fb2a02f3e9c14a501584ea0a523b4c0d90ed1404e33d878b0cb51b8e13a82d70dc61e3c3bd8608a023101c060500f80ba06ac158813aa00309d4800500d81463f1c35b500b8f121ad2804c7790d59401e34d90058ef219727dcc0591f71400e02b80a31fca04c2800c2951f460b5a7ffcfa70c113ff635b8feb04d93ee601d80609f533ea430446678f16199a048c07301211d062e68fb90e813fee037805903c63fdc7f1c20f0d563f863c586b693373f8c356409181b602424aac0591fed252603c83e08c9b25244aa81f31335190e35486b10c86193432c87111fc119ce33980a29fc33f84032470d8ef21c327fcc6b10e721c427fbc1e304013fd61078ff3845602427f8c061000604a27f7c07f04d63fb63338feb8f161b2a7f4c079080203027f3c7790d093f963428fe38ef219ca368c64d0da13f8600383929fbf01cc048476980e605fc3b44fdd8f121a027edc057007a03347ecc0611faf028c7d8cfb10cb13f563ae86929fa70efc1bb4fd180e6023a7decfbd0d513f3e0cb81289f9b1e243544fcb8f161a3a384c7890e113f263478fc78f1619c234bc697036d3f167d886969f8703bc09d46878d0e1d743574fc1825201847dfc6811f7b1e2432c4fbb8f1619ea7dcc78f0edd3de603c8f789f6f193435847538f1a1d4a7dac6b10146193433b416980ea05a27d9c1e303fd05a607a81689f631e243374769809a0232329c6530ed11b8603a81688b4718c42d1862c8caf195c3704fa39f461b8a32ac6550f093ebe2f686069f373e6c3714fad84ea3eae3058fa9852e3e9e3be86d58f1a1b52328c77f0ca21be419644758be60e2423a46f5865e0ab437a86dd8f1e1b727d2c1b3065d1b5e36b832f0ca21be27d1c78f0da53e8613982969f3f121c1c48f5693d327a425989d08ee71dcc2e64f9d8bf218b27cdc78f0ef53e660e784ec8e531e3c3944f9785d60bb414582248a1300bc01885089f2b07a412f82248e030974111444f8886113c21ec371002e1c043c48640886710cc056843c9f27007401883749af735ec1198f209f2311f423c80fe9ee70d4c7b94f8f80f210241a983e29f1b1aa4364c7890d913e2e17b82ee9f1302a405684db0bfe11fa7c3c40f035a11f426d4f858c6a0bf430d4f838eba1a1a7c0c3a11eff149c29585e29efb02cc05c80349ef7017c204839e9ef3102c1f14f77882603020eec4050346136a0ebc1dd0152075a7bac4eb080a10ea7b9c07908120f727b8c4e90c353db603c834d1ed93dbe201805f077e0d2c1d04f6d88020f727b5c2ff0c353da612f82269ecf18242888f658efa1d0e3c687429ec710ac21780c09ec317c43054f5f84ca16f27aec27906120b527adc3890779) (q (ReplayFast.packedGroup 6 0x11463ae84508e071d74398469d8eba1a72322c78b0c891c063c587028d431e2c35045cd8eee173237fc7750b991b263b785cc897f1cd425f464f8e6e12fa228c72508a10d2637f8348802f193c00b464b8c96005a324c649002d191e32380168c8b191400b46418c82005a030c0cd00aa018235ec2d10332094c18946b780b2416235ac0e900ae3f3a356c0771f291a5603b87008d1b03747ba43dd80f20f7204ac07301290a862f482a087bf01e41ef422980ee08a2111c0770445089603b8224844f01dc11343a180be0e8209dc05d027504fe02e813e828301740a0408d80e60232049c073012504f602e813c8a33179c28c416780ea059a0b2c07502c90e8e02f83a2873f017c1cf467b828a403a338c3531ef50d7e0bf808e862318cc30d406984c24042032c06900ca3b8c78b83111d4e39e4675835f204a377232ec6c9041d0d7e069819101ca05b401d8fb90cb619743c587790cf61a6c08784b3036d0c460a18ddd1cf233ac78b80cf1e02078c036824b1f7219643c486b50702083a032c06900ba0c440328e711db63bec6b6806d0332095c16881e304261af439c86951fe6028c7508dbb1baa05147f140a380ba067c0514065849a01941af8e5b1a7e399c724806b045e078c7f8435f83320d7c02c867119ae358474e80cf00720cac0b78061a05e0182338c06d049a0b440f182130d721de432e8671019e016481e80610072353a338c24d19723fac638435f80da09347698ccd1d2e355c16880cf02de00e4117835e80cb01947338d611da6335c0a18dcf02e6033c0cc806d0076039434640658286093403780651b5a396c6568d3f03c608bc107838b8d721de432e86a880cb050c0cf824d00ba066416886c500ca028e0a3813a80cb093403782d103c6084c35b878b0ce21ae43bc86ad0cba191c02c81990062038479b8ef3019e028c7fb83f30a3637a40b9803b002e01941c583a7074235f26f4c51b07e6347401c801700ca0e2c1d383a11bd13bce642817318e11b160378d571b8e08bc07281730422409c0a84143833e01740a18fc2862301a41888e711db63bec036819905a2095c0f182130d7a1ce434a86c51d4236ec6ea81451b763bcc6ea4dbb80da03940b681508d8b01740cf8147027600740709028862301a41888e671da6335c0cc86c51d3a0cac6dd8dcf204b05147794ff58a0a00d2779c0ef1d0301747f14dbb819e05b48178fb88d8b051c0cf8ed300ba04ec00e808f033e017409d80ef1b9e05ac070803b019e0664036868d9f72196432d87890f161a3433d8153070712b408743158ed61b12188c06906220c547408383195a3bcc0a28dac8707078c037824d00ba0b441c182130d6e1e2c375814505a206641268dba9d0309346668e5b1d2e033c0cc82d106561a3c0a28dc6862b017418a81e31d0232b47248ef31b5a03bc09d80a9009a0cac0ca80cf00de0934039904702d640943c586b71fe9409634c81b49f6701347e84ef3819e078c037824d1f7219643c486b5041e3ab61168e509d0301741c18e8101de3f8a1c1c24d00de078c16882130d6e1e2c33886b90ef21ab432e8647033201640728f3702da32e4067803b01463fdc00b806507e6146c19d8383074e0e847564e81849a01bc0f182d104261adc3c586eb033236ee7798dba862b093472d8e9703320b4419583150f161adc34943158dd60c52347c16d0d1e06d2188c069204a051c18846a9819e3ee2188c1e3033e093402e813b027e007401880e101de40a46568dad019e00ec81981e300b201bc23e8e811d0e0ecc03286590f121aa435a8fb30622084a819ccad0076033c0f180d900de0934039805d1fea078c02c806f0d721adc3bc878b0c8e19743568671002e01947fb80a307060e9c28d83f307423a02814c0d900e6417479b502580d2333472d8147033e017409d80ef1b8e00ec070801d05a20664067805500de023c0b5815120661a427f9c06d01c203bc0a881731ba93fc610786b70f161b2c7a04feb819208bc0b7806f05a2084c35e87390cda3cdc001807e9e8309347a04fe3835a04ea7a0c0d3065609aa79dc20f0d6e1af43c587390d9619b4135807f0652419279bc06f03320b4483f81508d1f01bc34e86990eba1e2c35d868f20a538d67f586b686bf409410841dd89d60772034c35f1dc63c5c73c8f0119d601a471a408f80e603640474ebf832e033c32e87790d3612ac0db4e0780e63fca034c197019e078c036824b00b20e047fd820f0a361ae435b87790f16197433886cb00c201a4051826d007e0e1c79b4381845a3afa1afc35f1db63b4c6668e5b1c2a01bc168819901d20e04824469380de084c0f08eb28703033c02a82d100de093434886930ef21d7432e86bb07011a1602a80608d030664067805505a2093481486810f12196402a806f1fe21ce435e8381a0b6084a1afc35f04ae0e041538dff1c5a3264710806d03320b440f182130d721adc35e87790f161ce432e86cb0dd61a543428e071de70cac18a4685819e066406c81a31de60ca479d81d302921a1279dc06d02d605fc0a880e51b313bce067825704d608ac3b486859f7236621c0c257070232b47388dff019e41da1c0c25700b201b47a0819904ae0e0477d435f86be1a1479d8edb1da6333472d8d57049a01bc1688055019e066401c822f04221ae435b86bd0ef2) (ReplayFast.packedGroup 6 0x361e2da84389a073b2467cc1910d721aec7f08fe71faa1a748188153036e0fcc24d84dd035e18ac26d8d0308de0ffc0958cf908fa32626c2c10f198719fc3244293990a05b40728293198533361a583a4871705fc75f41438eee078c1248143019e33341c586eb1a910e2e66681430eee01941c580ab01ba06840678249066a35f432c8685207e00e46c283bb1b0d35f60f18fcd201607fc10982a3059e0c9a1c5cccd02861ddc032838b029235f2375c22f00721baa6bec1e303423cdc6a7c6ef1a9d0e2e66681430eee3c5c06781e300b209240378147071608bc68e8d2d1b0e039401d86a9032e196439e8fdd1f9a19041f9812b12aa0cec23784710a360e946be4f179e2e050a79bc0cf049201bc11780391e753c5e032877703420cd40e9816b0ee53c0624d816b02a53a4e0a890270425333666681430dde3a4a666c1430eee33340324ef1a00a018a762c41106960e82666cec519991de606783bb0ef11da60868769021d3b26703820e9d8b1bbc06c80cf03c60164124806f0292051c3b9838b1b82383c0b5822b01ca1aa401d8197011a1964320873d0042013c7ee8fcd07e63b140958955067a11bc28d83a51d91333606c81a1066a074c0b5817f0ee532e62f485e505991dce0f18059049201bc1c5822d1b820394354803b0cb2196c7e6900b0c823eec0ff8955042613d4086810f0bea0b4c3b4d015088a1b4e36486d28717033c0f18249199a083c1c58dc08b170ac43b9414382860324638814319721ddc03281e300b20924661822d0e9e083c35c900903fe0a8c2c5835f1909162e1248cc3045a083c35d8fd50d721a8c7f3851b01ae33fc04b806f01ca011c32381f706760a443b48147193204ac237838d0b1633e23b4c3350342025c06181d3059a05ac2a4854d02a210dc32ec2cf017e0c9a2c5c405074908fe2bc823c82871ddc2c58cb903c60164124806f18e208bc3a7820f0a361ae481b8fe7201219b40ff82a3047e050c64c819701d204ac33b846f071e0fcc67c83a506760d2c325804519e108fe6388ef3190a010403f423b847e186411d458b8eee01942c58cb903c601bc0d080d90ed205fc115865d06523afe0a481d28b17162c65c46cb84923ff4107429383c60924116874f0526083a2c5c77700ca32142c5822d1985162e19a80e503c60164124806f0e9e083c7f090370d9609b475f81471932065c33b858b1dc718ac6814ebf83c60924107874f01b206840e9816b19860a4e0f182490d7240240ff85f50d4619f481b805900de0a4a759c6b70d0e1ad2149c0470c9607dc0fc810f09ea0a4c1b2850f088a1d02756c467021d3a9e03f8005041d3a5e1678329064d39e603f8de98eea19a26eec19102da00ec0304dc786960de26ddc0e9032219648398ebf02a5355e026809499d7036c21b4ccd83c200f4375499b808607843c7c07f0f1b408c107478b821e120c09547899f7e1a121a8c351069e178a3c0c6851f7e1ad23bcc5b707f2109a3bbcccd0dde3aca3b9c4c7027d1bbe0678249007a08b40f086eb841e1dd435c46c58d461ae2347c0c9008608cc3b943819fae1aa2189c4eb08690196189806505461a3c18980650702335c151824b0dd61b140ff46eb819e3edc330903d1d6d1b160ef8eb68d7b1aa432c865b20e63eec349c38302a50d7e026835e87030c4c12580650546078c34986b70d563f841c0820e8d270a8c0f1824b0d6e1aac7f08213041e0b44756468f9e2e39c477d825305a2078c10986b9201207fa340cff907250c4e03282a31cb63b8c7698edb05a2094c0cc83131aae1b1411780c904221ae435d8fe1206e40147f386ef0d9619b435e832906563a5c0a48ccd00721d4403f816b0d6a38540cf81d301ba3bc4136841d00c50c4e72d8ee303323b4c12982d11db601941518ccd019e1a0474b832b06261a3c3758dc71fc201341098211002208ac81a816b01291a0672d86811c2a051c72d86811c2a067c0cc82d10d261ddc0bf8dc68eef396c16881990d0238540cf87770d27036412981d30d260ca435d86ef06251dde01d8e5b01ca033c0cc82d102d605443488775a00a1a12347c1910d1d1976124865c8ee701ac7f7476f80b23ed2371c0591335113e2f886e2889b1134227476b80be3e02321c05b0c851d860c98fda8ebf016483c475d80d640b23acc19320951d5e0c9903a8ea301ac828474f84a23fea033c05500cd018e02a806282a301b40a841ff80b207fa041c06b0105021e0358086841f01bc107415380da054a0abc06d02ad0e5602d83948727016c1c9407f80d601fa1e9c07107a50e4602d83908733016c1cc439780b60e5a102c0590409080e02c82028263015c098412b80ae04aa096c057025904be02b812e8253015c09443d180e20f421eac07107a902060358080810b01ac042421380de084a1ebc07107ad0846037821082ab01b40aa474b8f021dca3a2c7810e891b0e3c686c28c8f1de4323472f8ef21cba351c7790d4519f63bc867c8e7b1e2482146418f12190238cc7890eb11bf63c487188df71bf437d46db8dfa1b6a363c6fd0d8d1cee39e873a86931dac1a447478ed61d5a39cc76b0e9d1c5e3b587168e6f1dac3a346c98f1e1b2239ac78f0ea11cce3c7874a8de71bcc3b047318de61cca391c6f30e451c1e37987068e4b1ce43af46a78e721a9a327c75d0c9d))) (q (q (ReplayFast.packedGroup 6 0x18ec21684ec85f70bec30d46c18e6a1b02796c21d1f153ca627c856a9e471df43054f1d8c7a186a27dc4fd09f600d22adc07100de156a78dc5a701813c5e810832e90db07340e080c0846b099411a4849909212e44364f11843a15b2787c21d05d13c2613a82d89e0b01c40378eda9e031dfc3aa4efb8c520baa771c4050862030276dc4f10ab91c4602c87110e1a3edc339800d04013b4e03883fd0e793b3e03980d901813b360278fd0862f0b4418b469981ba1a6275fc0d1018a033c6b74ebb834603748364eb782ea01fa759c4ff0ad53a9e1c98ea1a0ce018a728ce491e4e0ee478d4e49875a0ecc7904e07834a03d40b2458b80fe162c0db4ddd86560654030474b857a0502373c19b054e04a2222c6ef04a2078c02a806f00761aa407186590cb619047e6900b1f761adc4aa82130bea0a9415384f520020b5c08886e7088a1d2a375c0cf04a2078c37541438aee050a6e0c6671fc23a9a297c65900c514b62838ff486af14b429785e286ab0d5c1aa85e29b1301bc12982d120191a9e353864a9aaf3ef41004d4f854e038c35b86870251340e1a88374871706841c54cf983be40f47de81fe9337103c1d2478f8a3e0ec432189548f170f041d0477787f2362237fc0191fa11b2e2ba86c58b3a15ba35ec05d20dd1a6627581d88d2718d4316467b85a206640a8465d860a15f4121435f835e0d7a0d5c1e1041e1b140fc40698356017403445c38a360e822c5c6670d310d261a486fe86bf09847bb41dd881e11f41d1414389f215c2047d007036d0196032808f0286077476d42d38462266a0eecefb1ce235b467080c5007207746ea867b1c5a065c1af4293a00a19f47f3878b00c507760b980e5007203140f1806d04a2016434286590cb63f3480586411f761adc4aa820f042617d427a823105a61da20a1c08f00ca0774125814301a6162c7338d3f03c608bc149458b8b86162c6b0803902de064406986850cb6197c333869d010212d40db458b8496078c6a780390b15170e66b865d0b8631c464c80410cf6321232ec1e304960164074806d01a631c4117816f19f2083a2e1c1e3049631c42c5c0d302de08bc3c7414383ba092c04781431cce34fc0f1822f01920a4e10786b9200a32b401c86848287077404780650286358474e8cd70072032412586850cb6199c1498e210cf6373c0b9807f04663ada149c0390d0a196c7dd86591fba0cd40d0806d00b2065c074878102561cf415482a50d963c3c06e86bd03ca077c1498dcf02920e0627581da852705cc086810f052a110436941dd8eee3b4a047c06503ba3b6c7388efb19c2023c750829307023ca21c6c403073d0e06066819100da0e0434286590cb641cc7dd835f1c5a19ec6ea80e502da1a4a1afc06d01d20d7a1c0c0db04a2078c02c8037007e3c747ef822b041e1d3c35c8fe10a3640148188f6f207e0e1c791435f84a2078c02c86850cb23f747e6873d0c8204ac8408954852703340c8807306be38b40d5867b1baa00ec066819100da09446ee86850652196414980ab1af90d7e074806d06be00f475d435f84a2078c02c86850cb23f747e6873d0c8204ac4aa83f307ee0cec23785c2811f39c477d858b06be38b46ea803b00da065c1c080e9066a068412881e300b23acc151808f00ce19647ee8fcd1afa19040958955017e0cec237838d0b87146c83e408f866a068461c83a7011e05ac0c18e930cba170a047c08f009e340a2e1c5c10b85340e79583b91e391dce20184348b87036421b45c18b86170430d4381866a03640d080731e520a4e068825100b21a1432c8d7d0e7a02dc75f41dd80ca0a4c7698e6719ae092c03680cf03ba373c33d8e21032e03a41af8e9d07023ada35ec46f07e63f3402c82010a360e3c78483a51ede0cec782803f0c810e0602c81df207a00f43b086590cb619141f98fdd1f9a0cec095820108de0e3428d83a51e11077673380e50076077474e819102da1af20eec3811e1e036c73380e503420cd42c58e21032e1aa432c8fdd20e604ac23784eb03ba3c040ec4381819e399c036824b00b20e0474e81910d52196439e86cb87f218ac7884381819e399c036824b00b201cc06c86cb0b1638840cb83808b170cd406c81a1028e162c0ed46cb9a060fdc02f8f08852739446ab8f170eee0a4c3b9804d0322036c70380d301b6078c02c824900de083c36586b91fc216d48029031207e0fcc1d384369b7700fc3424d579ca23b3406c8e490eee019414987730cf637046ab816b1b75355e1158d569c93050c7244ecd9ca23b8c78b4dbb8dde034c7078ecd1d9e36ec720c3bb207d37060c880d303c60164124806f041e1d3c6e086b91fc2146c72090051fce40c4074903f0eb20fcc1c383a708de0e8c7a84f178286394665686ef1ca13b8e3bb82931dc601343b94ee383c60164377819101a63b347038dc1849201bc10786cb0d723f848029031083240fa3b9c6ef0ee605b46e04ec982563f7433c4ebf835e0fcc1fc80c104c23cb234bc73d0d2d340e0d783f307f203041308f1099ff11a4087429382861ddc0328293015602a406d8cff01a606440f18059049201bc68186771f6e40dc36881ff04260a8c1678327065209bc2db8ee29a070fe4771429380ca1ddc0a182930cf63264074804d01a6078c02c824900de3afc0b58d029d7f1ddc0a18fb30525) (ReplayFast.packedGroup 6 0x17c20783211d9d363602b82a303423684315837f0baa09c419384c7048e0974268862303b205ac6b781830c361d6c7b98df10246398c72b8da71cea39bc738806f03c6038c01d8d8c9be3015c63d8cad194a32c46518ca901c601c40f180491b1b11a419f8d848247033c02b8d8d1b5236c46d98da51b5a368c01f83b9067e01bc0f180630cb23b4c09186409b1b033c071803b1b1a1aa432d8fbb1be2399408784691cd537c606780e31b1a1aa432c803b00ae01bc0f1844508be1904744833f1cfd363601d8e5f1cb2154e1dc84691b1a018a22fc06f0076038c02b85530aaa396c74386a90552078c32c865b0c823eec087846908be0d226b7cd371a72342c6318d451a6a35bc2224da181f60b946cbc4d10dc1364e0d08d928b9b038c0748d0a89eb051c0a485cd1b2a13d46944d93864e131c16d82e50ea113d614985db0bc2051c23f805f081e0cd40d08ecf04ba324c718803b09ea0344717869902d605ec6fd80e50eba013c71483b908d2019c6c6d013021d1d760d08699030613ac3ae823d01211d767ef857d087113d60a385db0bc211fc02f81a1081e3b3c7098c93066a0a4c01d825d1c3a091c1388307098e13d40ec80e502f637ea36fc0e509eb01bc0f180590d0a19647e6864112aa0cec27a851b0bea0e8415686df07821dc41a08e288b9b0a8c0d083350bc2176c0a3829308fe017c20781490eba091c12e85cd1b2234246c98c79019e36346c7c4c703b136363158d9f081e09c4183817b1b1a363c28ec6850a3a196a6c7c03d1b1d147603781e300b21a1432c8fcd12aa146c2fa851d055a1b7c3b880ed0c8a0cec1a083a10782365a2e6c2a30292051c2f085db08fe103c02f82930eba097412381a1066a18ac1838da1098e134431181d90b9a374607d86e08b9b05ac2ed85e108fe09c46e881831be217326e8cc611a4e0d1469245cd82d6176c2f0847f081e175430d85cd1c4a32446fc803b1ba2039432d8fbb021e11a470f875b8696013c7ef857f06f517362ed85e108fe103c138875b068a386c6e8865b0b9a15442aa8f8f1c29374601d8d6700c60e9c21a45cd9fc23ed470443458076015435481e30cb2196c8058fcd1f7625542fa82ad0dbe195c36a86e5068a1bbc1099015021a039416b434580de15442798f8f1ba2155470185cd01ca0d143204dd19bfe390c2e680e508be043a3adc5db0bc211fc2078c9f1ba2326c2db83f90eb615442aa8f8f19311d6e2ca875b1fc23ed46474df18bb6178423f840f01ae033c64d8dd1878610d23aec1a1066a0c9c16d82e50eb9368617282db0bb617840a3847f00be103c0a483210eb9359e35480631c2e0eec70c4ce389821d423aec33503423b3c263875183160762149c5e10bb6051c23f814908de0cd40d082a30156030c06e80d9064e134431582cf05c60b9467182930ea234246938c611a5e34c41248f330b6e0fe432c87190b2a15442aa8f8f1a591d466b380410ea2388c7008249045e05cc03f866520163ee4708475180821d447128c911bf20eec0b9875d0466382a3a8c041049208bc3a882110d7240dc802866d0d0a01fc0b98c8c8ea308bc2a88f8f0ea2327c2aa8c988ea30104342865b0cce1d4403f83e902e637fa6b3cd9d1b26366c63c83bb049200e4031865920163ee46c7429388de0a4c6b1806b1b4237446d78df5049208bc0cb80e902563c4c34183fd1fc2359c6f74da180d636846d28dd3032e03a41278d409b4301ac124822f1be236c463d83bb0072018c32c900b1f7236826f8c19701d204ac789868307f20fd47f08df11acf08442a88f8e9ac7344c6918d0b1a3e01bc124819701d235061fc8f12852711bc07182931a82359c6b18d37049e0fe403681971e253506071806f049235040cb812b1e263e0c32f8f3318e60fe463b4f3380761a126a0c24918c635046a2803b0d0a16dc1fc86590e3216546b7c5510aaa3e3c69f429388de0a4c6b78e8f194a32cc124822f0b6e3ff4650cfb919413c4e02b8fe49d1f038c0b98e8b832e054481c812a9adf01040718cd91d1e32ba149c04101c611bc6b782931d163c4c747c173032e08bc0a8907500fd0a4e1498e8d1cd23974127822f03c61aa4827820c852701041494d6f8082038c34286590cc2198c8058fdd0da21c8c095809d032e35746b787791cda38361178dd983c608323bcc5b70ef209b41f4822f1ee6399a6b7ce610ef20fa47b98e5a9abb3a3c73585b7045e09b2671cdd919c601546ae8f331c623bfc6b88f2f1cea0fe412a80e300de05cc0cb8fc899c7329c6358ce31926339c668806d02e603940cb805707f209547e44d5d807635bc1dd80630cb241cc7068d5d1cc638740b980e5032e05426b7c03b1ade38bc739829381c605cc0cb82930d220542706d00b1f8638cc12a8d291f7238327e1cfdd2016038c095809d032e39dc7e1821303c6395a7e1c5510aaa3e3c7384fb983c208c41064dd998fe37646ca8dd71a2a376c6e68da700aa0eec035803907f209540cb87269c6b09241358e3504193ed612481e1045a083a7d9c3e90466020c7f6826c9f2b069407a81409f03103c1d14637881218da7bdc1a705ce09741934f7789de14427bac5750c3518de1a983a086fb18dc30d437386e600841be4f51809e0d341ba46db8db60a5279dc27f05dd3cde035806f04691cd631d861a885b)) (q (ReplayFast.packedGroup 6 0xdc03f407d898e0cd40d081db03ae02ac061816b064e0b3c17182e5194a329c1178249010a408c65040658bb617840d08149028e11fc207805f052618ac6d08c67021a13447b9809d00ca32b463d8ca51966010412a855500fa328c65381e3019208bc3c6808280fb103c1f483ed195e0c4c65440658292051c2f085db08fe0a4c0d083350c56368408684d1081e017c6338f73013a032c138846f032e03a409586831f9633fc032804102463212032c19701d204ac341866700f60684207805f18ce0a8c19a862b00fa053c6428cd71de63a3c043820900c9053e0cb80e902561a0c7dd86670e36048c74781730102021c04c80c919a2331c118820905520f4c1a387688247065c074806b18fa322c12a83fd1e26032463f407d8342103c02f8c6700fa32141f483ed190e0c4c640407d81d2065c0358e8f02e60b3c193824700fa334466b80c907923c4a03ec12b0d06199c7f0806b00fa01fc789822f0792338203ec07d0192338466383cb03c6083a065c1a1081e017c6338c99193a31e464f8c91191a0104072817304aa15541fe8009193613ac065812307da10d41df8c94824702040648c92819719a4332867d0e32043c2cc84690a363dbc64a400987fa155412a80cb07d20204332900b0dfa0f4c1ea8009002a3b4c0a78212813b176c2f0814708fe068419a862b081e017c1498c67029204342688f730072031404e81230306099c71683e90d0a198c391865b0cce031401c808102d605cc0ec8d9d1b3e13741dd83f90849099e06280390bb6178423f862b1ee6099c7128e271c420eec1fc85b707d2018c822842684cf10542f085db0c5611fc2078271060e08bc12480c50072099c6cf851d1b21099e062803902e60f3c6b3418385460a4c086809d0246068419a85e10bb6051c23f81491b4201ec2688267018a00e40d083350c56103c02f8c671ee6051c0a48271060e091c0c18d951c261b7c70e4183851e1a640b581831b3238841a28e14851f366c7118e1702e60d120c1c0c5007205ac6f480c50072103c040807f07da08bc70f83131c45048e2ed85e1028e11fc0d0862b081e017c6338da109a23dcc6ff8e031bf215546fb86eb1bf5027608680c5007201ec0d085db0bc2051c23f840f00be0a4c63382a3066a36843158183013a048c1f483f5051e091c342865b0cc2198c33386d10e4602040b581d909ba10941dd8d5d1ce90a3e19a81491b25099e19384c705b61d42091c183018a00e40d0862b081e017c6338da109a23dcc7448e870776018c33086630da21c8c7338255018a1de4738409d829217842ed814708fe0a4c086818303420cd4315840f00be319c6d084d11ee60dfc138846f04ce027404f8d5902d6048c1478dad1d12019422f8e7082470dfc2078e631cd2048c189c3bf06250a3e0628039051e0e0c6d98e771cc208bc35483cfa05601fa1c1c0c504e215541698e4d018a0dfc091822f1ede370428d8fb0851f3a3472e8e730aaa1baa133c0c500aa01ac133828f0cd219947f3812b01c636cc6d28dad04aa3b4a147c69902d6031401c840f06260e9c1df808100c619647ee812b01c636a41f68dac84cf36bc7428e691d1a038c12a8382830711bc01c80c501d2065c3c4812a821b06842ed85e1028e11fc207805f0526319c15183351b4218ac0a4846f09ea338c036819701d204ac34186891fc23f2c39282671d9e091c67f8cf103060a3c08685c3019e3c4c1fe83cf1ba63ed46e245c380be06842078ecf048e319c3158ddb1b9a375c1fe855509d6361c2ca410d80be06842078ecf048e0a3c0958f830cbe1a2c39886891f6e1a0c7dd803b1a021aa408685c31e5e353478f428f81a20fd4789410d80be06842078ecf18ce1a640b5875d0642043400f801d05220a3a2e1c04f0696017c0d0840f1d9e091c633875d1dfa019c4aa83a70b85340601d805f0342103c767824702561a2c39886831f763f9c02b8c670c5635046a68d01009e358c77083fd0ce603443ae8edc9ac704ac7c1865f1ab5340676c8d011dd5353601d84690772043c24a816b09ba07626a0cedf1dee3406067838387fa3c4a0c1ccf10bb617840a3847f0546068419a840f00be0a4c6338ce309ea065c074846f02561a0c7e58cff09363dcc0a48da104ce3e0c32f8fbb0baa131c31181d902d6060c30d875b1a0200ec1c14d019baa378c0678dba99e30a8c0d083350bc2176c0a3847f081e017c1498c6719c613d40cb80e908de04ac3418fcb19fe126c7b981491b42099c7dd84a1190a34040d085d5098e188c0ec816b0306186c3ad8c7119e133fe0d0815302d6363a638c04919fd319e03b825d0181099e23780e9032e04ac34487250d063f2c7f08fe700da015c0d0862b1ab205ac7458153059e126c19382471a9a35046b18c7718ce31a40f18f7318e215541fe820f0b2a099c3394d6381d2065c09586831f96054c24d8f830cbe01b40678f131ab600fc01d8d231a320ff47b68d1c9ab7033c3424d4d82561a2439286831f7634546b88c6b1ae600ec08784691ad2353404c8ebf1ede0efc346851b0b6a165a6a6c12b1f06197c81e8d4c9ab306846c74d4182563e0c32f8d5918ee31cc06b8d409ab33afc6b1803b0d52018c6ad83bb1ab1338e27a83350bc2176c0a3829308fe05246c682db05c606846d0862b1b4e338c6b74da78342) (ReplayFast.packedGroup 6 0x19640fe873c991f1b4c14a438785960e1a646c75b1eed322e02f8d070a3e33f2343c05f00ba39147aa82a70a3e3d0c3158f58870f0b2405c80b5014e017c02e81db0a9a14f42a4843b0d0e34147228ef51eaa3b447588f2f0f52092c3c887bb070e1d82343c7b70f5212343d74131840a1a1c09841d5816a029c0ed82ff03a9321e05c80a7086932162e0843a98ff0be40b0818698fb017418f82850565199605c80a70cc931ee125876e8c87190c10046f5832e066437a4c798bba17840f54c7785ee0baa639c33d07560e42635c1df18d309641004c65872602841004c639de21c82382c3f507ca0f441b887050e3931867be83a0974b10441d04b45869a0f725a1c6010c59129625286e090ff0c646cb486585f2186a1adc35b0bc521062538f72905b3c5c30647d9860a1f2e0c4818d01e21b823c7c4c70f1d1ec63d884af095a2cba3d8cb6d0f3f12e45a1478f8bde2d8425c8b38885b009c00c842d06ed1e363cc87af02121e7a3c5c77d0e86143a3c4c36b0ef313c4287477786d2143a14cc7770e6e14442e385cb0c123e9c14c47778db21e0c14c85c90c111da62c284f30aad1d9e00e906a812b013c04a47458e8a1d9a3aec4f10a221d6e36d87488ea301cc03b857f04851c6e6ab80628b4717f42d14719860e18b2377c3431f8d19962df843a838f071c33286ef0e3212f441a4719838e199425d86ef8fa212e43e545c38aea170a332c66b10ca12e433241c7896e1bbc0e384b30f611bbe25987d0838f01cc03a81c68dbf12f425888388d8b17c47b346bf8e6e1b6234cc07300ea062a335c2ff00e601d4335468b8b2e1c9433b466d8efa1b5480a466b839e0622332c841096620d232bc30104850bf617e824180e601dc1204513855a144c30445c380f201dc362459989e2144228ec5f1055a182c289c6570f0d0bee2f482fa88bf00a4057814109a2117c28987d9098e12dc43f451388be12c425687d088bf00a4057845f0275071e17f81c7031113d603980750392062222fc07300ea051c0a28184882f01cc03a818887af16742e241e783ce07a42f143d58bc607a417743cf80de092433b43cb81220c147e843c987f60d0c1cc870b07ad0efe02c81df0c810e2e1a5878a87070ff41a1851f07310d1e28f8396868b03a478943138192034c63242e583be07da171c1a705ce059216dc4ad17490b4e2568b9e85271454147cf650c110a2e278851284cf099c410836b1085099e1b68367105908465b58183895e2cb20aac4ad1745054625c8b44829f3c042ac41238b760436329878281973c5c7b0409d94ce12b453c4087895a2332042c3dd0ae501f60d0809c80cb037406c8d1e80130cd40d082a300ca01f4042809d00da015419a85e10bb6021c13f828d01460b8c16780c301ba0364065862b098e13440eb816b001238bc76e8f311dfa065c074812304a2078c3488fd50cea3a4c804858f12a90026237814f1c3a34a47098e33007209441fc80091c5a3dcc3c78e2a81970cd416680d901ba030c05680a3010e0b3c31584c709a2075c0b5810d02a2385c6978e230496032a0a8c46f029f03a4745410d82d601b402a810d0072053c0cb81230d223f547e590050cd6018c040807f082e08bc818824b049e3b5a0a7c03908fe3dcc2a6853d07420d2c0a780630cb6199c040807f07d208cc707414f87760edc71d410d82d601540a78197021a3dcc23f414f829e05440368673206240247e581231a4e3494698810d12aa3dcc28f8d2a829f0fdc1fc814f1ee6360a0a8c2490496354a0a7c3f50eed04366938d251a6234b412481e307f216dc2aa82130b2a1bcc35f408580fa0a8c19a85e10bb60194043828d01460b9417181a1098e076c0eb80c301ba03640b58084819700e411781e300fe408c10640858c56134423f8f73010a34e47388e631cae39dc72682510aaa0b4a042c0850492092c72a4085819634dc7368e691c96399c01c80848197043401c80ca821b351469f8d330aaa1bba065c22f1cf102162db8fb280fb0a8c19a85e10bb60194043827f059a0a3405182e505b60b8c2ea81a100fa02146318c8d01b20e2c0e981db02d618e430d847f0eb613047b98df0813b131c0ed408783420c9c26380ab03b50216036833503420b3c17184c703b6075c06180dd01b205ac6308c6b18d231cc02b8197024609247ea867507f218ac63b407d898e0a8c032807d0bb6178419a81a103b6075c05580c301ba05ac19382cf05c60b6c13f828d0516028c04e80cb021a02146498cdd024601147ea866b01010216061822f049202140438fb90cca41cc0918c8e821b030c0b582a301560c9c167809d0196043401b80810cca402c83981231926323c1248fb88247065c0748150821b02940538035069611fa065cc91032e03a40a88fd50cd6020401b8041023a31f204ec16b014e02940a6807b013a33641f483f119ae334c1a6803500a2062a04ec0cb013a092412a862b19cd032e11782311979027606180ad010e08341088011000a154403f866520e605540a8849b0796065c4a48c98810f030c05380a50d7640dc7ea866d00fe00dc0018045006a05540a8849b032e32541a58f8880fb0cd40d0807d098e076c0eb80a5014e02ac06180dd02d60c9c16782e305ca0a341458ca5195e329c1f483f1045e09246568ca919420d3481b80350cda)))) (q (q (ReplayFast.packedGroup 6 0x32f421b458f874e1e5a299c16b011d145e1538756811f023c34240838466020a216c7830c190cce0ef81fe85bb08247ae41818caa18320a4c0b500461b8408cc2f902cd02de067824b0e7a3c4c32c80030d0901160228181190214cc3198149016e046427640b78a6601140c0814907660eb405b80b500ba13ac6688eab1c763ba472480cd03261d5c125905705463ce419983270c560b7c16e8f4f1cfa3c1c1ff851f00da07560f1876e82930e9c1d683b3077a18cc0ea8148877b31f462741d5874e02e40538c9a82930ecc1d683b1074e009c00c8c5b02923d320c0cc810a66011431983a700be009c00c81d5077a0ee41dd8f4718a606021dec05f074e009c00c8f5518aa0edc0c08f4883f709444aa41d5808a017c216853309d63abc06681d503f63d2401f868500ba017c71f84eb1d5e064c0668eef0172014c01386590cbe1a740dd8f2704960cac79f862b09863d5c76983dd1ea507ee02e805f085a38fc299804509d63abc777841506ba0ef476587150e861b540fd8f2689d302e40538ca1086d10b602283b90a6613ac31984e90a2e163c21680cf0b7e13ac05c80b7016a017c02e80271d5238e47738c491e961d5c153824b197a17041518f351af20c9c01c84c305ba1a141ee8f030cb23d142aa8d7c8b1f017c02e842d1d5238e47738c490eae0a9c2e083331e69145e02f8e51085b150c21644e9814e0e9c05c8436853f205c1328872808b14cc64083a700be01142748cfd19f60ed4677863300be2f2414f44e9874e009c00c84e9179e34141d48cf50c660602274c3a7075e0eac6798633179a0a7e0138019030313b408c81498a2e186a08cc1490046006414f8181023101162998c8103aa0112189c37519dd011634580a7074e02e421b84e900be01141898cad197a31bc1d58c6c808b1a2c05383a7017210dc02f80270032011466583ab0ffa3322022c68b014e0e9c05c8437190e0112189c0a7198d0116275805f195a16fc2e08313053e0114677851f19ed011602f83ab008a337a189ccad09d6017c2df85c1053e0c4c66e858b8756337a189c07b00d6017c02e805304960c4c0228cef192a32d467b847103260ffc789858f00260e62022c07b0626017c02e83ab008a325c65b81931976162c1198cc09977008c00c816b023d1a2e05383a7017210dc2da84eb09d2017c02e8cfd179e327465d8193197a31d403580c70b7e341c1ff868a99a3029c1d38cc7817210dc01380190ff932f6053801907960244659c57d0c3532be8048200995b017c5e78bc907562f1a645c5f119133ffc7d04c7d804e00642f38378910f058414282ea8f2f099c418836910cd19963008c7c8a6732b40ea8387111e0e9c05c80a710c212443cb8ccf190e33d41d4836b1a0a221c21d86650a66322c444479783aa0e1c4478861092232b41d3802700320dd41d683b1074e02e40538f4d1dd21e5c644843a995b07541c3888f074e02e4053805f190e21842488cfd1e920edc1b58f55110e150c21d4c838f5e13043dac4ad0f69320602f8c8119060e9c6f683b9113a3782652c4830f5d322628f853b111132061d38c81075a0ecc6444c9b8b8210da644c02700320dd46f34c8199120eac6408c87874e2276013801906e92266364877a8e1f06c40a5458f8e1e1c347c18673001604aa0eac4dd03aa0e1c44b8ca5074e321c68241d5912e0e9c0ea83b30b1e18343c287870e761bec27384b70172029c21a87ec83f7077c125803d019a1d5c34282a50cb2196c14b8fcd0d4207ec64d82008fdb033402e8e451dea3b440c9803d03be1a1403086591f9a1fb4196825720ad1fb677a805d1c8a092c3ab87dd8d0e08022c7c1d50766225c1d380b9014e163c21d8ef51da200f40ef8f2f019e092c3428cf90cb21a1c7e682008b1f07541d983ad112e0e9c1c38027003214ec44c858f0ffa1e5e7a686651e9d163e1d983a70172029c28f84351de907561c38ca50fba32b444b83a7070e02e4053805f1eaa3154777843b0cca3d5c7938259195e22642a18ecb0b1e3abc0a481d50b81163e01e805f1dde1e5c067825900ba38fc05b80b503261d5c3b087c320ae1a14151858f058e0b0c79f8659113a35f43f68327043a3c32657c05f1dde3d5479380cf00ba38fc62a80b7016a18343be87830f0a1b5438b873b077a139c01f81930eae12dc82b82a3054a17040308f3f052e0a7c194832705f21f12656c897074e0e1c05c80a700be32947aa853b08751f7644b83a70172029c02f87dd086a37aa3eec897074e009c00c83ad190e37941bb8dc90a16370c01e81df0fba08ac0fc86a10cb6356c6eb47dd814e00647ef8d1f0fba08cc6eb47dd896a1f72654cd0d03263422653c3a7190d1bfe05386fe9947328c72381731a8d328e0ba816d1a79225e65183b70776225c20d8421074e017c7a4802700321ff44264ca3870e328c652c493091a21d2651c89700be33f263dc1df18f5225e210889708362132650c027003215ec1bb489787520ec41d7889719e90d161a183d08617065c1a242d586160b5244bc02700320e9c3fec54306f11a2e66780531a0e322c12c868a8fdb1fb43fe81f3112d327e36a8294993713bc287451583e6145228bc51706ed326600a80051d4d324e22084748f7f15fc30d438785960e1c64985490f6e10843df4c938a9a0b2c3d44c91a07a) (q (ReplayFast.packedGroup 6 0x186a401cf091f4640523fec3890a411fd6246848f16411fb602288248fd31234247848116311f762c28f9e8f87122448847b7891a123c50047058332362234dc0490d3501fe069807e8d170cfc382431784a60c5a23bc5df0d150d262f78476810715e41a440438086020a1a3c3ff068d1ece0208eb685c306a417043cb81b60f2a351c27f0d451eb62bb8f28894b06a4252475186021d423ccc62f1f391e5e25e883e8f2b20fc25c88628f2314ec2a583a08f171dd440647858a3e190a3bac06d00de3c2239fc41304be030239dc1f3046d1c5638a87e90aee1faa38ac57f0af2224a37fc4b90fe11ab620a84ec8d531fc425c87f48d470bd4174469b88d20442349c5ff0d251a2e17582f105ee1ab2343c5bd021a183203ec33500f91a0e01d8ddc8cfb09fc17a82ea8cf30cf41ca409381b6024a334c22d1e811956206825f0ad216ca321cc990c85170625685c088ef121422084768b8312ec25c896e8a67228c44f84911155139e27384e9895a12e448144e7922612c445144a581fa1292262c1df04ae07fa22ec503006911161a5838c879b18f42e243bd8a522e921c3c1c910da131409e4385834e0b9c12e82b101ea050443f832686f30c1431d8cb286c300ec6ad4349843a08f219bc5ed09de1e2c30442e591321822046c51f18d10116022808d00ba0b941d983ad190e38ea172c05d074e32741d5889d192901fe0ba807e85c3129c0b341658326034c789414985463dea093c45d0bc50116022808d02920ecc1d881271dea3cbc06786a9049619647e68ed119f2077c3ee4127866e0114080805d0692052c0938c830f65049e0228149011a040402e834902961e441d683b300a60e140938ee91d563924066819305c1049e046838507120cdc0228149020201741a4814b0f220e9c1d983ad077a014c17284e91ee205946a58e99018a3a8c354824b0cb23f3439e812704050596080805d0296137401d836102ca1e8c17c82f50f1905960c980cd016a008c167853302c90d86080805d029606143cc817502da350a1a4c4eb066f02341a4868b02920ecc02283b101c6040402e83870f86052c0d884e70e7e1bec19b83611dea0b1c40f8f2f0d5219647ee86e7065d0d861d383b3075a0ef405c80a719090cde0d880b5014e0cdc40f81d9065e0be44088309057a20121a4c3a70172029c21a8149011a0ec41d683b3074e3d341b0860d0f0a1e1c39d86fb06910d863db8ef5004e00641bc82bd0a72200c34388888693139c25b87ec829302340a483ab075e0d246438cf2869301140a4808d069213ac1c38c7d091a1244447434988e2040402e814b0f661ebc24684c70f6d05260228101074e01740a4814b113a1ebc67a83670f59052604681491a0a0ea46438cf4862718c430d42e589d202e40538019086a10dc1e5873485bf4084306408d990e0232047c23303be092c347807f065219a4351900905ca07fc14882a3059901fe119807e811b0234189805f0292023a154c265066105262758ca6811f023c1dd83b91e8d023e7a483b71ea9023602f808d1d3e011402f805d011a38140718e95062602d401186a9049619648058fdd0dce3a94047816b0292351c65182e302ca3a6c1678e0c82930114189808d0cf2023e02f805d1c0a038c74a86a90cb2196c7dd803b074e043c44e8ea906ce0d847488795077d0236189805f00ba0524046808f032638f41dd8e3e811f0c4c02280cd0076017c02e82a91dda38f479280e30d5219640478fdd09ba1d6438a8f5485530c4c02280cd0076023c26e8896811b05241898045019a029c02f805d003205ac0ba816d055238f46bf8e83032602341158023016a0594167805d00be38f47768f250b821aa482b86591e7a402c1718dd91e150aa6022817502d6017c053805d00320aa47e88d2a855305ac022817500be029c00c82a91fa23552154c193008a038c0b5802306260edc16f816d02ea033401d805f00a61bfc6b585c10d521d5c82b86590cb60aa41528d751fba0b8c3ac8d5f00de111432a873d08920f3427b83488b83017c011824b04ae094478a82e31df10b7e0b5805f014e006416f42e18d52092c7eb42df9fa2328a0a4c3a70172029c02f805d05be064c0c88dfd05c20524261843485c30b7c0c9805d00be2fcc0228101074e329c7b8867d029617040c6879885bf0e9c05c80a7086a0c4c02280cd00760b7c3ba869a85bf13741898045019a02d402f805d004606dc0b581750cf235546518d2b02ca19f416f82e11aea353c6af467d80be0114189867902ea0e9c33e84e91af20ee46c0467d80be2f6c7b8467982d61bfa189c05f008a1e5c1898cfc8cab01bc0f1864486270e9c32a80270032017c23483128cab017c02e8101016a008c640865518de19f4655816702f619e233ec05f1902195463783a7014e00647e8805f00ba325c071819702561a0c7dd816b021e01244aa467982961eba32ac05f00ba325c07186551956065c76487fc8cab010402f805d192e038c66580b50046059c370816b021e19e433e8fdd0cd21b9c0958ce9012e0b9c03f865519a9320642b84c1070e31f6430849310e91e5e02f83a70f2e33ec67e83b512ab227467747fd808205cc0874797808a1e5c08084eb00be017467e814b19491e5e02f8cfd0e2b121c245868b870e223a32ac22f19bd170630880b9014e) (ReplayFast.packedGroup 6 0x3d241d88b1e8c532de45938b090c522dca6c1c2f904fe0a8408a84b31aff12d447f462986d20cda1eac1610cfa09fc2f482f90c520f52647c36d06d62bfa2fbc27309e211042fb4b4789722d1a369c1f304e6323a0aec2f9005e05722fbc5f70da631f2243c5e506260be431784869aeb05340c34749896633da363c4ab0966273228ac4f10ab10f561ea8996846f07cc28a82370d8e1d226b1c2730ebb07cc3ae476d8eda16f26aec145028e061a594c4b306261f7625a8b288d1732044de44fd8c5e179417c84878a92160430d4423830e0624026811c862713f4189842314260be413f82a1022a2452189c4231ab60c4c17c827f16760a8408a84fd09a2151c24388f686270be459d816104fe0a8408a8c9709a20c4c33e82ef04ba265c01980251ac6353c27e849b09a618ac68085470a720f7c1ba83a30d161f7456e89d504ca2e0a3eecd5d123a09944e589d30fba26da345cce51e423cac797803f1ca21a2a6aecadf15a62b6c3ee8abe9a03024475d818889fb12cc27e8423141113f62598d0105f22cec0b0827f09a213f425982c50a8e14e425c8d5d166a2d3c5a48aff101b17bc4064d7399fe2dd205ec0bd086913f62bd854109f935be20984da8d271a4c26d4d6b8bfa18b26b4c3070f31359e0be82a0890f121c4884d63822e0a82211c2910845357e027818a8ec709942dd47338e661d8a6aecb771aa712e45a644238a8a354c2118d5b896612d45014d53884634c65098a098972282241dcd531075108e59d82f902c2108c64bc3191a61108e2118c971aa712cc683c4b51661325e211883b96f212e45a7479588160f7a27ec2ef05d6097427e44f789ee122425a8b2289ef058417c84b5137a2b1c5978a5104ca09cc2f884f688470be459d81611a4a13441898547084513de3058fab0f0e040437d8c97030d108e3f484230966341a211ca6f0c161e0c3298d530f0e1bec3be86d50f2a12e45a589c310762bfc5658b4d166a2954132844104e631f47af85bb06620cb43b88fab03e207b420c842304b6065427b81051f8d354e58489cf164e2b5c5bb841d04ca354a683cd55096a124c4de8ac71a0e2cba6acc4b5165913f627e82251997007c019837496772cec6654d5595f612d45844d4d84ca19426a5c48f092223ea0a7c14f0c11287625684b314e928062f885ed14c911b6542848d149d06060c0846c93ff352c56b47b78f6e2804519848d14391ede4ff87b7092627ea4ffc9ff0922284a6a5c493157d328e530849114912c4e49c88fd091a247a406c4f30b0a328a3d4c0450f511fa658987e9101a352a589cd55162635326abc4ab16dd35565ac8b7909162c226a9c5bd16ed2c4e24284911625353e03a802b132d353658f84831725352e5b184871621351e2058d289a8313cc2c2855883430be469982eb0342061a20bc4b50956281a057c0a5015e076c20b415d82ba265a69cc2f91a4a057417c8d251a5a056409e4d378be217bc51e4d3185da0bac03b85db1a6134ce0c3818b01b2076a698c63506323e5c1768d2f84be18b2537c5ef0be229ba696c285063e34ae30082b28627179c2bd83129a530d341ef4d2783960ce24efc9df095e270a692c285063e0baa149c1f3052611ac14c4d0784ca10843434d0196ea12e45a54c9f9ece1df42e58c9e852707cc14985150eb717243ad4b97972e33fe25a84ab16812e5e5cb84af1695140e28185e2932f0bbc175825d044925ce7b2860686ef01441bb429b8c06178a145c29b0515254e4a984b5096e25ca4b4c997159612f44b44997896a12dc4b24953968e12f44cb494f929e282425e8952929f12d425b894e89fb13f41124cf794be12ac5304cf1939a12ac4e7496b895e25aa674ca51095e297a673c57d0799338e67184ab096225fa671cb65096e25f2328c6510c11338656a8cdf895e2b1a5b4cb69095e2caa66ccb67095e2ca2147c28f0ef133462578b309997332c25784ab164d332e59284b516c9332650884af1405331e2208b8a932712ec4c94cbd895a12e459e4cb5897232d265dc4ad09722d0227ec4fd0a3132de25684b3172d264e25684b3132532d625689c0995b12b46564cb384e61dc47914cad8972281a5ccc4b3095a2e62514c4ad096628a259dc4ad097212cc59d4cab940612f44a84975897225d24e2c4b91389329e25c84bb129d328e1c4848b19452576259895c9947328c3054ca58e661dea651c7830e721482650c4ef0bda3d9a35fc2730bea1b2214dc6bf053532760f9896f92de3d8264dc273202e182a64cc60b0efa1d0c36a828b08d60a6a64bc1b1066132562488f60990f12f45944c85897225ca641c5ed0c1132060f98c7d84e60a521adc35906b52e36242848f171925c64b88c6912d612d44bf4c69896e12f45934971897212cc25d897092cf2b1c25e896697e70c1c1964b219b6636fc0b78d22963b100420685c496330d4c20483de931312144c4496f84e6405a4aac5ff0bc5032e18480ca920700bc0188229017e0f8a43fc0bb017a21fa455c14d1e1122760188021023922662f286390c35115622a8034912f17c430441bd837a0302447c0dd03110b9627985ed05c922262fe853090ff08a401983e290c7123c2488b1c907f069440fc0f502cd204680b860c901b12242498b0485bf0b7c198428d806a0a3422b85e286fb17941be48058b9e))) (q (q (ReplayFast.packedGroup 6 0x18222d2c5a51e352be618e831b0181218e4318b0d09262dd2577c08904892b2603a807909512b0e5618ac909722b5241cc4ad097220e2267c4cf01812b1617f81cf03191b5e6aa84b309722bfa236c6d708d92b0614486e08b4316842e247498e9212142488ac0958712b466f4abb845a0cb2556c59b0ad92a4e03a807705dd29ae309818c846301e4535422f845e3bfc6b882311d7908be117822d04663592117cd51045e3ae2547c4b3096a2b1a05ec0a901792a360d2813c834f069c3704a6b869a00d2527ca2d151e12445524a2d891e28b2524c0e302551bc646e848f11ad0d661ac83dc8daf328c2498a488cf71b5c14a431781ca19ec378831693bb27746638b6e9493291c524848f149d28b62498a8c945703e42f149ef8ae2168411149d9822600d2140c281050600d24ddc287145512364dd89ef091a2762515c2890069287e202843491f723dc24788fa816f016405b49f5943e34ca479c9f511e527fe55d8aad091a2a4a236c46d14d507160e28ac515c2123457c41c593fe12442478ac2837b07140de4a1f8346061a382c1e30e092866044818890db21b406080890fb128262f38f8493eb239c24288e893c7244c24289209253246c24289288b03160448f49b9892224424d4c029163d23f64598485116920464088491090a26e2408c9cb091626da3eec7dd0922121458a47dd961a122c5af4749957e122c56946d39f2a052a2c0c8fd090624b227ece8108fd105e4e384af13c50e1e0b084a886430724276431389da132c43642fb89e2155a0aec02502ba0ade31f81cf05170be45a341818b020bea0aec18102ba0a1413f84fd13520c4c14584ad070d0a2e2568a18830306040ae828504fe13f44d48cad05160a4e0f98cb4851725bc108c4ad0972294a0c0c15d050a09fc27e8025030213c4261829283030adc5f9415d830213f44d4821102ba0c8414584ad06271f74516428b82ba08444d484ad09e2009414589a1098e1b4a145c4b9082e27d40f984c706260a2a20bcf610efa1b546408a06864306040ae84fd04220c8450c838793aa32745334321935206040ae8417191d057619180250c76057417c8d4f1a5a18043328321070e282220bc4fd030226a410884f105260ade2578a0303e625bc528429394222ebc4e6421193520adc1088cbb095a12e45298f610efa1d0c3c4854b15f9084615b89a904220a4c25782c311fd0a4e2788b2514be3d843be87430eee152c583418193522e4c27e802503021e3c5b28417052612b45d04417895a2792149c749095a28ba0c0c9a9172613f40c08417102212b4516829313c5204625684b9138213c41328baf095a009426380250c66287c2f786070f061e1c32986fb0b76160c2c28aef1455105e5cc8a1913aa07cc40885cb082d2e665cc8c8f939a2fce25789bc973313c41328b99175f07cc20b4b99804a131c0128633141e17bc30387830f0e194c37d85bb0b06161450b8aef8bfa2fcc316418189fa26a45c98b99095a27e4577818113692e664fb8add136606060f981809727009417c8b918bd22e1e2c0831096cb2db42578b2e8887110c2208ae2856f009426382b6968f0c6419c4a31895a28c25a0c4b914312ca66568cc8963f006c08e86988ffb16143fe4b099af63b1a53cca79030712b40c14a79968212e45b54a75895e2c8a52ac2070a2913f64d484fd145305442568cd082a305445b7432385f20c8c0ac82ea94133b8c27643218642169c31649dd8886111c5b142b7856e34e24edc3211a5e0ba24d4c4c30049265e2448b5a9247298425c8a548fbb29e464e89e28eb712cc25a8a508c071d6c28845018c06178c22ec50108b91d260f9828a882f105c28846d3939a269c4ed84410db513de244848f139510fe1328f5f09c60cc2189c5ef0be229b2012c025087e0c4c243cb4716e110fe0128b28885b12cc3ee44178e6e10b2012c0250577134459d4181887e1832012c48705f213dc64b8161082e00942568b86804b13dc15d841705f2325c0b084870302121422080250da612b453a46d38db613c465b4025890e13dc17c8c9702c20094514448785f213dc64b8161082e0aec2438b7516f2273c5ac8b6514c213c45378447004a1b4c50944178966105a36dc5f1196517de1fe83d0882f13dc17c8c9702c200942fb86db082d0aee15d8d388db71d2436d8cfe8e9312ac5ab46db8bde122436d81f30c511b6e25589cc8bef0be464b8487124513de01284f7090e1d242fb89970db626a44f58b91150207cc242896e935329bc278828b03e627744d48485088232ca145cc9908ca119c1454997890e009427b8a090e9117de2438baf13de2e4c51981f30bee1b6c542474996ea2de44e78a13132e2d6236dc2bd1a7113de2598025090e341c27b86db161212ac20b8cf10e922d5c0f985f10912326a584c63105f20c7c3008d250c5a05642d284da8db70be40b08d25096a356c5288b2304e617c4244860b0f0e26f40f986da89ef121c0128d0709ee12ac20b8cff19e22d5c4cbc1f309e217bc7b344f7890e009468382f902c2349427b8d5a924705846ab46298c0e10fe7b2859887ab12144914181890e2e62012cb3b04fe0be46a785e9090e0c4c0b0867d132e0c84150801f004a00cc08083d5087e360c1bd862309a6340430d85810a961e4429d87e90c52323c0c08cf51e9a) (ReplayFast.packedGroup 6 0x2f142278bb9091a3dec69c8bc08387035c0ef824b0bce17a435786cf03fe0a9c5e2862b17a216dc5be8a1b03e609b20dec5e50bce29845bc8b7316e22b5c24a848d066e1cac381830f00923f7432f8a4900ce2eda084c0b30bca04243fb85e70c2e18542f481a308ce2b4c5b18b5b141e368c27b853f16ba06f40ec80d9048906f62f28b6310ae06c42e786170c1e185464187870df60cbc183823d0c5a097c20981bc8213119c5ac40b3874e179c2f484dd039202cc05f84eb03860f1c29f8467092a1cac39787031fba1c8432f846d074a216c0848b5b141e25ec42c8855067617b42778107020619240f78f6688db0f1c1d3847d08da2fc45fa8bb70d3303445af446d9492066c04b809f207e2f345e28bc3085218ac2db8bd083870f041ae81c90bce14fc236885b0212070c19b8b5a821317942f4810888db173c2e981c5828e11fa0e1c85b066e179c2f48dad144502ce0e481c50166070c0e4887d0ba613ac1e3840f01822b2441c86df0fa102ce43e81c30392071405984cb018107166d887d2816700b46d740b1858e152c05884c7016502c605880b3038a04042e786170c1e1be431684cd0986169434c86df0fa902c615e81af01621be423640b18baa185c0588a93064d1be60228db1105111b605981c50202183c30a846d06be1714275814a88db02cc0e286f90a76077423646f986be174430a840b18ce15b44a4446d816619ec09b846d08d2312c62482270e262f1c61a866306c119ee2f38372826f04dc62483b3178d11b62638b04826f0eac1dc8bc88213289c2f28b6302122642059c1c50202173c30785e50c2a174c2a587e91b6202cc09b847f081e052c0d1846c891b17c457f41378bca1fa426b81c50bca1fa405985e50fd204dc6d8860f0c2a11b62d284350b8902ce2e785d3005a02cc3c8847f0272117a0e2c46d0a960712236c60f086207420e2c2c7015a02ac05380a50bca071415e846d0e8e06c406c81bd091a17943f485d50c2e0c1c18484d10cf60bac52789fe8cf702b405485cf0ba620fc0b3847f00621e42246c5e90bca1edc13986170c2a0cbc33d86f90efe091444b85e90bca1edc2f3848d03e62dfc3fa8ba88e8f1d1c2f28101057a11b42f3875d14aa12446de475d8bca20ea3a3c5e5057a11b43ae87471b6d1d762f385e516361fd458547478be217a42f287b704e6040430b860f0c2a295406e85c50b0616744318609051e1d743c184690e8e26da52ac5f10bd217943db82730b9e175430b860f058e052c0e281210c121df43bd87530dba0ab418383090c5a293c2c1859d05d229544314dbd89262dc26ddc5e71b8d36e61b98bc69b6f17942338b109b6b123c49b4b2b896a2caa6d9c1370346052a6d8c5cf0ba6017402f847e9b5f179c00d837a9b5b04244c5487d8c1e10bc0e8c1d109d9216e2f4898d144a04245ae47f78bca21f4247885a8fa717a442b87d302121fda6d5c27504120b626d4c57909fe15b20a7c4f30b0a053a6d3c8611eb936960d284d709a20304577881e8e330cb42c187189b4707cc3014da1819e40f21eac3d51229367e48284b91229114e22983588d1f0cac126868e8c3318640c44d579aae40f24b6c4af12d9366e3c4849112e52ab627f8aac9b3312f40214d97809a02422cdc59b1d65365603b825f1619364e0c283cb030d364630b81868f0b0ffc3c24d8f882616ca5ebc25f04512c8620183a282e705cc5fc817517a905ce0b9816d17ad05be5908d8f1a4236c40b78dbc9b1f363c6c881df1b261a046d4816f1b6d364e6dc816f1b551a061ff86809b23368c0b78db49b1f34646888d1b07fe077c340c33d07561a024a4c1ad12920f7c2608031028136360f183ff0d0116f608685bc837306e434e86ce9b133f2c0a94d8781d204aa6c1c2ff031135f60f382229af7102c5a24d7183ce1a526abd04104d535561268fc49a9f095c39e4d29880234a216bc27905ad34e60f0822d1c6934ce0ef82009a5f0c142bc88989a5b18e42764a8d81ea2a321a9c40906a60e92692c7110726003e0078cd1802a1dba320c57719a10abe02b8059055d0aae7ee82af0556015c2248640993f3f9c32384491491180e64f85c70c05327e64f86089a0f0fd42134d01896626f267fc2f505410aae15582af033604aa5d7c40b07b92c7645c848f11652bce47e88be8e8b10741b485b90e8a143a2cfcb1d0b3e15aa3a3c747175d1c9e57984b315b1087e10f8215004911ee23d847903cd0d0e02a8726844f0fec1a1839083d3089c11181e90ad533c607a82e08aa700ec2a94ce3832e04aa66fc33d075611a41b84cd189f215b2664c59d0ad9331e0678062996b13fc5c9411f823e052a659c5db02c20be477d41fd83fa148a651c3ff03be1a0264ec1091f41326e13a82d69933401c031410d821a182264bc2750d9114be1ae8415078d0efe01e83bf0a5d32463188b4298d309e418482aa975f1454430c207047920f641e84b910c12e6617b8f0e972715e4788407f83be40742624041808201fa556c5751559264e25d8c688f67264c671408385ee020a021c0c90085031e06387b2811f03140474b6f80b2324237ac1910de92d961288d7c8d03147c340808c96bf0edc01f8062968f1abc32f8685000a0802185c06d0615046e0288f9302352c7e2fe85b10c592c56180861a961b03748084aff9e2e)) (q (ReplayFast.packedGroup 6 0x348203ec18f068e3434051814701ee03d409f8d0b0332345c19a807d01560c9c26381a103ad0d1e0c881951a16345c6888f9508fa0e146898d1b18be34841d9846f068e12a63158d22868f36341a380071d41126623e839e892f147c19e83ff073106e67a0832b032a06e21dec3c1077912561828089031911b631880c10b4a10142e243a9875233d41d88f4c87530ea41d68d0488bf2c4c227c8fb1a96124c48a4429990632942778524836b03340da43f197860cac5e243ed963a22fa1f4c3e91bde0fb468f43e987e20f9468e436181a2318c1b0439787ee13941d78428869b0fe41a6437d8cfe1a921b0c3e51a0d0d3606883bb18c610a2179c04f1b750aae01e8780852b011413bc7ed0972208210ac74b029507967b08f9b1eb9076603980770cad071603980770cb9070e41c885f095e20d20dec3fb0ddd05ce03b807505e60bb20b6c07700ea0bd479d41378afa0df2088c5fd0a050426084896309662582084c4b709762a92082c9730ef1039603b80790285031e180823c818b09dc0818296816317c47ff8c7c8103172c14a406799ce0092009c46700ce004c6bf406780ce004c48a40678026131c48840498e82143a021c4bd11fd004e16380430162004c024867b018a038c033865f0e0619647e68709057a179c30b85e50c2a17a42a7851b0102031c2348b1113f62afc5858827148e12542f8827309ba18243018da30efa1dec0f7850d136e1b943a986dd047a369c1038a2d0106218c28a877118d6039c15540c78a3631246158c1f0a52031c69940e387720eec62640c58026010c33d80b10bce179406280e30772153c294851b1856314460f8c3518d63ef41b040e3808602c4009804900ce197c38186591f9a031433d85e70bca153c294851b01c630ac234849509ba10ca071c5e70bca031c100820303ca077c60f846916221b1458540c784b2092c61e40c58026010c33d80b10092179c2f2813700ce19643848fcd0a9e146c0408c2d184230dc059c1df0143092c10040818cf20e5c1ca8c2b01420054100406987660dcc6244043802601a45e38469177a02c42f385e50a9e146c30b8615177e2f0c12581df04021aac35786b30cce1c0c389808101660ed45e680c517660914119804306d22742062c40319d502ce2f385e50a9e14a45e88bc3161e12542db84dd08662f32040cbc7179204dc33c4069802619ea024c5e7007601246dc4013802600ec0238bbc802702c4059810102960af422f8081018a004c29f80c7078e179c02783a706f6039403484e518a62f34071906700cd01a605880b30202052c15e845f01020314009853f00d2031c1e385e7009e0e9c1bd833b0bca183c27685e902122de4448888d093228cc5d48bab150a1cb408282730c8a07bc64641098bce04242338b7082130cdc2338b72818f183c27680c680d3183c276810102960d7406383c680270e9c06d83c3078a01a4024801280d32f1c60a8c2b186a3124066824b0f0a1a0c6288069187d004e23481091792305c03380cd0cb6197c2a987010e06004c1b884b50929042623480db0212019c5dd8bbf177a2f0c0ef868101a62f440348407178a10e40ca832b09ba06d424a87310d3d042632c865f0e121c0c639849507e6137421c40c5820202cc040853f057a052c1d380b1018a04241e28111182e30545dd804900ce196c38084bd19bd04460b583a702da036c22f86170c2a024c7e8822b047a00dc0b98c0317fa2fec0ef811100ce2ee2088c6590cc21c243688111044e301c32a8681181505ce06d805d034a3e54703881f042a133a084c0b302020af404080c502d6052c22f83a70bce185c30a83c7009e06b4072816d1d9a02543b3837b015608ac11e8141021200ec03386590cc21c2436880e3022330dc6028f411ef63102084c05d0c2e18546d28bb881cb013c2f38c17177600ec03386590e12038c1bd40c587860312063c5d308fa3e1c7ca83530951031630784ed132502061d380b302020af4072803b00ce197c381865b0cce196438480c70c2e06340a5808102e606947ca881f0982264a040c6170c2a091401d83a70bce17a40408469092e25444c08da3128902060888109018a0202084c3a717b22f741e0822717b502060409071021104461d38c23183e089c1e0811082130e9c61a8c39078a0f0411383e918a5039630b8101031a179c2f286150bd22eec5d9853f02ea2ef41228bc30c9a08cc4a3894d128a11a419b40c7820202cc0a583a70076019c32d8667021205cc07280c682232f6c6109071186d039601d83a700ce196c7dd80e51d59042630b8101031a33c2063cbf917aa031c5fd823317fd02ce2e785d3021202cc0e240e3844e0cec1a6839107ee315a059c467038600ec0e1810907360af405881b1074e179c2f480670cb6197c7dd86a10e06125c50086090efa1e1c3a186fb0166285c50d89f7022228547bb82a9002207da059c101021211f41cd82bd074e070c033865f0e06125c50080b30c121e1c37d877b0dba1df436a865b1f7619647ee81b1037a36cc23680e3025a113c0ec446d8786137c5fa444f833629220ecc2730bce185c30a82ad01c6043c0b58fa503b20a5439380d903e609144d941c3821211f415e80b103620e9c5db83c10786038c5e38bcd177e2ef45e180d7038619fc7c187030d361b9c671812d092e) (ReplayFast.packedGroup 6 0xe841d3846f1a120384123812a81f3103c62f8d15033e00c407c83a10a360e7c1cb812d02533e0c5a38d1081f3344462f80f91f06197c3448fb7074e0e5c68a8cc7000a07fa07cc0071a1203e404f81971a1603ec07e8d11025a04a4098c3c31a3d04b60038d0901c211bc09641299a2a0e5c0188bd3074a146c1ab82031a461acc2db86f30b2d03e60038d0901c204a207bc6912012078c07ac2a703fd001e018818f1a4603dc00382051a35001e003818f1a46345407a8d0b04c2345c12f8d1305a2067c09880e118be03e40d08147207e343432c865f065641cc34e81bb0956055a07cc007031e348c68880f904be344c0558d1504c2345c35b82a301ea342c168819f033a04fc6878d3906520cac26381db1a1903e6003818f1a46344402c80f51a16098468b825f1a260b440f18d15033e04c405f806d072e038401886ab20123f847e586730426055c1fd85510ce903de003818f1a46344412f8d1303c634540cf82611a2e02fc07a8d0b01f203dc1cb8bd30a360d5c68d85650d6208020c7c18f1a2919d624d83e31a39188e802903e831f063c68845d3800a3f622b3c3a70ed5139633783430a3600fc33c418f8062063c1fc83ff1a3e139468d418f833e317c098805901ea342c03683970ce6001c05f80310ace346c0c786228acf11f41d2839f0a360e9c3374131800e02fc05580f51a1603e407b83970062008c01480970332345c1af8d2318be34440988d1b0a07063c3c2413197a6140a003c0f901ee00c45e98131000e346c281c47d0a05139623e838c800f001c69180290046067409880c10186344407a8d0b072e147c1ff85671a1a064427245678186019432b878518bd140e7bf83a489cb06846924007800e0e4e3158d168563103c68d41318262089662f80cf1a2904c60038d1702620ac403e413187e6344402c80f51a1601b41cb86770ce63edc38684131a4604c420484011a36347c28f85d307e6195c1c9413181ea342c036839707e6344402c84131a4619cc3868d1d081e101468d8d1f0a3e413462f4007800e104c2818fd5000e139407a8d0b060e344407c80f7005e2f4c098851b06ae346c2b282251a2515960cc839701c200c40f182d103aa07ec0ab83fb0d56126c68e8fe107c615441094225844a159c35041318a063f5400384e501ea342c0cc83071a2203e407b80e1006200bc2b286751a3a1abc1128f791a26126c09846758062001c27280f51a16066468880f701f215942818fd5060e03840178675044a344c16884a102ad19d602c8bd30aa218942f185670ce91abe02c85510ad219d63828d128acb2f4c1028d1b0aca0fec68e45658aca16743ca420588fa0812281c00709ca03d468581991a22016403680f901ee0e5c5e986750a060fdc1fa8d1b1a3a11f41ab83528a0700c407b80f9000e197c07a8d0b033201b41cb8d1100b2139433a8029004606741f980c10d9e1abc183802f17a601946868d15065609bc2da85031a360fec68e85650a3607ec6898569044915962d985650d4318942f1450397a60d5c3508ba489cb008c014819d0186034406084071a3d001e0118029033a001c1efc0c301a203042028d1e800f348c07a8d0b0332344402c806d072e0f7c27286730e1a001c237847d1a36147c6688398800f1394018899b1a36344428f805901ea342c0368397033219cc802870d0342001c62f44e581ee03d41ff83fd1a3634747c8835287bf17f428d8d2301ea342c0cc83071a22016407c80f7072e00bc5e985e309fe089468981e305a2139410985551a3a075401883f307bd1396036839701c21aec7f08fd52062055c1ff83fd0936346c7c78d1c844b08a463b8224872f34441a6c2571a2e096425443478e2634641d384e501a20d1c68d805b07ee0e5c19e85b50b6e0e4c691851b0caa18ac6898d1700de06541958d54868f3464272834718be348c01f85b706990d1e1d384e50362034420a841100be14a41c58c5f01be34645af865f0cc61a7439186e700f2140c1af834703751b9e06884151a3a0fa41fa84248d6b033403140d181a2317a33cc38b1a31001e0318007072510ee15384c4833b317c0ce81af1a2d06760ce81ad1a11067668882a704ae10ec0ce8d0d019a33e4687443b8d123edc68882a7098a343a123cfbf207d079e0f38228833f033c62f419d833e06741238d08873719e468c42478d6a342a102c411074904c616881568023348c1fc80d70a36091c05f846f073610ec6848d110017066c02b82a7001619cc801900900220812005c00b001a04c224cc5b701ae091c12e8d111a26343c0fd8f8d04d910ee1ce8498810b348c05f80ab07f20ffc1fe8d1f1a3634741ce839b0dce13fc5568085098210ea373c4d11f1d1b7e07b8a2a8d8b11f40a546a5849208b46ab8e9704191a861d380c3207e317a34fc2290af23e1210ac011040104d60a3813482730fdc1fa83f91a363474691852906a504d609c8133026a08521c6c3c307191a6e0ff8fbd207d19fe2388d208cbb03440314657875e3482136c22d04d9075603781d48c9b3dec68546238a3e0ffc38690090726174e00a808c8b97035c12c83b10f09154e2538f8e8a1b31ec68745039a1a037c0ca835f1a2d13de000800d0e35133e82b8d0885c3068c25382e10dc2188c432438585f206321a3c32b1a2d068662f818f8766))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c339851b0e4a401434c8d19069600ac31b8ba51a3a348c2aa85b70b2900ae62f8d15074e0342005c02b010a01f468d800b0a362c8404b877308fa13ac654400b80163474691807d1a36100c0ce805f010a025c07d8c671a261554688801b1a2a092c0fd86b30de6418c2c940978016347403881291a2a3444125819f001634740388c5f003601f468d840309ca146c04b8d208253006c68a8d110496317c0cf80550ba61dba07dcd17033606546848d0d03ba168c346408580fa0f0c68d400b80fa346c095807d1a36146c1e180851a2e01f468d8671003634540cf8d11049611bc00580f8810b01f468d840300be317c68a8d11033a319c68983c30c6e146c09481fb1a323f3401f8659198e0ee4690401b80fa346c07d8d1f0036021469183fd1a3a04ae1e1863681f73454688824b033e317c07d80991a2e01f468d805f07f20fd46918d1d00f20d7a042c19d00fa346c02f801b1a460ff468e8fe907e63454688824b033e317c07d80991a2e319c04283c30ce1006e68a8d110496067c62f80fb0132345c03e8d1b00be006c1af40fb80fa346c003819d01f611f409e40fb80fa346c003819d026a11f40a040f78a3e03ea03ec07d1a3e03dc07dc02b1a4503de62f8d151a22092c0cf850280fb0dfc68a8d110496317c0cf819d0b9603dc1d883f71a46190c28d807d1a2601dc12f80c100ba342407d812b00e21e4c68e854b0ca901f66888c5f1a2a172c691807d072504ae02a812a80fb34440f1806f07ee317c1d88d150496067c02a807d02571cf4095407d98be0ec468a8d110496067c03e869a8257196481f407d8336342468a819f054601f2094d061155a34a207ec415076e0fa41b0833f0cba161432c86fd07a503e623e8d0881ef346c68884131a46172c62f40d1833e188a004cd19007e0eec0a383611a3a198c39186591fba0eec125819f000e2f4c204863706a60e2c2378d19068e343423e84791a12026468b814701a204bc09580090b9a25542a9856305c103460cb813f1a150266684819b099d025e1d983b91a363dbc68c402d89f21462015cd15005634340cf8c5f1a1e348481e865f0d3a00b41c9408d85c6342a016c195065613840dd402b9a42067c2df8407005602346898659005a3442046cc5f080e40fc1dc83b31a32346c294838a805b001c0ce8fcd03f61adc28d82a3014634241538d1704c20cd42d9855116c900ae62f80dd0b7e101c0ce807704be365435e805f008a342468d8d2108e240fc83382271a3a19542b4851b1a520e6a014c34b0779006e003802b003600b403c8d1d07f6346c29483c318c1003e6868c5f1a2a344428b8392800f00c404b8d1b011a342c00383f307f603da003c0071a120e5c07080230052067407c80fd001e348c04c8413018203440328d0d02ca3452068c0fd01a2025c68d865718be04a43898663207d04a604b8d1b0cae003c69180f9082602346858031044e03de07b8d1c801f345404b8d1b1a22147c07e80d101f2001c6848397004600a400781931a1a3aec62f85cb1a3d03f607c8d11012e346c0038d09072e03f411281291a46147c0058d1704ba3454689849903f6347c35987130706125c68e8f6d1a3104a607c8d11000e34241cb80e104c2097c68b8d1303360a9c83440fd81f234440468d0b000e34241cb80e1094e3474038822501fa348c1308d170336415207ec225011a342c2538d1d093603e468880971a36001c68483970a3e002c1e48d170aaa097468940fb83360e4a07cc0971a36001c33f8d0881ef129c1ee4099811a342c018802f00de01c468980991a39027e2b48bd6813310342b4822902c60f8a007c711001e0e62046c0071a12344404c82a71a2e023425440999a2a027c68880971a36001c68480230052067404c83f307ee03040328c5f0eae343204ccd15033e026204fc19f011a348c68880071a12065c04b8d1b072e038401880bf04c2097c68b8d13054e0b4407b809902ae0fec24d8d1d0b5a0f8a046cd11000e34240cb80971a360e5c28f83ff011a34540cf80f9054e027c68b408d81a2025c68d83ff1a22001c684819700da015c1cb86771f6e02342e98c5e81f3025c68d83ff000e34240cb839700da344428f86e281a3008c014819d07bd026604b8d1b000e3424036819701c20e5c33f9002812f344462f80d10a3603e415180071a1200c45e982a70132345c04b8193032e3434685840f066a03ec07e8f7b1a2607ec7e686590ace40fa04ccd15000e342462f809901a2146c1cb80e10062067c0948411168e3e0c095846f073e0e9c27b866e82530e5c0cf809901a2146c0ea8d13000e342407c82a71a2e027c151812d0a1a04a403683290c9904b6068852b0a4e348c07c82a3006200740118029005e06745e985b71a3e0e3422b828d064e1a7c6b84129833e1434137800d195e1b3204fc25d1a2a344c0cf81d48133317c0968099013e0fcc068851b000e34241cb80e1006240fc1d3839f08de04a4095412d813e001c68480e10cb23f74095846f025a04e468f412d80620fcc070809f000e342432c8fdd025611bc1e1839e81a300c420783a1026200c420783a1074e001c684841501a2317c096809f0336065c68b8d0b1a2a0f0468c8b5f0cc61c8c0a3842710820fa20a3c5b7095104fe01f836110823472096c031081e0e940038c5f01a2) (q (ReplayFast.packedGroup 6 0x130c3da41b7819a32640db43df90ea0f5625c885087a7200425c87fe84cf099c2c78824879f33742c58ce4879315f400d43c189fe16a444443bd902e12e440942ef83962862110c5e10726088417742ed80a2357a10ec579043a3cb417685d50bbe186c3108b92875315ac2b8825f1af90e961d28a8b083e2a421d2c41b08422a821d1c587083216e21b0c58506c216e209fc13f15f204aa1cfc06b00e234fa1acc4a308160d621cdc0990dc10e66037806b00e235821cbc44715a90e461c884da872b18cc58f439388b60e4a051c1c901450e4e22c8034872318cc316438d897a2cba0d1c1a309d90e2e2f685851906053c65081230f0634e432980d70b710e0e3a187530ef20fac3b4414f8bda053a178c4310b89078e0f18251041d026604c82f08703121448e42e185c225dc25b8b4c86ff01dc39f436187ca155a1afc66d0c0d0d5e7d78f011a810d4e4a284b912850d3646688d3090a233a136c26d0e16089a145c63505150d1e2778776868b086c28381ea867f0c9458f4335827614c207fc28901fd0c5e2d48eb280e701cc11d41d39ee60d6423f40d981b2074a174c96b12f90b8e2f6842885c312d425e899885af0c2416b42d1849206aa07ac25701e90ac617f8d26851b068c1c042818aea167a137c2ff15dd0576285815c84db0fec1a240fd8c6203f2131c575199106962ba859a82d306940b442618aea27ba0ccc199062d091e2ba85a08453058c2c04225832e361a032c065042b0ea41d983af075633ca032c065042a0ee41da8cfa842b3d1c1dd8cee80cb01947a4420586963f4a101c2630b1a16ea09bc305026d048e0918608840304046ba41ff8bce1efa0eac307105906f65a08a0a836b0c945a1406580ca3d520d0c4211eb5067e2358336833b1aac3338d9920e1063e26984d50181058e0b1848b1371058e47b848511f103be23f80ef09f9055e11081ea829304c4290402d8aee00b20a3c2790ee104362f6810d0b7102060f987430daa0204288413f89b2169209dc355073d04e608b811308b904d620083dc809b06240268186826301c40de412f84123502079c0f308a9004627d8010825b18ec7ba412b8bfe18c4316412985ce129208cc117000903f62ce862c81f70c0414082a081f30db428740f79676034626385ef1242131c2f785f1057a29b2051c305030d026608c82e8812f12e4583408d89722cfa03ec07d1272247c240892c810b0a14560407d87aa123c3e1407591fe2414247890e80cb0ea41db8cfc809f0c0414181130541006e2f48b14802b16142dc40118afe1462007c4f10db5002e17f8f1c801305d4347400785fe0ce2001c04f04610006688834d001600240618c5f0002000c03283f91a46344404c83928007000400480df000e3474686800f1a36002c6848c5f1a22000c32c8fdd1f9a0f0c338863708de146c10a8758800f002c68483fd000d000e6868d110016342462f800901be00040078d1b01861a1400d83c3000634647b784450a3611bc5a38f830eb1003e0058d0900120fdc1ff8065000f003c691400584fe33fa000cd11002a002c6848009018602ac62f8007033a343c0ef80010cb2197c8058fcd0d3a07fc1518d150d4a344c0028329066a34340c981b50ec205ac036808c800b317c0ce8d0f03be002406180ab002a000432c8fcd03fe0a8c8058d150d4a344c100800b1a1201d47bd8b6f032e342a000c0090186317c342801100020012008c009001634240c98d0d00220192002cd150016342400480c3015a317c02a873d0ce63f6405b865920120014237903f04020e9c1c4851b0746346a03ac00b1a1200240618c5f00de01b404d8d131a1605247e0401b98be00fc00480c30d0a317a00ac00b1a2e00240618c5f01323442008c0c3012e317a005c00b010a3454688824b001611bc00886590e123f340d0801b01ee080400a83948037002c23780110cb21c240d08d151a22092c0048fcd000e347c06f83f7072200540ff82a30145004662f8009018634841d9903e8017001c0ce8141026a04f2004c07d1a36103c03e8d1b1a2a344400880091a12066c68b819d032e342c03a805f06be348c0058d1f0b6e319c689824b033e034433086d104da343a004c0090016347c00d807d1a36017c68a8d110496317c003819d02820a8c06886591f9a1adc0ff82031a26001428d807706a633340608d1d1a32097c07e8d2281a300240058d1f00fa346c62f8d15033e1a6481f8d19074e00ae1a5839e8013002c68f807d1a36017c62f8d151a22067c0ce802b1a2e319c68980090a3607ec7e68659012f390469040098056345c0058d1f00fa346c62f8d151a22067c69083bb207e0e2c004408588fa346a015c01100fa346c0cd80f88023002c68f801b00fa346c02f8d151a22092c62f819f000e06740428d130022346401f83b70d320d0c27b865900e2003428d8fcd1a3a0d4c0ff84090546319c68b82a71a1204ec05186c48023021468980770016347c00d807d1a36017c68a8d110496317c0cf8055033a0d2c015867300e234742048c670182345c12f80970a36004427b83a70ce1025e03e8d1b00e23474204838a8057021468980770016347c03e8d1b00be34540ce802b012e0e8463380c1073e345c12f8010812f01f415840858016347c00d807d1a363454688824b18be067c02a806f03aa) (ReplayFast.packedGroup 6 0x126c18482790c1212343be877b0dca1b747ae82d7032e31a2078c1cf158a03c46c145958972133a2c9cd5916e9163e25984b91209086610c81ea8b1b12144c54381870224aa295c8d1091e23321f9c4c307d31704174c2e9097a12c459243bd877a25d44c143bd897612f459642e98b820ba21c6c52b07190e5624784851441087e215842f07e613341ca83bc83f7086463c419783f60ab40cb817101d2362435541598cfa1a8c0ac821f018104ae26c83e90255162e65e8cd88b032a9c25c8a9c88db2e34236457b94c62dec4e882dd15b1155e2f68556801715ec2f3800a8ae7356c6984569947612e451c45678eb6248a079ca810966299a077c3030586159c150811701e603ba2b3c5e1050613f22b2c1070541149e4b384bb0972259228fc51f0a4d158e2b18a51097a25622b1c4bb0972255a2abc5ef0be229c2280cfad0c1604043be81870dca14022aaca57095e29da2a9cba7096e26721c6c38d130914be0128bad15ee2a0c4f68519157114b62598a828a5712ec25c89768a4f298425b89588a3f12ec4ae45198412079228bc4b914ad0ace5468085810a0aca288c4b9095e2732286c30503fd141e36389de83a3132c0e84503864a169c6484501829a36aa27dc63f1ed5126624c8480888b11142598d5289ef36d448e44e5895a1e7a26dc57f0489135e1818734899f123c2428b34897f26244bf442d885a2492213c4270953321c4c044a189422462252c4b91211128e56d84b9159912862428926893312cc59544978b063242243c933091e245a240cb4909722dca23fc48f16b911e657a84b315b501360268fdf1b0511de2b5856d07ba00cc11141e983d215ba236c99716e1117619280c088b712b42598aae88b3230c24288c488af329c65540438086228a22aca8d08ed11165bb84b5165d10e6265817303a110c650d84b91419074631984cd077a0742216c485122d10a630984ec884f12ec6424419862613341de4413885a121a208ca8d0565014e18f8052853703cc14d440d9f4206f21edc3db0ad5001e31f81cf000d0bbe1778eb2823f16742ba811f01f9102e44f84bd11e9098e2508eda823f098c08f44099b1e18b20e8c1d10181101e26686e0866b1b846c1431982023eb2110c4cb099a0c6c1ef41bf899a0f7a0b9c325072904fe2ee85e10669019e18c81730c6a0ac403384d7027d019e18c81730c6a001c1588067037e32cc1f4862c80cf0c640b98635000e0ac40df83e904421a4c2eb84050502019a110c3190c6a35bc3164019803208821bfc01906fd0e4e00c8392831f00640c740fb803203ea008c019002103ce00c80f2880300642804139803204e209fc019027d000e00c800287ef006423643f380322be21f5c01916190fa600c85a48463006411843e3803226ea1efc01910d90f5600c8c6687a7006476743c980323b8a060c01901810ef600c8f62806b006401a437b8ea61d32189c0190c660c4a177c6710a61072e00c82ff0c6216742ba85c31eea173c2e884d301fa15ac57c84a7039636441778d831b2e1712198c5e906063dd2197c4f1028d0a7e13c82d70612147437a832f01d205c40a99073097d025e04b84c30dad0a5631883c8851b00643188ee30b89098e12e81e906b235c208fc6cb023e098a13bc4ff0b5215ca04bc09715fa12b457d4097895e025a10ec2f70439025604a802c84cf1d943b1419f89722c0a0b7c0190a5905262d48cb4823f14145d7411d8af2186a083c019022e2762053c6df0279017e27987fc804f18fc7cc4023867a328a00cc023058e006414a854b014e0f8c3d74019852a017c08383c7004e00641bd41078a8e0a52081c5790ad902e60a682d6816b16143b1405385f2221a022cfcd0cb2331a011c02300a6011429f87a8808b014c3dd402380460f7c2a682948047008c02987a88047151c01183f310cd008e011804481070c2455d8f5c808b320c3be874309de142c02280f90a1e21cc2a58266808b0114410854b1099008e1de8c830efa1b943a184ef0a16181428d805300be16d4287835d00460b3405a82650a9e0f1c20a810d0b0a1e6c3de87a10602020c2bc8da70f4502d62da850b0bda181428d83e90a9d008e2da850b0c0a146c2a78c830efa1d0c277850f06ba3ddc2da805f078e105415a810d0b06029c3328022814f02e405384388047017c1e386d50032014c011811d016a029c02f828d09861b846c9878d1fa205bc3e390190f89014e15e805280bb17b402e4053808a014c13b405d8b0a048a029c05d004600641ea80530586047a029c1b10a960f540cf83d30f9a0b0c16588750be21fcc13983bd10e6014c058848d0c123ea4184830f061a1df43c187870206041c40487530e721bec198829f04d2020c2a3853f10de219c43587690b0a13cc0f7814887ab0b2c0cf887507aa067c1e982c30be21fcc30483bd00ba1df43c386d50df63e8419881010e1d0f560cf83d50a960a7e14f87e087ab152c16183d5033e0b2c43a43d5833e0f4c3f985f10c121df436a85470a7e01747d0810110e60f54421814b039212d441e43d5906221ac1de85f10c121df43728305070621bc04185791b4e20220cfc3d307aa0b0c29f854707d6067c1f9c4b91085067e2f886090efa12e436a8fa1033e211a1eac2cb07a90fae25c87ee87d3017c19b852f0b790f963198d6a87c7))) (q (q (ReplayFast.packedGroup 6 0x46306877d0e86003c001809704f61e2428b4003801e035c7b087830ca603bc0fe815d010e000c00884b9009e089c59c404f9ec21dec39487830e72242422085f1043100467b087830ca622bc25c819f016a2c02001c15d01e6021c0fe80ef01ae003c14880031ec20c042bf87830e7208f410380110976263c0a7898c802312ec454805f114d000e7b0877d0f061ce418086e50afe369c02784db011600446658375000612b41a784b9054a2a5c1c38b32854b243402f8908852315fc18085e906221b5a0fec54301e703bc2f8800f012e366c07940ef81ae3d843c186530efa1d4c3a1815d010e07f402185430522035c00789170be203bc0824291852a057630282cc81df3d843be86e502ba025c45982dd01dd09f62ab86070f06194c25c8a5b134602d452c400f84fa003c134427d801e233213dca510ace09b625784c314bd09a625c88ca801f003c48884b91201089e59b80b5137d07de25a8b58826312e4502400f81ae3d843c186530efa1d4c3a1800f010e152c0fe81310882151c252830305223d843c186530efa17c427982e5028e09c413e827b03ee24f446f80b5029e22ec103823b1ace3e2a0fbcf610f06194c3be87530be218a40828f0509720d941b781f702ba238405a88ac83ef08ac0fb87ab0d4d07f648c891d09e602d40a788b3040e031c47f857f06c21de448b4131897212ec450400f8262110429f854703fa2324007893a83fb13cc36d84b9118104c629f80d71ec21e0c39c877d0ea61b542f8854b1232247446184f303fa16143b4805d04e631f47d086db0a46148413481df008e112c2398131061e147206bcd370c0e1df43a180d7044e28ec51b8789148214e451b8a3d1a6e181c3c187391486017c2a18a44844f34dc303877d01ae1d0c1138539012e239c3c488ec844f23a469b860701ae1dec39487830e72239c47788e30882086627982e507121494152834881af15a429f83a71a6e181c3c186530e721df43a9854b04da137410c8ad315ce2ba427985850ed2017400a852107ea089c06b870d0e4212e421242198a9634dc2a38219094509b62a583a71a6e181c3c187390efa1d4c2a3847909e60b64569881d15ca206c57484b90c5204141c5814f0b0a1da402581e1028e1484226826c85b3151c69b82198c0e1df427988e711e223b42208218853717a426b42838b0a1da41f385b8827704ec4f8425984b212f42588b3284b325b44c34219828e0e2a0fec4f30b2207f20fdc63b05e103ae036839e811f03ac64f407f80b201fa01cc039011d04c602d81308373034c0dc41d5894224fa0c0c0cf1aad04fe12c878480231d44008405f8be6017a09dc083157904e625f848f091225ea08cc8e70922238a061c8d7090a2362052c5d9027d021e1618087014a001413f816d0a7208ac2f486050a7614fc04b81bf02d60464089813906e604ec10c8229020e17f4191835500ca14c421985b10b5e13741f580c1018618ac0c08f391e4206e475541bf87e625c209dc29b03f61002052c2c1014904461318970814b07ac04385390a7614fc04b85fd06e617a41708111027601942198437014a02ac0df41118c0a08a418085e105060a7408882d90986075427342d98c0a08a41b9809708661114032852903020b620eacac31676101c31981bf030e2c7c0d881d485c3132c2698b3a85b33d3479085b71e9d06fe26184cb037e139a131c4c309cd07ae26382ba830303cc1b5836911fd021e29c808682232b240e140878a76021a079c9170972241a077c36b06d22a52043c2c3056a021a057c4f1051e1184364408781de021c05781810bd204441c08163095a130c079418187020b84012852f0966058e56f8a691706275c28c8aaa82230bd45c340f397422bc453d8ab30a322792043c2b5010e03be31a8180810f14fc0778087072e0b0c01281110bde17c40798a6e8223044401280970c0e1e0c32989691b3e12dc25984211ebe2512088c6050fd1021e161808681e712dc4ad409d93d612dc4a5408781de17f429f809701e6058c26181eb013a15540438d371b3628ea043c087022107ae2f886070efa0b6425688db1262366c19789e0822318cc06889a70c0e04263c386fb0f06194c13287190ec503ce04b851b0926042407985f10c0e1e0c3298d9f0966108456e8f5f11650426088849b021205ac0f5826306c612cc2108a3b0d0e09944d2436394de366c530426394c612cc53f41eb8be2181c3be87830e861d4c32983a303d613c43bc87890eee0d8c21f88b31db60f4438f864f08423d7c47341eb8e4e27a42f886070f06194c28c8f5f08422ada088c45b0a3e141c2f886070efa1d0c372875302222e5c3c4826311ad044639381e5095503be16182c1015f02bc1cb802509a21eca057c4c70a36042418180af0bfa0444019839d01dd044618180af0bfa17a408885dd0bc20a8408381eb1ed211ec2984111860602bc088829d09b213446e889f482230c0c2f481110ac912ae55b84ab1561124e2498d9e865f1b9416e8443065e2baa16cc5f10c0e1df43a986e51166235c2bd891b04c709e416e820905b2098c56a443f8c0a01f42f886070f0e1bec3c186531166246c1048a89087e2a9222dc5070b2e32dc104845a8b2f35cc1048aa309562a9228fca1d19ed0e5e17a8b90832f0e5c56941098a3e1ecc4b481090be2) (ReplayFast.packedGroup 6 0x9625c84ad0986294a00bc26d14a1003e2b38003802e03cc00785f1000603bc304877d0dca0ef40e481150606023c05c8186802f003c0de82730be23ea408080f3002e142c00180ef004a0ef4047c1c914f231fc54f84b9155100962f886090efa1b5463e87870df61b940418138802f003c1de8025000603cc2638016804b17c409886090efa1b54051800f000606f4012808f013a267464e8b7a813b17c4304877d0daa368c4a58c9d13a9023e04782730be23ea408081c918fe02745cd84af16a102766d18416804b003c0518131037a023c01285531b460272047c0b10be218243c386fb0efa1b9409d85f10c121df4372877b0dba09cc7d480b1008e0abc6d181ef0fd626c418482d71eba31a432882ad0dea0924107874f0d7213bc0478c96827317c430487870df61df437280b104e63ea402383091eba0b4419640a38146003c1de40a3801e052c00180f3026217c4304877d0daa04e405186e5029a0b5c54f816119762cb20a5c1310be218243be800301e6003c36a8139014617c4304877d0dca053416b800f095e12e4554816116d504e60808115081903ce09c800f01e612e409cc00f0b2504c6077800f8262131c00741318576003a082c1c515de030200bc1c9022a0c0c3698186801f000c161800e80230044248848b141d00464fe848513f5003e0078011002e1214098400f801e00441f985f10c121df436a8139097a327403acb2709122c8a007c5f10c121df436a8fa102020044007800300ea0412088cb6109162c3a082c6050a8e1fa2008c01107e60412008c105001e052c00180110a86044421881c90be218243c1865304f6267c7af86330d5904460078111020900460828003039205ac26e800f0a1617c40a586090efa1b547d081010a8604440b18197002212e425684c31381065e2f886090ef61b7413982af0f0e1bec3c186530efa1b0c79b82a90ec609947af80d50b12161c10c8650802317c4304877d0daa3e84080816b002226f463f851082c7058c25c84e5139231fc28c8aa082c72cbc0b184af18fe2db2087c305062104164b88105001e142c0a5816b032e00942b98445021e14e424c4197860a003c2bf81050a72111424c886106ad05de25c89c2821f17c4304877d0daa3e843c186530ef613cc05a86bf08c6004600889ac820b150c00740c5896a2a52027ca9b154226ac1d28f5e802302c42f886090efa1b547d0804704e61dec36e86e50a320c2416b81e5055a03a40f081f906fa043a007c003001e00440278a23090a2852027c5f1051e119400bc269072a283c2448a12802317c4304877d0daa005c7d0846d020201d42548c9d0b19003e0a58197044e115c26e84270be218243be86d51f4202c4023877b0dba09cc15787870df61d4c37284f1020a3c140088d6303de013c36d84bd018a12c40bb800f08920a7c4168647061a1ae438e820d0a2a17dc76d4227844e065c13ec26904f7130c6564269940612bc2618a10844f065c2f8814b0c121df436a8fa1020205ac0088003039217c40a586090efa1b942c5822718fe028c05c8580844f17c40a586090efa1b942c58c7f0b0214644e2857a832f065c4a781970296254c4c98010832f104c0b5814b0ae600462f88629020a012c304877d0ea63c14278877b0dba1b9436a82731f4207bc36d804f055e0044224844b1b09061622181968297010c08cc4c3158504462f382d880eb07240a58f95030e061430984ed035a0f2c00e814080872a3c56b84b91595000e02180031236123c49a84c7008624a40014043808609a446640438222010c001811900ea131c2f886090efa1b9430283ed004a0b7437840f9891e237203ac0030c0a08a403a8547085901d600185f10c0a01f4147846511fe12bc26189128087000c302807501f2010c2a3853281f301d402185f10c121df43a188a5114613c407c88a0808712ec021419f91ce123c4754087860217a418840178be218243be86d51f4202c4023877b0dba09cc157875309e23c1414781ef052212ec3b880c5097a12c41a08649002e1144383848b06e101d618282270bd201d40cf80750be2089c26386090f06194c3be8753000610b4278828f052a021c242836d1201021e3028003070223fc1b0808703a901d62f886050006113c2a38487051e01d41b6827a8233000c08c88e70be209f42a388ec84fb0a3c1b688e4844f000c13e8227000617c4304877d0daa3e840b5827318fa1dec36e82af05220a942f3827d05b30c140cf42a588ce245a148c0470c121df43a984f11e0a0a3c0f7877101ce0d046618c7084fb09f4461848f118d09f62f886090efa1b543028fa100ea119c13dc4b51229095646a84af11b5089e263845884330c3c34b41fd952a107c552419f8afe0c420aec593097203ce2598b4a81df2b3c25c8adc81af16e43d8401588420052057c6050a9d013e7b0877b0be209cc057400383d6000a008cc81001f012c78284f10be209cc7d081ef0db60abc1a080e70c96192481b8451093a127c17d8edb05ae095410640038006246c25c890a8007035c007800302ba021c00880ef0a8609f402740ef8022057404385570c0e1e0c39c877d0ea6000c007857f0a8603cc027819f14e603bc538419f897229642bf83010bd2017c188852c81e7292c52680ef9a82081c063404f948e2974532880d14d1)) (q (ReplayFast.packedGroup 6 0x13e07285f1021e007c2a186090f0e1bec3c186530efa1b9436a802d0aee15440df80050bce142c2a3853919963e4c06f8573191231f40238445009e010c24c81391eb9013e3c18653028e013a06fc2f910ca058417680de821f15dc0df85e705fe18d430d40e59676007e00f857f0bce043c0df401f8276150c0df860509860394001866b024e009c26382b7058e007c10f8086803f009c202843701b6007a09dc1bf0bce0b640df80e50006130c09d8143039e0bfc2f882c7056e055c280825482af054c25784ad1379054e28889c0828703942618a788277001413e4111940e12e450840e5837e179c2bb802d09860c4417c801b01ca0f146bd8111062504e60418203035504d617c83108263085c11e41278bce13ea08dc59d0c81046611689c2822f09440d54115939e272c4db81a113a502fe4e589cd136e274c2238474803715dc01684f919963e4c05f85ad0036088c08a403184663602017c031005e07142b68135048e088a05fc6410f5a088c05f8b44822702244474107811a13bc2c54095812a22fa082c4ff05dd03ee2be862b051903ce2bc80df0c3503be2d685ab0181037e30f8034818f12d468040c38afa041200fc1cf01e2007c30c40bb8aea16741e6409f8be209e428940959172122445a408795e6079c0ea80c3027224a201bc5a91b520f9410b80368073009441d4037899a0c9a012c4c31451001616182c5000a065a010c5610049007e0d486e08037008400f85ad0b56088c1ee8570803315b42b7850507b9001600c8037053a001416082b5000615e40ec8117022605bc2f480c70436006c083861d06b6187c2b54037800a0ad418082a10bbe17a416080030af2006418881d9048a031c044808b042e03ec01b80c109aa2cea01bc3d90b5615aa00cc971000a0b0415a80030af2021a002c0190a720ad400c82c10006150c27c85470aee00b42f4803705ea09fc161800500a2055c7c9811b1a0608c418887ad086616ac31380de806f0064160800309f2151c2bb802d02f20b0c01b8ccb1f2600e42ff856d0ad6088c27e80bf08a500e67c98ccb0bfe16b42d582230286114c27e40378586006416080030a8e00b4302809519963e4c1148037022e046201bc02d0a8e3e4c66585e90aee0c0c18882c309f2142c16082a10bc2176c1d481e91ea200dc01c856d0d2a088c31680ab0176076c53540398bd20c0c15085db0bc20ea40b58551013e08bc30d8621007203bc0d58cc51d7a35443758eb481df094c1288ee480733b546b28eff19b600e475c409580320b0400182c30a8e00b408d80190582000c04a84f90a8e15dc01681790a86181416182c10bd23e4c07780f30986049c3128d7b0ad5049e1a8812681e717842ed83a9098635ea077c2290866075c205813101e604ec077814b1be63ac468281750071046608a8231044604462d687ac80f317bc2f680d1095a2d7201ac07900ee05bc1ed803481f304442428491162d02365b484ad011903b62778522819717f42d484ff07ca131c2668531064e14fc338825d04ed00966b8862c80330b0415a8019004a000c318833112e1009616082b5000600642ba84c305360fa200cc2b50582000c00c82c301da009430284c711e623f40f3834d018617c41848d4c804b03e401280cb152a12bc2618aa2819712b425c84c31531009608c80030aa2009448684b9123900960b5860d0efa1dec37286dd004a005c2f88309019635345f940258dca05ac2568025019717c4065827903ca0c2416b8c690a3a3534074c19101d2054c81381e281f3149c1c685630c1a1df437280f902da258425e8a9482db12ec25c895e81f317c4065830905ae35340b8835281db0b0415a800300320b0c076819f09ee14ac58e85f104ca35342de830901f207f2076c2c1056a000c00c844508260ad42b385f10c161dec36e82c100061544161804301da05b40f2830918d235343a7416d91aa051e25a812d89722a92076c5f10c161e1c37d877b0dba1df437282c1056a000c2a884ef066e3284025812d0106079416b8279028e31a40f1806f03c203b41578341203d04b616188d5096a083200cc5e905ea006409682c30032130c0b684c713c612bc25688fe82db00142c5820f05860b040b68ac3001e1ec42748f610f06194c5b48337041212bc47f4209939a2c941f78f5e82db05b408b811302de09fc2f485fd0b5208241aa8888841f0fcc00cc00512e217a40b682f504fe045c089816f167632cc0b080190bc508361b68aa484172e0425c8b54841305b408384ff02ad079e1c0894082f318dc762856a818f15e4063413b827631d2019c63703ce00cc10441598a8a0dca027c04f150d037e13f816d05d605640be817901bd082628281c483f307e45bf836706d62d4a0fcc36906d62cc20f4c02d0aee08c41d441e787422e9431b80bf03d107162ba82610ad5068e2568a7c833b0b6c5c24197921e12e448f4163847609142bc81e6829b0da41b589bc827704ec6c5414b99ca3cbc1d88f2682770eec1d88d80826304c449b841d120904e6104814e8263106c210890c822b00b4118814280f315b42b7807902dd03ce6628ed107623b2a077cccf1dde0ec477a40a183be067405040d986d6110402440b9802a017c59a40a38346036204ec8b7095e22c2047c20b05a9003e1088ce88007003c0018017802e) (ReplayFast.packedGroup 6 0x39441e7409f860a0472047c005059902261928d2a80fb100c80d4075860a044a00dc3b9003500ee06e803a80cf0c140614045807a011405e405f84ca03ca029c2b90039011e26685030791010e27980750a4100ee2758a1e806b00ec0db402f88fa19c200dc03f0d69005600285730036010c00a802f107615242228265006a104c06380810b061bdc6b4832c806b00142b980a5005f00546d180d8802b005400dc2c910760ae400e80d8802b25c459d809f00a602d459d84d1002a019c04f802f0efa00d436a80050ae6405480c874302ba20ec00584130ef207bc02186e504ea023c3ba82a300be1264023853f0035011e04f801510760014033802f0efa1b542b99015001600d40ae90190dca1dd420981ef12e21d0c3bc846b09e2011c3bd816b105e2c8c2f78c9701ce0d046c2405f8e86002c209877908d6011c17280e70682017c4178b23087a19141c486ab06660b8a02fc7430ef2006c1c1854b088900be59d883b0c1218342f784d1005e16540fb40358af22cec4b883050daa1b9401a80050ae64064080824100be01f4121818b040e22aa03ec579060a022c044817b072613544fa80ef00f900d636a8579167625c418280050ae640640808241030e063424a815f02b6022c02f80ef0069027e59d849b0086005441d806712e205ac00185670aa217c4304877d0ef61b9436e80f9016a0c2404f8f5d05ae31a4074848c81f3058410e40f381e6138c26f82de81e71a1c270876c81b3002c209401580ce2cec0798014816b02d40968a9a802b14f407c82bf000a25c4182862f09a2057422285670ae612640ff82730bea161427984130a9a025c3a280d90966005459140d9964e036459a40f992e20c142f2862f023903ce033813712e103c62418c9281cb0f541bf839081bf033434b40c78102099a062c4cb099a05cc06040bd84960cca05dc01d000502d625980c4814f336c78683ad1e0d02962a2883a80fb03fc01a407789e6417a03ac37b0ab1008605a83c10c221854207802080e7029c284813c80bf0a1c1a240218c0202d41e085a90a7e15e433880a50041005600a873300bd0136142831f173100be2678074804f01dc039401d800a00bc0df82c7000e181415d807c800f00740e7866b000e130c1458220803b073c01384c3099a001c145801d01e100be0df82c70c1a1df436a86e5017600bc0268905096623fa026c2ff039e0b1c003828b060e031c46a402f805e02ec05e860d0efa1d0c36a86e50972037c0df8445167612d40268b750ef20e0c00d853f0901013617f85790262013206fc1bf05fe073c163800705160c1c46b80c7a032080464d40bd8c1a1df405d8081017a0b1c45840bd817618343be84b9010202f425a89ce817b02042618510817709f42b94067818e05dc4e7402f8a9600bc0df80f3038e142c04b837300ce15f4137831d06360fda017c54b0a1618140df80f3005e0b1c04b845f0a76159c2f886070efa1d0c2b98081029a1de407c40678c7a168c158812b143e00ce7c08064805f019c163863d039615d429d859d0176037c2a58097017a0dcc22f803301f60c6c017811f0bae0a0423b402f8aea1744072802f1d023e2207dc4050d2503ce07981be81f327cc1a389c681e7001c18e831b039e0a2c33580fb09860c74078831b0cd6007418940e58ba231541408435042902e631880b881bf177407940d78c6613340778b43017f132c22e40b98aea0f5a05ac6010b5214fc08240919b4626ca01bc149006d021e08489a080bb053419b404d8af209bc17e818e803b036c048804d003a069a010c31704ee1854010404f8b520f92016c88b096a212a00dc369012d002e29c8547001601742a18605005a183459d87830ca61ce43be8753003500b615d87e88037134405c400b837e002c02e802d19963e4c59d83050aee179c027400b81ca06fc02e8577005a13e40bc86050016021c05a843306ba006c26887e90c1a1e0c38b82bd088a1b5c0a5804304ca163c08a40b58016014c59d408789f215dc30085e70c62140c08d859d01fa15ac18f83590a1a35f202ec1bf00ba037c05f84c70c66143400584cd0bce181405a80d7021e021a06bc4c30c660724276841501ae160c5a183250386106206bc08d021a1ec205ac1bf0c66143406f80bf01ca18343c1865301ae130c5618a79011a1ec405a809c81af18343c186530c66072426184ed082a29e406b808d0b0a1ec205fc54100bb06fc319850d0016133406f80e50bce18142a184c700ba043c2618229017d017626384cd0c66130c04c80bf0fba1d2440880f904ca017404640bf8c1a1df43c1877b0ea6194c39487b114f22b0c0468127016a02fa097c28508220baa093c4ad09722704272808d197604bc54c40df837e179c2bb831105f20c142a380de82331014276410f8c020a1418f8b431a56115405340998c020a1418f8b431a561024099825f013103ce1ac856a810b05a4042404d839e0bfc02640b9888a057436b8499050602e2078c1cf01e20cd2072c2b90015037e261801a8017002c2b380170017002c06f801f0005037e072800b037e0c14016857f0bce151c6658f93009f03cc0458244803f15fc504400b800a007c02781bf0a72000c00585f10c121df43c186d50ea6194c2b98c7d088a057424c805d029e037c11680c681bf01740a782830231)))) (q (q (ReplayFast.packedGroup 6 0x543198601000e000c0df85cf013e001426185eb074e007c304877d0daa12bc594868b001d016600a84c30b15007627784f31761001e00582b9003a104c00381be809f00542618ce0806b013c55f803515b628ec2fa86090efa1d0c563834700162b6201ac0350a722b6201ac00513ee14f457080350121013e2a3854d15c22b6451d85f10c121dec00a80050986131c4fb818504e6368c36489b309de00d456d40218c1a07ac05d805900f2013c18f802080f307ac3048059098601e202cc6090c1a07ac2f685ef00b211fc5c7405980b218340f5846d0c1a07ac30285370fd10166002860d03d602ec30485ed0bde016451285a9012a0c7c07540958c1217bc0f5860d017600142f680211449016630681eb017618146d1805901aa16a418f814907ca0af404a40d58c1a07ac05d802100b318340f586090bda17bc2e485c700b20a5c36c87370a1e11945ae405988ce2d72006c00d00b102f600680de816f003434b40ad801a0d0a04dc00d077d023e0068164811b003405b4071801a191a036c00d0ec101ae182857909860c44402807b0ba2040c02fc4cb01c9007e00f87b10a96025a029ca2f13ca368c5ce401f80d6002c016805f00d6007c0298097002a01b406881bf00e2131c047807f85ee180418f812e80db034403681bf00e2131c04784cb000a06fc18289a9099a01ec06280d70c020a8c4f1863301a2030419281b501ca160c11d823d0566022c30a807301120f8c144833b113a108c0d8807f05323eb46ce8dcb1bbe07bc05e407f801a18243c187390ef6236c1af81f5158602340838aff01da325c073807e80f702ac05683de80e30c1430487830ca618cc27a8321083210542dc8583036a000c10b823e80db2cf425c8b66803f007c15c82c7003a24ba035c02d02a1017e0168a2900da01ac02981531b46025c02f85830a8e01c4575405f80f60c7c5a185470c66368c575805f172901ee6d180030aa2151c5758a77001a17c41328da311020b3c05886511916182409185bd03da096c18781010efa1e1c1fc86c30df60aa40d880d50cee40dc109823500f605d41c2899480e3099407b812280d700b4029809700e2151c4f38b9f156a07cc13a806a80e3014c04b854702a6368c2c5406d80a600b404b854700d901be80a80b1146901b603682c7125d01b615c801d14fa09cc4f381f300d7323429f820a80a700140884035802a00dc001402d8a9a025a00bc54d011d003600680350efa18242f688490a72005c00680350efa18242f7800503d621ec6d187f8802f003401a877d0c1217bc30680170fca131c3f3848f0fc5005e00680350efa005c30485ed109200b402681eb0041005e01a877d001a225c00b8014806b00d4419803500a612b4372802d106e00143f887750976201c07c87c880a701b442286c300d601bc3ef873b000a1fc201ac4b9002a130c07a402d805a212c25c8870805b00540168f050eaa1dfc06c402d81de2124074877d0ea61b94002807100de00b40798052805b026c2f380ef109203a43be87530d86003401a806b00de03ec11a814f0fd61c5417b8311005903ee2a1807100de226c079c4f30ab9026e077884901d21df43a986e5000a003401a8329000601c403788930136053c279831f112a125c2af40ef81d21df4372800d006a0ca400180050a72224c04d831f0ea6156c2c180eb87ca0052074c01501b300343068043898e02ea01ac03500da010c43484b91089026e3c587fa80db002c0064053837a1dd4407404380a6003201ac81509722062006c035001a010c3eb84ad0f9d010e25884bd106d00d601a84b709861e5c01ac00d098603643ed400d801a214c00684b910ed003600a816b01d2026c036807100de13740218305026e2264006823901d6399c0be817b1b9e3a7407783a7006a335a075cd2f01d50036697800d073203ae26183e0801b01ac038800d01d60c146b6822b09ba05ac0d480f31aee06e46a481cd06fe1e62079c5e5025209747bd82e70bf6058a006c3051a5e0034036806b163203cc0c48d3d0382073469a837f1a8e350c6a286811a7503ce69780f302c20f82079cd2f098621fc48186e0808703a4002804281df18e40bd8d2d023233aa021c54d0d5203bc44c804301e6150c2bb85350982212407d84b901eb12bc42e40f380d601bc07a84b910d21f8c4138369046d010e07780f3008603f407ac06b00de211441987df01ea208a07ec06d097212bc1b987e310d2209c42e81f306d2058472740439132150c2bb8535109203ec261804281f701ac03787df102a213c42582350d823502021c06f095e20ac43c8883110a0e242f98585008503ce16580f281df0b2c07740f586d608da077c2f901ea0be407740f58dfe03ce035806f0f4e1e743d287750dd20c5439d82350f72150c3e040ef80da01bc3f1880b100607cc2a2886881d30b2443b84b910a5036625b84b50f91031e4bc8ad103662d3a02cc0591a9d030e2a68158817b095c0cd82a70dda03d205dc015098602ec005858a817702ec0c18b89090a2daa05dc0150176119425680d1051d02ee27880bb017a00540e180c30bde122c304877b012e00143008b291b46031c15e89e2818f18cc2578447137a1b2464b8419060a09c44ed8a94818729d45ab40bd817a096405e848505d102f62618014816b061c6c98428814b) (q (ReplayFast.packedGroup 6 0x1429f80090033179c04b8019179e007662a83ad00370dcc6274019812e179c0068bc9075636e2006c0970bce0ee403440098bce100c1e1809700122ef461283b9183e00ac1a5837708de001a004c0050bce0f0c04b84030a36002421b837301b60034007cbc3077230d2006c00d07722efc0508bb280032f940508000801b30ac0508bd88013001428d8c3b185e02845ef80db00f9001600c801d001e179c2f2854f074e0f0c006801f0012006c0108bc717762f145e48bbd07e2016c19e8bbf03be0014366900900e2131421d80e105462edc0a28e80800b09347a080050456365c5d940218c2e183c19c8021183e3074606832b08ca013a010c5e70bca153c1d380cf00c619647e686170c1e0ce40108c13181e011421d82a317d6051465c40218bce17942a783a7019e018c32f869d0cb23f741e185d5004230fc620833d1852011409f824b01360a8c62380e1197205145f7806d024a08941fd8c011886129c0d486550735008606785e5032a0cac6ee81bb009e05ac26e848f0972031a00fcc25179e311462a8c19019e09340ca8063015a19841ff83fb0da2317462c86690caa30c2004c01f184a2f3c6228c19049a0cac0048683030200d45ef401f8c2e183c19c800f0042007c5e38bbb08d20fc402740218c2e183c19c8c1f183a3034234832b009d007e067801308de185c30783390042305460b8471067a2fac0d6801f181d008606780630cc21b4432d8667008200dc2348021009e0cac6204037987e2f646ee8f41006b05ac11580928043004c23880cf08de0cf4234804f06562fbc0d68c29003f011404d82a301c2050200dc00f17c62fa45f08bb5049a0654195818100c208ac119816b01260002006c6170c1e0ce41e183a7186a30dc5e18c3b182230cc60d833d019a006c0ca86590e123f3461381df098a10ec632800d05462fb41c78cb9002605145f3400f801e2f1c0258bbc803b13ac00a40198bce17941e2854e8023179c102400f807e00f460f400b8bca000c0cb400780262f8a002c0c9046609aa001c015001e001426183f30032002c18280350006133400e8007003e004430a8021008e01ec05f8005060a00d400e8633001e18b4204825f047900862ea84cd0c66130c0e88099064a02240428d5c80230fcc00c800b000a0c1401a8003000e007c01087830ca6007402184cd002218cc261800f006e07240e8832101321f2c0da8325082a022c2c180850b7202d4256878f08620c64555403780160fcc3198005060a00d40018007003e131c00e84cd0a1a003c03984cb001600141f98305006a130c00184cd008e01ec00384c7074e007402182a302d6003c06080e5064a02240428289084608ec0bf803719da38dc78c8e7b1d82033c1554037806e372c76a81991cbd00de01b875f1dfe336c0228eb8806f39d465880451ca5007e266863309860cfc2658439008e0f7a003c0030072025a001c00707e600640058005060a00d43198003006e1434302854f0006131c00f85ad0831007e319809f0ba22e4c266806a8023130c00f801100730af40058039008f131c03f403987e6002c0028305006a130c266807b018a0e9c00c83f30c66002c28680ae806b13d44d4401d809a1334261807b01ad0046261801f074e001c1f986330016143400c8605000600dc2a7400b87e6130c003800f0072002c06880350c121df436a8049003a011c008805d18f9011e31984c3000a011a00ec0070986002c01c80d1006a1824319801c809318cc2618a3f0212269a008c4c3003e12440018049000e0344304877d0daa01bc28587870df61dec36e86e50aa2322c0858053135e00444da405380921dec39484c3003e18cc08484c701962b8c0788aec806b0fcc00c80390016001c00284c3003e03440018551086229ec0298b6d15e227940588c950a16012424881f10efa1dec3c38ab30dca1b7437d80108017131c256800b000a01642f784c30c1200d43be40599396283c6d18b5a8093179c2bb81348073002c01c4047810e27e201cc0210efa00142618035165232f402e860280330fcc007801900421df401c8503099a132c03340198996130c00184c70b3a15d400c84cd03f6039201cc4c30072070c3a185430986001402380b9165232ec65e805d0b3100e62a184c3006b0014594858b0102323a00ec00f006a04244e6400f800a0054261800f165100460f28083022e31a2007c039002200542618049003a005431985cf001e027c0df400f80b200e4008801509861804007805d8526162a02cc00b0071003e4b7800e8093124403b40398bf200e200ec5f90bfe17f430080150022130c00189dd00b20174105801d0bd601e404b82d306d6012413981a280f300542618011074e01de256801e80bb000c26180051461000e003800280b300542a184c30bf2067400a84c30bf200440028a31002a130c2fc80110c02068c00a84c30bf217fc0088059095a2e2a02cc0150bf217f410584c3002201642c2815480b309cc2fc85fd0416005426185ff13ba17ac02c801f17460e2403b4059895a004600a85f9004a002c00a84c30bf228a400a84c319b2180400385eb0022182c3be8003002a18cc26185fd0b9e00140df8079013e025c02c80811651016602e89d2802318040038003002a18cc2ff85cf000a01640df809f00f220446d1801080f3) (ReplayFast.packedGroup 4 0x13040e98c4b07fa0234615400b8c1e18542e2802901c5001e0038bb7000a025c00085e70bca0dcc5e383ab03f22f240ee802f08fa069405d40078016001404b80010bce173c2f286150cf62f1c1d58bc90b7e001c7c08105017607e2003cbc30002002c09085bf17a2093c02b84050b9e11bc00a84dd09d613242608bbb03a6034c0c98bcb07fa023c18580b701c2001c5dc400b800a025c000860f0c2a17145e683af076a2f240148bc6800b2f3c2f3801b1876025c1db800518b5002629d8f80800b033c004840f00aa00042e7803b000a30642df846f08fa31745fb824f0326005426e84c90982074c62c83fd0616023c05e8c0901c2001e0b58166800b14ec59040018016000430781bf06420052000c005000210ac00a400580020e9c0028007184a0f141e18c4f185e3154011862b18b9001e00a8005000218ac21781af07aa131c30a85d10ada179405d80248003179c2f280970a9e146c0008bc3179e2ef433d8bc707562f242018bbf014233ac5d94001812e00242018001184a0ee460f802b002211bc02880068003179c2f2854f0a360024201800d003a00ac00882f308de0144009800117cd007604b85e70bca153c28d8009001a0ee40078c2b01663f3432c8da0801b100c61d8c2f014233ac5ef4009812e179c006801c800b))) (q (q (ReplayFast.packedGroup 3 0xecc76182331af1001603283c7012d00062fc80050476131c00080078986133402f40018a9a025c16580a901560014263823b098617e431c8549057e14f47c0800700ca037400480010fb201d4173840880130b2c1314005804e131c26684cb001602ac0048005018600362a6853d012e10dc019400985960022005c3d30182036c696400989960b2431c800901b600b41d38549086d002605184ec800f0b2400b81588003000404f400580020de2001c00314510006002854b000100160008019000a14ec0ee4005800200240028097000e0ee42f380150002002c1b98bf109d630540c9800f0b7e314420785cf08de) (ReplayFast.packedGroup 2 0x25c00280db00120272007c54d0a7a3e02005c00b001e00441168ec307663b1a008cf030766029a007c00b07720eb4053822d1d95002e007800b045a336c1d58cd4801f32fc1168cd280130294004800f197e08cc636400f801608cc63a83ab18dd002e66083ab1989002600483b9075a00c476540099612)) (q (ReplayFast.packedGroup 1 0x606182cb0002002c263854d012e15240078005117a002406d80068017131c0064007814a17e4003800a801b16d416580010986132c2a6800f001a) (ReplayFast.packedGroup 0 0x5400084c30005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25105 : (runProg 6 (evenMask 217) (s25105,get4 s25105 0) p25105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h64 h84 h92 h102 h106 h108 h111 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25105 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4330 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z5361,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2007 71),Z6258,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7183,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z269,Z4625,Z269,Z269⟩,⟨(R u121 Z1270 121),Z5490,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,(R Z6740 u68 68),Z2243,Z2243⟩,⟨Z3422,Z7377,Z3422,Z3422⟩⟩,⟨⟨Z440,(R (R Z4850 u12 12) u102 102),Z440,Z440⟩,⟨(R u126 Z1544 126),(R Z5658 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2547 121),(R (R Z6870 u68 68) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,Z7654,Z3632,Z3632⟩⟩,⟨⟨Z690,(R Z5015 u106 106),Z690,Z690⟩,⟨Z1766,(R Z5781 u106 106),Z1766,Z1766⟩,⟨(R Z2821 u102 102),(R Z7018 u108 108),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4470 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,Z5383,Z1067,Z1067⟩,⟨Z2047,(R Z6374 u82 82),Z2047,Z2047⟩,⟨(R u127 Z3246 127),Z7232,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4740 u12 12) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1339 u82 82),(R Z5539 u102 102),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u46 Z2304 46),(R (R Z6765 u68 68) u82 82),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3489,(R Z7438 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z493,(R Z4868 u12 12),Z493,Z493⟩,⟨(R u127 Z1594 127),Z5696,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2634 u52 52),(R Z6897 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,(R (R Z7708 u88 88) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z739 71),Z5200,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1814,Z5832,Z1814,Z1814⟩,⟨Z2855,(R Z7054 u82 82),Z2855,Z2855⟩,(R Z3990 u12 12)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4528 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u88 88),Z5437,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u57 Z2086 57),Z6574,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3317,Z7278,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4788 u12 12) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5589,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u111 Z2428 111),(R (R Z6799 u68 68) u82 82),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3527,(R (R Z7535 u82 82) u108 108),Z3527,Z3527⟩⟩,⟨⟨Z545,(R Z4901 u12 12),Z545,Z545⟩,⟨(R u1 Z1668 1),(R Z5728 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2704 116),Z6927,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3775,Z7782,Z3775,Z3775⟩⟩,⟨⟨Z788,(R Z5260 u102 102),Z788,Z788⟩,⟨(R u116 Z1847 116),(R Z5982 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2916 116),(R Z7089 u82 82),(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4039 u12 12)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4562 u106 106),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1175 71),(R Z5466 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 Z2141 46),(R Z6714 u68 68),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3357,(R Z7331 u83 83),Z3357,Z3357⟩⟩,⟨⟨Z387,(R Z4823 u12 12),Z387,Z387⟩,⟨Z1481,(R Z5615 u106 106),Z1481,Z1481⟩,⟨(R u46 Z2467 46),(R (R Z6833 u68 68) u88 88),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3579,(R (R Z7587 u83 83) u88 88),Z3579,Z3579⟩⟩,⟨⟨Z635,(R Z4969 u106 106),Z635,Z635⟩,⟨Z1714,(R Z5758 u106 106),Z1714,Z1714⟩,⟨Z2749,Z6976,Z2749,Z2749⟩,Z3825⟩,⟨⟨(R u1 Z817 1),Z5286,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u102 102),Z6110,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2963 121),Z7145,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4382 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1032,(R Z5366 u102 102),Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R Z6278 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7202 u82 82) u83 83),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z287,Z4654,Z287,Z287⟩,⟨(R u121 Z1277 121),(R Z5511 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,(R (R Z6744 u68 68) u108 108),Z2248,Z2248⟩,⟨Z3428,Z7387,Z3428,Z3428⟩⟩,⟨⟨Z459,(R (R Z4854 u12 12) u102 102),Z459,Z459⟩,⟨Z1554,(R Z5665 u106 106),Z1554,Z1554⟩,⟨Z2556,Z6884,Z2556,Z2556⟩,⟨Z3642,Z7667,Z3642,Z3642⟩⟩,⟨⟨(R Z702 u110 110),Z5022,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1773,Z5792,Z1773,Z1773⟩,⟨Z2829,Z7026,Z2829,Z2829⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4478,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,Z5390,Z1075,Z1075⟩,⟨Z2055,(R Z6414 u83 83),Z2055,Z2055⟩,⟨(R u127 (R u111 Z3256 111) 127),(R Z7240 u88 88),(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4748 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1361,(R Z5547 u106 106),Z1361,Z1361⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6771 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3498,Z7461,Z3498,Z3498⟩⟩,⟨⟨(R Z514 u12 12),(R Z4872 u12 12),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1606,(R (R Z5711 u102 102) u106 106),Z1606,Z1606⟩,⟨(R u116 Z2645 116),(R Z6906 u88 88),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3716,(R Z7718 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5215,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1819,Z5841,Z1819,Z1819⟩,⟨(R u127 Z2862 127),Z7060,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4002 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4535 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),Z5447,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),Z6602,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3323,Z7301,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z337 7),(R Z4794 u12 12),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5600 u102 102),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u111 Z2434 111),(R (R Z6810 u68 68) u83 83),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3545,(R Z7546 u82 82),Z3545,Z3545⟩⟩,⟨⟨(R u92 Z584 92),Z4932,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1680,(R Z5733 u102 102),Z1680,Z1680⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6940,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3783,(R Z7799 u108 108),Z3783,Z3783⟩⟩,⟨⟨Z797,(R Z5265 u102 102),Z797,Z797⟩,⟨Z1873,(R Z6002 u68 68),Z1873,Z1873⟩,⟨(R u57 Z2941 57),(R Z7102 u83 83),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4567 u106 106),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1202,(R Z5470 u106 106),Z1202,Z1202⟩,⟨Z2151,(R Z6719 u68 68),Z2151,Z2151⟩,⟨Z3375,Z7338,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R Z4829 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1495 u125 125),Z5622,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u111 Z2488 111),(R Z6849 u68 68),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3594,(R (R Z7608 u83 83) u108 108),Z3594,Z3594⟩⟩,⟨⟨Z651,Z4984,Z651,Z651⟩,⟨Z1724,(R Z5763 u106 106),Z1724,Z1724⟩,⟨Z2761,(R Z6984 u88 88),Z2761,Z2761⟩,Z3829⟩,⟨⟨(R u65 Z856 65),Z5292,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,Z6134,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7152,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4414,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1047,(R Z5374 u106 106),Z1047,Z1047⟩,⟨(R u71 Z2022 71),(R Z6306 u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3201 126),(R Z7210 u82 82),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4667,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1288,Z5529,Z1288,Z1288⟩,⟨Z2256,(R Z6752 u68 68),Z2256,Z2256⟩,⟨Z3445,(R Z7404 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4859 u12 12) u106 106),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1565,(R Z5670 u106 106),Z1565,Z1565⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6888 u83 83),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3649,Z7677,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z707 7),Z5027,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,Z5798,Z1787,Z1787⟩,⟨Z2838,(R Z7040 u83 83),Z2838,Z2838⟩,(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4514 u102 102) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,Z5395,Z1082,Z1082⟩,⟨Z2076,(R Z6478 u108 108),Z2076,Z2076⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7244 u88 88) u108 108),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4773 u12 12) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 Z1373 92),Z5560,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6775 u68 68) u108 108),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3505,(R Z7479 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z519,(R Z4879 u12 12),Z519,Z519⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5715 u102 102) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2665 u83 83),Z6916,(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3729,(R Z7726 u88 88),Z3729,Z3729⟩⟩,⟨⟨Z758,Z5231,Z758,Z758⟩,⟨Z1825,Z5858,Z1825,Z1825⟩,⟨(R u127 Z2869 127),(R Z7064 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R (R Z4012 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4546 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R (R Z5454 u102 102) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2105,Z6626,Z2105,Z2105⟩,⟨Z3333,(R Z7314 u82 82),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z341 7),(R Z4806 u12 12),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,(R Z5606 u102 102),Z1461,Z1461⟩,⟨(R u127 (R u111 Z2439 111) 127),(R (R Z6818 u68 68) u88 88),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3550,(R (R Z7557 u82 82) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z620,(R Z4942 u106 106),Z620,Z620⟩,⟨(R u65 Z1695 65),(R Z5739 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2719,(R (R Z6955 u82 82) u108 108),Z2719,Z2719⟩,⟨Z3801,Z7818,Z3801,Z3801⟩⟩,⟨⟨Z802,(R Z5271 u106 106),Z802,Z802⟩,⟨Z1893,(R Z6026 u68 68),Z1893,Z1893⟩,⟨(R u121 Z2951 121),Z7113,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4575 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,Z5476,Z1235,Z1235⟩,⟨Z2198,(R Z6725 u68 68),Z2198,Z2198⟩,⟨Z3384,(R Z7347 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),(R Z4835 u12 12),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1499 u125 125),Z5629,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2512 57),(R Z6857 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,(R Z7618 u83 83),Z3611,Z3611⟩⟩,⟨⟨(R u46 Z656 46),(R Z5005 u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1734,(R Z5768 u106 106),Z1734,Z1734⟩,⟨(R Z2770 u125 125),(R (R Z6988 u88 88) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3835⟩,⟨⟨Z881,Z5299,Z881,Z881⟩,⟨Z1937,Z6202,Z1937,Z1937⟩,⟨(R u57 Z3022 57),Z7162,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4271 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4431 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1054,(R Z5378 u106 106),Z1054,Z1054⟩,⟨Z2036,(R Z6334 u108 108),Z2036,Z2036⟩,⟨(R u126 Z3208 126),(R (R Z7223 u83 83) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4702,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5534 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2267 u12 12),(R Z6758 u68 68),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3470,(R (R Z7419 u83 83) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z487,(R (R Z4863 u12 12) u106 106),Z487,Z487⟩,⟨(R u127 Z1583 127),Z5678,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2611 u82 82),Z6893,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3661,(R (R Z7701 u88 88) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z719 7),Z5039,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,Z5821,Z1791,Z1791⟩,⟨(R Z2851 u63 63),Z7047,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z3974 u12 12)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4524 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,(R Z5432 u102 102),Z1112,Z1112⟩,⟨(R Z2080 u102 102),(R Z6510 u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3302 126),Z7265,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4777 u12 12),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5569,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6787 u68 68),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3521,(R (R Z7508 u82 82) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z529,(R Z4887 u12 12),Z529,Z529⟩,⟨(R Z1656 u88 88),(R Z5722 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6921 u88 88),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3756,(R Z7772 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z782,Z5249,Z782,Z782⟩,⟨Z1833,(R Z5966 u68 68),Z1833,Z1833⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7075,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4027 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4555 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5459 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z6658 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R Z7324 u83 83),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z362 71),(R Z4817 u12 12),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5611 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 (R u111 Z2446 111) 127),(R Z6824 u68 68),(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3568,(R (R Z7580 u83 83) u88 88),Z3568,Z3568⟩⟩,⟨⟨Z628,(R Z4956 u106 106),Z628,Z628⟩,⟨(R u65 Z1703 65),(R Z5754 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6966 u83 83),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3818,(R Z7845 u108 108),Z3818,Z3818⟩⟩,⟨⟨Z808,(R Z5275 u106 106),Z808,Z808⟩,⟨Z1909,Z6070,Z1909,Z1909⟩,⟨(R u121 Z2956 121),(R (R Z7124 u88 88) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4092⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4591,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),Z5484,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2226 111),(R Z6731 u68 68),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3412,Z7364,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z428 65),(R Z4840 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1536 126),Z5636,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2538 121),(R Z6863 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3616,(R Z7636 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z679,(R Z5010 u102 102),Z679,Z679⟩,⟨(R Z1762 u106 106),(R Z5772 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2807 126),Z7009,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3854⟩,⟨⟨(R Z887 u20 20),Z5344,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1987 7),Z6234,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7176,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4342,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),(R (R Z5363 u102 102) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2010 71),Z6262,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3058 121),Z7187,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z270,Z4635,Z270,Z270⟩,⟨(R u121 Z1271 121),Z5491,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2244,(R Z6741 u68 68),Z2244,Z2244⟩,⟨Z3424,Z7378,Z3424,Z3424⟩⟩,⟨⟨Z446,(R (R Z4851 u12 12) u102 102),Z446,Z446⟩,⟨(R u126 Z1545 126),(R Z5660 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2548 121),(R Z6873 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,Z7660,Z3633,Z3633⟩⟩,⟨⟨Z692,(R Z5017 u106 106),Z692,Z692⟩,⟨Z1768,(R Z5783 u106 106),Z1768,Z1768⟩,⟨Z2825,Z7021,Z2825,Z2825⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4471 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,Z5384,Z1070,Z1070⟩,⟨Z2049,(R Z6378 u82 82),Z2049,Z2049⟩,⟨(R u127 (R u111 Z3247 111) 127),Z7233,(R u127 (R u111 Z3247 111) 127),(R u127 (R u111 Z3247 111) 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4741 u12 12) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z5543 u106 106),Z1341,Z1341⟩,⟨(R u111 Z2332 111),(R (R Z6766 u68 68) u83 83),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3491,(R (R Z7440 u88 88) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z505,(R Z4869 u12 12),Z505,Z505⟩,⟨(R u127 Z1595 127),(R (R Z5708 u102 102) u106 106),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2635 u52 52),Z6900,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3696,(R Z7712 u88 88),Z3696,Z3696⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5211 u102 102),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1816,Z5833,Z1816,Z1816⟩,⟨(R u127 Z2856 127),(R Z7055 u83 83),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z3994 u12 12)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4530 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u82 82),Z5438,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u57 Z2089 57),Z6578,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,(R Z7279 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z334,(R (R Z4789 u12 12) u106 106),Z334,Z334⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5591,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u127 (R u111 Z2430 111) 127),(R (R Z6800 u68 68) u82 82),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3528,(R Z7539 u82 82),Z3528,Z3528⟩⟩,⟨⟨Z573,(R Z4926 u102 102),Z573,Z573⟩,⟨(R u1 Z1672 1),(R Z5729 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6928 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3776,(R Z7787 u108 108),Z3776,Z3776⟩⟩,⟨⟨Z791,(R Z5261 u102 102),Z791,Z791⟩,⟨(R u116 Z1850 116),(R (R Z5986 u68 68) u88 88),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2921 116),(R Z7090 u82 82),(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R Z4042 u12 12)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4563 u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1191,(R Z5467 u106 106),Z1191,Z1191⟩,⟨(R u46 Z2143 46),(R Z6715 u68 68),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3359,(R Z7332 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),(R Z4826 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,Z5617,Z1484,Z1484⟩,⟨(R u46 Z2469 46),(R (R Z6834 u68 68) u88 88),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3589,(R Z7599 u83 83),Z3589,Z3589⟩⟩,⟨⟨Z644,Z4972,Z644,Z644⟩,⟨Z1715,(R Z5759 u106 106),Z1715,Z1715⟩,⟨Z2751,Z6977,Z2751,Z2751⟩,Z3826⟩,⟨⟨(R u1 Z823 1),Z5288,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,(R Z6114 u82 82),Z1923,Z1923⟩,⟨(R (R u121 Z2964 121) u125 125),Z7146,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4215 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4383 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1038,(R Z5369 u102 102),Z1038,Z1038⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6290,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7203 u82 82),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z290,Z4659,Z290,Z290⟩,⟨(R u121 Z1279 121),(R Z5521 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,(R Z6747 u68 68),Z2250,Z2250⟩,⟨Z3430,(R Z7388 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z460,(R (R Z4855 u12 12) u102 102),Z460,Z460⟩,⟨Z1555,(R Z5666 u106 106),Z1555,Z1555⟩,⟨Z2560,Z6885,Z2560,Z2560⟩,⟨Z3644,Z7668,Z3644,Z3644⟩⟩,⟨⟨(R Z703 u110 110),Z5023,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1777,Z5794,Z1777,Z1777⟩,⟨Z2831,(R Z7027 u108 108),Z2831,Z2831⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4483,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5392,Z1076,Z1076⟩,⟨Z2061,(R Z6418 u83 83),Z2061,Z2061⟩,⟨(R u127 (R u111 Z3257 111) 127),(R Z7241 u88 88),(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4749 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z5548 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6772 u68 68),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3500,(R Z7464 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z515 u12 12),(R Z4873 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1614,(R (R Z5712 u102 102) u106 106),Z1614,Z1614⟩,⟨(R u116 Z2647 116),Z6910,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3725,(R (R Z7719 u88 88) u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z748 71),(R Z5224 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,Z5845,Z1820,Z1820⟩,⟨(R u127 Z2865 127),Z7061,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R (R Z4005 u12 12) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4539 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),Z5449,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),Z6606,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3325,(R Z7308 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4802 u12 12) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5601 u102 102),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u127 (R u111 Z2435 111) 127),(R (R Z6811 u68 68) u83 83),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3546,(R (R Z7548 u82 82) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R (R Z594 u68 68) u108 108),Z4933,(R (R Z594 u68 68) u108 108),(R (R Z594 u68 68) u108 108)⟩,⟨(R u65 Z1689 65),(R Z5734 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6942 u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3784,Z7802,Z3784,Z3784⟩⟩,⟨⟨Z798,(R Z5268 u106 106),Z798,Z798⟩,⟨Z1879,(R Z6006 u68 68),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R (R Z7103 u83 83) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4570 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5471 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2154 46),(R (R Z6720 u68 68) u88 88),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3376,(R Z7339 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z402 1),(R Z4831 u12 12),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1496 u125 125),Z5626,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u111 Z2489 111),(R Z6850 u68 68),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3608,(R Z7611 u83 83),Z3608,Z3608⟩⟩,⟨⟨Z652,(R (R Z5002 u102 102) u106 106),Z652,Z652⟩,⟨Z1726,(R Z5764 u106 106),Z1726,Z1726⟩,⟨(R Z2766 u125 125),(R Z6985 u88 88),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3830⟩,⟨⟨(R (R Z859 u82 82) u83 83),Z5294,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u46 Z1929 46),Z6174,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3018,Z7153,Z3018,Z3018⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4426 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,(R Z5375 u106 106),Z1049,Z1049⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6314,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u126 Z3203 126),(R (R Z7216 u83 83) u88 88),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z297 u102 102),Z4679,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1296,Z5530,Z1296,Z1296⟩,⟨Z2259,(R (R Z6753 u68 68) u88 88),Z2259,Z2259⟩,⟨Z3446,(R Z7405 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z472,(R (R Z4860 u12 12) u106 106),Z472,Z472⟩,⟨Z1574,Z5673,Z1574,Z1574⟩,⟨(R (R Z2585 u54 54) u58 58),Z6889,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3651,(R Z7678 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z710 7),Z5029,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z5800,Z1788,Z1788⟩,⟨Z2848,Z7041,Z2848,Z2848⟩,Z3927⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4515 u102 102) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5401,Z1088,Z1088⟩,⟨(R Z2077 u102 102),(R Z6498 u88 88),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7247 u88 88),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4774 u12 12) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1393 u83 83),Z5563,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6778 u68 68),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3506,(R (R Z7495 u82 82) u83 83),Z3506,Z3506⟩⟩,⟨⟨Z522,(R Z4883 u12 12),Z522,Z522⟩,⟨(R u92 Z1633 92),(R Z5717 u102 102),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u116 Z2693 116),(R Z6918 u82 82),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3732,(R (R Z7729 u88 88) u108 108),Z3732,Z3732⟩⟩,⟨⟨Z774,(R Z5237 u106 106),Z774,Z774⟩,⟨Z1827,(R Z5954 u68 68),Z1827,Z1827⟩,⟨Z2874,Z7067,Z2874,Z2874⟩,(R Z4014 u12 12)⟩⟩,⟨⟨⟨Z88,(R Z4547 u102 102),Z88,Z88⟩,⟨(R u7 Z1143 7),(R Z5456 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z6634,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3335,(R (R Z7316 u82 82) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z342 7),(R Z4811 u12 12),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1464,(R Z5608 u106 106),Z1464,Z1464⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z6821 u68 68),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3563,(R Z7572 u83 83),Z3563,Z3563⟩⟩,⟨⟨Z621,Z4945,Z621,Z621⟩,⟨(R u65 Z1698 65),(R Z5741 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2732,(R Z6959 u83 83),Z2732,Z2732⟩,⟨Z3803,(R Z7819 u108 108),Z3803,Z3803⟩⟩,⟨⟨Z805,(R Z5272 u106 106),Z805,Z805⟩,⟨Z1894,Z6030,Z1894,Z1894⟩,⟨(R u121 Z2952 121),Z7117,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4086⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4578 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),Z5478,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R Z6726 u68 68),Z2204,Z2204⟩,⟨Z3385,(R Z7348 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),(R Z4836 u12 12),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1530 126),Z5632,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2518 57),(R Z6858 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R (R Z7619 u83 83) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z657,(R Z5006 u102 102),Z657,Z657⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5769 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2771 u125 125),(R Z6991 u88 88),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3837⟩,⟨⟨Z882,Z5303,Z882,Z882⟩,⟨Z1977,Z6206,Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z7163 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4433,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1056,(R Z5379 u106 106),Z1056,Z1056⟩,⟨Z2041,(R (R Z6358 u82 82) u88 88),Z2041,Z2041⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7226 u83 83),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4711,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5535 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z6759 u68 68),Z2295,Z2295⟩,⟨Z3471,Z7427,Z3471,Z3471⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4864 u12 12) u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u127 Z1588 127),Z5687,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2613,Z6894,Z2613,Z2613⟩,⟨Z3663,(R Z7705 u88 88),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z722 7),Z5042,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1799,Z5824,Z1799,Z1799⟩,⟨Z2852,Z7048,Z2852,Z2852⟩,(R Z3982 u12 12)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4525 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5433 u106 106),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2081,(R (R Z6518 u88 88) u108 108),Z2081,Z2081⟩,⟨(R u126 Z3304 126),(R Z7268 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4778 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 Z1426 92),Z5570,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z6789 u68 68) u108 108),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3522,(R (R Z7516 u82 82) u88 88),Z3522,Z3522⟩⟩,⟨⟨Z540,(R Z4889 u12 12),Z540,Z540⟩,⟨Z1659,(R Z5725 u102 102),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6924,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3762,Z7776,Z3762,Z3762⟩⟩,⟨⟨(R Z783 u12 12),Z5256,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1836,(R Z5970 u68 68),Z1836,Z1836⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7076,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4030 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4556 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5461 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z6674 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,(R Z7326 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z364 71),(R Z4818 u12 12),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1474,(R Z5612 u106 106),Z1474,Z1474⟩,⟨(R u111 Z2449 111),(R (R Z6825 u68 68) u108 108),(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3570,(R (R Z7582 u83 83) u88 88),Z3570,Z3570⟩⟩,⟨⟨Z629,Z4957,Z629,Z629⟩,⟨(R u65 Z1704 65),(R Z5755 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6967 u83 83) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3820⟩,⟨⟨Z809,Z5277,Z809,Z809⟩,⟨Z1914,Z6074,Z1914,Z1914⟩,⟨(R u121 Z2957 121),(R Z7127 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4095⟩⟩,⟨⟨⟨Z247,Z4599,Z247,Z247⟩,⟨(R u57 Z1250 57),Z5485,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u111 Z2232 111),(R Z6732 u68 68),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3413,(R Z7366 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z430 65),(R Z4842 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1539 126),(R (R Z5653 u102 102) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2541 121),(R Z6864 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7637 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z680,(R Z5012 u106 106),Z680,Z680⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5775 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 Z2809 126),(R Z7012 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3858⟩,⟨⟨(R Z888 u20 20),(R Z5353 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1990 7),(R Z6238 u82 82),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z7177 u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4362,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R Z5364 u102 102),Z943,Z943⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6266,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z3071,Z7195,Z3071,Z3071⟩⟩,⟨⟨Z271,Z4639,Z271,Z271⟩,⟨(R u121 Z1274 121),Z5492,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,(R Z6742 u68 68),Z2245,Z2245⟩,⟨Z3425,Z7383,Z3425,Z3425⟩⟩,⟨⟨Z450,(R (R Z4852 u12 12) u102 102),Z450,Z450⟩,⟨(R u126 Z1546 126),(R Z5663 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2550 121),(R (R Z6874 u68 68) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3635,Z7661,Z3635,Z3635⟩⟩,⟨⟨(R Z700 u110 110),(R Z5018 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1770,(R Z5786 u106 106),Z1770,Z1770⟩,⟨Z2826,Z7022,Z2826,Z2826⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4474 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1072,Z5385,Z1072,Z1072⟩,⟨Z2052,(R (R Z6386 u82 82) u108 108),Z2052,Z2052⟩,⟨(R u127 (R u111 Z3254 111) 127),(R Z7234 u108 108),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4745 u12 12),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1355,(R Z5544 u106 106),Z1355,Z1355⟩,⟨(R u111 Z2334 111),(R Z6767 u68 68),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3493,Z7454,Z3493,Z3493⟩⟩,⟨⟨Z509,(R Z4870 u12 12),Z509,Z509⟩,⟨(R u127 Z1597 127),(R (R Z5709 u102 102) u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2637 u52 52),(R Z6904 u83 83),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3703,(R Z7713 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R u71 Z742 71),(R Z5212 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1817,Z5835,Z1817,Z1817⟩,⟨(R u127 Z2859 127),Z7056,(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z3995 u12 12)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4531 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5440,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u57 Z2091 57),(R Z6586 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3319,(R Z7283 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z335 7),(R Z4790 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5596,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u111 Z2432 111),(R (R (R Z6802 u68 68) u82 82) u108 108),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3531,(R Z7540 u82 82),Z3531,Z3531⟩⟩,⟨⟨(R u92 Z575 92),(R Z4927 u106 106),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u1 Z1677 1),(R Z5730 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6931,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3778,Z7797,Z3778,Z3778⟩⟩,⟨⟨Z795,(R Z5262 u102 102),Z795,Z795⟩,⟨(R u116 Z1856 116),(R Z5994 u68 68),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2928 u88 88),(R Z7094 u82 82),(R Z2928 u88 88),(R Z2928 u88 88)⟩,Z4058⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4564 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1197,(R Z5468 u106 106),Z1197,Z1197⟩,⟨(R u46 Z2147 46),(R Z6716 u68 68),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3372,Z7335,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4827 u12 12) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,Z5619,Z1485,Z1485⟩,⟨Z2472,(R (R (R Z6835 u68 68) u88 88) u108 108),Z2472,Z2472⟩,⟨Z3591,(R (R Z7601 u83 83) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z646,(R Z4980 u102 102),Z646,Z646⟩,⟨Z1720,(R Z5761 u106 106),Z1720,Z1720⟩,⟨Z2757,(R Z6978 u108 108),Z2757,Z2757⟩,Z3827⟩,⟨⟨(R u1 Z827 1),Z5289,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1925,(R Z6118 u83 83),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7147,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4399,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R Z5370 u102 102),Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R Z6294 u82 82),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7204 u82 82) u88 88),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z294,Z4665,Z294,Z294⟩,⟨(R u121 Z1280 121),(R Z5522 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,(R Z6748 u68 68),Z2253,Z2253⟩,⟨Z3441,Z7391,Z3441,Z3441⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4856 u12 12) u102 102),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1558,(R Z5668 u106 106),Z1558,Z1558⟩,⟨Z2570,Z6886,Z2570,Z2570⟩,⟨Z3645,(R Z7669 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R Z704 u110 110),Z5024,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1779,Z5796,Z1779,Z1779⟩,⟨Z2832,Z7037,Z2832,Z2832⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4490,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,Z5393,Z1077,Z1077⟩,⟨Z2073,(R Z6422 u83 83),Z2073,Z2073⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7242 u88 88),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4770 u12 12),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R Z5549 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6773 u68 68),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3501,Z7468,Z3501,Z3501⟩⟩,⟨⟨(R Z517 u12 12),(R Z4874 u12 12),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5713 u102 102) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z6911,Z2651,Z2651⟩,⟨Z3726,(R Z7722 u88 88),Z3726,Z3726⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5225 u106 106),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1822,Z5847,Z1822,Z1822⟩,⟨(R u127 Z2866 127),Z7062,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R (R Z4006 u12 12) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4542 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),Z5451,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z6610,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,(R (R Z7309 u82 82) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4803 u12 12) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u92 Z1443 92),(R Z5603 u102 102),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u127 (R u111 Z2437 111) 127),(R (R Z6812 u68 68) u83 83),(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3547,(R Z7552 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z5735 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z6948 u82 82) u88 88),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3786,(R Z7808 u108 108),Z3786,Z3786⟩⟩,⟨⟨Z799,(R Z5269 u106 106),Z799,Z799⟩,⟨Z1883,(R Z6010 u68 68),Z1883,Z1883⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7107 u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4571 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u20 20),Z5473,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2160 u58 58),(R Z6723 u68 68),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3378,Z7342,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z405 1),(R Z4832 u12 12),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1497 u125 125),Z5627,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z6852 u68 68) u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3609,(R Z7613 u83 83),Z3609,Z3609⟩⟩,⟨⟨Z653,(R Z5003 u102 102),Z653,Z653⟩,⟨Z1729,(R Z5765 u106 106),Z1729,Z1729⟩,⟨(R Z2767 u125 125),(R Z6986 u88 88),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3832⟩,⟨⟨Z869,Z5295,Z869,Z869⟩,⟨Z1931,(R Z6190 u88 88),Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z7154 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4427 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1051,(R Z5376 u106 106),Z1051,Z1051⟩,⟨Z2030,Z6318,Z2030,Z2030⟩,⟨(R u126 Z3204 126),(R Z7221 u83 83),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z298 u102 102),Z4683,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5532 u102 102) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2264 u12 12),(R Z6756 u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3447,(R Z7416 u83 83),Z3447,Z3447⟩⟩,⟨⟨Z478,(R (R Z4861 u12 12) u106 106),Z478,Z478⟩,⟨(R Z1577 u63 63),Z5676,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6890 u88 88),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3653,(R Z7698 u88 88),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z713 7),Z5030,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,Z5817,Z1789,Z1789⟩,⟨(R Z2849 u63 63),(R Z7042 u88 88),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4516 u102 102) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5423,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2078 u102 102),(R Z6502 u88 88),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7259,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4775 u12 12),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5564,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6785 u68 68),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3517,(R (R (R Z7497 u82 82) u83 83) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z525,(R Z4885 u12 12),Z525,Z525⟩,⟨(R u92 Z1638 92),(R Z5718 u102 102),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u116 Z2694 116),(R Z6919 u83 83),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3742,Z7769,Z3742,Z3742⟩⟩,⟨⟨(R Z779 u12 12),Z5239,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1829,(R Z5958 u68 68),Z1829,Z1829⟩,⟨Z2878,(R Z7069 u83 83),Z2878,Z2878⟩,(R Z4018 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4553 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5457 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R Z6638 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,(R Z7320 u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4815 u12 12) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5609 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 (R u111 Z2443 111) 127),(R Z6822 u68 68),(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3564,(R (R Z7574 u83 83) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z624,Z4947,Z624,Z624⟩,⟨(R u65 Z1700 65),(R Z5745 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,(R Z6964 u83 83),Z2735,Z2735⟩,⟨Z3805,(R Z7823 u108 108),Z3805,Z3805⟩⟩,⟨⟨Z806,(R Z5273 u106 106),Z806,Z806⟩,⟨Z1895,Z6038,Z1895,Z1895⟩,⟨(R u121 Z2953 121),(R Z7122 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4088⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4582 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),Z5481,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2210 u47 47),(R (R Z6727 u68 68) u108 108),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3386,(R (R Z7349 u88 88) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4838 u12 12) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1533 126),Z5633,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2521 57),(R (R Z6859 u68 68) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,(R (R Z7623 u83 83) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z663,(R Z5008 u102 102),Z663,Z663⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5770 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u126 Z2800 126),Z7002,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3839⟩,⟨⟨Z884,Z5319,Z884,Z884⟩,⟨(R u7 Z1981 7),Z6214,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z7166,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4435,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,(R Z5380 u106 106),Z1058,Z1058⟩,⟨Z2042,(R Z6366 u82 82),Z2042,Z2042⟩,⟨(R u127 (R u111 Z3243 111) 127),(R Z7227 u88 88),(R u127 (R u111 Z3243 111) 127),(R u127 (R u111 Z3243 111) 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4714,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u92 Z1317 92),(R Z5536 u102 102),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u46 Z2300 46),(R (R Z6760 u68 68) u108 108),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3472,Z7428,Z3472,Z3472⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4865 u12 12) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u127 Z1589 127),Z5689,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2626,Z6895,Z2626,Z2626⟩,⟨Z3665,(R Z7706 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z733 71),Z5043,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1805,Z5825,Z1805,Z1805⟩,⟨(R u127 Z2853 127),(R Z7049 u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z3983 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4526 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5434,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2082 u102 102),(R Z6530 u88 88),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3305 126),Z7273,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4781 u12 12),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5573,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R (R Z6795 u68 68) u82 82) u88 88),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3524,(R (R (R Z7518 u82 82) u88 88) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z541,(R Z4891 u12 12),Z541,Z541⟩,⟨(R u1 Z1663 1),(R Z5726 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6925,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3763,Z7777,Z3763,Z3763⟩⟩,⟨⟨Z785,(R (R Z5258 u102 102) u106 106),Z785,Z785⟩,⟨(R Z1839 u52 52),(R (R Z5974 u68 68) u82 82),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7078 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4034 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4559 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5464 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2131 u106 106),(R Z6698 u108 108),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3353,(R Z7327 u83 83),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z369 71),(R Z4819 u12 12),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1475,(R Z5613 u106 106),Z1475,Z1475⟩,⟨Z2454,(R (R Z6831 u68 68) u88 88),Z2454,Z2454⟩,⟨Z3572,(R (R Z7583 u83 83) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z631,Z4959,Z631,Z631⟩,⟨Z1712,(R Z5756 u106 106),Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6971 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3823⟩,⟨⟨Z810,Z5278,Z810,Z810⟩,⟨(R Z1919 u102 102),Z6078,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2961 121),Z7139,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4210 u102 102)⟩⟩,⟨⟨⟨Z263,Z4616,Z263,Z263⟩,⟨(R u57 Z1251 57),Z5486,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u111 Z2233 111),(R Z6736 u68 68),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3415,(R Z7373 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z431 65),(R Z4847 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1541 126),(R Z5655 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),(R (R Z6865 u68 68) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7638 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z683,(R Z5013 u106 106),Z683,Z683⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5776 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u126 Z2813 126),Z7016,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3859⟩,⟨⟨Z935,Z5354,Z935,Z935⟩,⟨(R u7 Z1993 7),(R Z6242 u83 83),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7181,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4379 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R Z5365 u102 102),Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z6270,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7196,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z272,Z4650,Z272,Z272⟩,⟨(R u121 Z1276 121),(R Z5510 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,(R Z6743 u68 68),Z2247,Z2247⟩,⟨Z3427,(R Z7384 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z457,(R (R Z4853 u12 12) u102 102),Z457,Z457⟩,⟨Z1553,(R Z5664 u106 106),Z1553,Z1553⟩,⟨(R u121 Z2551 121),(R (R Z6880 u68 68) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3641,(R Z7663 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R Z701 u110 110),Z5021,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1771,Z5789,Z1771,Z1771⟩,⟨Z2828,(R Z7023 u108 108),Z2828,Z2828⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4475 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1073,Z5388,Z1073,Z1073⟩,⟨Z2053,(R (R Z6406 u83 83) u88 88),Z2053,Z2053⟩,⟨(R u127 Z3255 127),Z7237,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4746 u12 12),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R Z5545 u106 106),Z1358,Z1358⟩,⟨(R u111 Z2336 111),(R (R Z6768 u68 68) u88 88),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3495,Z7455,Z3495,Z3495⟩⟩,⟨⟨Z512,(R Z4871 u12 12),Z512,Z512⟩,⟨Z1600,(R (R Z5710 u102 102) u106 106),Z1600,Z1600⟩,⟨(R u116 Z2642 116),Z6905,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3713,(R (R Z7714 u88 88) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z745 71),Z5214,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,Z5839,Z1818,Z1818⟩,⟨(R u127 Z2860 127),(R Z7057 u88 88),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z3999 u12 12)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4534 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R Z5444 u106 106),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6598,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,Z7300,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z336 7),(R Z4792 u12 12),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5598 u102 102) u106 106),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R (R (R Z6807 u68 68) u83 83) u88 88),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3534,(R (R Z7542 u82 82) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u92 Z578 92),Z4931,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u1 Z1678 1),(R Z5732 u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6939,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3780,Z7798,Z3780,Z3780⟩⟩,⟨⟨Z796,(R Z5264 u102 102),Z796,Z796⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5998 u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u57 Z2939 57),(R Z7101 u83 83),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4066⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4566 u106 106),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1198,(R Z5469 u106 106),Z1198,Z1198⟩,⟨(R u46 Z2149 46),(R (R Z6718 u68 68) u83 83),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3373,Z7337,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4828 u12 12) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1487,Z5620,Z1487,Z1487⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6838 u68 68) u88 88),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3593,(R Z7605 u83 83),Z3593,Z3593⟩⟩,⟨⟨Z647,(R Z4981 u106 106),Z647,Z647⟩,⟨Z1723,(R Z5762 u106 106),Z1723,Z1723⟩,⟨Z2758,Z6981,Z2758,Z2758⟩,Z3828⟩,⟨⟨(R u65 Z854 65),Z5290,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u46 Z1926 46),(R Z6126 u88 88),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7148 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4407,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,(R Z5373 u106 106),Z1046,Z1046⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6298 u83 83),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u126 Z3200 126),(R Z7209 u82 82),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4666,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1282,Z5525,Z1282,Z1282⟩,⟨Z2254,(R (R Z6750 u68 68) u82 82),Z2254,Z2254⟩,⟨Z3443,(R Z7394 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4857 u12 12) u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1559,(R Z5669 u106 106),Z1559,Z1559⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6887 u82 82),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3647,Z7673,Z3647,Z3647⟩⟩,⟨⟨Z705,Z5026,Z705,Z705⟩,⟨Z1782,Z5797,Z1782,Z1782⟩,⟨Z2837,(R Z7039 u82 82),Z2837,Z2837⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4513 u102 102) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,Z5394,Z1079,Z1079⟩,⟨Z2074,(R (R Z6434 u83 83) u108 108),Z2074,Z2074⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7243 u88 88),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4772 u12 12),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),Z5559,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6774 u68 68),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3503,(R Z7470 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z518 u12 12),(R Z4877 u12 12),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5714 u102 102) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2656,Z6912,Z2656,Z2656⟩,⟨Z3727,(R (R Z7723 u88 88) u108 108),Z3727,Z3727⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5227,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1823,Z5848,Z1823,Z1823⟩,⟨(R u127 Z2868 127),Z7063,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R Z4010 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4543 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z5452,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),(R Z6614 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3327,(R Z7312 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z340 7),(R Z4804 u12 12),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1447,(R Z5604 u102 102),Z1447,Z1447⟩,⟨(R u111 Z2438 111),(R (R (R Z6814 u68 68) u83 83) u108 108),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3548,(R (R Z7553 u82 82) u108 108),Z3548,Z3548⟩⟩,⟨⟨Z615,(R Z4941 u102 102),Z615,Z615⟩,⟨(R u65 Z1694 65),(R Z5736 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2713 116),(R Z6953 u82 82),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3789,(R Z7814 u108 108),Z3789,Z3789⟩⟩,⟨⟨Z800,(R Z5270 u106 106),Z800,Z800⟩,⟨Z1885,(R (R Z6014 u68 68) u108 108),Z1885,Z1885⟩,⟨(R u121 Z2949 121),Z7112,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4574 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u20 20),Z5474,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2189,(R Z6724 u68 68),Z2189,Z2189⟩,⟨Z3382,(R Z7345 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),(R Z4833 u12 12),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u125 125),Z5628,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2509 57),(R Z6856 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R (R Z7614 u83 83) u108 108),Z3610,Z3610⟩⟩,⟨⟨Z654,(R Z5004 u102 102),Z654,Z654⟩,⟨Z1732,(R Z5766 u106 106),Z1732,Z1732⟩,⟨(R Z2769 u125 125),(R Z6987 u88 88),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3833⟩,⟨⟨Z873,Z5296,Z873,Z873⟩,⟨(R u46 Z1935 46),Z6198,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3021 57),Z7158,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4270 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4430 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1053,(R Z5377 u106 106),Z1053,Z1053⟩,⟨Z2031,Z6322,Z2031,Z2031⟩,⟨(R u126 Z3206 126),(R Z7222 u83 83),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4686,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5533 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2266 u12 12),(R Z6757 u68 68),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3469,(R Z7417 u83 83),Z3469,Z3469⟩⟩,⟨⟨Z483,(R (R Z4862 u12 12) u106 106),Z483,Z483⟩,⟨(R Z1579 u63 63),Z5677,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u116 Z2598 116),Z6892,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3656,(R Z7699 u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z716 7),Z5036,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,Z5819,Z1790,Z1790⟩,⟨(R Z2850 u63 63),Z7045,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3967⟩⟩,⟨⟨⟨Z35,(R Z4523 u102 102),Z35,Z35⟩,⟨(R (R Z1101 u30 30) u54 54),Z5431,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2079 u102 102),(R Z6506 u88 88),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3301 126),(R Z7261 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4776 u12 12),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1423 92),Z5566,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6786 u68 68),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3519,(R Z7506 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z526,(R Z4886 u12 12),Z526,Z526⟩,⟨(R u92 Z1644 92),(R Z5720 u102 102),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u116 Z2695 116),Z6920,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3746,Z7770,Z3746,Z3746⟩⟩,⟨⟨(R Z780 u12 12),(R Z5248 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1831,(R Z5962 u68 68),Z1831,Z1831⟩,⟨Z2888,Z7074,Z2888,Z2888⟩,(R Z4022 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4554 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5458 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z6654,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,(R (R Z7321 u83 83) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4816 u12 12) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5610 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 (R u111 Z2444 111) 127),(R Z6823 u68 68),(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3566,(R Z7577 u83 83),Z3566,Z3566⟩⟩,⟨⟨Z625,(R Z4955 u102 102),Z625,Z625⟩,⟨(R u65 Z1701 65),(R Z5753 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6965 u83 83),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3806,(R Z7829 u108 108),Z3806,Z3806⟩⟩,⟨⟨Z807,(R Z5274 u106 106),Z807,Z807⟩,⟨Z1897,Z6042,Z1897,Z1897⟩,⟨(R u121 Z2955 121),(R Z7123 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4091⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4583 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1245 57),Z5482,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2213,(R Z6730 u68 68),Z2213,Z2213⟩,⟨Z3388,(R Z7352 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4839 u12 12) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1535 126),Z5635,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2524 57),(R Z6862 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3615,(R (R Z7629 u83 83) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u46 Z665 46),(R Z5009 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1761 u102 102),(R Z5771 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z2803 126),Z7003,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3841⟩,⟨⟨(R Z885 u20 20),(R Z5342 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1984 7),(R Z6218 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),(R Z7175 u83 83),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4462,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,Z5382,Z1064,Z1064⟩,⟨Z2044,(R Z6370 u82 82),Z2044,Z2044⟩,⟨(R u127 (R u111 Z3245 111) 127),Z7230,(R u127 (R u111 Z3245 111) 127),(R u127 (R u111 Z3245 111) 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4739 u12 12),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u92 Z1326 92),(R Z5538 u102 102),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u46 Z2302 46),(R Z6763 u68 68),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3475,(R Z7437 u88 88),Z3475,Z3475⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4866 u12 12) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u127 Z1592 127),Z5691,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2632,Z6896,Z2632,Z2632⟩,⟨Z3666,(R Z7707 u88 88),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z736 71),(R Z5198 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1813,Z5826,Z1813,Z1813⟩,⟨Z2854,Z7052,Z2854,Z2854⟩,(R Z3986 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4527 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5435,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2083,Z6570,Z2083,Z2083⟩,⟨(R u126 Z3306 126),(R Z7274 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4782 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5588 u106 106),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u46 Z2370 46),(R (R Z6798 u68 68) u82 82),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3525,(R Z7533 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z544,(R Z4896 u12 12),Z544,Z544⟩,⟨(R u1 Z1666 1),(R Z5727 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6926,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3764,(R Z7778 u108 108),Z3764,Z3764⟩⟩,⟨⟨Z787,(R Z5259 u102 102),Z787,Z787⟩,⟨Z1845,(R (R Z5978 u68 68) u83 83),Z1845,Z1845⟩,⟨(R u116 Z2910 116),Z7081,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4038 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4560 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5465 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2140,(R Z6713 u68 68),Z2140,Z2140⟩,⟨Z3355,(R (R Z7328 u83 83) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R Z4820 u12 12),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨Z1476,(R Z5614 u106 106),Z1476,Z1476⟩,⟨(R u46 Z2465 46),(R (R Z6832 u68 68) u88 88),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3574,(R (R (R Z7584 u83 83) u88 88) u108 108),Z3574,Z3574⟩⟩,⟨⟨Z632,(R Z4968 u102 102),Z632,Z632⟩,⟨Z1713,(R Z5757 u106 106),Z1713,Z1713⟩,⟨(R Z2745 u61 61),Z6975,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3824⟩,⟨⟨(R u1 Z814 1),Z5285,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u102 102),(R Z6086 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2962 121),(R Z7141 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨Z268,Z4624,Z268,Z268⟩,⟨(R u121 Z1268 121),Z5488,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2239 u108 108),(R (R Z6737 u68 68) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3417,Z7376,Z3417,Z3417⟩⟩,⟨⟨Z436,(R (R (R Z4849 u12 12) u102 102) u106 106),Z436,Z436⟩,⟨(R u126 Z1542 126),(R Z5656 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2544 121),(R Z6869 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3627,(R (R Z7639 u88 88) u108 108),Z3627,Z3627⟩⟩,⟨⟨Z689,(R Z5014 u106 106),Z689,Z689⟩,⟨Z1765,(R Z5777 u106 106),Z1765,Z1765⟩,⟨(R u126 Z2816 126),Z7017,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3860⟩,⟨⟨(R Z938 u20 20),Z5356,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6250 u88 88),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7182,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,(R Z4326 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25105 ok25105)
