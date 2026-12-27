import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s30152 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 864779649745617040) (lf 105565196386356) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630279) (lf 8191246156226359771144) (lf 1630279) (lf 1630279)) (lf 66527500738633)) (node (node (lf 352267) (lf 900819990360948790) (lf 352267) (lf 352267)) (node (lf 12416589961) (lf 9150548936441364922432) (lf 12416589961) (lf 12416589961)) (node (lf 14698504387) (lf 7305793440084505690132) (lf 14698504387) (lf 14698504387)) (lf 62129856716849)) (node (node (lf 12013707411) (lf 8486367048604578218008) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 126459138850916) (lf 16174686383) (lf 16174686383)) (node (lf 5973254165) (lf 7674728328156437577760) (lf 5973254165) (lf 5973254165)) (lf 206716307046488)) (node (node (lf 119307280490633) (lf 119860190478408) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711622837) (lf 7305577260705321746440) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579599) (lf 7969930296323065118788) (lf 140202699579599) (lf 140202699579599)) (lf 3195163))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 666609717644263436) (lf 127007486173379) (lf 127007486173379)) (lf 1062978719843958954)) (node (node (lf 10537246853) (lf 1785991) (lf 10537246853) (lf 10537246853)) (node (lf 15771984035) (lf 1035947774485250120) (lf 15771984035) (lf 15771984035)) (node (lf 129756332376204) (lf 720658410730946582) (lf 129756332376204) (lf 129756332376204)) (lf 1153054011597390000)) (node (node (lf 99516071190661) (lf 128653061865496) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 9150621013826612281444) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 999900283486847014) (lf 135804653084887) (lf 135804653084887)) (lf 1720444884563640414)) (node (node (lf 120407194837147) (lf 139652607737982) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114341559) (lf 5903651732698609958920) (lf 17114341559) (lf 17114341559)) (node (lf 15369789603) (lf 999913473465630800) (lf 15369789603) (lf 15369789603)) (lf 3375405))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 8486403093894271664182) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745223) (lf 7305793435686459179020) (lf 57730333745223) (lf 57730333745223)) (lf 69826572574823)) (node (node (lf 1302663) (lf 1035953267681312868) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907620) (lf 8855473093253559795784) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 7305793441184017317910) (lf 13893198023) (lf 13893198023)) (lf 1859763)) (node (node (lf 118209782161559) (lf 11544002604) (lf 118209782161559) (lf 118209782161559)) (node (lf 1098979476296319140) (lf 1103489669972656136) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106505241) (lf 972870984980430890) (lf 48934106505241) (lf 48934106505241)) (lf 3187075)) (node (node (lf 87971467526284) (lf 981883686356418604) (lf 87971467526284) (lf 87971467526284)) (node (lf 17248559289) (lf 738665112659066888) (lf 17248559289) (lf 17248559289)) (lf 1099008066820260004) (lf 3350935))) (node (node (node (lf 1237127) (lf 94568469331979) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 139650191573046) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614601) (lf 8191029990041315360788) (lf 114912455614601) (lf 114912455614601)) (lf 140203907735759)) (node (node (lf 5436219409) (lf 981879286967664664) (lf 5436219409) (lf 5436219409)) (node (lf 1433767) (lf 8486529212276024311894) (lf 1433767) (lf 1433767)) (node (lf 132505178546321) (lf 972878684917268506) (lf 132505178546321) (lf 132505178546321)) (lf 7986667575)) (node (node (lf 18143619751945) (lf 900819991501799478) (lf 18143619751945) (lf 18143619751945)) (node (lf 16577388695) (lf 134703462809670) (lf 16577388695) (lf 16577388695)) (node (lf 122610245066907) (lf 999907981276201030) (lf 122610245066907) (lf 122610245066907)) (lf 3178765)) (node (node (lf 1318945) (lf 1144034163663290412) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 882806691161735176) (lf 14161600707) (lf 14161600707)) (lf 131407143297191) (lf 3260753)))) (node (node (node (node (lf 548875) (lf 3391851) (lf 548875) (lf 548875)) (node (lf 3422855203) (lf 8486403092794760036404) (lf 3422855203) (lf 3422855203)) (node (lf 56630687899719) (lf 7969903241739952013320) (lf 56630687899719) (lf 56630687899719)) (lf 61030076604459)) (node (node (lf 1400971) (lf 12886007872) (lf 1400971) (lf 1400971)) (node (lf 101166211170440) (lf 125357211287616) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314800843) (lf 8191246162823429537812) (lf 129207314800843) (lf 129207314800843)) (lf 1657386792661942320)) (node (node (lf 14161207443) (lf 8486403077401597247512) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 139653278580836) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 936836690403262496) (lf 52232775721031) (lf 52232775721031)) (lf 9445854497302812229816)) (node (node (lf 119309428007049) (lf 1053952274437324872) (lf 119309428007049) (lf 119309428007049)) (node (lf 136902151184537) (lf 8191020976244990836744) (lf 136902151184537) (lf 136902151184537)) (node (lf 1144036915530023070) (lf 7969903275824812474438) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244321))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 10773348927599370608674) (lf 8855473082258443518004) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8486430125394151096454) (lf 7305631306099873546252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941739)) (node (node (lf 647185) (lf 15301927012) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 125357748158536) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 7305658333195195957270) (lf 5436465223) (lf 5436465223)) (lf 811091)) (node (node (lf 810731505810817156) (lf 8486529178191163850776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499315) (lf 9150666049822886068324) (lf 1499315) (lf 1499315)) (node (lf 135804653068439) (lf 882796793409601574) (lf 135804653068439) (lf 135804653068439)) (lf 17249067231)) (node (node (lf 120407194820755) (lf 16107405424) (lf 120407194820755) (lf 120407194820755)) (node (lf 2089135) (lf 6493974564656153624584) (lf 2089135) (lf 2089135)) (lf 15772442819) (lf 3178801))) (node (node (node (lf 10000375941) (lf 1105931) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 9371846809433940754486) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 7969885229540465754124) (lf 57729796874309) (lf 57729796874309)) (lf 61030076833871)) (node (node (lf 1695903) (lf 1117019160485757030) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 9150639012831959007304) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 7674737329858134196246) (lf 16040714439) (lf 16040714439)) (lf 2007269)) (node (node (lf 6715326495144419672198) (lf 1080958479038808108) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296204436) (lf 134702523580428) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8120901657) (lf 101166881767472) (lf 8120901657) (lf 8120901657)) (lf 3293443)) (node (node (lf 2080595991) (lf 981884785868062764) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 7453232278088559411208) (lf 106115288670369) (lf 106115288670369)) (lf 1892455) (lf 3473729))) (node (node (node (lf 9739988966106397196292) (lf 1278091) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 9371972910223507357750) (lf 15503646887) (lf 15503646887)) (node (lf 119310502109321) (lf 7305631310497920057364) (lf 119310502109321) (lf 119310502109321)) (lf 131407411994799)) (node (node (lf 14026940557) (lf 9150359763266782461976) (lf 14026940557) (lf 14026940557)) (node (lf 35737416622125) (lf 8855473100950141190230) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 738678306798600224) (lf 14698602707) (lf 14698602707)) (lf 16712130743)) (node (node (lf 10330573015638421454856) (lf 1026920781068402742) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 101717107974297) (lf 6493884492663606050824) (lf 101717107974297) (lf 101717107974297)) (node (lf 122060489179290) (lf 972891881070067792) (lf 122060489179290) (lf 122060489179290)) (lf 3211535)) (node (node (lf 1297071879269629968) (lf 131952938975276) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 8338874188302428700867) (lf 999900281473581064) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1071983720075411622) (lf 3473749)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 117659824472116) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 936823496263729160) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 130307900334251)) (node (node (lf 1206973497100812292) (lf 13422878792) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 10994466657705893576714) (lf 136352327729216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15906513099) (lf 972858890352525332) (lf 15906513099) (lf 15906513099)) (lf 132507191877809)) (node (node (lf 3556941843) (lf 117657945423896) (lf 3556941843) (lf 3556941843)) (node (lf 12953460881) (lf 139653412798566) (lf 12953460881) (lf 12953460881)) (node (lf 52232641470487) (lf 765702103586127908) (lf 52232641470487) (lf 52232641470487)) (lf 2105581)) (node (node (lf 7969822186296669536392) (lf 119861130002518) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1400987) (lf 6493929528659879837704) (lf 1400987) (lf 1400987)) (node (lf 7181475939) (lf 936857581124190278) (lf 7181475939) (lf 7181475939)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 7896071254737473241142) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 7305658327697637818380) (lf 1646665) (lf 1646665)) (lf 16175177901)) (node (node (lf 1187979) (lf 15435874315) (lf 1187979) (lf 1187979)) (node (lf 11068262641749675245580) (lf 136352864600136) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731147) (lf 828759098526138390) (lf 7449731147) (lf 7449731147)) (lf 2023669)) (node (node (lf 47832447000599) (lf 9150620972045170425880) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466515) (lf 9372026979807314968678) (lf 1466515) (lf 1466515)) (node (lf 9076770979996205891734) (lf 8191291208715307974694) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249067257)) (node (node (lf 88521223397525) (lf 1053967667600113764) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019870683611294) (lf 7453205256490795139080) (lf 1144019870683611294) (lf 1144019870683611294)) (lf 57731139264549) (lf 3375413))) (node (node (node (lf 13221666949) (lf 900803497418096664) (lf 13221666949) (lf 13221666949)) (node (lf 30239724199971) (lf 8855401025763917086774) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259970569) (lf 5903633724897170210836) (lf 57729259970569) (lf 57729259970569)) (lf 110620845065368920025317422)) (node (node (lf 2214731789) (lf 900805697582202904) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 9372062992111659581512) (lf 7449468967) (lf 7449468967)) (node (lf 1513271052884099088) (lf 8191264178321450680342) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8121147495)) (node (node (lf 7896026205551422750854) (lf 900818891990171700) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1396180759362289686) (lf 1103489670912180246) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 136903762043033) (lf 7969885249331675054128) (lf 136903762043033) (lf 136903762043033)) (lf 3482023)) (node (node (lf 1319071) (lf 109962706092076) (lf 1319071) (lf 1319071)) (node (lf 5033730115) (lf 747672311913824264) (lf 5033730115) (lf 5033730115)) (lf 56631493189671) (lf 3211591))) (node (node (node (lf 10268778629) (lf 139648446849150) (lf 10268778629) (lf 10268778629)) (node (lf 12416508069) (lf 981894682815037504) (lf 12416508069) (lf 12416508069)) (node (lf 972888033719779464) (lf 7305658332095684329492) (lf 972888033719779464) (lf 972888033719779464)) (lf 140203773452463)) (node (node (lf 11879587985) (lf 8855247886883911794712) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446929) (lf 15302606948) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569875) (lf 747685506053357600) (lf 14698569875) (lf 14698569875)) (lf 16577781975)) (node (node (lf 119307280507029) (lf 1144014371380248630) (lf 119307280507029) (lf 119307280507029)) (node (lf 136902151184567) (lf 7674476113383164837896) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364418639) (lf 1071975470918910040) (lf 69825364418639) (lf 69825364418639)) (lf 3195157)) (node (node (lf 106113677910169) (lf 9371972904725949218860) (lf 106113677910169) (lf 106113677910169)) (node (lf 13490495683) (lf 7453367386077380771848) (lf 13490495683) (lf 13490495683)) (lf 62129454243941) (lf 3162463)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 126455917625396) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 999873891047030792) (lf 118211393167559) (lf 118211393167559)) (lf 129207851638955)) (node (node (lf 95118293082253) (lf 14362435670) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 9371972915721065496640) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906513093) (lf 828750302432985110) (lf 15906513093) (lf 15906513093)) (lf 1153054011731837104)) (node (node (lf 99516071190675) (lf 14630977560) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855301943827497320592) (lf 136355548954736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151126) (lf 7969876235535350530084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1720444884563640414)) (node (node (lf 155033153003530) (lf 1080981568782991446) (lf 155033153003530) (lf 155033153003530)) (node (lf 1581215) (lf 7674521149379438624776) (lf 1581215) (lf 1581215)) (node (lf 7181459491) (lf 8781650087062056714310) (lf 7181459491) (lf 7181459491)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 8855301946572114755638) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 891813890684928012) (lf 40136939708425) (lf 40136939708425)) (lf 1957999)) (node (node (lf 1695889) (lf 16107233392) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 8855464086054305038408) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 972878684648833046) (lf 14027448523) (lf 14027448523)) (lf 2023651)) (node (node (lf 84023517546408279781031942) (lf 864785696924631084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387137825643986964) (lf 9372063014101892137072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973401673) (lf 792726999885283370) (lf 5973401673) (lf 5973401673)) (lf 17249018049)) (node (node (lf 720662262378037388) (lf 1080990364876013670) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926222913568) (lf 720650714149552136) (lf 175926222913568) (lf 175926222913568)) (lf 1603336999258325028) (lf 3522869))) (node (node (node (lf 188423) (lf 1026904286984699928) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 126456051843126) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 7305586274501646270484) (lf 57730333745161) (lf 57730333745161)) (lf 132507192090799)) (node (node (lf 3288473609) (lf 1080949682677350424) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 128657222615126) (lf 16040468655) (lf 16040468655)) (node (lf 132505178595529) (lf 972859989864153110) (lf 132505178595529) (lf 132505178595529)) (lf 8523800663)) (node (node (lf 48929945346069) (lf 1053941279321047092) (lf 48929945346069) (lf 48929945346069)) (node (lf 16577405111) (lf 16443179112) (lf 16577405111) (lf 16577405111)) (node (lf 136354006220952) (lf 936856486981271620) (lf 136354006220952) (lf 136354006220952)) (lf 3178761)) (node (node (lf 14966579355) (lf 117659287601196) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 7305703361494888349704) (lf 13624713411) (lf 13624713411)) (lf 108203214755541699262988326) (lf 3457353))) (node (node (node (lf 13490135177) (lf 12080701492) (lf 13490135177) (lf 13490135177)) (node (lf 12416508041) (lf 117660629778496) (lf 12416508041) (lf 12416508041)) (node (lf 1486230763019452426) (lf 7305703368091958116372) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 9372026984762097385646)) (node (node (lf 1543675923) (lf 7379562404179991855128) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 16644784248) (lf 11879702701) (lf 11879702701)) (node (lf 680005) (lf 972878685319921696) (lf 680005) (lf 680005)) (lf 2039929)) (node (node (lf 88520954912905) (lf 12886179904) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526453) (lf 5534689829625983565832) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612375) (lf 7674737355146901635140) (lf 140202699612375) (lf 140202699612375)) (lf 3277079)) (node (node (lf 106113677861009) (lf 100067638165556) (lf 106113677861009) (lf 106113677861009)) (node (lf 13490495621) (lf 8781532959386884407304) (lf 13490495621) (lf 13490495621)) (lf 62129454243913) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 286725) (lf 286725)) (node (lf 864779649611399312) (lf 8412580087702768582708) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 47833655337027) (lf 891787499989942280) (lf 47833655337027) (lf 47833655337027)) (lf 66528037642313)) (node (node (lf 614411) (lf 12214919222) (lf 614411) (lf 614411)) (node (lf 828759099600830600) (lf 14631305280) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15772246211) (lf 882786897804951572) (lf 15772246211) (lf 15772246211)) (lf 62129454063665)) (node (node (lf 14161191059) (lf 8855301930079440338968) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 128658162139236) (lf 132504104607919) (lf 132504104607919)) (node (lf 565269) (lf 882793494874718240) (lf 565269) (lf 565269)) (lf 141303956054201)) (node (node (lf 119309428007061) (lf 13423050824) (lf 119309428007061) (lf 119309428007061)) (node (lf 136901614280857) (lf 7453151213295266594824) (lf 136901614280857) (lf 136901614280857)) (node (lf 140202699579551) (lf 936856481612562500) (lf 140202699579551) (lf 140202699579551)) (lf 3244315))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 29140078338083) (lf 8486529193584326639668) (lf 29140078338083) (lf 29140078338083)) (node (lf 127008023044291) (lf 7305586270103599759372) (lf 127008023044291) (lf 127008023044291)) (lf 1071985919098699946)) (node (node (lf 11610988677) (lf 1785867) (lf 11610988677) (lf 11610988677)) (node (lf 8633859947400709554314) (lf 1053962172994764872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129755929673868) (lf 8781370837496880168982) (lf 129755929673868) (lf 129755929673868)) (lf 974947)) (node (node (lf 99516339626117) (lf 131951596797976) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482931) (lf 9371981942711529554020) (lf 1482931) (lf 1482931)) (node (lf 135804250415303) (lf 101166210678822) (lf 135804250415303) (lf 135804250415303)) (lf 17249067255)) (node (node (lf 10537361555) (lf 15302099044) (lf 10537361555) (lf 10537361555)) (node (lf 1499311) (lf 7453178234893030866952) (lf 1499311) (lf 1499311)) (node (lf 15772475619) (lf 999917871512141912) (lf 15772475619) (lf 15772475619)) (lf 3391789))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 8633977046484216512566) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964745) (lf 7674728317161321299980) (lf 48933166964745) (lf 48933166964745)) (lf 69826572574799)) (node (node (lf 1433735) (lf 1080989262411497479) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907596) (lf 9150620998433449492552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 7969876227838769135638) (lf 14966972619) (lf 14966972619)) (lf 1728691)) (node (node (lf 118208171532435) (lf 1026915283510263852) (lf 118208171532435) (lf 118208171532435)) (node (lf 1098979476296319124) (lf 1103490769484300296) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882073) (lf 891813893100847152) (lf 66526426882073) (lf 66526426882073)) (lf 3195139)) (node (node (lf 1302559) (lf 98967589650476) (lf 1302559) (lf 1302559)) (node (lf 12953460897) (lf 828753600028393480) (lf 12953460897) (lf 12953460897)) (lf 1099004218327990436) (lf 3375425))) (node (node (node (lf 1368199) (lf 98966516621364) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 8486529194683838267446) (lf 15503515811) (lf 15503515811)) (node (lf 119310502125705) (lf 675621314945531924) (lf 119310502125705) (lf 119310502125705)) (lf 140203907735727)) (node (node (lf 9731940489) (lf 94568200896536) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 8855464093750886432854) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360086160) (lf 7969930273233320935450) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 17114800375)) (node (node (lf 48930482233353) (lf 963870386285101110) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076626847213796245654) (lf 134704670769240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 108864000032838) (lf 122610245001371) (lf 122610245001371)) (lf 3195149)) (node (node (lf 35736342749209) (lf 125355869110316) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235342531) (lf 891813890416492552) (lf 15235342531) (lf 15235342531)) (lf 135805189808295) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3441003) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 8855337974269622157364) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 909801898499457032) (lf 56630687948871) (lf 56630687948871)) (lf 1630363545429098570)) (node (node (lf 1663115) (lf 119860190306376) (lf 1663115) (lf 1663115)) (node (lf 101166882275464) (lf 126456722931776) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314768067) (lf 891794097059708948) (lf 129207314768067) (lf 129207314768067)) (lf 1657386792259289136)) (node (node (lf 14161240211) (lf 8855337958876459368472) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 128658296356966) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775720983) (lf 972865487422292000) (lf 52232775720983) (lf 52232775720983)) (lf 1121531563521802424)) (node (node (lf 6789122479188201341064) (lf 1080973872201597000) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 666607518621007880) (lf 16711622809) (lf 16711622809)) (node (lf 1144036915261587614) (lf 909835983359918150) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3277089))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 9371981916323250487348) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466154191170060422) (lf 7969714092754625363980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726061)) (node (node (lf 385055) (lf 15301640203) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 126457259802696) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 7969741119849947774998) (lf 7449747535) (lf 7449747535)) (lf 811059)) (node (node (lf 810733704834072708) (lf 8855464059666025971736) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388643) (lf 9372026978707803340900) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 7969885243834116915238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114783967)) (node (node (lf 14698143899) (lf 16644276344) (lf 14698143899) (lf 14698143899)) (node (lf 2089119) (lf 828750301493461000) (lf 2089119) (lf 2089119)) (lf 15772442787) (lf 3211569))) (node (node (node (lf 11074117765) (lf 126452897726475) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 117659958689846) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 891789699013197836) (lf 44535120437257) (lf 44535120437257)) (lf 61030076833839)) (node (node (lf 1695919) (lf 774704908015599640) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 9371999941716876279880) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 7969885235038023893014) (lf 16040845519) (lf 16040845519)) (lf 2007221)) (node (node (lf 7895918115861830975622) (lf 1144008873822109740) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 1103500665357533196) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 7674728336952530599984) (lf 66526426767385) (lf 66526426767385)) (lf 3318163)) (node (node (lf 6375596055) (lf 100067101294636) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695649) (lf 7674593206973476683784) (lf 141300197695649) (lf 141300197695649)) (lf 61029942616135) (lf 3522881))) (node (node (node (lf 79791760533807327459983364) (lf 125354795655268) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 8855473083357955145782) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013001) (lf 7969714097152671875092) (lf 119311039013001) (lf 119311039013001)) (lf 140203773485263)) (node (node (lf 10805715081) (lf 7084360455804573614104) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 9150621006130030886998) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134467) (lf 7305658338692754096160) (lf 14430134467) (lf 14430134467)) (lf 17114783975)) (node (node (lf 88520954929301) (lf 1035927980323160118) (lf 88520954929301) (lf 88520954929301)) (node (lf 136901614297269) (lf 7231754255613330292744) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410617757850) (lf 114361558171728) (lf 120410617757850) (lf 120410617757850)) (lf 3244303)) (node (node (lf 10625612834976808763408) (lf 136350985551916) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1613893) (lf 101164197412872) (lf 1613893) (lf 1613893)) (lf 1108012517094375590) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 14631206964) (lf 11476967587) (lf 11476967587)) (node (lf 113812943986883) (lf 8191327221019652587528) (lf 113812943986883) (lf 113812943986883)) (lf 130307900137643)) (node (node (lf 9887652990688889487364) (lf 13422911560) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745468587) (lf 139650862661696) (lf 11745468587) (lf 11745468587)) (node (lf 14027415693) (lf 999880488116797460) (lf 14027415693) (lf 14027415693)) (lf 132507057660081)) (node (node (lf 3556974613) (lf 8412679151501408124952) (lf 3556974613) (lf 3556974613)) (node (lf 16174817457) (lf 131957099724906) (lf 16174817457) (lf 16174817457)) (node (lf 47834326425623) (lf 792723701350400036) (lf 47834326425623) (lf 47834326425623)) (lf 2007277)) (node (node (lf 7969822190145161576584) (lf 14362574934) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11946770586) (lf 828744803935240200) (lf 11946770586) (lf 11946770586)) (node (lf 6778806307) (lf 8191327255104513048646) (lf 6778806307) (lf 6778806307)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 105565330604086) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 765688909446594572) (lf 44535120453701) (lf 44535120453701)) (lf 1941733)) (node (node (lf 1187975) (lf 15704342535) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458380) (lf 139651399532616) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 7969786155846221561878) (lf 6375989319) (lf 6375989319)) (lf 2007267)) (node (node (lf 84022336846697872777953286) (lf 9371981900930087698456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 9372063008604333998182) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 972868785957175334) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249067249)) (node (node (lf 88521223397517) (lf 1080989265364385892) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 7674566185375712411656) (lf 1581121) (lf 1581121)) (lf 57731139018789) (lf 3391797))) (node (node (node (lf 13221798021) (lf 963853892201398296) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137507) (lf 9371909859828724056118) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333810761) (lf 6124994653782087483412) (lf 57730333810761) (lf 57730333810761)) (lf 132507192090855)) (node (node (lf 3288473613) (lf 10470227992) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 14631485526) (lf 11879702699) (lf 11879702699)) (node (lf 1513271052884049936) (lf 8191291199919214952470) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 8121147479)) (node (node (lf 1253401) (lf 12080873524) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 1103490771497566246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903761928345) (lf 891809490222497840) (lf 136903761928345) (lf 136903761928345)) (lf 3514795)) (node (node (lf 14966595743) (lf 8486403088396713525292) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 7305676339897124077576) (lf 5033746499) (lf 5033746499)) (lf 61029808136231) (lf 3227975))) (node (node (node (lf 13490004101) (lf 11543830572) (lf 13490004101) (lf 13490004101)) (node (lf 11208532105) (lf 109964048269376) (lf 11208532105) (lf 11208532105)) (node (lf 972891882211819656) (lf 8191102047635353419796) (lf 972891882211819656) (lf 972891882211819656)) (lf 9372026984762366017742)) (node (node (lf 14027071633) (lf 100065759117336) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 15436824678) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 981902380672499858) (lf 7969786161343779700768) (lf 981902380672499858) (lf 981902380672499858)) (lf 16577781943)) (node (node (lf 88520954929289) (lf 900825489059938368) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 7969624018563054534664) (lf 12416639129) (lf 12416639129)) (node (lf 69825364418591) (lf 122058139566174) (lf 69825364418591) (lf 69825364418591)) (lf 3162391)) (node (node (lf 88521223381137) (lf 8855473077860397006892) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907571876035) (lf 7674728314962298044424) (lf 125907571876035) (lf 125907571876035)) (lf 66527500755045) (lf 3277151)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 128654940913716) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 1071931485487693832) (lf 127007486189767) (lf 127007486189767)) (lf 1071986469458690250)) (node (node (lf 10537279629) (lf 1035945571099918422) (lf 10537279629) (lf 10537279629)) (node (lf 15772000427) (lf 117661166649416) (lf 15772000427) (lf 15772000427)) (node (lf 14027366541) (lf 7305631311597431685142) (lf 14027366541) (lf 14027366541)) (lf 1085498367919390896)) (node (node (lf 99516339626131) (lf 1080983767537811480) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 139654083887216) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 972867686445547556) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 210015244697710)) (node (node (lf 155032951603210) (lf 1786012) (lf 155032951603210) (lf 155032951603210)) (node (lf 2089153) (lf 7969669054559328321544) (lf 2089153) (lf 2089153)) (node (lf 15504023779) (lf 1071965570348154950) (lf 15504023779) (lf 15504023779)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 981894682143948854) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 972878683977744396) (lf 48933703852103) (lf 48933703852103)) (lf 62129856929895)) (node (node (lf 1302667) (lf 16644104312) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 9150611991234194735176) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 999900282413105174) (lf 14027448519) (lf 14027448519)) (lf 2023635)) (node (node (lf 100615582834835) (lf 900814493943660588) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347742228) (lf 1103463281693196296) (lf 169328347742228) (lf 169328347742228)) (node (lf 8120901719) (lf 891813892698193962) (lf 8120901719) (lf 8120901719)) (lf 17248952513)) (node (node (lf 87971467575444) (lf 1144040759659315302) (lf 87971467575444) (lf 87971467575444)) (node (lf 175926222913568) (lf 7231862342004387381256) (lf 175926222913568) (lf 175926222913568)) (lf 1603338648727093284) (lf 3359031))) (node (node (node (lf 319495) (lf 1035911486239457304) (lf 319495) (lf 319495)) (node (lf 10847144912192639614982) (lf 128655075131446) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135164195684672269221896) (lf 7453160227091591118868) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 140203907735783)) (node (node (lf 5435957257) (lf 1116978479696379928) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 131955757547606) (lf 11745452199) (lf 11745452199)) (node (lf 16174948553) (lf 999881587628425238) (lf 16174948553) (lf 16174948553)) (lf 8523800631)) (node (node (lf 18143619768329) (lf 1080962877085319220) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388647) (lf 1103490773510832196) (lf 12282388647) (lf 12282388647)) (node (lf 1117012018962432152) (lf 107764488405060) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3211529)) (node (node (lf 1302679) (lf 8412679162496524402732) (lf 1302679) (lf 1302679)) (node (lf 14161584323) (lf 7453277314084833198088) (lf 14161584323) (lf 14161584323)) (lf 108203214782563297027211302) (lf 3162443))) (node (node (node (lf 7379382255801213173892) (lf 1026919677798285319) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416589989) (lf 8412679173491640680512) (lf 12416589989) (lf 12416589989)) (node (lf 12175328513094792527882) (lf 792714905257377812) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 9372022478413690945710)) (node (node (lf 1812127763) (lf 7896071238244798824472) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 17047437438) (lf 106114751783085) (lf 106114751783085)) (node (lf 679957) (lf 101165808025632) (lf 679957) (lf 679957)) (lf 1693419988264484952)) (node (node (lf 101715631349909) (lf 1026926278626541632) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288703129) (lf 5903624711100845686792) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610245099679) (lf 7969885260326791331908) (lf 122610245099679) (lf 122610245099679)) (lf 3293463)) (node (node (lf 725166411895472272) (lf 8412535051706494795828) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125907571875973) (lf 7453376393276635529224) (lf 125907571875973) (lf 125907571875973)) (lf 66527500755017) (lf 3424613))))) (node (node (node (node (node (lf 548869) (lf 3211625) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 981894682009731124) (lf 2617548835) (lf 2617548835)) (node (lf 56629748359235) (lf 8781541966586139164680) (lf 56629748359235) (lf 56629748359235)) (lf 13282160193960349040712)) (node (node (lf 1155211) (lf 1035927978913873974) (lf 1155211) (lf 1155211)) (node (lf 101166882275492) (lf 1026940574693621824) (lf 101166882275492) (lf 101166882275492)) (node (lf 15772377291) (lf 7453376399873705295892) (lf 15772377291) (lf 15772377291)) (lf 1657386792662138960)) (node (node (lf 10403111059) (lf 9150449835259330035736) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 131956697071716) (lf 12953460909) (lf 12953460909)) (node (lf 1531272257321074708) (lf 7674737335355692335136) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 1153058410315284696)) (node (node (lf 119307817394313) (lf 1026930676673052744) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953526425) (lf 7674512142180183867400) (lf 12953526425) (lf 12953526425)) (node (lf 1144036915530088654) (lf 972885278631592004) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3178785))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 8855464075059188760628) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 7969669056758351577100) (lf 127008023109831) (lf 127008023109831)) (lf 16175177963)) (node (node (lf 11611119757) (lf 1785995) (lf 11611119757) (lf 11611119757)) (node (lf 1417261) (lf 1080983770759037000) (lf 1417261) (lf 1417261)) (node (lf 129756332327052) (lf 7969732112650693017622) (lf 129756332327052) (lf 129756332327052)) (lf 974931)) (node (node (lf 702645114753925252) (lf 136349643374616) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12148170915) (lf 8855491123045232099428) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 7305793449980110340134) (lf 118211661586583) (lf 118211661586583)) (lf 141304358887647)) (node (node (lf 120407060603027) (lf 15436316774) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499295) (lf 6125039683181291503624) (lf 1499295) (lf 1499295)) (node (lf 15504007363) (lf 1071975465952804952) (lf 15504007363) (lf 15504007363)) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 8855337975369133785142) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 7969876222341210996748) (lf 57729259986953) (lf 57729259986953)) (lf 69826572574767)) (node (node (lf 1695879) (lf 1080989262411497483) (lf 1695879) (lf 1695879)) (node (lf 1062944631225090188) (lf 9371981927318366765128) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 8191237156723686408214) (lf 16040714443) (lf 16040714443)) (lf 1108019663920054450)) (node (node (lf 118209782145171) (lf 1035922482765021228) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 1103500665089097736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901705) (lf 936849889374634032) (lf 8120901705) (lf 8120901705)) (lf 3227907)) (node (node (lf 2214846487) (lf 7379517379178834346028) (lf 2214846487) (lf 2214846487)) (node (lf 17248559281) (lf 7231871349203642138632) (lf 17248559281) (lf 17248559281)) (lf 9003074083391570215076) (lf 3408193))) (node (node (node (lf 1630343) (lf 1278087) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 8634103147273783115830) (lf 12282355879) (lf 12282355879)) (node (lf 119311039013061) (lf 6125039689778361270292) (lf 119311039013061) (lf 119311039013061)) (lf 140203773485287)) (node (node (lf 10805715085) (lf 8412490000317058220056) (lf 10805715085) (lf 10805715085)) (node (lf 1958063) (lf 9371972927815693402198) (lf 1958063) (lf 1958063)) (node (lf 1728595) (lf 972862188887408666) (lf 1728595) (lf 1728595)) (lf 16712130791)) (node (node (lf 10330573015638421454868) (lf 119858982518838) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115288719541) (lf 5903588682303826657288) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060489244874) (lf 972888582535184458) (lf 122060489244874) (lf 122060489244874)) (lf 3244301)) (node (node (lf 35736342700049) (lf 126455380754476) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161633475) (lf 936849886690279432) (lf 14161633475) (lf 14161633475)) (lf 1108016365720846534) (lf 3375445)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 9150485879449511854132) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 7969930263337716285448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1630363545429098538)) (node (node (lf 1155085) (lf 119860189790219) (lf 1155085) (lf 1155085)) (node (lf 101166882259080) (lf 128655746220096) (lf 101166882259080) (lf 101166882259080)) (node (lf 8634058124478159274122) (lf 909808495569223700) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 141303419363537)) (node (node (lf 7748434236364146507923) (lf 9150485864056349065240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 131956831289446) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106488855) (lf 999887085186564128) (lf 48934106488855) (lf 48934106488855)) (lf 1153058410180837560)) (node (node (lf 7969714099905612644488) (lf 1117002669220626504) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9150449853405433594008) (lf 5903633718300100444168) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1859683) (lf 7969930297422576746566) (lf 1859683) (lf 1859683)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 9372026952319524274228) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489772093574) (lf 720652913172807692) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175177957)) (node (node (lf 647215) (lf 15301959780) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 128656283091016) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 8191102048734865047574) (lf 5302214727) (lf 5302214727)) (lf 679987)) (node (node (lf 810733705035423876) (lf 9371972893730832941080) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12282388627) (lf 9150639029324633423974) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 8191246172719034187814) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114718431)) (node (node (lf 14698111123) (lf 17046929534) (lf 14698111123) (lf 14698111123)) (node (lf 17114259631) (lf 7231844327605877866504) (lf 17114259631) (lf 17114259631)) (lf 8634112179769926238370) (lf 3244337))) (node (node (node (lf 13221601413) (lf 85772108619800) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 8412679167994082541622) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 8781541968785162420236) (lf 57730333745221) (lf 57730333745221)) (lf 69826438324303)) (node (node (lf 7600842271574581133446) (lf 819740904289386520) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 9150666034429723279432) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 8191246163922941165590) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 7896026202252887867526) (lf 819754098697355316) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 1103489670777962516) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043081) (lf 7969876242132420296752) (lf 136903762043081) (lf 136903762043081)) (lf 3350935)) (node (node (lf 10805829787) (lf 105564659515436) (lf 10805829787) (lf 10805829787)) (node (lf 1153027619828400288) (lf 7969741112153366380552) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 61029942616103) (lf 3547567))) (node (node (node (lf 9740205138888510980100) (lf 125354795368459) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 9371981917422762115126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211819716) (lf 8191075026037589147668) (lf 972891882211819716) (lf 972891882211819716)) (lf 140203773485231)) (node (node (lf 11879456905) (lf 98966247473176) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 9371981935014948159574) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 7674593220167616217120) (lf 14430134419) (lf 14430134419)) (lf 17114783959)) (node (node (lf 84122774184073) (lf 1053942378832674870) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526455) (lf 7305541231908302716936) (lf 12953526455) (lf 12953526455)) (node (lf 999919527894007962) (lf 999917876880851032) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293455)) (node (node (lf 88521357631641) (lf 139649520484396) (lf 88521357631641) (lf 88521357631641)) (node (lf 6778560579) (lf 1071957875511640072) (lf 6778560579) (lf 6778560579)) (lf 1108016365720617126) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 1080983769416859700) (lf 12013838499) (lf 12013838499)) (node (lf 118210990497987) (lf 972852293282758664) (lf 118210990497987) (lf 118210990497987)) (lf 131407411962027)) (node (node (lf 1206988890263601156) (lf 1035937874518523976) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 129204361732267) (lf 8634103152771341254720) (lf 129204361732267) (lf 129204361732267)) (node (lf 13624713357) (lf 1071938082557460500) (lf 13624713357) (lf 13624713357)) (lf 141303419117745)) (node (node (lf 10182836929063844724740) (lf 8486466127796380549144) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16174686353) (lf 136355146301546) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 101166076461092) (lf 52232641372183) (lf 52232641372183)) (lf 17181868268)) (node (node (lf 7969822190145161560200) (lf 1026938373254447190) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1581239) (lf 7231799291609604079624) (lf 1581239) (lf 1581239)) (node (lf 7181492323) (lf 972886378143219782) (lf 7181492323) (lf 7181492323)) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 8412580088802280210486) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 7305703363693911605260) (lf 48933166964805) (lf 48933166964805)) (lf 15906676909)) (node (node (lf 1302673) (lf 15704580202) (lf 1302673) (lf 1302673)) (node (lf 1351104630041640972) (lf 8486529204579442917448) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 891813891356016662) (lf 7449731143) (lf 7449731143)) (lf 2007251)) (node (node (lf 84023517438318590189256710) (lf 810742501396086828) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856932) (lf 9150666053121420951658) (lf 169328347856932) (lf 169328347856932)) (node (lf 9076798001593970114710) (lf 999890383721447462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249067201)) (node (node (lf 86322065875085) (lf 1144039660147687524) (lf 86322065875085) (lf 86322065875085)) (node (lf 21475369008) (lf 7969714090555602108424) (lf 21475369008) (lf 21475369008)) (lf 1603338648727339076) (lf 3424565))) (node (node (node (lf 1105927) (lf 10201653272) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 14631223350) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852041) (lf 828744804740546580) (lf 48933703852041) (lf 48933703852041)) (lf 140203907735787)) (node (node (lf 5435957261) (lf 1026906487148806168) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 125358687682646) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 936831192845123606) (lf 14027448521) (lf 14027448521)) (lf 8121147447)) (node (node (lf 18143619768341) (lf 1026919681556774964) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639155) (lf 134703463465030) (lf 12416639155) (lf 12416639155)) (node (lf 136354006221000) (lf 972874283515314224) (lf 136354006221000) (lf 136354006221000)) (lf 3547567)) (node (node (lf 10671579287) (lf 8855337969871575646252) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 7453250292487068925960) (lf 6644359235) (lf 6644359235)) (lf 108203214782563847118798918) (lf 3293511))) (node (node (node (lf 10268844169) (lf 1116987274648551468) (lf 10268844169) (lf 10268844169)) (node (lf 12416589991) (lf 8486403099391829803072) (lf 12416589991) (lf 12416589991)) (node (lf 972891882211803272) (lf 747678908983590932) (lf 972891882211803272) (lf 972891882211803272)) (lf 9372026984762366017710)) (node (node (lf 14027202705) (lf 8412535036313332006936) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333678124) (lf 15705260138) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 729171) (lf 792721502327144480) (lf 729171) (lf 729171)) (lf 16577650871)) (node (node (lf 119307280507017) (lf 963875883843240000) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622839) (lf 8190984947447971807240) (lf 16711622839) (lf 16711622839)) (node (lf 1576329145188204574) (lf 130854232637544) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3211543)) (node (node (lf 106113677893785) (lf 7379517383576880857140) (lf 106113677893785) (lf 106113677893785)) (node (lf 15369543875) (lf 7969876220142187741192) (lf 15369543875) (lf 15369543875)) (lf 57731273498697) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 131953475846196) (lf 15235113123) (lf 15235113123)) (node (lf 127008023060679) (lf 5534689831825006821388) (lf 127008023060679) (lf 127008023060679)) (lf 1071986469458690218)) (node (node (lf 11611021453) (lf 1117010364392734806) (lf 11611021453) (lf 11611021453)) (node (lf 11745452195) (lf 9371909869724328706120) (lf 11745452195) (lf 11745452195)) (node (lf 129756332376260) (lf 7969714098252183502870) (lf 129756332376260) (lf 129756332376260)) (lf 9445818464107209818288)) (node (node (lf 86321931657349) (lf 125354526933016) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 139654620758136) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 891813892429758502) (lf 119311441748167) (lf 119311441748167)) (lf 210015244697694)) (node (node (lf 87421711769747) (lf 125358956576868) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953510063) (lf 8191029983444245594120) (lf 12953510063) (lf 12953510063)) (node (lf 15772459235) (lf 972888577166475338) (lf 15772459235) (lf 15772459235)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 109963377180726) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874311) (lf 101164465848332) (lf 57729796874311) (lf 57729796874311)) (lf 69826572574827)) (node (node (lf 1433739) (lf 16644137080) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 9371972920119112007752) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 101165136936982) (lf 14966989007) (lf 14966989007)) (lf 2023603)) (node (node (lf 118207768879251) (lf 963864888726962220) (lf 118207768879251) (lf 118207768879251)) (node (lf 99517816152213) (lf 1103464381204840456) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401625) (lf 972878685991010346) (lf 5973401625) (lf 5973401625)) (lf 1157564758855909568)) (node (node (lf 87971467575436) (lf 1144042958682570858) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953526449) (lf 7305649318299359805448) (lf 12953526449) (lf 12953526449)) (lf 125909316706469) (lf 3424567))) (node (node (node (lf 581639) (lf 1080947482513244184) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 131953610063926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614661) (lf 7674521155976508391444) (lf 114912455614661) (lf 114912455614661)) (lf 132507192058063)) (node (node (lf 3288604689) (lf 1144000077460652056) (lf 3288604689) (lf 3288604689)) (node (lf 1433771) (lf 136353804124246) (lf 1433771) (lf 1433771)) (node (lf 14027399313) (lf 1071939182069088278) (lf 14027399313) (lf 14027399313)) (lf 7986798679)) (node (node (lf 48930482233367) (lf 1144013271868620852) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388631) (lf 1103500669115629636) (lf 12282388631) (lf 12282388631)) (node (lf 1117012018962432152) (lf 936857586492899398) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3227913)) (node (node (lf 14966579351) (lf 9150548925446248644652) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 7969786148149640167432) (lf 15235326147) (lf 15235326147)) (lf 127008828350631) (lf 3195211))) (node (node (node (lf 106507) (lf 1026919677798285323) (lf 106507) (lf 106507)) (node (lf 11879620745) (lf 8486466149786613104704) (lf 11879620745) (lf 11879620745)) (node (lf 14698537163) (lf 972878684514615316) (lf 14698537163) (lf 14698537163)) (lf 1974385)) (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 1080989269525135460) (lf 132503030849709) (lf 132503030849709)) (node (lf 729157) (lf 1071957877122252832) (lf 729157) (lf 729157)) (lf 206716307161192)) (node (node (lf 119307817394325) (lf 1053947876390813760) (lf 119307817394325) (lf 119307817394325)) (node (lf 136902151184565) (lf 6124985639985762959368) (lf 136902151184565) (lf 136902151184565)) (node (lf 140202699612367) (lf 891820485338775620) (lf 140202699612367) (lf 140202699612367)) (lf 3326231)) (node (node (lf 864779649745649816) (lf 7379562419573154644020) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15369543813) (lf 7674737322161552801800) (lf 15369543813) (lf 15369543813)) (lf 66528037642341) (lf 3457381))))) (node (node (node (node (node (lf 286731) (lf 3359083) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 109963242962996) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 7674755336560062316552) (lf 47834058006599) (lf 47834058006599)) (lf 1925227)) (node (node (lf 1269899) (lf 963875882702389312) (lf 1269899) (lf 1269899)) (node (lf 96768164659336) (lf 1035947773948379200) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410416439491) (lf 7674737328758622568468) (lf 120410416439491) (lf 120410416439491)) (lf 1657386792662138928)) (node (node (lf 12013723795) (lf 109961363914776) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 136354743648356) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 891800694129475616) (lf 1761367) (lf 1761367)) (lf 1153058410315284664)) (node (node (lf 119309428072601) (lf 1035937875927810120) (lf 119309428072601) (lf 119309428072601)) (node (lf 16711688377) (lf 7969660047360073564168) (lf 16711688377) (lf 16711688377)) (node (lf 1144036915530088606) (lf 1071964470836527172) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3211553))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 9371972909123995729972) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7896134315035445444742) (lf 6493974566855176880140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906726117)) (node (node (lf 6346382602072256233604) (lf 15301640199) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 1144034165542338632) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 828753600967917590) (lf 5436465227) (lf 5436465227)) (lf 974899)) (node (node (lf 810733705035423890) (lf 139648178307096) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12148170899) (lf 9150639028225121796196) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 7674728331454972461094) (lf 135804653068487) (lf 135804653068487)) (lf 17249067247)) (node (node (lf 14698127515) (lf 15704752234) (lf 14698127515) (lf 14698127515)) (node (lf 2089143) (lf 6272613635771236352008) (lf 2089143) (lf 2089143)) (node (lf 15504007331) (lf 1071978764487688286) (lf 15504007331) (lf 15504007331)) (lf 3522861))) (node (node (node (lf 13221568645) (lf 83571943604235) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 9150485880549023481910) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 7453376395475658784780) (lf 48933703852101) (lf 48933703852101)) (lf 69826438324327)) (node (node (lf 1433759) (lf 1117018060974129252) (lf 1433759) (lf 1433759)) (node (lf 1062946280693858444) (lf 8855491107652069310536) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 882787997316579350) (lf 14966972615) (lf 14966972615)) (lf 2040053)) (node (node (lf 118209782210711) (lf 1053936881274535980) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098977826827436180) (lf 134699302060040) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973286937) (lf 972878686393663536) (lf 5973286937) (lf 5973286937)) (lf 3260675)) (node (node (lf 6375612447) (lf 7896026213243641315372) (lf 6375612447) (lf 6375612447)) (node (lf 17248559265) (lf 7305658325498614562824) (lf 17248559265) (lf 17248559265)) (lf 1099008066820014244) (lf 3440961))) (node (node (node (lf 1122313) (lf 1277963) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 8855464076158700388406) (lf 15503581351) (lf 15503581351)) (node (lf 114912455598217) (lf 828750302298767380) (lf 114912455598217) (lf 114912455598217)) (lf 131407411994831)) (node (node (lf 11879456909) (lf 8855211858086892765208) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 8634112172065223917654) (lf 1450033) (lf 1450033)) (node (lf 712787) (lf 7969732118148251156512) (lf 712787) (lf 712787)) (lf 16712130775)) (node (node (lf 10330573011789929414664) (lf 12215091254) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416639157) (lf 6124949611188743929864) (lf 12416639157) (lf 12416639157)) (node (lf 122060489244826) (lf 111063023288394) (lf 122060489244826) (lf 122060489244826)) (lf 3162383)) (node (node (lf 1297054836638023696) (lf 128654404042796) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15235375299) (lf 972878683709308936) (lf 15235375299) (lf 15235375299)) (lf 1108016365720846502) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 1106053) (lf 1106053)) (node (lf 6644097059) (lf 9371846808334429126708) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 8191291192222633558024) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1630361895557480490)) (node (node (lf 9887652990688889487364) (lf 13422362631) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (node (lf 14027415749) (lf 936830093333495828) (lf 14027415749) (lf 14027415749)) (lf 141303419363505)) (node (node (lf 1220629) (lf 9371846792941266337816) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 136354877866086) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470535) (lf 1071944679627227168) (lf 52232641470535) (lf 52232641470535)) (lf 2105589)) (node (node (lf 7969822190145161576596) (lf 1144024266984898632) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466539) (lf 6124994647185017716744) (lf 1466539) (lf 1466539)) (node (lf 6913040483) (lf 8191291226307494019142) (lf 6913040483) (lf 6913040483)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 7379562420672666271798) (lf 12148056227) (lf 12148056227)) (node (lf 8486466157489704943750) (lf 738667311682322444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1974509)) (node (node (lf 81605370723245044590002182) (lf 15436144742) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 131954818023496) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 747680008495218710) (lf 6375989323) (lf 6375989323)) (lf 1666396739890462770)) (node (node (lf 1237015) (lf 8855473066865280729112) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 9150666050922397696102) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571222) (lf 891803992664358950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153061708850118878)) (node (node (lf 8043492070650799079562) (lf 1035953269090599012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114259615) (lf 7305631303900850290696) (lf 17114259615) (lf 17114259615)) (lf 1876069) (lf 3309873))) (node (node (node (lf 11074183301) (lf 85772108652568) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 8486466144289054965814) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 972854492306014220) (lf 48933166948361) (lf 48933166948361)) (lf 69826438324271)) (node (node (lf 1140957193) (lf 864776900563173400) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 9372026963314640552008) (lf 3154468903) (lf 3154468903)) (node (lf 12396716465226540187664) (lf 891795196571336726) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8523817079)) (node (node (lf 7896026205551489900678) (lf 864790094971142196) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1396180759362289702) (lf 134702523662358) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 119311441666201) (lf 882802290967740464) (lf 119311441666201) (lf 119311441666201)) (lf 3449251)) (node (node (lf 10805829783) (lf 981894681472860204) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 8191102041038283653128) (lf 4765294659) (lf 4765294659)) (lf 57731273252903) (lf 3162439))) (node (node (node (lf 9740205143287027277830) (lf 126454307283046) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637157) (lf 7896107289032050409536) (lf 11879637157) (lf 11879637157)) (node (lf 936859236700815496) (lf 720657311219318804) (lf 936859236700815496) (lf 936859236700815496)) (lf 140203773452495)) (node (node (lf 14026940553) (lf 8486313005409049673752) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672337) (lf 9372026971011221946454) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 8191102054232423186464) (lf 14698569923) (lf 14698569923)) (lf 17114783927)) (node (node (lf 101715094462613) (lf 1080963976596946998) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 7453115184498247565320) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826911) (lf 118759604682840) (lf 1826911) (lf 1826911)) (lf 3326223)) (node (node (lf 106113677910173) (lf 8634103141776224976940) (lf 106113677910173) (lf 106113677910173)) (node (lf 6778593349) (lf 7305793433487435923464) (lf 6778593349) (lf 6778593349)) (lf 9076870067985174806694) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 125356405981236) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 8781623031379431981064) (lf 127007083520195) (lf 127007083520195)) (lf 131407411765419)) (node (node (lf 9731940485) (lf 14362402902) (lf 9731940485) (lf 9731940485)) (node (lf 11611234467) (lf 8855464081656258527296) (lf 11611234467) (lf 11611234467)) (node (lf 15906463885) (lf 6125039690877872898070) (lf 15906463885) (lf 15906463885)) (lf 1153054011731837136)) (node (node (lf 86321931657363) (lf 9371909843336049639448) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607889) (lf 139653681234026) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151174) (lf 7674728330355460833316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2089087)) (node (node (lf 1270031589404983306) (lf 1035945572509204566) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1581231) (lf 7305586267904576503816) (lf 1581231) (lf 1581231)) (node (lf 7181459523) (lf 999907975907491910) (lf 7181459523) (lf 7181459523)) (lf 3260711))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 8486367065097252634678) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259987013) (lf 792710507210866700) (lf 57729259987013) (lf 57729259987013)) (lf 1941677)) (node (node (lf 1433745) (lf 15704342539) (lf 1433745) (lf 1433745)) (node (lf 1351106279510409228) (lf 8634103157169387765832) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 936849887629803542) (lf 7449862223) (lf 7449862223)) (lf 2007219)) (node (node (lf 84023517546404981246148614) (lf 819749700650844204) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 169328347856916) (lf 9372063010803357253738) (lf 169328347856916) (lf 169328347856916)) (node (lf 1777753) (lf 8781650069469870669862) (lf 1777753) (lf 1777753)) (lf 17249018097)) (node (node (lf 88521223348365) (lf 1053968767111741542) (lf 88521223348365) (lf 88521223348365)) (node (lf 21475368992) (lf 8191075019440519381000) (lf 21475368992) (lf 21475368992)) (lf 1603338648727339044) (lf 3473717))) (node (node (node (lf 73735) (lf 10201686040) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 125356540198966) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 7231799298206673846292) (lf 57729796874249) (lf 57729796874249)) (lf 132507192090831)) (node (node (lf 2214731785) (lf 1035913686403563544) (lf 2214731785) (lf 2214731785)) (node (lf 1450159) (lf 126458199326806) (lf 1450159) (lf 1450159)) (node (lf 16174948559) (lf 8191327228716233981974) (lf 16174948559) (lf 16174948559)) (lf 8523800679)) (node (node (lf 13745439023113) (lf 1035926880811532340) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639127) (lf 134704671424600) (lf 12416639127) (lf 12416639127)) (node (lf 119311374549144) (lf 891820490707484740) (lf 119311374549144) (lf 119311374549144)) (lf 3383707)) (node (node (lf 1302683) (lf 9371846803936382615596) (lf 1302683) (lf 1302683)) (node (lf 13356277955) (lf 7231916385199915925512) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798886) (lf 3342663))) (node (node (node (lf 13490069641) (lf 963869285364187188) (lf 13490069641) (lf 13490069641)) (node (lf 11879637129) (lf 8633977051981774651456) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 765693307493105684) (lf 1663051) (lf 1663051)) (lf 9372026984762365821102)) (node (node (lf 7674638256168252833928) (lf 8855256894083166552088) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914795126800) (lf 16107913328) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973368901) (lf 936849888300892192) (lf 5973368901) (lf 5973368901)) (lf 9372063017957162926262)) (node (node (lf 119309428007063) (lf 119859653607488) (lf 119309428007063) (lf 119309428007063)) (node (lf 136901614297241) (lf 630578721601978376) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245099727) (lf 7453376426261984362564) (lf 122610245099727) (lf 122610245099727)) (lf 3227927)) (node (node (lf 106113677893777) (lf 7896026217641687826484) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369576645) (lf 882780300735184904) (lf 15369576645) (lf 15369576645)) (lf 66528037642343) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 7305577262904345001996) (lf 118211393151171) (lf 118211393151171)) (lf 1071986469458493610)) (node (node (lf 95118293049477) (lf 1785863) (lf 95118293049477) (lf 95118293049477)) (node (lf 15772016811) (lf 14631370824) (lf 15772016811) (lf 15772016811)) (node (lf 114362766885004) (lf 8191075027137100775446) (lf 114362766885004) (lf 114362766885004)) (lf 1153054011731607728)) (node (node (lf 99516339658901) (lf 126454038577176) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 8855473108646722584676) (lf 3557187603) (lf 3557187603)) (node (lf 122610110881991) (lf 972878685722574886) (lf 122610110881991) (lf 122610110881991)) (lf 210015244632158)) (node (node (lf 10671595675) (lf 131956026343536) (lf 10671595675) (lf 10671595675)) (node (lf 12953510047) (lf 675614717875765256) (lf 12953510047) (lf 12953510047)) (node (lf 15369789635) (lf 972891875701358672) (lf 15369789635) (lf 15369789635)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 8412616117599299239990) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453641) (lf 1071957875780075532) (lf 44535120453641) (lf 44535120453641)) (lf 62129856929839)) (node (node (lf 1695883) (lf 17046757502) (lf 1695883) (lf 1695883)) (node (lf 792728653582860428) (lf 8634112164368642523208) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 1071957876451164182) (lf 16040730831) (lf 16040730831)) (lf 1859795)) (node (node (lf 118208171548823) (lf 119858311430188) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973625493) (lf 134702523547656) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882121) (lf 101166479114282) (lf 66526426882121) (lf 66526426882121)) (lf 3162371)) (node (node (lf 86321998758028) (lf 1144046257217454192) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953526433) (lf 7969732104954111623176) (lf 12953526433) (lf 12953526433)) (lf 1099008066820260036) (lf 3522871))) (node (node (node (lf 1122439) (lf 1116976279532273688) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 136351656640566) (lf 11745419427) (lf 11745419427)) (node (lf 119310502125765) (lf 7969669061156398088212) (lf 119310502125765) (lf 119310502125765)) (lf 132507192058031)) (node (node (lf 5436088337) (lf 7895981166252251250712) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 139652339056726) (lf 16040452267) (lf 16040452267)) (node (lf 16174948497) (lf 7969741122048971030554) (lf 16174948497) (lf 16174948497)) (lf 7986798647)) (node (node (lf 48929945346057) (lf 864791194482769974) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282290327) (lf 1103500669249847366) (lf 12282290327) (lf 12282290327)) (node (lf 136354006106264) (lf 972886383511928902) (lf 136354006106264) (lf 136354006106264)) (lf 3326217)) (node (node (lf 1826975) (lf 14631141420) (lf 1826975) (lf 1826975)) (node (lf 13624729795) (lf 792708308187611144) (lf 13624729795) (lf 13624729795)) (lf 135805726941383) (lf 3178833))) (node (node (node (lf 221195) (lf 1116991672695062580) (lf 221195) (lf 221195)) (node (lf 12416491657) (lf 8855401031261475225664) (lf 12416491657) (lf 12416491657)) (node (lf 15772278987) (lf 101165002719252) (lf 15772278987) (lf 15772278987)) (lf 62129856913457)) (node (node (lf 10403094675) (lf 8412580072309605793816) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 1080990369036763238) (lf 12953460911) (lf 12953460911)) (node (lf 729109) (lf 7305793446681575456800) (lf 729109) (lf 729109)) (lf 206716307161176)) (node (node (lf 101715094446217) (lf 963880281889751112) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 828743704423596040) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 8781541999571487998020) (lf 140202699612319) (lf 140202699612319)) (lf 3490073)) (node (node (lf 864779649745649808) (lf 7896071253637961613364) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026930679425286276) (lf 7969885227341442498568) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129454227529) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p30152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4de02c8136826701640994479810611e2048c07d0121066e03f819a8e0b1b1c382477f905a1dfa3dec82d0f791fee41687fa8f4720e43d14745904a1d123c8c8250f21201e41a8e868e7f20d439f47db906a20423e6c8350fb51f2e3e687ca8f731f343dc47a78f9a1e9a400c81d10191ff640e88008fb320743ec47f5903a1ff2357c83d0d5d1f8e41e88068f831f043f1478f8fea20523c5c8130f151d0e41b87428e8f20dc3c746af903e1aba006c74700191d163a2800c8e871d0c006473f8e7e003270bc0891c2d0b6e04482da9c1f1b1c7074de98d8e37a2386c6c70e19170636485c0868b1b2c1a243478d960d1a136c06304d90a8e04482a288530194214414980c205220a7c061029d0546030815080f7017c03d40a7810a029a0a6c0610299052e030814a8b7f1b242df45c78d92171a2e1c6c90b85171636485c486871b2c1a143498d960d221a0c6cb06811c1e36387068e171b1c38547098d8e1c22085c087021506be04381ae88570194215442d80ca10b2213c065084d39b60b78e6c9bef1b2c6fb4df187be37c26f2c0471bc936ae0318daa9d4f18cc38a4e4f839e01840b58e4e9d4b16a40164ea38e7a1c523d2c81d0f49395606c8e549cbb18dc16047058a9a1b9c382479b9cba1e6a217c065085d3a862c4858b1d3f13a42b54e9d87e21e6626d849c8e9300343a487989d3710742984dd1808e374274cc2df0cf51fce40987f30ae9096602d82589d2f03d474ac4bd01991f3e18080cc8e9b1f3c3ac40af8e9a02ba749c7d10fbb20dc3ee42d381120b4c066476780ae02bc3b388350eb201b40018e469d230c3c0664e57815e395c09a448d81161232747c06305aa0332746c0e70949024e01780929d170d7c1454e8980ae056c09a4e878ece02ba723ce4704b1208641c88210d5d3a1602b8e8480df015c0374e85806601a23a6c74d04b91e7e3fa879e9cdb03f473647d78f821f5a3b4c769015d3a0e73e83ba9d030fcc6e64e7f80ae033c047806b0edf1d743b2429181020a4215ec08501ce0af43b74e7d90561f1a3a0c7410fc51d263fa87489cf71b3c37e4e798c72179a415c82d10551db63b680ae8fcf20e43f34e779c660cd273ac5f31b8d39ce1e6881b81ca206a41dc83d107638da738c4bf019939be26585888e97038c3a54e6d80c2076c1ab81488f2b20943ca4e6b8f121d76412875c9cab016c72a4e69866a399e71986fc9bf3010c6fc4e55806201a23b1c8370ec5391672282f68f2736e43fb476f8096029a3a6ce550f291d2e0428041014d1d06057874d0edd00163c987990e821d2c3ac87d500091dae3b580ae800b00140364e65815e103c3b587d3904a1f4a731c7990fea1f52730c3d30a2a104272fc08f05e61d8c72ec8370f55396e0458e59897203323bbc8250eed395e3bb8e55904a1daa3d7c74b0f5d0016002840e903702140db881a8ee720d43b94e4380d202bc72187588f0b1f3c3c24e5385c20d8a728c8350f251e0641b87808f9f20d43e74e4f81fa0522726c773106a1d623b8c8370ee137066e08827107a207a6f7c08b1bdd392e3a587989c9320fc404c8391011391e3cc80af0e961db2722c0af0f52390e41a87669037012405347518ea2206a720c6cf0e3638fe6dd86fa9b7f090470447bf8d9e36fa3aac7550f7d1d5e3ab883a9c7b01d40c94e3b82820d8a71cc09b094938de367871c9c6b1bfc19b8e3390521ece41c87b29c571b2c715474f90561d3c718c7c707691d5e3ab88270dfd38be17383b49c5b1b7420485169c570c841a14e298d8e1cdc3834e278d9e1bfa712c2170059388e36d871c9c43047c71047bb907a1eea710c6c706460e0c1a147b58f6a0edc3a787c69c3f20ec41e87b09c3b0c7419b482380f211ca3bfc8230d5d1d4e3a9877e9c371b1c38247ed907a1fb218bc82d0f690c0e18b83030199386601380290b59385e10e82df054538560fb809b0379384e359871485b70b6c1514e118c52121424e4e0f8e621c1a6a6c6db069d311662282ad1a99085610a8213072538361c9808904260b741514e0b811613041ef848c9c131b2c1bc83409c0f381c606843d17fd381e6fe8c1108822ff2702c2f71c071e4c41a87a89c031cd438a4dff817203240fd4dfd88a610ec6014dfb80ca10a437884269bf3017c075817900f51de640987789bef0c8c1a04df581120e4a6f9c0bf018a00b210bc215042e1b12296c6f10a5a019426084289be3019426084269bdf130c2464ded899603326f5c6b90d7e14ba3efc7df099d1c3639c870c9bd31b943854de780520f6c1ee812b067a1b126f2c0eb00be0614234807a9bc705f42af47f1906a1fc26f0c0fd0249080e05980c103fd07f610180b503f9377e363870c9bbb1b1c37187089bb712f42714dd9818e07fa6ebc0f106311f7e3e788350fbd14ce29986bb0a59375636582410b8d161e297852d0de2117625d806508ba0f5c21445858b0e03242c24dd383a612f42c44dd180be03bc233807a9b9f13ac27686c30d6a0d046e6c24b046e00b26e5c6371b931ad438a4dc78dfa16dc6e2c8290ff320e43fc4dc38d861aec1b9826906c537062c886ae9b7f1bf46dec71b1b77209c6dcc83d107536de36985430dfd042e08581ae9b6b14ec56d4db38daa1bfa6d8c6ff1b5f1a9c19a4dad85da1a2a6d5c21905b609b26d4c2ed055d) (ReplayFast.packedGroup 6 0x72407d8138a05f13ac34fc3e70d8905ae0b5814a8d371a6c388869ea05b11f477d476d8eda1942815c09b094140a64aa811311a93d5641487f90b693aae32d86eb0e5d1fae36886fa8fd31bd436247b988e23aac23a46a987de1ee428286a90d5a16e47ef83368f731fa43f587f50f723d52813c6ab067140961f790238b2216d280fc1410dea3f9480f502186d238aa80fc4e90aca3d7429a501d9c660ce280dc1d11f1540663058e490e31405e36786faa02b0e1c7fa5013890a128a808c59b0b7d403e388847f09413d6e31e85911eb6182a806c63b0b2a182a805c637014a0b0a804c3f307f600b2767c08b01123b3a803c2e70d0d20663fd8818a00b1b947fa50038b2216dc7a7cf4f0ffd400604280890c6a091c1624fff84720afa7fec23906913fee03c828c8fcb1f943f685189ff3022c04385689fef04c465d4ff58e721c1a7f9c07903253b7e3128ede9fe318b438a4fef8e6a3a9a7f6c3130d413f4e04280871fa53fae31086230c4a19e27f4c6390e353f9e12085c09fcb153c2974fe38a923f860898e349fbf1fd43db478f810a021c0df476d8f1e1db2431c5910b6d213e427811310c53bfe2568efe9dbf022c0448ede9fbb08e41624fdb8daa0d4437f875510653f6613e83cc9faf138c2504fd58116021c74f4fd383ea06f27e8c6cb0e293f3e042808703793f3637387089f97195434e4fc98dce154439c87088437086c10e86c49f8f1b1410e83929f8b0204164876c9f87016c102873e896312c41e985d308213f0604184af100d3efe06980dd16c93ef610282269f7704841a44fb98dae1c6a7dbc0f11f6b07440664fb383a603327d8c4c908593ebe1db8db18f8a1f1c3d9882b1b613eb6022807a9f5718042fe8ac0957317dc2fd85f3157120ee41d88269f5317ec6d28d330ba636527d3c5fd0b763e966e286fc87c713ac29383e30d893e560308f949f4713a478d4fa18b2216e27cfcf8b019a021c1c94f9d9e1218327cdc6871f331d444174f979e2e36ca7cac0650a653e4e0788200832f07240cb4f918ede023a7c7c6330b7d3e36067802f01213e2e04482dd01993e26314861c9f0f07440ff4f85866200b27c1c7430eb5395e02c8e569f03014c0164f7f81d6061403d4f7d8b4a1bcc3624f7b861618dc7bcc09d05851e6e16482f30f360a427bbc1d5020a05427aec4c11eb93dd662f8c610a3e31627b9c0a503813dc61c183429edf163c2db4f6d870e1c327b5c11f06853da611c83409ecf1ce438a412d89d2159a093c12d0026049a7b2c63d0e353d8e16e83b09ec31b1c39b8ed49ebf189438a4f5d87be10a27adc5b50ff6202a7acc0a5058d3d5e39b87149eab0ce435585b89ea718b43504f51863a3d3e3dc83349e9b1b042e24f4b86460e4a7a4c247068d3d1e1bd83489e8b02940d381be9e731b3c2ce84850aca3ce430d4f4382823d0637a85349e7f1cec18986989e7b09041a44f3b80f2065279cc6390ade1c6279bc31d06a13cd619083448fc71f8c3d04f33834e3cc6242856a9e5f15bc71b4f2d85360e4a795c59d0c353ca624285649e4f16840164f2580f211d2791c73b06260f32790c8290dfd3c7e3648ea69e3b1cec38a4e918b42167c01642fd85fa3a4278dc1a70acd3c6633180cc9e2f39f41db4f1584820d02789c29b0c393c460c181ba9e1f16742e04f0d84260a8a785c08301023c1a784c82b10153c1e2c8860e8fab016c3ea87d31c96001e3b5800704b13c1604184b1100d3c0e70a80cd010a06f222fc3d708be109a780c0f303fd3bfe1e984450e9b103c3a680569d2b074c0798e949dfb168c30d4efb8aee3be627485648ac318dc251410b8ac2042a77bc5a30ced3bd638681fe842f1b1410b802d0b3e0932763c6271d8d3bce05281bc9d4b16ac7524ef187c60f843624eef897610a2776c6610e5d3bae19083409dd301840ed80cc9dcf07740a44ee58c521882771c59d0b7d3b863128edf8caa187a76ec6950d261c520cbc0fb032d3b6e1d8832907253b661cc80cc9daf0b5c0ef8e969dab18bc38a4ded83be37b2769c125025a04041a04ed18cf219dc767c5a30c4110361e7840c9d9b195c0664ecb81fa05423c3c1e701221d8c3c34ec99bea0ffa723c4cb1c8d37b61728dec9d8f16743104ec58c4a1882735ce6b03cd391e3968eb880d71d743bb8e4700d53b0e2738eac9d8312ec2134ebf866a1ecc75ec7c507693aee3ac8e549d730b9433c4eb7823608bc0164eb58c4216742d5824c9d670f5c2174eb1842e0932757c4c907ae10a2756c6af0f613aae25d842e9d531bb43974e8983b603f40a44e878b1e371a73fc4db0d41398e31487149cc3009c08383430499397e3ae80689c9b18ac1614e478a7204d26fece4d00d137d61ee83db0d89379e1728727076137763988ddc907b1eec3d848398e6e377a412c2cb01a600e41568824906f013c09448358eca0242416ce63081d209603e8e5e903f016c72340af80b602ba40ec0511bcd001602e80048a5b14b42974815895e3982409c07d1cfd20460438df4901b0714744409380fa024a036c4551bf9015e02b806c80d3015c034406b80ae01aa0cbc07f032d095e02d8256812b01f404a440f80ba103a047c07d011d11ee041847a881b0174206441180ba10420ccc07f0331096e02d825a84bb016c12e413980b204e209ac0590269)) (q (ReplayFast.packedGroup 6 0x33dc001889102c211bc1f588970dc2139c3f285048007036c06280c100ca018c0308c9f1942326c64b858b0952173c0028003171e0962001c00b00061d325c7c2d10e5a328a426c06100be34845ce884d00c2017c5cf8065172e018c5c785cf018203145ce8c5b0b15348660c8cf70262225a67bc0c1112a02cc60c81530402006c007888319a604a41ba8c549803030444a80b31832054c1008035018a3004426858b1c1e339c44b8cef02620dd44414cef80ca018402f8b9f087a2e5a673c06500c2115c21f8ccf02b6341a630c06500be2ee421e8bae9833225406180c1183240fc68783b098330e2c42a4895870e306439c889b006a1c1c372884d180222547ba806318c2348244ac8950aa6216a66dc62d0b7d31ce18683cc98ab018402f8c5498331ce41c387070dca21347ba8c7318c222ba1b8c6e906e23fd2600c06500be30646cb84571801306621f843d1831319e31a87149137226c01a8cdb18ce019402f8c13087e364a633c84d18cd336e01a84cd19b62242384c89b07161c246b6489b806a133444d806500c20e2c66d87090a66333244dc89b19b7019402f847299a71ba41b5904699a30c7475f4ccd912214e444b4cc59d5a0cd265dcf4f1edd32de032805f182e174c5ff4c6798ce21da44dc89b10a921de06280c100ca01842c588770b1132b66528bbf02b6339a2a0c855112e1504448489b8a8e2242426c0c501821b9c426403591360e1c01a889b018603041ba83b118db1b8c633c7311c35226e01a870900c2019429980631ada358465d8d210a1a1c2c372889b18c3173c6b94709818a030403280610e121cc42c585890dce21de27485308e13031406087091f9a2136371858a89232f9c0ae8b92806b2134825803510ee124262acc0f18aa2dfc030805f18bb05545c94c5580c2303c02f8baa981f303c0ad816118a9303e6338157193121de06280c10b16148436388770e060e1c38a80c30c5e02cc31b831900c6017c1c08c5d050d2ede0ab8cb697131c54442c0c5016618bc2714491806a412c0a985570dce124443bc153018a030405987071fea1cdc10084e319ed124601a904b00be1b1c06280b30e06124443b8c0f1daa138a43bc1530036003c4428cad10ed2216032806119b63334222889090ef055c0ad8c6c8923054c06080b3110900d68258153109a031406080b30a9a162c01a8877092222161c3820090ef0304062858b02a6006c007888502520df41b58876910b018402f8885173a05545c4488580c233bc0b08c6090ef03042e5c0c307611246030805f176e33bc64f4035806a412c060884d018a15342c58c7300ca018c02f8d0f1dee12446988d8f0d220a2a248c0c1018a162c0308490806b412c060884d018a15342c580610b9600d46878ef7092322147fb889a806b213406080c50a9a162c82585cb00be054c36380b300ca01843818877173a336c6668cd308ca331401a83870402327c06b8eff19a2124438a4877909a0304062854d0b16412c0a9805f0036003c6778d2d06e20df4441812902622e2408988769a5b0304062858b02a602cc02f801b001e08045db8155195a2e22677c153018202cc00d800f02ae056c1c3820118da32b61c0812898e7054c06080b300c6018402f801b001e2f3c656815702b634846398cef02520df410045cb818a030c03280630b9219e46c78d351a5a172c69b4d8f9b1e365c2e68d989b1f173c2e98da69a6301940318da11b1e173c698504b90aa0e2c4268d0f0182030c82583b09def0314061806500c61b9438385eb0bda1cdc77b504b8182213406285510b163dd47fa86e5112e412c20488aea097154c4484f7580ca3582687c06300c21ba419483629a1b317438a4c65876a1f2c422484da08a213442a4c5d801e00743198637049930760d381ba909b3174426903f0dc60e04822806500c6017c00d800f10f234340948c65022622bc60e8b889a1b018c030805f0036003c5c7815502522df2632c06500be006c007812902262e042e78b8a98bb1b8c82280c101664054100884d00be2edc0328baf1772018c5d285cf18b71cb42f688ae983b1cb42f6484da08a215481f83810dc6405442690451839315e3d98336983b006c0078129018202cc100806500c621e40898c6918de31942e788af0bda1cb4636484d909a006c822800f207e0e04094806500c2035c4488d0d10aa056c0b08c5d18b2318c2328c57006a3bfc02b8c5b0eb6124c3b180911839343642a8ceb80ca018c030815b02c2314c62c85cf18c5213600d9045001e40fc1c08129018202cc3719015040214dc03084310aae412c457884d10aa056c0b08c63088a3dd2426c06500c633ac4268d071a1a33c42e9872d1a1d213600d800f02520194030844508a2326c6348cff02ae213424d81c099d701940318ceb1a0a173c684504b886203140598061003e003c821904907fe138c42a904b18bb056c0b08c5ca09734042288d08a0930194031865b0bd93d367a68340a08f018c030832106c533de030805f196e2f940ad8cf6a08b1b8c1c58e0ea087019403190418b3617aa81fc6e31c1d40f616587d4a0770b2c40f50398d7e1b0c10f5037840a038e168825880830104071807aa06b37cc2145033899210a2676c5a30c4533ae675843f19d93bb63998eeca063199c2d185e482730b34069876a81f7) (ReplayFast.packedGroup 6 0x20c0318c750186015400e87d10fa61f743b1876b08f6024c1678607054a0a8c63b481580be12cc031806100aa2e145bc8b7d091e2e0c1e98b8b0b9e21fc40a44798fba11e23a0c69500be10fc21e8b8a89a31d04268469580ca017c34a8ce7190e32245c04ce7969a2d7c289856f0862007c00d800f190b17b40c183ff19ce04a4381833f0ab631e62e08c7180ca018435f86b90a69307e3208fb88d2b10c40328b4d16be144c030848f1a1e316464281cb095e0194687849b183e01f424c8da70e2a01940308c5900c631c402f8b81018a02cc27180550e061a542af855518f2054c28380009a1f060c5c7870319cd2d362188da7018a02cc031805f169a326e68784e2969b017c64d8d89169a2f926c4cc9b087e213264dc05f00ca2f8c64d8d5c9aa31b4c37f4b5f96be414a69bcccb08b2333a604cd5108b2354a5afc51316be30246c48d368003036416588071cae1d6400080689b1315bc7ca903d00c6018402a8d89088a41646aa8d3319b2123c24d80d90596072c6ce8fc1189d36262b78f95207a0194031806100aa35446658d2b19ee03640e582cb091e126c6c48c491f833f040178761012140f62188541112e14fc1c588ba9a6f34dc604cb5f0a2615bc7ca8c0920b60194030805f20b93026032806300c2017c02a8bdd17fe2e6c5e684b30396305421b85cf17ea123c24d8c0916e62054069903ca0bf11042268beea0bb2e5c2858896a0b7142444b4b5f96be414a827c06500be41548274b5f96be1c3c82bc4311f9b03140598edd09c533de67b8d7b08b235f267bc44f19ed2d7e218806520ae369c7e6905916be113c5ad5059887211142218d84a0af10c438a888520a541562219054a0a7019402f905700da41648298bfca0b311042218c10a0af415c82a9052a0af019402f8e071829415621f84451b3d2d766d38b5ca0a701945bd505186960ec2827ce07182a019402f8e0708763042826c83b1cf5412e2e9885a8f571d1c3d55049980610d45fb4ff78d4a2ffa7e6c06500be2d145a1843516813bde36a8e671c39369e00f800f0d920ffa673c5ed18852f0e00d800f0d9604a25aac18318852d362228d6a8bdb007c007863307fd144e5a68431000622ec5aa85130a6e17b445785fb0da21bec41487b30fce2f0c21c855f0a6e14143568865066e047c43c4be99b42340a5e1c0030a262d342188b8f000622ec2f688af0bf6144c29b86d10df6209c6dc8b550812225c031805f17862fa42e98719114215e445f45ed8a262d342f6800319cd35865f5843717c1339e45d843100be2e3c5f58ce70aa917b6001843100ca007c0078da71a5a17b42aa451396aa000c45d805f0a8a3bdc28986a597ea10dc60a4513800622ec2a2805f1dee01845cd8c1316aa10c403283eb1ac2381c3808829104e1f9c6dc85050d4a144c45088970af21c7445f4d6180be031405984e3091e3024031805f179a30546b08eff8b9e22ba77bc003117615145aa8431018a02cc0328063003e003c21f84451b260ffc36486331c1e367c45784e31b1e3ea26c9c4450872361267bc4511b29339e2fd8ef696ab2d345aa84cd000622ec032805f0a8a339c5bd8bfe99cf10c4032805f171e33da5aac00311762d34218854519ce2e3c5aa4ce78862000c45d80651b2a364c2fd88ae992720a43d98e1c96f72dec22a84571b292dee6c684591b212d365a6806500be2e045bd8c871913115c6454b7b969a01946448431018a03040598c8b000622ec27185fb0c0222bc454889b19ce162a5a6c431018a02cc0318b7b087e10e42228b4d191e320c63a8c9309c622142478c8d1ac222bc2e98d8f19292dee0018b7b00be018c5be88bb1716173c77bc601115e339c4544b7b80be10c45bd80030a8215745c3420f841e08343574d358d5e209a5bdc05f00c22de45bf8d3516f6061c5c3850d112d34d602f806103c234d40c64ebf886e2fca5fccc1b086e2fe2749c4e3110a36826a5c59b0b8123062fd86011181349e35f86b90a61310e00d800f1fa204a20dbc183018202cc0318d011a4e22540fd83c9036e352c1d988251885390e78287589c1f10c406280b30872110c6c28d9f1b46138c2478d611b39369e2188da69b27031406080b300ca364c6c684e31136162c37888769b4f000c5c74da19e3a22526cbcf1d0401363e346871499d7015467581c51c8535ce3d9833a9ac30f4c25680c50182172444d858b0a0e21fc20845ed99ce0ffa2f4c5ed0d7217a244ac0c1016622525a6c01f001e1b241ff8b4c9a6f019469b84590886358a69bcd5f088a35ba69ac4311a63000c2aa4d2d9a5a114421c8d629a5b355c2228d5a9a43126c61e4b5580ca357406280b309c601940318b5500be343e76e828a99ef2f8c64dc4571ac531a603280611936055c6344ce78de2410a651c6cf0e31327e242861a992f141c2aa4c5b877e080260cc637014a1292600c20520752e763998714971f060c2af48c78862155244dc6eb209122560c3820090ff3a4c23c487590ea21fc11288c68fcb1ecc19a4035818202cc0a9820118a9000e44a889b006a3064001854d1122030405981530402006c0078ce718c233bc0aa87e502520e04426c06500be2f8c21e8bea8fcb019402f8b8b087a2e023a6c3751a1d000e690884d1802030444a80b31832054c100889b0a6e00d4266806500be))) (q (q (ReplayFast.packedGroup 6 0x23c62a815300be0024218806104062e4c5a7843f08f62eda101c05f011e00040ab843102a6043c62a8b3f08f6080c5f2447b818a0304059888504a3365c2714203811e00040ab884c811f017c0478203109a2f92101c05f011e018c59f8431018a02cc64d4133806e01f407c81c50a2603443b287610eee1d1440382510265023e0048065087e111404780cf1a5a34846b5408f800200c40348009088a10fc000803101860194031806100aa00743ac875b0f9a1d8c6968d23197a35ac07c848f0936359c61e84ad07a611ec04780810c0e0a941518d3e81271454429400b8396145409a400980ca00240058d2d001200040308065001632d40ab80311ac6115c6ae849b1872033c034875b00d71d8c048400b80160024032806b0406024c60443c98eb601a2049c203000200241e4806501250f261e4815700ca018c384876f08b21d0c697476f82ae01940318d2b0e8739543ad87631f191c26625845918910f2603280611a6d080e101800a822b03140598e9280d701ac0328431022a3f345bd411587922252049cb7b093633da035c43100ca369c08a400b80120004005806b00ca00c461480cf106a019461480cf021e31a43a1406b80ca341c22b84511a0a126c67f400b8016002422b800101ae00c4049806500c2333a005c06b001200040328d5d00c2019466480f902c2035c018843120a601a43ac8773101a141c0058556841707140b080d71cd5024e0e287dc80d701ac0e2800900020184032816101ae00c46678451198201a424d875b18461d8c289406b8012000421880c501662214271806b0126082c38447438062397a384c16101ae00c403280550e2a3b74346870908a201a43ac875b0ec6144c61a8c4d18820b2c2478f05188d1c260b080311896354c289876f1ca9082e087843100ca1b246d38b5b03820fbc4354093818a02cc21884e3110a019424d8493012604565ad845116c1024e0b080d70062019402a87151dba1a3404982d1022a11446bb8e4300d10456168816101ae019402a8d8b1aa63c1475d406b88620024032800100c634740358c31093634942288d2e80d701840328063195203e45a9888502c2035c01885130eca1ddc035880d1a56141c3b58554812735fc2288d9a801b397c3c4400980be01940308b9700022f8c0048093175e071407c8155026a1ddc3c4877b0f5e1de43ba8431001a2ff406f81e6801b017c0328baf018a02cc44284e30cfa003408a8037007a2db424d8bee822b1d8c02f806500c22e5c07c8063178e01542898b6d09362fbc249811517f62f4c1e88080822b02cc00780a7054a018c032805f178e0ae45ec82cb01ba0bda006c7710ec6017c0328061172e2ebc0aa80f900c62f1c08780c300aa003c00e8f730b9a2db424d849317de2fec01e83d1022a0204041800d06662f4c10282a3177a3b8c12640818102082c3a145cd806e144e06880908127019402f809317fe080e1df889482b318bc2e0409380be0194218850117de080c049805f00ca01845cb81590a6e043c0c68854812717b402f80651686024a101c43100ca017c2808bef0bda15141018513021e0702289c53700be01945a187150796144c2b78f951999144e06080b304021c2445d420380ca017c24d806d17f9024e38a83cb0405002e1c585548013017c0328be300120e2c02f806500c22e5c0058bff0a0e231a005c50b0a7e000c45d40098862141c032805f0a82155c5ff400188620314059806500be144c5af8093000221fc271888510ba00245c0805f00ca300c0318bc716aa1a3460285cd00ca018c00540098fa610c444280c50166138c032806300c2017c2598b3b178a2e545fb8da1039614542e78bad00122f5c348800b8bd222ba004c5cf059603743ea84110012002c81d4b3b88621f4c06280b3110a138c031805f086e2f446c7806500c6017c2f48bf90ba622ba42ec0010126019402f885c90ff024c000885f80ca017c40a885f17dd205640a8bf70866304242fcbfd0892300a42ecd6117c5216e38884a490b3019403186f10bd5205621e8ebe8fa7017c00d800f0d962cec0c181288e832e5421b8b9e800310c43e9874108a200040498b5f00ca34b40328c8b03062e3c3818c428fbb056c73580688fa71d04228844b000210c403288851b211d06000809300ca1d046bc84571af91d0603280930002355c5af8c8100c233045ad8431018a02cc27188850e82056c6d08cfe8e8301946be818316b61d0442f876b8e061c523a0c5fb0c06180442d885d10b21a563169010836f20bc38040018002054c222843f0872024c5af843100c21a5464181b702b6331a0dbcbc3018202cc3a081b71a02345c10083cb067e34323a0cbc3018a02cc271888517d11a560328d2c8003024c0328d2d16be024c21c84450002060c64140018a26024c21c843f088a1a5428a81cb09661d046c1884700ca018c02a8d290002353c34885e92096361a3a0c093087210fc22280c5016610c42718d828d2b01846634093969a2d7c289856f0862007c00d800f190a024a258c7e70a09024e02f86950a260184049851516f2111463140938e82144c34a8b4d08622d7c40a8445102a12cc6d380c50166018c0308c8f18ea318c24c848f0936138c0e58c8d1842020c1e9802f019e024c20884b1192a1a4463d82cb19d636846374093819e) (ReplayFast.packedGroup 6 0x110c2228cd88017018402f8b9b08822e7a000c06100be001c0478009086200040058b3d171a045401b400b886210e4035844500c2002c08a8ca08003018400380090002043c21881e1010210e421f844500d602440e08cd500c20314059806500c6221427187150d1a32bc66e85e90ba621ba048c439088a0184005849b198d0206000808103c2043c0e088648103017c0038061001200dc02f806109361d02035c0611b4e2d4201bccef1731002e030843f088a3352003c009010210e421f8445006e360c00580d3011e10c400381150d8e157a003c00b000202040ab88470012111421c803701a603e421880c50166018c02a806b09c6141c2af80031a0634a40e584b301ae001c72b8d4f05a21a446c34081806e002c069808f001210c42af843100be1b1c3818b89102901ae2ae8093000500f63ab8718806f002c069808f0862369c2f684310ed6157a005c0090002023c069800b007a024401b843d00c6017c5e880090002023c069800b007a024401b843d0952061c0a9853701f201ac283855118c2071406f8135109222ec3bb8e570f120b2c0f5874f0e0101ae00480d3086202bc44b4037830e054c031805f00aa02a401b8bcb01562eca01bc0a9030e054c032806300be015403580d90d2217a401b80ab1dfe2ee201bc063006e017c040406b806e018c02f806b01032e940e280d10f0d01ae01b808d01f210c402f805501562ea45d88fbf059612b41e9806b039607245d080030aaa141c04087d10822173c5dc408180be01540408391174d01ae02a803700fa03e4035820a815700dc03e80f9038a034405685128153061c0a980f900c6017c02a80a909362dbc5b28b67010612b41e981c501562da406e82cb08f2082a055c4311b4e415a054c431030e054c07c806300be301c5e58bb3095a0f4c0e2847b026a1df43eb84110b9e3042048c0d3007a123c005808f030e054c00080f90012018c02f8055092a02a404880ab17962ecc0e280d10b9a02b63b287630eee082c09a80ad080604ca055c001006e002c069808f030e054c06a8c61038a1e1a048c00b0012017c04840a980be01f4048cb71087a2dda01ec00b01a6023c0c38153000203e4004806300be015410183cb080a02ac04881c5092600f45e28bd716d60b2c06e85cd0ec6082a01ec4310926071407c805f00aa0f3c01e8437080e15bc0018251015a02a410587630a262dda128c493038a018c02f869316ce2da416580dd04a11a4e031805f00aa04cc5e84407807a0f3c031805f00aa1a4c28a840716ea04cc5e74693838a03e4031805f026a1dd43b1851316ce2da45ba82cb09661a4a055c00901a6002c1e584050406023c0c38153000203e4031805f00aa02ac5d88bc917e22f6c0e283cf007a0374165820b0f0202045ea8391032e2e8a349c1c501ba395a055c009011e034c00583cb080a080c0c38153000203e42568431018a02cc02f888509c602ac35281c50e121a4c06e8bde8e13018c02f8bdf05962f42352c05f17711a4e21884ad1cae11ee28380af8a2a34c2055c0c30182018c02f843701562f145d68bd70e2a173c0e280dd05960f043999051015d1016202808300be124c5f884371815101603e805f16d610dc5bb420b8eea082c3b443cb8016217a12cc2910f3e3f12128c0f9192e395a105c4070269080e005808f0012000442f805f01b21a445fc806300ca17a4349838b00be03e40318055061209ec1bf85c704062f445fb8bc10ba60f3c01e820510961d2481b420380be10dc46088751775036621880c50166138a055cb47086e2d02048c05f175a10dc5dc400b81a6023c0c3800908721114101800b0122126c68140918016002422280d3011e061c0318cf100160024000803101a6023c07c8091088a061c0a98055185a033c055827b19d1024600580d3011e061c00480010122033c06c8c268123061c0a98091088a33d2048c445185a39543ad876300620242005c0090002054c06980d7006237f421880f9001620340018c968407002400080d3011e061c0a9820b0405001e0e280d701f2395416587590eba1dcc728880d0812101c003420b81ae00c41058068815701f40554203887e111468440ab840a02ac74284031f0502ae102807d019e3a143ac87731ca23f0c09a840501560962069c00101a6055c004808f04060f2c2b785151f2a094442943cb8012080c069904f000610c4221843916ba111421f80c50166018c44284e30e2a34cc707868d1192174c6d242038012080c0698431018a02cc82984431b26138c222843f00ca018c00f800f1c1e22bc7d483ff0d1a3c7a101c56f0a2a3e5444b40d381a600242868203112d09461c5889c8407019403085330ade000c2a288ba81a70024069904e826f0dcc44140d380be2d1421880c50166138c069873b1711034e21880c501660004004820309c62214031805f179a03e4047825116e600dc1e58507026e1dd43bd87631c9602440698bdd0d22305c65b827b206e2efa09bc05f168a030c060813706962e741d843cb80be03040598431018a138c4428b450796304c5ce858a8797002428a889684a3017c24d86a48407017c5a2808f0012000421880c10166054c0aa8bb504062fd42198c0d04020f2c5c442038862017c000815302aa2ed4829805f168a126406280c101660942047c001021e)) (q (ReplayFast.packedGroup 6 0x2c0c4d381a71f46144c16e82a3002a00745b08f8b074a2e665cc853b15b12e664f38a5b139b08943ffcb991b6513de27b8bd1175e11f40b5847717a61ffc0d38513095a0a3c39d82dd0546005400e8b61203606f40468f07101e1e9c23c89cc8fff2f4c23b8bd70a6e14ec2a285491326260c4698979128213a426d8bcb0e7608943f189671ea21ffa5ebcbd7135a25044b386cf044a2f6618e8e770dfd2f5e1ca897897a7268c256873b151113de5e8816b175e11f4045847717a613dc0d38513051e3c1c405880f05ba0c5c3e582a3076e005400e81e116c206ec066810f074a0cec19b8225063a272a27bc59117ae14dc29d85491326234c4d6894109d22f2c4b386cf044a0c745df87b70f621fd435784f71f412f5e4d689410d9e08945eac6ff10521fe43d98fa10a060cea5e9cbaf1346069c7d18513172e0b741518015003a2d84066901b074a06ec087884714ad2f4650d847d02d611dc5e88a1712a627e47d1851314220a3c29d8f071e1236ca3f1c5911f420fac25286970d42023431c82e70c161f8c15b4bd186522ebc4a9887917a2069c28982dd074a0a8c7cf8015013604a40f981bc97a3254c43c81a70a2606ec0df80e520352d8604d81bd16c206fa5e7c73717892f362748bcb8dea050429743bb83c20eea3e7c3150f9d2f263009024978f136c34b4bc58dd20dd43834ba98da22ea25e1c2e70d352f061128bbf863a0cd234fc3e50d3d2ef66a585e904de1a6a5ddc2211a952e5e29d8ad48f231654323860a844f1e4411344ad834e1c5435a856682d705ac39983ab0e2a1ad435885670e5e0e440d38865172d05ae23e816b095a06ac0d3808b10ca0bf41618493172e1a6a3eec30d0d411de6030853482d7022c240847d0ef205ac43f89aa8ef3022c5d78481052e1f7423e816b052e0a4c5d7895310ca269c4d680cd005a1de43678567025a0e9427286bf1326259c40a853b063a268c6e086fe97630c745d84bb79fbe0ce23f5c5f30fd52ece13485ea961f191c58743e787ce16b25d8c22106692ebe27881ad0acd2eb63678ba98be61bf25d3c6f10bc92e961948f7c974711b40238472972f022c26282e5172d2e86000889097330c7473b4b9785fa3de40664b958dda1b1225cc4b909c52e4e37285ee918f231c37f4b8f834606fa5c6ce330e012e2e24684b909492e2606483b0959317f42ff8ac8970b138c60c4b83827e14ca5c0c3f718312d7626e80cc803f007c5ae4b7d89d600b25bdce830dfd2dde0f081bc96eb05042084b7186120b1a5b7c3eb099a30625b6c6db0e352dae36a86fc96d307b40664b67833e2d960e881bc96c307cc0944b5f833e06f25aec0c509192d6e1f3848c96ab133434240098b2a1b440044b5387ce0f642df4b51843a084c2e044078da2101c806480d901a21025a7c4ed00592d362a28aac968f15145574b438d7e1ae42954b4187ee404259ec6410bee390259dc0f309c52c862fe86869573166c55c4ac1902e1a1255fc6d70c821c620c2c18503f52ae637285e4956b0c5c19d48dd8c7a191c56048cf8c7a191c58648c982262372463cd73105123060168331022b13b4362406d822a01b244eceed0e6621d244ac4ed028a3d02442c113119d21fe3638f5690eb1ac438a486f883a0b6a1e5c3cb032505ee3638f6682d7029414981a7052e3d147d181bd0ace040c0b586b50d761b0c6e587dd1e3a1ccc80d81d10402018c1d8817b06c521ae41d86fe90bf10242ea40cf8c7a17f4067485d860a0b1a429c63d1c81213602984a490970fe42524847992636ca41ac80110861c6a40ac3fd04921712409c4db07ee11ba406c82b1cf51f76059809d0fba00b2403c3fd09491f7626f830f094a014c16347d78bf62c023eac11311a51f4e11e85c68fa326342fe898a8f9b0fbc7d347af8d9e371a3cfc23d0b811e1e2ff9024831b01e40c6412b81fe04aa3bec1cd03fd1dee18382c68ef30a4c0d580cc8eeb28a43238a2c8ee70b7c33b47718be232ea3b7c6291e711dae11f8eb68ec703f473040378be600da09cc4e9203d01f603e813884331b4c10c40818c5602023b0d05919ed1d6e0198fbc8eaf17cc7d5474985ae3eda3a2c1d30b151d0e3178e7e8e8300bc40940ab83b202aa384c73b18e505ae0e7816a8e0717c47b746a583a63c02349c3791e7919d63138f2a8ce7047c81046158e663aaa2f6c3891f91042e0ec810a8b9b185470b455d85021a6a28dc1a70ad1144e0d384ad8ace11ee361839288f3089415a44418716377a21bc8170d0d10462a78532880f3c2437f44058de60d8c201c6c10bd50f4e2ce86270b810f3e36183628797053c76581948707132c0ef872d0b110b6e37684e90af214aa168c57902590946027812a843314ec273851a8417303c5f342038dba1b4c36c8b32839317fc2fc8603164104ce0998ac50c762b2a099c6410c7a2afa08ac1151c0d01b608a8c1100da305208ad05516f5038e2f885ff0bfa2b0a06ccabb15722ad2034c02f00d1034e3628df501a3169c01640cf8d9e38fc38c40af9a8635141eb8ec0815b086416d4069819e3e4403440ab8986158c2c440a98e6e0e0c38340938c5216a4241861a81230844136408f8ce6032c33a408185360b02035c04d014d00de368858f1eaa1bf2005c53b112d002669a86fc800f174c071400180c2002400380010016) (ReplayFast.packedGroup 6 0x1e3c6bb8d010036410c2798d369aef009c2798cd4853b007410f829d019934de37b8cd5114234022a0c5411a6d35860fa81bb1eee063a6a2c39501a534265a88d091a01150629d85451535034e3cc83f70aaa0ff46b08d45071a034c00d805f00c202cc0608541000204a4100820b10a1034e6818f1f0f320ff41fb83f50c661b2467f8d01004e168427981290d8a341c37b8c05033e08440698de70196109c2f44d459ac21e641fb8ba107fa0fd46bb8d7d1a8a34026bec0bb017a0ec26a2c11707ea18cc011832f1a8935de31986c90f1e33fc68080270b4213cc36286f70462352a6b0c79907ee2e841948d4f0f32355e1fe83f51a0218cc01383f51aa708c46024d459a8a30126a7c087004631ba6a2c3fd07ea38340438d4384623402694c0f31c711e6631987991a6222846944d37956214e456e4d35816634da694cf1f0e46350a3cccf1f0c6616146948b410f321cf46988d35072a156437b8d4300be1ee269ac6331a622e2c69a8b4103ea0e5437b8d4319aa017c0308385031606d42df86c118dd350e3198b8b1a6a02140508cd51a011e660b587989a5f1b3c36a86d114d934a62c28d291a5d34de062801f09c6127269ac6bf0d8613cc2e281a31c1934be3198d2f1a63167c2df4d2f8c662e2c04280a1013634c424e84e3018a34ba698c63317160284042801f1a5f3404696c5a10b7d34a6319816b0946021405085bf0b42167c692cba11a01348612083469a3b165431d860c93ef1b5436989f69a2f17ac2f282670ced343e2c48c709a1b105c2f44d0981860a8a683c0e51a0b07440dd4d03816202ec1008fce9a0333fc016854b834631ba29fc53f0a86152c54d453f920e14fc4884cff865e3e1267bc6d50da628c2072c1bb037e03941004b8b9716128a67ac4a301d2138a678c9e7151a33be17683b499d71b4c36a8a4a973b1b243168b9c99d3387c19b4ce78d9e38d266ec63d19453356364832f0b421b12667c6471f71333637982690b36179a664c62d10fd3196632871a97d316fc5f485c6998f407437f4cc19f3639ea65dc5eb0bce13242134cb78e723c7a5a0c633168132be13985e8993718f436c871a956b2ad41768e30992f2d840664c95821e07840dd4c938aa637a2647cb1313ce2c0c58b8c8d844a17f4645c6cf190932261d38cd114b52c963d987ee956f2c942fe8603156d2c965928601158d321e1768b52971b2e3419d4c859cf61f966e388290d561f92641c6a71e9d32060a4853498f718e434c4c778de6169c3624c75809231ce07380a698ab1afc35d8c5497a30ca45e880ff072531be1c982dd054531a618e8e3498c3043c4634c5584d617ba069c027065e034c37983b0989b371437d4c4b8b4208c42e04c498de21b125fccbf91f41311e262869a988703746004c41870e0c4c1424c358c8e1e447248fb898631b1c19486e90d8930b639d8fec98530e5c76c4c278526402a5dec74f0df92d4e1128cd0913b3e94811466385ce0eea0b5c16b16a6227400f848d07b22ef4331899b0c5e1ccc38a86b707563e7c26f8e38977b12341ec862f0e66007c04583a90756033426f8e8d0d392276317889c96a718bc0b58af510fe2d4a5adc05307fd2d4e0b58b5b1c162d4c24684c509ae2ef423b8afb15e62be436b8791101620ac73d86ff0bf6152454f891900f2204a610c1e11f5d305e18e88211e412d6e60b816b15f6284c7058af913be2bc436782250b22371c5eb85f314aa2bcc13486f30bd217ac2628b5a862f0c5c6d74c1782d6308457c816b1c1611dc367899b15e2305c1478f07101620ac3fd86ff179214dc2a48a9f1232136c4114c2389b63062610c16b15f5305e184900a981703940534bd186520e4c1d281ae936f1b9c362416b8c5e05aa4d8c2790bd11aa62a386a88e5f139c35744f7881217ec29f872e82d713dc399816b12b31b2438a47a5863a3b0a397c6ff105e1ff42ea416b89ee1ccc25683a70c2a05ac3978959128e26c44db896d044a163c5df87b70fea1e942db85b90bea0fac5e889888e5f1cbc31c8733095a0e9c23b89530c2a302c2c8860b10160c5c4a0822518272efc4b34c0b935e25a42ca86df063a182c40583170efe13ec19b4c09844a301e2c786d11ce921d618e86df0d5d1cbe39988750e5d30162e385c107fa3c9a601c73b0e852fee31c8bc297f33f7c19d44f790fe13da3f1cc6516d913de5fc816b09ee2fc40458baf0fc6120423b89ad10ca260c4d589a70a8a1b3c37f88290f6620243c889a50b36352c2df822107fa2efc19a802d12ce1aac13586f31cf2182a5fcc4f702d6254c5f8cbaf08fa069c28985670d7e1b0c70685c505ba12541fe82a3037a2d8400e901a8fc70fdc3f185bf0b8e069c5f4c6c11c192f7e1948bdb8de60d8a3f1c3f709b612942df874b0d82204c03287e297a71bcc5d947e38d920fdc25285bf0b8e1afc35c804b042d13de27b87e310fe2c525e8c4db0e861294173808d056d1f8e27b8baf08fa05ac23b8bd10fc6069c289887f051e3c1c40582dd062e0a8c00a801d16c23e2c1d28a1f14be2f044f547e388ee254c4a0822517a626ac4d68bd712ce1ba43f185371c352f5e2c8831d0db62efc3db87b10fea1abc27c8fa08fc70894374870706ee1f5419d86a90f6e260c3fa84db0fc52f4e39b89aa97a321fc58344f788fa05ac5e884f7175e)))) (q (q (q (ReplayFast.packedGroup 6 0x350c35f86bb019207b40ef8773037a15a404684771e0e203c3d3847913da30d44f242158fde164473083a70666069c6cd831b0662341c10a810f03c20cdc3d887b30f8a0edc5198a790dc21cba3f7c1a70fde39d43618f6107260a3c6a98e211442284450e86d90c7a20d26a9c1a71aa61fbe73083a7034e164470d8d431422366c4fc88ed1e361b8409884e70a7a0c6c2b788210fde146275fc31d02260cda3bfc31d0dc21dfa75dce15072e033275bc6e706fa3fd2755cf77029a009c1988c6e9d270e1c8024e8d8f26218a724ce791c921c7a742c10f04420d1a741c54d0e15395604683eb08ee3952740ce231c3e2efa73fc201042920d641a8e798b2218323b9c7730bcd385e7e38c6e9aa739d43618c6f002a38342788e171aa539de08e80a1037d39d60d3856b1e3611f4735c1df0b15398671087310d8e1c540d38e4f192e1b0c2b58f1b0116125c2b7857f075206f400181f30199397e5df8fdf10c5395e11290029cab133424f4e1b8646069c70d4c979c9e353c6378393002a007401382dd0756325a727c57d1c9711f42b44d9b9b3631ba5aec4d516b9390e0d38d069c7f0e0481f4e3398de0e4c013802b09e6086a718c3231c37383470bc3811bed172e2978531098e16222a3c32306fa151a10ac1bb037a0124094401f842a007c0d3832318de00742e545398a722a6c29e89069b7b02e42c54d099b7a1bfa069c7510f91007e00f8f1f0e62034c45085ca842f15246fe8920803f342437c80d3042e0fdc319801f1e3e342437c80d3064636fc39e4e0f89d610541f44dfd86fe3daa684cdfd14260cbc57c41b386f63daa00fc4db093a007c0d9432f8646383a0d9c3231a9e381c0d9862d065e336c68485c09c1f0e0478a4d0983463a02680c2410b85332627586c4996f06d41a34217842e034c54f80010b970c8c3198d010346381c6a781b30b7e17041fa8dcc8a8f38341a042179bfa32dc68786331992214410b83f5142618cc68483230726075c0d185471bee30141b5801d0b95151e11b8e0f1b9914e629c85471221383e66985cb8646353c2e5802c9c0f048c12583469bbf1c1c6ef86e70aad37f619982149bc711a41444dd3870e3c8a1c4c55307121c326a1c1a71a85370602681be9b5f40242df4da786ea1c2a10bcd0f0c66085a6d0c2ed0d0d366e00a80271aa5350e36184f118de00546a94be9830e3c423ccc63b16210856069863310fe350c6cd87990ade000c3198be907ee0ff442882149b37229468788a10429350e04381a71a1e22840d986330b7e17041fa8d4287771bfc71a8833021e1f2c1dd81ba9b2f166c6bf432f8c5a34045f4832f066240226c9c66109b21a5a6c8c41d08e5363e13185ea9b170dcc71d4d898bd609cc2384d878b36170a6bfc41d174d35de3798d769afb18b46a54d77883a17aa698c3850329349602382869a0335dc70685c08ef3090c2e341b38b42167c68040d381a606cc3bc8b8b8af23e8a3bcc6330ef20fdc6988f1f0366034c6878b8b010a16fc2d08d010e5231c23bcc1b301a61de41688d0f1aee18cc5ce88510b7e0fd46924d5785da2ef210acd770c6616fc2e083f5042a34025f8c3f50b891de631981b3173a214478f80d3034e343c5f883f50ef2349669285c0911700044454c7998f2249269ac5450a92241a696cf9d0df91de637686bf0b361ca43bc4bf1834e343c31981b3173a214410bcd351a5a34c468041b38c6606cc6bb8217100f0fdc2df4217842e06cc70a86c90c663c74069885117e240b4271838f100d2fc631986c9042e3c7442881b31a1e201e6bb8f1f0c6616fc2e083f51c1a33fc1e083c517e10e3e31980a1100d06ce3648633042e3c740698087034e067c0d18d0f071e17042df83f507ee08c46f98d01091a162403080b31f2a138c2af84a1070a06ca687c633002e02841fe8b8a98f3151c5584587863a1b541a7438f8346067c0d380870b42167c6f98d0f1a01085e0698f1f0c661b2439e821707ea0fdc1fe8c791aee170470686c30d7a0ca46ab83fd07ee0fd41c7849b037e06f46f18dd31c9e161a6bbc6c10b4231ba6abcfa309d23f542bd856b092a06fc0de8de31aae1af437a8d619ec60e4a6abc6c510ee33fa1c7c6330d921b1466a8331071e37cc24684a1010a33fc06080c31db5354e0948d0698f3034c78f873d042e0ff41fb83f5010e069c0cf81a31aa631e4692c2311a4931e63198c791809354e04386330b1203146a98df29a8b287c2a28a069a6f151451e4bf180be018c14541b3810e06d40d9818b00be350a3bcc1a3010e335481a87791a01085e3198be90c66069c0cf82170b1202ac25e849c842f068c04386330d9205ac25180a10b7e171c35f86c10d7231c410b40d39e3e034c3cc87290c66034c3cc81a703be162c5f883fd08fa15ac27880c5017e0fd401686c316a20e4a5f8c4bd08fa12723ccc63317e2146a105c4c30b15034e78f86330f320fd41fb83fd01a62e741058851810a022c05880bf1fad082e5d08d010e4635da069c79907ee155478f80d304160f0478f83fd078e34dc00d805f00c2214269bcf1f078e355c04380bb017a02fc7814851832604a2105c0d31e3e0f1c3cc8d4501a63c7c1e081bb1eee18cc1fb855507fa0fd46b08d370a821ae42e0878f07fa0fdc1fa81c10936010410582311a02019403688509a6f) (ReplayFast.packedGroup 6 0x8441b589c3163a2c544f58a1f077608941948bd714bd0eee1088af904220dac2a58b150b22270c50f89eb117a2c740d383bb072638346378a5f074a0a3c0568015043a2d8414e847d0ad6146c2b784c70996392462a8b0e9733069c1c9821d07323e8c2bb8e1505392dde1c28f2296a7069c1c98c6f043a02b41cc8e0d1a9e385476a829d0d6a40b473a4b25883a11b256ec1a706d61b0c19483311cea3c6c2b58fd50af60ec406180b708f239fa55ac6f51b15270e55a821113862be255ac21115f20c8c0d38e0d1bee0d9c1088323034e38341a3811f124a37dc736836b14be35840ef81d11f4615a40de8add05ba156424a8131198632942d98cd893870c8c35448cf89d63df2422c3671bed1fee39d8ed48d53069c7068e08877708945e0831d0db63a043d886af0ade139478d436b87360cdc00f8af106d60cdc00f87fb142e2a244f181a717160e9c5cb8ceb14ae0c741dd82ed0d522c123fdc39b003e2bc454483231152069c5c583a707262e5c52b83ab1f2e07840de8e4f01363e2a1b5c3370422007c583433787360acc5c589df05662e2c57a83a705662e2c19b836b1426295411286d50e3d0dae1598b8b13be0cdc1598b8b0ff60e9c365836b056e2bda407cdfd12310dae2fe82ed06d629523fdcb8b15051fbe2d2802c8fc717f46ab433785662e2c19b47a580f211c23ccc7330cb6185434c8ed70d2d06de3fa81b68f0f0c8c3658e1707261afc05685e68ee30c8c3658e1707261afc05685ea86d71b545de42c986d61c0212cc2c904b11b861668e448bdb1b5460b42b385661b842f683a7173233ac2c8871f044a27644e5853b09ce305a38fcbd509fa13fc5fc45ed874e0acc50884e70dc214ec3698a1b0b22270c4fc8db310521e942f688208dc3084458a89eb15ba287c1128215074e297a36cc31509c21a6a2f6c31b0bd91aa63998ed50d6e17b60d38c968a8f1bec1b5cdc510c50ace36582b7064637f410882b306d615641d38eab07722b4c52a891915ee04c42fe8cd88773152429d891086d70acc19bc21115f10b762a4853d15b90ade3998ed48567069c1918e0d18de00741c980ad0756393c7c5809b037a03ac0788286842b0c742c884e70ff5084610a8211003e2bc210ac01f04223d845828215072a295c58181a70736151c5848a170db618f418e82af1f4617b42b7891d0e32044c67442af803e069c1cd8b091c2a2c0c4548ad51cea139c35d86bf0d860e4c1cc80ad1f161c6c23e883f0a36208426384cb0b2a17bc5804215803e0844578801f04222a244f18f61160a0bb458181a70f322b5410a83a706522c241c9863d0db20a3c38d883f108a1e8c3e582b3077202345bb42158422007c52b879915aa2a244f18f61160a0bb45818e1b042a3984584863d0fc5085600f8a17063a139c37081a71a86341c48e8f1b021e14f4098856f066e2c9428c4211855e0e5410882151436279c7b08b1314b60c7411287711d262c2a157c21115ea08443cc8ad9034e2a344f382151436089445a8f6116260bb415b8b171cea1b6436184f11a860e4c73b828f05ba2d841578cd10f42296c6dc83a50e3a3e7c2b78e4a856f08444f38f6116260bb410a8a1b044a322210ac2111c362bd2108c211042a0dac15b89df0bda1ce43828a1312322a7c11281130d510ade10a89df042a0adc7b08af6856f1e1c1b58211042a3d845098a8315f60894176863d06ee0adc7dc871f15e615bc40785510282370c5e5478786d63d841088215074e277c3988a1315ee295411287871cbd0dae108821506463adc6a78e3f13be0c8c7b086c71506228457d8af705da18f43f7836b06820d0c11082b70ed613ac5d28ccf15e51fbe57d87e314a91e1e2ff8705153d0ce618e8cc484230854108839b072a1e1c57d8a1313be2b4c52a82250db20c742c884e70d5e1fdc3d88fa10a060ce23c3cf61042a08441cd873906460df42a38341068608840d883cd05ce2bec4ef8b930f0e2bda2a5c0270a951e1e31e82b78b2220fc42187f90f4620243a88fa1056e182c72a868886ef284c5a98a54842308544ef88cf042a1fbc1088f61156a1ba41bb8af7172620fc3fc8787153e154c3854b9395a62bdc64d8afa956b16443d248cf9ec2084410a8a8313be203e509891915ee08940898ab484230854108880f13bd08461918d4f1c421b1c3748cd306d60e941d18e3306820d0c0d1804f036a052c1b18211005a37d4383870b0e22155c5ae84a4901f08543f78e2115063aac718819f1ec20ec416b8ad314aa246457b813105da0e0465847fb8dc23ab45df47ef8b2208541d38e3f13be1e96509822515a629545df86e10f491e9e05081c0842b069c10a8fd51f4615bc2bb857b00063aec3cccfa30ade000c36384e9034e1b9c70b833106520c8c2bb8b8b0af63a841d880b71cfe1b1c27481a70dce385c7ea8479834e120473b8cfe842b069c2c88215072a0e6c2a38f611cea139435f86c31c2a353c1c98c6f07320e5c14780ad003a033423e851b0ade132c2638b930ee6392473c8a6115be28843bf880a842b1fbc19981a7042a39d435f86c309e2350c7b08d4f072631bc7068e77051e02b416e8b6108f20ec414e847d0a3615bc26584c718aa1dcc7248e7913da2c6c588880b044a1fec3814773919e1e6458d4479834e39d43618393015a0a3c7b087ef0666)) (q (ReplayFast.packedGroup 6 0x10f422b8be2998b1bd408a4ca38b821b042cf85a1068e326e08d802c992f0c94193802c99170cac6454c95819210a2647c0b7017219ea645c32d005932263678d08807b1b3c01e4a81834207b40dd4905950224120cec19d022e07b40dc4c178dea13b419686c4861715bc1854b1d982e2c72642c6f51c75320e05284a098ef047c1a44c458abe3d0c2aa4c178a8a2aca5eac1471e812f2e08081030d892ede05c80c904012e6637285ea96d307cc5b44b61982a1d04627479f8b3a18ac3cf4b53813206f2576c4f10acd20363688aec8617203465142c381320c2c1614b1597aa0d02540c53b0a9223ea482ca810a7a241256ec6cf15b92bbe2fe87be95bb13f444e421d8042087246fc53b0a92237a560c6f10bcd277620a847291d3277429e88e893fb14c4773852a916f1b3c3698aee91673ddc0dd48ad8be617f4514486b844a3212407c28f101d217e0d3856a901f11dc3074787816e02d41d8477187ae10aa305c5910c151c7e1458fad050915de2fa8b2e8a970de47914497826232e21ddc22519150dae369871e855f30d41a0429d8c7a3e6c80b421d802204a43c742118c76217a067c7f9158102b66228d18803f02b4002801f115222b41088b0706d62e5c2a4891d15e2069c274856b08f2033a056c005003e22a44568211160e0dac58486cf15e2069c05686c306360c8c2b58a1708f23f8448e40ad800a007c57881a706d62c241088b070a9638346378393002a02b41dd8b61043a0abc067cb99019d08760d38393043a1b3c45683a517960a72157c005003e2bc41b58e750d6a285c1088b0716121b3c5818a57092e0c743fd82af0c7a2c121ddc005003e2bc40d38211160e0dac58486cf16061bfc4138db9199e1c7438d8b010ade18e478d86bb0f0d086e29a841d0abd033e0d384e918aa15dc63783930dea1b2c10d4005800a0c8c0678a1b04222c5435b801f06d6323c57a87fb15b9033e40783bb06d61dc440780cf000a0c6c43584fd09fe22ca435c0050d86069c2b5836b1cea3f5435e80cf0a6e3c6c43b83bb08f22e4a407c0050646284c00283230776033c2a488ed065227e436a836b1442164436181a715ba3c6c2b581f50ade11dc5bb90190c7a2872067c3bb000a0ca445b80cf13be08943ff8a54819f22dc1dd836b000a0ca419186b70d862b7478d856f10d608943ff8a61019e203a435c9cb13da1b5443548b7800a0c8c50983bb000a0c8c1b58a210d6e1b0c56e8f1b0ade033c3fd8a1c916708945db8fa086071cec18183cc8d5318044fe42b3990616da10bc6f10d8a03462d280d0800b001410b82b315ea0eec1b5801f191e1cec5a942b3800a085c4f3822515ea2a341dd836b162e1b3c19981a70aee2b6429d8c94842f085c1dd836b0ee2001210bc2b30a6e085c1dd854b04222e641ca83b90a820e640a881f5070a3fca159c8b30776001435482b311670dac10b8b991cea1ad427283bb034e0e541c9828f0b2200142f68a61192e405c2fe880f8ff6297210bc00506d60eec10b877195f61aa636786a88ed3169c6c746a993be1346112871e842f08441b583bb000a0ccc0d385771c1a0e4c6cd8497051e02b410b8c890a8112be03c8288866f14ec56f4217842e1b3c64d421793da2a4c56f82250da632520cccc770059001619b8a1b000a1aa457a4005866e286c1dd8005042e279c54686cb116e22cc367871704221bfc413883315ea36e43e581a71c1a0d1c1a0811f095e0edc1da8e370e3633c4490855903c2071c0f282e90ade12dc0de84d10ed2146c3c084930332338a19bc3bb066e203c3b8853b14222e64509480f866e0eec0028717101e14ec5088a130aef15dc62a480f866e1dc61dd80050d9e1bfc50981a707260a3c64b433787760cdc40781b307722e643b84b938a92238a407c3370776203c1a08f6b1c1a069c3b8480f866e1b2c1dd80050e2e2e4c0a9811f068e38340d3880e97270ee425787718a922462257c1a709d23154637839306b2086a19bc4af0776001419b86cf06f238241a182211c1a151c0d885fd1e462bda257c4af0776001419b86cf1a9e228437f8829104e1fe46dc8bc9199e2a7c57986f1083a1dc40cf8c170e2e270a257c00507760cdc36786ff10661f2c4138db910521fe438b8a8317922a7c5c9871b076a136c5fd43378d9e069c1c9828f1935001600283bb06d628842a48dfd124d0ace1b58afa800b0cdc00282b3162d0cde19b8a2115f61b2c0d384e91732383470b8c5506b20d02002c591077608441b58a2115f62b7c0d386d31c1a0e4c1a383411cda0a3c056810f023e38241b389270ab21bfc5498a611ac220a441388311f2e04c40ef87f910121fb43a981e519ae329410c816719562f24783860d095e174c0029036998717cc7b74cb18d9e21aa0dbc1b70b6d30b631784db1859326e37f8c979052209c4048db91e0e38dc23b856f0ad115de2a581a71f4631bc2bd85770746005400e8b611f3d32567d78c95118d322603c8373051131560d38c551f45125e10881a71cea358435a81df03a215a40de816b092e3a8a5cccd4f034e38346378393015a2e6262ac57b1ac130d6117823f0059305e1b38bf906821dac1a14bf98de609a42d284170bd52f5670681b106852f2e37f847d104e146c6dc8f2e961f371c1108e0893870ec417282e10bd10eee108801f160e) (ReplayFast.packedGroup 6 0x17c45c85f7026e2e341108287074e0b9c45f867916f619040ad8c1a826f055c0aa8bb8803b000c45d86d300c6017c14582e7026e222400e88b90bee2ef200ec06300be0a24110828b000e000c45d800f003a0c240f288a9049a163c2f990470b6e1bbc3fb87f5117e36e44178e370a161faa0f2cf27174104de031805f0516001c28380031176031406083a1062622fc2c588b90b92031406180650cfa190459e86790a1614346cc4035800e0e141b688550262220a005c0011122019402f85f30bee22a440988b8800f00d40f280070a6e000c45d86d30dfe209c3f682190b9e22bc03180650bd218e409b86eb001504de03180650bd218e46dc80031176410c45485fd1172226c38d88be80ab0194031806106e6101201ac0070a6e079400188bb0da6018437d88270fda0d4c2738219006a04dc65e40358712000400188bb0a6e1bec413884900c2015465e837f030e060c10788791942318c2f680d7006204441ea80348713018402f8b9e86a7000c00385070ab10b3e00188bb074e002e64488be800f000c45d806500c2001c66585070015001e00188bb0a0e002c167800706fe21e41b98388800f0b3c00081e5000622ec369806100be21542a18b9b06a6327409a80d707160de41b3833f1112220c6528db703c60814019882700ae36e43f687591ca21fc427380070a322db425985748717018402f8003117621542a18b9b03ca0b3c1a98c9d01ae2ed400086d310f20e2c1c68e35118e08240198057074e1d6445f8e51000e32221c5c003117621542a182cf10f20db41c4c883063a000c7ed88ba86a703040598c5a859f000c45d850700c2002c65c41e580c6018465381e5000622ec369850706e60dfc4418879063a0d4c3aa883300161bfa0f2c06100c6000c45d850710aa150c2ac8caa806b3e0c02b400380ca018c030801b001e000c2b780351742079444b82cf19521424655855310aa0e241c088790252044c6294389859e018c0308035194d0b3e5d0874d1106000c2b781e5112e00d403280630a2a142c0988d2b0aa6215201ac0350e9a220a01ac035000615bc03280011122079444b85150a1604c442a838b0aa6357a0f2c54d1f2900d606180c1006a21543a6904517420e241d8403580c6017c01a887907020a2411c806300be0a2c06180b300ca018465e8cb50b9e22bc3728f211d261c1c3478318806b0ccc43c81530036003c094811302a6000c2b78849018202cc032806300c2017c6318b7918b211142e784b3115e1b945cc85eb1e423a4c454858d0b4631c431c8889040200d445a889718a20dd428781c703ca220c3b3877f059e202c73c4f2b9cf2088414782c0861b18c439d830d0d313c9e032805f10252e662cd806500c62e62790c06500c617a2789c62b1e253c6603280610a6e349c0054f1780ca018c2f4889b0c7200f445f4e4b8c4a392a78ac0a50ac13c463168778902b18dc40a4f098c6a1f4a6a9c6292025168631a85a0905b1bd45f18363101a354a2e9c5d3105a001a712c0451c493c1620e854f08e53c0e184823905193c06021807a9dff18b43cc4efb8b7e312c8044eef8c721a12773c1511dbb0c9c1a14edb8da63c82738c0f31ce13b6611c8df69daf18dc38a4ecb9e2e1bf2330c6611e313b0e2cd8fe69d8301e40a0854f032120ee41d9016809b013402881b89d77031c064867681f718b407d80a5047a2dc275bc0850116128a6fdc087011615aa6b6c7611fed33a60a28d2699c305142988d430a5d3316379826916cb05141b1488b9916331243bc087011602ec7508ff88ff704ec1b147838602197c34d43598c5a0ff43bc41978602196434d40fb8c5a312c36487fb003e16742df83fd07ea3ab407d8485034e146c42f8e9f0d7613c42aa887681f7007c316859d0b7e0fd41fe86c90ff63adc445855f1d5a18b42ce85bf18961b2467f802d03460e4c683829f01fa2f2c6fd85410b0a03ec3798ce9092a2d9207dc42b0dee0d2c1ac8cb919c2357c6b681970a2a1e0c3bb80fa9bf733146b080c903be37ec2994eb78d921fec316859d0b7e3ab4625888b07ea0ff467f802d022e068c1c981bf0376026c24a901b0cae19d2756c087011202ec05e8eda99771bcc1348cba83b315942b58efb03b20332755c6f30bd539fe03a80f69a6f34dc52f45a18b4208d42e04e6d820606fa730c1c1037a03fc41b4e5f80a204a272ac1a5022e06fa5b2c39116ca0ec266bc4eb07d133261948c84901b1bd4664420384062032125c24b19ad39260e88d609a7f07040de811b1c9131761908f7c981f345461e82ab1a7d2dfe6078bab18ba2dfa725c6530c39045637881149c93021c0164d3d9a7a351c1548c3a9c77323c34d4b8781162e1a719c1a3023606fa718c48d188f135c6234e1b99161fa26e6ce9f0ad2371625e858a9b8717a45608df095db069457647e989d21fa20eac1d50295366e191834298d70754082814898bf0c8c0d94b8787b200b209acbb518d62e1c0ad8c5e81f303e409a4bb5976a2e6c0b08c9c976b05540ab8bb49b1f0d8c6c5c1db0295354e030802c8417082c2b54d4f85ca19ea6a1c4c70851346636d8f3690ef21dc0164d099dde40cc34d483d977e20f479b4cf18342159a674c6530ce9335e6e68c9719ad338e3798c8b0d89335e08d834299a70f5c64b4be386c6042608486c4887b))) (q (q (ReplayFast.packedGroup 6 0x163c28589a90c6218944a089a70c8e103c20289ab03f62f3c4a98ff512ce1b9c18e89930a220cd2207c6d706f20e1c4a989ab0be621aa0fdce930626152c31281d11fea1c3435e834302fa37fc0fd8d4f01e61a6a202c5f31ede1fd44178bac87ab1904381881916410d462d185e681ab19042f8858f0dae1ff42eb824f0509019e4bc8067105220bc41387b30ffa36e406a8e93134a1b5c1a889a30b1e0f542028c1f1351101674989a50e720e1c1898c410d421a647fa824f081e18e437385db130610244c943d580ce20a43d9835113463a4c4d287f904421c0c4d483130a190d461c383711fea259c35e86b91b7e17045d8895281ab25e403388271b7226ac36780d513461c6c03388290f6618e479f89a906a208841208953066a0c741ca896686a318f478789a685df09041c440d592f226ac3678067104e36e423380d50e350ac6245856481ab26ac36783d5080a26a44a0886b12a6143c1bc8067104e1eec6dc882f0ea220a43d187f910ce18e431e86430c8a19044d389a50b4618741478df7044216dc2c9871d072a259c1a783510396207c177868b01aa0ac2287c6ab06362c3a233c979080a26a41ea89ab00ce209c6dc882f10521fe41828467093602044d3450984d20a1224dc63d06a5119e36782210b6e218c2c689a71fd23c4a202c3130e7626ac3678067104e36e420243d593561b3c03388271b720f544d185fd08cd0f564d586cf00ce209c6dc83d508cf26a439d8313080b3fa434c43d58bee180c4d28b411305019e202894100ce0f544d48467135639ec28785fd134a352c4d144679d260e1c7fa89a50d7a1ae470485c112a6268c11285f11a29116e11283f39bee254a1eac71700ce02bc4d183130e76101435083d507e6260c20789ab0be614244d2440f870e1c34235828c87e717d430089a51d2626aa1eac9411cf626ac1c383d5051a1d2c60740af86261cec6be86a10d3217042e384bf0b3a19ec64782e3050a0a1c1c2804708ce01ea033c40507e6269428b89a90e760c4c03389ab1cf617ec207406786261cec4d2822112820e1c5e78ff50e1a1a844b386b90dce14dc26689930a1a268c12085bf12a60fac232849b08ba0c744c1833508121edc0578c390fb20aa422d8d3b00ce36ac14545118f6236e43dd86af0e4214441a8451787e62694110850f1356145c28589a28a2f1ce44ac450f8bee39ea1f9c86900023a4c4d58e7b1c4e14dc28789a90c0617f44c189a320220fcc1188243005a152429d88d3132604f420e86f10a2b13b4298450f8e7614244ac89a28a130c4c39d8e93135639ec300840f8e86260a202c305080a268c28482210a1a103c4d5450d90d2000474983870e7226941e681d10a1626a4350869905ca39c2285cc1f0f261c0a284c305058214241ea89aa8a130c1420289a3081f39ec2fe86011352300c4c14405860a1c5c11e82c107aa26ac73d85c10b3616744d285f70bf626a44c18f3f0e761a8426c8e9887ab3a4c1c383711b560a121c5c3651c550e261b28eea86a716443fa88011e5616da167c053170d09562bc8ef8841f1b6c41e41e5853e0a4c00f4155839a021c0798e58818b0f1c38a40c38b3a1872060c6550c3902ce2d18f1280c71be42ac40618d761cac78d405584aa175a01ac4b5040a174a007c73b1ebd002e3c2840e800f139c28b4003870a064a000c0031176000445c800b115e17dc36886fd104e36e40038897183e22fc45086ed00ca018427481e48003001c44b800111061bd40618001110600d4031805f001e0db4189828a801f001c44b80c10166006c0078ba10a9e080409488a1183a219201ac007112e1bd403280610a6213a4450400180ca017c0008891006a01540008891000622ec00588af0da2001c44b806300be14dc2a7885502aa0a1c11080c511120de443c8113063a331a0f2c5790a690316110834b001622bc00188bb076636cc1c680c51051055629b800311760b9c18988890e9e36ca02ac0031176002c45786d100c6017c144822100aa14dc37f8bd9105221e4062c7f90482330c454405580022244032805f006b136c239400b800e225c378800311760194031806100be17a442c90430c7216346388d27115215bc29b8f17117217f40db8701044220bc1438751200d001e00188bb00ca018c02f86d3000e002c457805510f217a431c80c5110604c442a837f05160a241738241115200d445c85fd164204de7cc86fc806b002c457805510f20314441889b0069031637980c386ce411a02ac00b115e030c44180031176019403185e900aa18e442a8543059d030e01a8063001622bc032800311761bac2f5858d1e32139c2f6403580c6002c45780650bd218e41a580070a0e000c45d80c5018222fc2c58c890a1614347ba8035138500762ce8627100d002e00188bb0da6002c00e8883018621e418e806300be39a41108289050e00d41738bbd1111030e0058007003a220c0988855000622ec032806300be0dfc14482210482348c6b188a90a1a17440db400b8006002c45d401d800622ec0008891018600742f98f2711510076061801d000622ec1b9885506da0d9c43c85430002224405980c10402001c031805f026e2e341108287061221cc79382251151030e00e800311760dcc42a836d11120d9c43c85430166030410085c9000e1b4c06280c300c6) (ReplayFast.packedGroup 6 0x1e3a452c3691e6911ee23d88a49733022c0448ec4913314ec44c4b918c663b0a5c6c085011218c47ee4023810a02247ee4021848235f200cc085010e00640dc88688033006404280250042004401181251a7e04a25bdc7330c5e2f1a5bcc23906312dde3158ece96d7022c0448cec961f18cc42883f71d6d2bae36085c2944718cc6a544038d7a100a43bc0bf10ed256639d8fd092631cc45e2491386522042488c0bf017a022c0448fea88f7022c044808708f615aa483c089010e3d2a474c6331809238e11c8c7691bf313481148bf8c021eda15cc2b905ae0e4c0eb80cc917718f42fe86cf0df60a743f7882e9173129425083eb08ee3d6a45ac08901163b1a457c239058122b62a78f3a9153131475c40eb81d63eb2450c5d70442093c14146b18d661ac420e8bb2912f22b451185f71449224620c853091170814106833491131b547338bbe8d571aac19a488386121d0a43cc30904423d62435c6d51d9516062c08eec90cb152448f48598a92248a42bc1f51a6120f61b98ec086030c04132828a905b152448948079d1a3d92382c62b0b461872357c5950c7617dc696460f8b46199430e4215842a24843328807123a20f44918705105a249430780b311c5183e2fe8858842b201c48e883d124620b449285fd0e0a1abc39a88fd10ae0d9c47986d50dfa20cc3e5821519de238a10ac6af100e24742c8883d124620b449285fd0e0a215c1b388f30daa371c11082150e6a23f437e882910661f2c44e880907d62194147860f08ee3c5446948659c5e0b0242bc705105a1abc39a83a707191abe403891d107a248c41689250bfa1c1442b836d06f21abc4764857905a1c1410a83a71fa20e32416c7310d8e085438a47ef85ce0d4a382c705042a1bac42b80010fde24842d186650c3a3bf443288ed0d9620b447983210d8a0f943658eeb1c56013c1098bcb005920b643288ed042a1fbc49086650b461874403891d107a248c2fe882d0daa0a3c37e88290f460a6c6fb88e3044236a2432c7ef124219942d182150c3a201c48e883d124617f440c829b11c5200633285a310c91fbe3f7880111d91fbe3f78ed911c52006403891d107a248c2fe83a70d5f164447988010daa0c7441384f9913a13e435748658dd6179a416c8fd0e6a3f423f7c607054a201c48e800511a508563f78537042a2194476886b124a20b4439c2211bed21ae10a903e90cb085429b863711c6201c48e8225105a1c1681f8924842b14dc31b88e30c52248441e8923100e247443288ed10d6395c10a85fd12490856403891d107a248c388863711c618a4490853710ca23b44358e570e0a24441128bc5042a23ca435c31d074e23ca432c86507022492432c807123a18dc471883d124617f438088330f960de467788fc8fdf18dc471883d1246201c48e8c6d124a17f43f78859903223b41b3837911e623f442ac6d51aad1fbe403891d107a248c63689250bfa18dc47187ef11da206611285928fdf18dc40386eb10ae000440c82691dd60c843f78363047e076c3b1814a903331b44928807123a20f449185fd0c5224842c888f30daa20646fb482d900e247441e89230bfa18a416489208fdf09a43898845064238ac117823f06c603f43f7882c9093168c421c41d0cca2e9a382c5fd0bfe24943828906907b18bc00088570f3120661108dc6900f166c31985bf1a9608841fe83f51682000442b86c90dd6312c12088ed100e249463688c10aad201e42b80011a6a1ffc47989191c3632ea400cb6b11e51fde11e86350b811fd6445802c8fe3121428d47eb850a0a1c03c838c8bf3132c2618efc842317e410847e58bfa26ba3ecc6f5028214c23dbcbc90a8a31323cdc4cb09211e4e2d18e4a8f0b18cc2e3477f81fe040c2b347678ca63bf23acc08905be39c229ecaeb0a7a24c23aac48107d11d3e3788769086e00b23a6c2a31b3619d4126472b897610b2345c36d0a1104de09b868a89230b9433b41638922058c0ad8cb8805f00bc0b1815b196500be5c8815d17b90036017800c8e4311dc2b24719840e0a9c3cd47178dd2369a0eac0eb039e0802082c10503a9191602181288beb053c0a680b5002601ea1efc4c107be10ba2f5c62d1e7d030e31380c282df05bc2edc0fd0299174e0ed814e8ba3044c62b45cf8282064a2c9c59305671a8c15945938fca1bf22bac6d11d0d15360fa8b768a2f10dc6458c848a23014c126450f8cba179a286c6e71d050f761bf83dc88cf325c01681190685116e03c8f04886f169421185ea87bb18b41208c4b1baa17041a283dd00a20464016440598d614d21f9c6d10c8e1c620fdc8df11d106163658c5c81ab18a40bd40cf8c7a033c431406792f2019c0fd83f308b626ac0c280d5135106161c383131ba61c3414681d101d6061206ac387134a1c4432080d505ce0c144a086330c52268c4d385f1080a10da06ac387079a307c42180d513463fd4386828d0d7237942e1445b87e62694033862f135217dc207c6410f7d0fce033862f12f2019c0fd83f2880b1fe422d886287e726a474989ab0d9e0fcc1bc89530c66268c2fe886b0c6e25021f9c9a91d260fcc31989a287e726ac36785fd1cf6209c6dc83f3128218ac7b289a687e726ac367886b07e507ee4bc82210c66268c0fd89a51d2626ac367862f135217f46e385910c52269a0fdc7170dae)) (q (ReplayFast.packedGroup 6 0x3446378853099e3165432385d69077071c41d457f8afe075c2b441d983b212240668ced8af633c2154c4bf1e4603cc1544cd38b3a03ec665c3f719b5245e2a489168c43188430d82df0cf1331e02883fe99870dcc1b38126997314c407e89fc996b093c6a64cb38542087a170c2e104d932ae0eb83b0979b15e45e64ca983f22dca629c62718a52f762bc8bdc8d5708943fc87b30d5616da351c58d0d463fa430e4ca79d4a3b122ffc5ff0bfa2b425b9c311079905760ad815d16e5079e0e281e6994b1b04196832b2012336a631c59d18da18cc6298d530426012c15d8c6299430fdc3c2406580ca334a213cef1084d005600a80270249327e091811b01a132760288ec8990718f473c4c7986f60d0263bc1bd009206ea61bc04f009606fa5bec10316f930ce0fc8e3c8aef0dcc2bb419987023da20c2c321030a0662617ce91048e0a72611c0ff035d2ca607f81cd035d2c7e778842a8aef09a466441c98a9e3a6a06cc0d9039215dc30085fb163d15de0e4857716511cde3148c9e8aef16bc0e4857688831cdc2204bff86fe31da5e1ce910b852eee315829b05892c5e3fc87b3204e16da3d2c54f0f490916091824495d7048c62c47799df6312c74890090ef12b4e5df8e1f16d92a0632980b28fbb1cec31887dc9177196476648b3992e0d1a1b4caeb1b7d0d16190836902420d12451c6d514aa0e9c3678afa913f10743dbc2690bd1059638081650ea620c22f2c5a5084617923b6c32106d23212366c6371fa117e611c88448b8b18dc1634245848a31622b8c58317a912ce089895a8873022c2618fb281c7038c61b8c2f054e30ca175c3b91249058e607844b17fd057e0b1815e85d30c9c08d8f48853b18d42e2400b86fe3c0a002c6f10dd61aec73a800515e21bc4372800b16821502005c4391c4e0a7415588290f66007c1e9822104822efc50940058de21bac35d80051052002c73a8ad282cf0374722400b8d9a14ec37f40058de200140b3800b15a6002c4ef84e70a760a7421c86bd17762bd42c885ed1bfa284a0b3c00502ce002e37586f10015059e21c86f107721b344ef863717762bd445f8a9f11762bdc26d8c1919060c241f88e3080171aec73a4005853a1ecc5e0800514260a943db40058fce22cc21c853b1c4e20cc3e588271b720a9414e86f10dd61aec2e480050c0e39d4451889f00162db471183b50ae215cc17682e905d61db2005c4e70a760a7421c86cd0d7a17242fc850507de0fb40058a8303662462005c53b1c4e20c43a988270fda139c098816702ca086428c80d7096615cc00581e88bf31af40878343054a001462e85f906f22a0a459c2a50de21edc56948799c4e20cc64487cb0c722f0c1da429d8de60a7452a87b790f2007a14ec6f31502295c21c88b31cf620bc3788a4b0d9a14ec58b863714b60a743db889d14ba28f41f58c22962f18ac3798b16977702cc24dc63919110a7614e82e709352a0615586f3087222cc73d88271b721aec52a876f003d22ce37986f1149610e429d88b314ae17f43008a5d0c5e2a0458bc5f914a92a0651e84db0c5e389c41487f914b6007c0528c1906120b1c1f582211f4122ce37986eb0dca2d0451e80fb0c06297243cc6290bf31bc437586bb1e623ca40d085f8897b22cc0c544398dd621e451084bd0de22b7c29d86f314c21b3435e86ff1052209c41887e70fda1d4c690810f023e249c09884e70432059c282843916822aca43cc4bd0c661bac37886f314c20c743668adf0a7612f437f88290f662eec19a44bd8dd61bc456f853b1db61bac3798a610de22b7c58484bd1442174449384e718f214ec4e689ed10f22c6c2fe8a8107d602946a98b17193316442f64a818fce1fe437886eb15be139c35d85052046043c58b8a810c6e3ca42fcc5f90b1521e65848c9d0c6221e464c45d1863a17444148db6897b1bac3788adf0a761bcc5308db30dd62c2463c86bb0de22b7c29d86f314c21b3435e8829104e1fe43f68ca1163617f46528fa710c60fac58b8e111e623ca425e81a10b153296273853b04420d1c08f8927026214642b78f1a99431f9c37886eb15be139c58486bd193a14147428c98993b2c241f583ef1566136c7088c19003d32663fc8fa1162e18bc242876698f31bac57d4c718c560a6c3104c6d890a3b92631c0a7016e03a470882a298bb18a431b801e8eaf1c4424e84a301d2029a156c63719050aae31a823d1a950aa61728fb481c7038c69c82ab1a25038e15682a91a21036606c875701c62b3262dc08f0cf213143104c5986460d1a62bc2a505ed314e2ce85c498a317742f186c4989b18a477e440d88661032348c69109c510be2f084c9085d05460ed815098830b940e88e7098731be42af4109820e042260ec05f01da033260dcdf51f01015e06d80568cc31ccc06686611dda12f434e4c0f981e2fd421f8d80981f10cc21c8c0c980b34d463c4c03868238ac0278124975718c418488ae8a47029c250451d8a461474362409181220a320afccf91756057c64c4b93972627aa5eec4e91e51051e0a386f50a5d2f66465811312690d463298350978f075c1c94bb991ae044c4ab48c9919225725dac9f91396089452b4bb3844202025d8c58910ee03325d6c1d304012e9e0778f0086731b5419c4ba186260a325bcc0bd01620a245bc828a973f09a41454b9b823e) (q (ReplayFast.packedGroup 6 0x2d3a175c00105d5072600081c8964f00045934cf1800233c25fec00117f931560008c54966700045994c0f8002303a0ecc00103b131060008c408553000415447cf80021f3a5e1c001178532960008ca4916700044594c2f800230ba21cc00108712df60008b7c81a3000406842178002085a64fc001193d145e0008516830b00040c248bb800222ea72dc0011cb5306e0008c1a859f000416746618002198215cc0010571338e0008ce29cff00047484bb180022ec2460c001118139c60008efe8e9f00043a7475980021d6271cc0011ce10556000815487bb00041ee44678002119a3bcc0010ef12da60008b68994700046514b8780022e1a125c001049530a60008c28992f000464b4c8b8002322a23cc00108f12d760008b5c860700041814c35800230d267fc00119fd23a600088e89bdb00048044dcf8002406a169c00105a537060008f9e8e9300043a442fd80020bf2449c0011d291dae000876a902300046f646b780023a5a187c0011b9d033600080cc805b000401640c195360c3c4c180010c5e0ea42c08733166e2e2c35b86b310220eac06684df013638e425083d9091a0ffc06083911b8112b63998b3713050c3e0008a9b0e6615042aa862f1e02260c54f8893166e069c256857d07561ad41d483a71e620334781801f03e6137c04d830f1cfd3c0e1c68b569e032a6c31787331fa13bee31887629ddb05ac2504ea584423a9225cd02310c60fac11084b89537260c54d8e4f8e621b1c59b4a9b9536260a67ac32306fe3da254dca9b17162a7a5c2ce8f1e252a6e4c18a9b1552150462e8a9f15622abc0d386d30bfa393c67a801f155a029446f81bd07d634a45c24cf599ea3cc46e084ef07fd33d6314848519ea3842700c6371c013b8e00080a51ee6306478a8155037d3b6e14782e720153b3e3658321084d387e3998e1e9d9b18dc0bd4ecb8bfa2a92763c379060a08e47634bff84422ffa3f7c637014a0b12343c7510fde1a1a523ca450bfa291a25ccc191e2a171407a84b89d8f3ff41468df907993b0e000859d090a3b941508ca7169e3b061fe8be2994f000479881ad1e5212143128391194e187c6f684df012e1282759c331027a364a752c37f1bed391e72383911e613a862658ea09c8f18a42428c6d0c3e168c7234e9b9e521afc74d4817902e368274dc48518da0e442b442b180022d3c158802c9d1f00047524e8d82320aba743c66501653a161228e7c855f00041574e83800208bc61a85a91b5d026604c8d989cdb18a425045618c561c520dcc1a303710f9614b80a51cda0f6c1f285609cdb000401683911cd939f600085131e360a5c5a74c9b8002048c64d4e7981ea3a3a084c109029508462ca821082cb150c0b24e6987d6170a733c56f2099399639d8f5290b7216c1e64e59844217124acc62f12b1395e31d8da09c9717dc7254e5384820f4a725c6d11c95393618485c49c9718ec68a4e3d85ce171605285c49c63060c7b94e25899a04da70fc6311fa1386e31d86849bdf1cdc35f8f288b6b163c2f885b49bcb150c7134b5383ee2d4a6e9c6c3169e0a841c94dc180a23702654c385195136ee6f88674966b08846504b278d9233544604ac98a76276200dc0290036350c3b58844956f2adc5938ac91669349e2a08d6e94a71c3c1e6480d810e075c6d78c228feb1bd42988d270d860baa25ac6d314a50bae40687f485bb0b74175405d80ba12d47324daf8d8a2d3e2788dae839307242758b4e9b5f13bc0164ba981e20f0c18c471982060942153c6fd1052202468a82a70c1915d6368863b17521abc2ba8d15105e1c643a880e10d091abe36886ae97670b9c5d94b199b6a2c626d3c62b0b560a6430e4d99853639326c9c1ad1b1b13c40864d7b9bd62b026bcc0b50192138a6afcdb31b762db2696cd2d1bd527462a289d09aaf06a42bd812c8373045c0dc44b389662362599ccff1ac12cb65968b329a870d9c715406b894201ac24e4d3f847a0a7269dc485189934e63328efc857f021415f4d31876e39f473d4a8594e218045424d2d9a86349a62ac0bd19163152691c0d91add33c6116823b0059315637a8e529867263c30089b4981f1b041968dae97fb0be41838bb0820f041c0a8435b8d821af41ad85e694a71b543678a5297df1b5c6784b379cc6348a0e4c6f103910da61208368963f0e1461940af8c5a02ba471c6b3163d1a4607a86908f3718dc59b440d895210322f2c6f10bc91cb61bf88e283ab1cb43cd417382e6075221bc6f1086d030631280c084071be41014b2983622ca25f1c6271dc5160637685808ecf18943b3405f80be389258ac32d17c511e6045847889ef1b4c27b489b86462c523cccb8b18a91d8e44d87988c0f004c3b142038d9e080a2b1c7331b25110e303816a81230244145443b82fe2e9a1e2c3c50e2910d62b18dee85bf0b7c30b8f0c879f1aec1e7416382c6303c221843b086a2fca0b1c16317de113c2238bfc97df35e422a8bee82c7058c6bd4b1f8d721b0458f4d2b9dea0f2a691ced7003d0596098816485530c3415487dc9a431b247f8426b88ea3acc239421f84d6087a68acf9b0df92ce62658676966f0fdc3e94765844e1d9224bc543092d2cbe171828a82c7058c6c64b2d965a2cbc3238b34965b18f43208b2c96672ccc59c863b166d344e319848107ea128a348c4bf0d21) (ReplayFast.packedGroup 6 0x2e7c14482e7044229c2128cbf904d21bcc23d837300f219fc1808b9f05120c2418a8221186a0c7c12885710a6e3e1c0ca457185ce254c5388978863f1bcc19483a5003e37043128efc84132ecc549419b9346172407a867d086218144018e51100a1e04134834b155a15c450b81130df2054c2ac8b9715aa1b4c57888c71c6a082418f81a704b6066c66f4571923a2e5c134837300f22e7c14482e704422a245388a1683ab19bc30a81df019903d60ea80f506d5100e1b6847b0282153c03c839d163e173c0f880cd08322dd4449882286d717cc2fe8b0c81eb03d40ea85fd135103d60ea85fd0c022abc1b58aad03aa17f407a85371146287207aca050d7e09a420e8403113e1ac423d8b4319d219bc3388571042e03340398ba308e203d45bb48a384d20dac20e8403156a07542fe836b147e1b3c58d8b8b114528fe2fe85b312451ab63658321068a034451f45b3822612c637f88c71c6a20a42d986ad09612c6627381130da6354441487e71892231a1b5c1d50be617f458681d50bfa18045578b8503aa17f458c89a9155a09a40ea85fd143a07542fe85431c4e20a43f386f3180218e42f385a315b6248c273811306d631262d98504980332242a1cadb0a86248a5deca4305110dae56d836b16252c660ea85fd135207542fe8b850df20dcc03c826905121bcc33f847b17f233c458c8bb384d21bcc00f85a30936179a5c2c1d50bfa0e9c58d4b43883a1bd423d826917f2281444f87690b4633a45a1802d167201cc16c847116ef014c14347fb80f20dcc23d867f0512306c0168ef108e119fe19687fa83ab11ec58289cf0bee2c0433f8a05083a227c35f81d50cde19c42b880cd00ee2bc42bc8b5d112a11bc1fc80d083ab268c58285f71602273c33f86b10df207541b68b558e7a2cda33fc67f072a2a2233fcb05172e19fc1d38b08968f40bc12a4b21834a3632556c6f30ce60c8423d8d4300360d9c42282690ed60d8c21b8d8a954f0d9c5234aa5873e052a0eac269086e1bcc23d86b1140a107444f86c10b46169c0ea8491097e22546f980730512306c2374aa396ba11ba538cdb1076919fe71388330f96322433f83b4948f37dc11f85f90d960ca423d86f304d20d8c30382af01a23bc47554a438cde2fe413486f300e601dc6458363075a3ba2337c41b0cde1eda1c4c32107160e2407e8362947f3aac7788cba94772c546c74a0584d235da4eac261045e0a221a2c23f0689273e55489898c062c121c4cc3507110b0e1618aa90bfa2aba49dc3791b360c8c704822f047e22043658b7d0bfe085c64f85a30232275a2ffcb7d189112e6275821685870b0c55485ff0972273c4c4801f1275273e4ea83bb1415262625c85ff05862aa44c4893b92a2323449d49899312399c3f84989940a32344e744b989720304787882905862aa44c48586941b209c6dc8f6493130c8c3fc801f141a31e411088631311283600f89d7864638241bc8985847e38346cd87d181fe049225ccaaf1306161c06085ff1e1e20bc3a88aa90d9e18a448383231c120de41108d9b1f4e1dac1f58093090618e45aa849c85870b0c4c582c3018217fc787882f1552161c25c86371e2e262225cc4b9130e0a6c7bd80b316ee214a25cc82f0ea220a43fc86410e062ecc59042c381823c3c41487f915520b0c25c8aac8587161c2ff8aa905860a6c31588510fde1f44110859314190b0e5bb82c291030c8c1bc8f68858718ac14d80b30586214e3338c288fa3275c31c87be8bff030455945878b0e25cc2c389850fa2161c2ff898b1cf620cc3e587bf0c72190431e83b505da24ec4c380b3131117fe790858791022aa42ff88530182161c51d85fd0a362d1c7134a3b9cf6146e4138db9105220243d981a71d5a388c2b78f1b0a26146c361828f08ee358478381d11a0a31dc0878001111b387450d45879d9629c473d88270f7636e436a8b6d1c4612dc5528a05111a307c4448bbd1a32161c69882f1038a3002440c0c11d5a0c8c4408aa91d9617fc4298a711cf628ec55249d7864609144eb4a3b904e36e45b6863910661f2c36a8c1f1eca2a8455180b319de273a4fac2390b89275e79681a3170917fe42980c1157a17fc78788290f6627d450788191c3a275c0878f45154d27d67568323154e22060d38f271ac2077c3f8801e90a7258451f8a47148a03045248a3b1102271442983bb13e9214e19187990a82214a440ca490d9e22045218f2713ea164c68a8e3d844238f2793c1a706463a1478cc1df1ac1290e31c86410c7a29040598a42967b194c79f4423825a13a42118ef88a5b122c30d44238abe31ac299852d08463d72429c853167a390431c8f189e4303044c74f19948634ec5204f178c7a1a1a2ffc0c1157a17fc5674f0f8dfa39ec36a8a489e1b199c33480cc9dfb199c81884c11df93c0e1c282a89e0318bc3b14eff8caa1a5a6ecc2f9060e0332171c0b705c601ec1434cf3816e3762331cbbf1c3a08840878662805f00bc67946639ee6198c2e242c98592286a74bc2891d2e0a12023c289050a011c74bc0ed00f52cbe16c8b2e941b28346038a08983b0a1460e82889a0b075c68240c18736030274ac0a7093d3a4600a83469537263429d897e895b088472640c181822a6c36384ac9ba71ccc7af40018002374a3fac0010fe92036000880c9b5f00046d74b4f8002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15541ad8277047a312c016813b06e615c418081931036172c2e7869b0942131433d84198832266a2e5c03d04ee1be42df83fd07ea11ec07d8c8b07ba04ac38c85ca86b718b439d83130bd60d6c3504277807a16fc1fe83f508f618b4625802d02760dcc64583dd0df215ec2aa80fb0b8202bc35c867f0bce01d413b86071f0e063a303c6f90c5a170435f83fd01f611ec09585cb0d362044302c77f1335179e14681930b9f0c547c345cb891e15ac4cd430d8e1211ec1868c410fb916fe37c857b007a18b42aa847b0f0a16fc35c87d31e220dcc73f867f0276099413981930322206c0e88577094915ee01e857102821be407d862d0d9211ec2bd85b319b60fd41fe8c4b08ba1fd22d9c59f1a5915ee01e85710dea1be407d862d08f615ec1fa83fd1916312c55a802d04ca13b422e8c4503be15dc2d984cb1a9e167459345b38c5a11ec34d83150f9e0c24261806a88bb3d7422e8d09062a0c24035457b8ae200f431686f908f61e142df8be30d7e1b042cf8ab504ca09bc6848c4503be15dc34d84cb1a9d15de26f84d7019915c62bb8571007907fe05c80c903fd15de01e86951afa014c23d83f51916014c2cd86c908f608c417545718d2a166c1fa8cba8a5f38645e545258a7620b2287c5490a76245201ec3a700790ee630087d686df386460b40f58f9e0a1a01ec3b90da20dbc01e8b0915aa03d448e8db71346209c6dc8af11c6e1c6c2b786470fe22c0a07ac36f007a2e5c56a83b90bf62aa41ca8a8916121b4407a847b06e601e41808d51104e20cc6dc87cb074a1c6c1da814b17f510665a78f29090a0e760b9806a807b0ee42fd836f007a03d423d8b0915520e7448e85490da21bfc4138db915e213a46538ccf16050ee61b7803d16010dbe01e85f316220dbc2f9803d10ca17cc01e836f123e17cc01e86cf01ea11ec2d98a1906ce37dc2fc823f045e2bcc5a789a5194e007a1b7c5f3007a0dbc5884389969e15b21b7c0f5007a0dbc1ce85f3071203d401e836f073a17cc4d285f30ce62864367847b09622bcc08781a71cea3d1473b8001003d0e761b98079060211ec37a81410a9e20f466483a504c2052c4118f250832014404b8b7d0db2323c65385ca871314ec56b436f807a17cc3008aaa85fb11ec31882fd0d410d6e1ce839f06de11ec25f80cd163e03bc745431f8bf62c8a154c4e919d9096e03e836283ab40a41128bd882e702d46de414b89b21384066409787460e94066407d86420d5c0a580fd0685017e2508565012e2d3a01ec6f301ea11ec134807d086e15dc01e836d06260e241548285173e0114645824d06c6169c12d8a0501d6294c758403d807a2a9c0cd805f007a01f42bb8d3480bf03d423d8f0100be00f40ea414791fe180447c405f807a0d6c0b9805f0ade32c202fc0f500fa15dc37c855f04d217a42128ac10d661afc21b86f308f614bc0a381450f9e0d5c18f805f05090e0e34d8dd1050d0d6e31c8c8902e5096e35f85251d5505ce01e81728413014c692403d81ea01f4379826908f6107444f825b0ed218e432d865f154e0d6c2b78383019a01dc27084730a6e00f4104847b019a01dc07a84e108e614dc1dc8a92870715ec1c143b981ea11ec06687cf00ee1384143846f0442144404e8c2101ed0d6e44f865f140a1afc134825b083a11ec44a8bd50e9e03343e7807309c20a1c029846e86ab1aa4501425d8a76245a12dc65d083617a2128ca0f0c02289a104caa7144105ce5848601156504264968601121d01f613486f301ea11ec0b9807d06da0c4c154868b173e0114084824d06422ab41b1860718050426013832b154a0d8a03ec2690de603d423d8109041201f408481d595121804539407d821201f40ea8367033507560848a470337281c3008a1680fb04240b983b904d21bcc07a819b1c4e20cc3e5807d06aa32241da863905ce179c2f4869b0d6612ec213407d82e60ee40cd8e2710661f2c41487b30df2156413485c90696347c02d888b04b61e5418f8c8919620edc1da8041096e071c03e8c3a83370944584410981ea11ec084865b075a1b640ea4109833605cc07a810906ce09744a986f304d20ee45108c890c72284c2f386bf1ce90b2e26d869a84bb0ee423d83a50746094464486390db21edc20d80cc84a30ee44938b1915bd04260848a4702e60ee437c855912a60ccc09387d518f905ce13486f301ea11ec1b9867f02e60e7c1ce8313173e01d403880cd01a2143a104c65b0c2a1d8c1ad85e9098e1c4c213417382e6097437c85550a8209443008a07041229ca128c17304ba2a241288a1684bb0dcc13486f30cfe11ec35642518df215542a0820986e62d5c13486f30cfe11ec18f807101a232ec75583291de105ce12880f4821303d423d81090cde290c1d787cf173d042607a825102121be42ac83b904d2172433e834b1a3e05cc15283091a8e0b2c12e8e0305e905ce1dc820882132ab437c80f504a215641dc8bf904d21bcc2e4867d069611ec2b88d1f16ae173c6a38b9f050a0b2c039825d19161e541b187ad03b604240b986bf19f23ac406e8c568b9f0b9c1da87c7144223b4508882b1bc915c637c8aad01ea09442ac83b917f209a437985c90cfa0d2c23d8d1f16ae0c7c0398c8b06c6076c08481730b46169c67c85711a8e0a1406e82cb049a09741528e048ae30c2400f431f84d2) (ReplayFast.packedGroup 6 0x11ec1bf86cb064637dc6cd822f047e046406885fe87bb151455443cf8c020f3a132ca2514ce0994495420f863a08945e08ad31d02083c3d886390ade04bc3dd8cb51af50f3e00f898286070c746734265863a3f82104c37b073230a40fc83028283167c09c403d874e00f209dc0b9063104e61fa8f8e82672f2c09240f18096013c0e0404796d2070201ec03d02722f8c0788133008e0fdc1e740478266180c0238549007a04e41e9824101e204ec5a08a0e827700f424d8ccc827300f41de81330bee03c41ee8a18826700f41de8418808f011c21781330c0617dc01e804717c603c41fb8138826700f4132804787ba00f407880470bee04cc1de88ee826700f409980f107ba05040234139921204cc504404787ba00f402380f1027617ec10488f1048204e2104c03d008e03c41ee813b0bf6082420183f7007904ce1b98132880700f4201841981e2011c50e440388f609041a288a502322f0a104c3bd141504ee1de8a288267090477540f181e200f409d813307a6088410482030831082601e8403026704ec10486030bee03c401e83dd02a6143c10186ff104e36e408988c70442328410181330e362b1209dc209027610bc01e8be307a6090c3138c4b07ee180c2fb847b1542261c2428b4f10bd10be01e84038b3a2f8c07886f304d241041eb8b41197504ee10483dd027600f421783f7080510be2fb891e880703c410483dd027601e42fb803d08f618cc3bc842509aa39ac5798aed134904ee2fb8603007a11ec4848aa1130e18cc2018c4b07fa0fd4645813b0059100e01e847b0f0a3e3c12186c11cfe2a844c3813b8276045c590420981e2011c01e88b704120f4c11084030833044c2a488c6880700f4104826597c6099420185fb008e0fdc5574265807a2f8c1e982430c4e312c2ce80f1008e1b2423d86f304d23bf4820845f07ae322c65d8daf0ff6246a104c3dd04ca03c402388b7007a044c2a4820908322cd446344198bf6011c20c8ace8413152408988b716622ba46f284e7118e082441444198bf6011c563804711ba3222132c0471246011c0788db507ba100c20c807906e6011c45b803d08f618cc65083f71896303c3bc82211f1e04ec35f86b906c609942128b5d03ae3184086442588de0f7c24e44198bf6011c5574403808e2c321eec047007a1bcc1348ccd2082132424843cf8c0617dc01e8a09077b0d9c1c1c2411bed082611087e70a0a0fac3c241399942242a078c03d008e082409c824101e228740a0c5f7143103c601e81390442011c0a080f104120ef42fb886516221b3c1c1891e877b011c01e814101e2216409c822104122c3436889230707044c46341398272328401e41418dea1b2423d862707a62f8c1de8c4b0652306a078c14106e61bd401e86c908f603c41218231027201e441e854f03262df43fa8fe5070610540e98c8b18aa16243f488930b7a11d209cc047007a082409c85f70c062aaa09cc139161903c60a08373008e00f436486f901e201e4201854f079e0a240c9873d04ca319c6eb40f1807a18cc1b98141007a170402382090b6614dc2cf8c4b08f6106401680f107ba2bfc09cc5fb155d03c601e85c10d822ad413283730282011c10485b30a6e11ec8168d57027203342b7807519620a3407880e7037226ec2fd85f7131510662e386c90df201c4028828d03160f0c75143dd8bee180c0998c891589082637a86c908f6166c1348ccd140a410421b8425182e0f7420c82e30c4e082433b42e3848608c4016420985b2361c10482e2883311ec6a58c4b048600b21eec6f504d241042128ccd08f60dcc28b8ec1092109de3c8856f0e41011e023803d0df209da1e7c07906e60a321dec6c90b3a305a1c1c54f11210d6e29d8a7884ef11ec652862d07ee2d046658ca109b61ae43bc849d04ee11d4236827f04e62d941ef427787ee18b426d8b4119422f8c1ac87d319960d7c1ab849d08f61de41ad86bf194a1b242ac8383112a02ac13b43839c16147c576435f8c5a12921adcccb0b3e1ae426d8ca107ee01e41b98f25102619fc2a7826f085e1a6a1abc0a7057a38ea180c6f519c104ae39d83bd18f63222023c5710df200f407d812b06b6117429f8359060207f40238cc30b7e0d7c1ab813486bf18b413f807b04f20a042e383d3191e0e0a023c57108ba00f43168c4b06b2131437c80fb02560d6c18081fd0a7e11ec1e780fd008e08f42df857b1f5a09f426f869b0832323a023c03d0c5a171c1af8046879f00f43168c4b06b2131419686f901f604ac2b8835b060207f422e853f07ba090411e81270b7e2dfc020827d04e60f3c086839118fa34f45ec45bf91a217ec46b44c588f613121eecdf7007a18b42e0812b0d821afc1ee86f901f6049c08681ad13350c061ac847b06da0c4c73284df00f60c041cf85768af72f9c63e816119f111761ad85710df200f407d862d08f6312c1ac845d028a13160168e7f07ea336a22ec3590c5a312c364847b0b661fd466d83d708b90f7623d85c707ea23a21adc12b187109de37a8e1682571be401e80fb0c5a11ec2bd85550b7e0fd41fe8c8b18960dcc016813b04ee0d6c0958191031e01d4139877d079e0432095c6f9007a09dc2df83fd07ea11ec64583dd01f61c6409584c500ea09f42e5869b1022159c4cd44c58df200f407d85bf07fa18b423d83f50af6)) (q (ReplayFast.packedGroup 6 0x17cc4d2404b89b632841fb804b06bd0d5e43c89788097012c1ab445b8a922472041c01f01050f76210823f045e0f72222c0a1109510f615484e915da3202210c3410692048c64b43dd9936325c1a1435583be076c299414787e2105c237408388f618bc3b189ad007a051c4bc899b0042136c3c186f908f621e429b808305ba1bc420e8d9109d240b403b853113fa050c0664083828e00f4010847b0c5e1d8c041837f06a90f3e378841d09d2385c1dcc1ab1385042e378841d0ed231bc6358d11021614ca1aac47b064637dc6cd814b1c1a03fc32f82671a1a30d20a5c3231bee32ac7064147810600842a5837903a2275c189873b08f601e4654828b04ce052c0a380cc83ab0c94748408380422d04010847b0c5e1d8c26d8c2d03aa254c010803d0772020c3ff41d589b615241aa4083863a1b542e48c690dfe13ec0ea8829104e20cc41080791e0a36e43dd87cb0b62020a1dcc96912da25c449b86cf09a10d561aa845b11a50d5629d8992859b1e141fe8ca284a318c45d58239061236ac1638287050a0dfc02042238da61b5452740218446094401085f7155d00860108aaa84a3088c12886f90412008455585f3155109464c182238042180c2fd8b0d04460b34128430d86120c0e11e85c4859b1be416686c901f61ccc76b42cd80420ee2128c0210bf62692111c01f130617ec010801f134908265ce80fa828f197434d4139887a2f942228d5c8107088c4da402181060aac010808304820822010c08300420c0c37c803d028e166c23d898115363e3c09c83fd09d209420a3c951059a2582010c021010600f430181470606020a166c2cd0ffd0c0e2cd847b0c6604e46a582e303460cc4706414792b615140a382cd8442288a128c6f1164d08265118082828f1ffc4b74021810600840a341a99c1a075c4e1414781061be423d8e7101f6051c37c847b010639c407d8d7d044200f40d484b50dfe20a43d98c1312a506a63168c4b08f635f434a80530b361b243788167827223020a3c545130504264cd8b4f035215aa041c083018218043018b0502ce020e01e86f901060b0c30089888107020c37c854101060f3c10481470612094408489f5136909462588cf504a1051e04183cf04120b3424d82a50cfa00f425a86ff104e36e45448d5f1c462c0c45588a7028d0b36186873b0a2e3b1c0844209807a020c1e78601147a082454e8acb0612139c2c885ed04a208e42e28c32841311ec01e8083079e1804166830304123c9c54f4303807a180451e84b50dfe082428d8a9e85ef139c64c42cd879e020c1668601061a2a74565888109ce16442f68a0e859b180401e830d149109962a583791136275a0e3c3231bee071c7064223863a26544a1886d12f6088c6af8f971c460ed46a684b701ba15cc81d4109807a2b9412881090ba229a2104c6011305071e23d837b06460d046cd804f0232034439d854b06260abc1048b2909de1084243865d07d21a6424c869a833711ec77d4083810603043018601033626cc5c58afc8337020c0b3c47b1e01020e1e7808302ce1be467a8c0482cf020c36583cf0de200f437c847b02ce071c11c8265157a180c59586310335099611c86cb08f617f43008acf0c620c245d5832318b20b1c14b80490bfe327c4c741c784ca2aa41328083079e0a9401e86f90c06071c55b8a67118a230c6d988271b72220454b8d5f1c46051e3278146838f059c04186cb079e1bc401e86f908f6071a0cdc309058e01041438263064631640248b7d18a2066a132c16701061b2c1e786f1007a1be423d86010586071e318832304720c245d58c59058e0a5c024804116fa17fc14385dd0337157c65c416b88f624ea0b3c3cf19ea020a0a3cdb310661f2c6af84b71f2e0ed40e3816681070f7404182510212051c01e812b14d1051e01e8601149204ae36a831d1fc5020e1ee8d350d9e0f741e7803d0df2020c09582c30c060992095c12b061219f4186819b1c4e20cc3e588270f7636e441487b3054a141c2728e231d7e0bda095c03d061218c436786f913f623d408988c704420b1c020828d02560e32041c3dd079e00f43008e2708f2209c6dc86f905860c242fe82a5061a0e340a38d5f1c4615bc0b5855f1a8e3594166808308bd051e0a3835502260c0a1eec3cf0df20f741288b1d096300f42588a69157a180c5958309098a26d2258c03d0c022b2c52485910daa12c422ec4fb0bd90f761e7845d07ba00f437c8601058611e41848d450c022d345eb8e591305145e23d8f0288f3180401e8a3c88bb054c1e782a50a0e00f437c845d08f2126c7138829104e20cc3d98db90f761f2c28b85870c06147c54b451788ba0f3c24d8e2710661f2c41387bb1b7220a43d98153054a141c33e85170a3f388c17bcd5f096e3e5c1da81c701ba0b3417b87ad0eee147c43e887b1c89147e70e80f91a31145e1e7830908ba11e424d835509cb25ec262ce590ffd126e01e8a5688f30c344e7445d879e0a942e4803d0df217f430082c3061a389c4148827106620246dc87cb147a11746af8e23096e3e5c1da80dd059a0bdc3d487db0ca23c2c22fce27104e36e47118d5f096e20cc3e58f97076a071c06e888f1c891176300803d1c4e20a4367835514ee0c742c8897310421394542842f90be11e43cc430d8c6204ac18643cf879e106600f89a28807) (ReplayFast.packedGroup 6 0xd9c6fb890706ce38ac11783210de609a433f83450ce61b2c068880d18dd107603e805c87db233c48382ae80fb0c84379836704d20d8c0ed89071bee01f410ac3210de60d9c13483630d9605144678c3480bb107402e86f90586131425a83ed06fe085462f8df704421f344d1421589ca0dfc25a8005120e0c8c26c8df7029637f401482211c1a031c0d784ef0a8a1bec417882710661d446dc87cb090215942b78cdd12da1f3410a44e5896a0dfc00283231bee37f411085450df620a43fc89bd10c626d210ac00513de085454a43ed898a017437c82c3083a14fc00f89d707d9131602e86f905861074483893b0a8a0fb61f68005202e20cc3e586cf003e28344a38cef12f9085610a8dac87db0fb400f897087db001436a86fb10521fe41f6801f179226f21f6c0050daa1bec41987cb07da27c225ecc6b1bd615bc71189ac883b0e9c20e4491847e01441a4441d883a017424842fd805600a400b85a505f91246675801f0182268c00f88bf134d1076201805d083910f619184238d963b2464e823f18b1107637c801f133615e4211405d800a0174379832104d22fe41b38363083a10f42488079068a19fc4ea802d16f20e2c0b888991add124619086f306ce09a41b181db00f910f619086f306ce09a41b18bf9028a227c24880bf055d10761d3805c883312fc23743ed99de2a6202ec01f00ba0de4483832313ae37dc6cd84d91c1a0e6408c8517035d04b62ac8d6e80bb01740964215876a1a046af412d800a259c4bc86d50dfa20cc3e589ad141a0ed417689e680bb06a419184310b92001437c81fd1346259c4cd89790daa1bf441788270ea21fb409682dd0ab2342c20c8d9f01be08540f189931282269c43381311b42237c10c863f07da017220cc4d509ba0ce61d583a91b8104b6375841d09d204b20d4c323120e0dfc26c8df7005600a400b85a5082e06a417ec3231bee383448386cb0dd636bc1d581ae845726146fb41c986fe325c272403b9102007a010c2671d762ce4640400585fa17dc002803d14b2131401e82fd0bfa001452b400b851e40e2002c33905fa17dc2fe800b004200140e48b00800b001419c82fd0bfa00ea088c38503ea12f201dca17114e22ac58187ff108e00ec27d81110bda16642cb873f0f1a08ac1528418880b285c095891c800b0ce417e85fd0016008420280050393162422d40058ae6101419c82fd03921b542fe8021007a11ec5788b03123a00146d988270fda13d45848519087a2b5228cc4e7026214642b78e85003d145e2d2841707e213bc3aa44f58c7a357a202c33905fa17dc2fe8b00867300845a0802105fa17dc28b840507ee32847c78a190442163427a8338880b328411087ff14310bf6005803d05fa297215dc2bb027a101217ec2fd0042002c29d84050b06162609e82ba8b07008400582fd0a76160c20286d50dfe209c09e8b13160a287456d8591063a1cba2c1c2fd0ae707242b8c72d003d14ee01081c90f36007a23cc54f06fe01e4792882308f20194272c467004e0aba258c2410a360dfc1a042fd801600f429d84e509620bf4365800b0df215c45aa800b004211ec1bc83dd082a10140028af70b4a40b468b457189ca12c417e800b004200f4376840515ee10f620e857908790bf6005803d05fa14ee52e853b12450bf601e800b1246297400584e510b236cc41387ed007a002c17e847b15b6007c57b84e7026214642b78e848ac7191c6af44b1801621642728021007a12c465082210ac623dc3ff88f08ac7002c01e8a5d0a7704ac50e44b1804211ec28d8e07096218d400f451f8eea286a28dc6c1064a0c9c6f68d008a2f008428ac2411941139600589a889c3064c160815089b30dfc7468d9a89a308fc0908f46882310442fb87e4898b2d040104405960a17cc586412d8af210140964411937217cc4d941c98016008420889a91682072221ac03d14ce17cc5354411935217dc4d243898a76284209ec6f1027907262fe89a2827b107423d87a50ed20fc41fc802d027a072217ec6d30daa2942160c19501fa064a15dcdb50bfa2e5a009c1d71bcd002e02580210016004c0e8c4db055a0c24441900b0d36311c3998e9880270084005804b09b630641f8803d0025066e21a8f188027066c3ee847b061217140098cf08287160c75440138052004c0d1833116660e4c0e8814284c71fac6d582c0835714ec525418388c232ba0a1c2bb0379002e0258021007a002c05b80b50172138417e87dd0e660ec2005c03d00160324065804b0c6200842b184d90fba0ec2005c04b00421e6c00587331105002e01086f908f6002c26d81830a6e121c16e8b250f061bc420e83f107f203343b4802d028614520c1c02100960c2426d869b0c7232244d6417783560e220a3c1ab03be15a2005c04b0612008426d869b1a9e012c01084db00f2002c318847b028e1e0c0668177047633fc5e381df05763bb20bbc02109b601e40a3804b06121a6c318847b1ff60a1c16382630bc2028c4118cff005a060c0bb8d931335051e26d8146827f04fc0ef8410831b04f40c6404b80961ccc010847b0c5e1d0c2b183ab0f9d088e3688222896311ec1208ca28937152447944259e4a01e42a784248097007c025448790ca17cc22d44798a9e2772041c03d14d217cc536404b8042020c025835f1345117e1988d9286bf))) (q (q (ReplayFast.packedGroup 6 0x209c6dc80c1131e333c4c3410b8216017400c8db3104e36e431786cb0e2a1ccc4d68ccf1349042e00f805d047218c418482c70b8a028c4cd86cd06463164399810a80bb1be402e8063804e0014031812d0032088c37d882f0ea2081c0b2825312d624dc72b896e84a705941038005025a006411186fb105e018c31b851512d625bc0e8896882cb059400f422794a2293c72b89c682cb04b410380050032088c37d88291012018c11c812b0fde05941478a671a3a298a103c063025a006428a8223000a295c26d862f0df620a440488270a8e237c272822107d60c6c24e834108ee0f7c305846f0c7215720b2c5470b220a0c46f403f855608f478486350b4200fc131816185aa09b2031c063004e04b40b081650a2a00646d9882f0ea200140f189971332395c49e41e38c6e26644cb899503a318ec3434165804e018c096801902c214540b2412b8482400431a812a82cb36cc4178751000a03845718ae10a3214ea070cdb31052202436a80e082c304b4031899300320582070c00501c1018e013812d0032015c0b280630a2a073e6d9882f0ea21b5400288d911ae235472b86af1c96151c465828f02d30b9c1108e5c80c7139c28a8db31052202436a800500c6038449440639b6620bc3a8800500120c6c031892b1cae1abc72588e5051e0b9c11c8fff196e0e4a031c5951b6620a440486d5000a018c2a3416591a605860e8801e8257146c10340e18a8e1644031c8df00b70a0c00f40578262001403185d319b1015649788f1063a0022018c1311b6620c43a9882f0ea21ff436a859500aa102c72b86af0c76392c70d85d705e2016c12982590522078c3ce816502d21d740188056804f33dc00286f90df620a43fc80270ab603845178bc912be28d40958a2f146233dc37d882f0ffa1be451b8211041228e2070c6f9000a009c2ad80e10257006417a40e18df233dc00286fb1052009c2ad882f0ea21ff43fc816114de29f45e48a7b02560ccc12081cf14fe038468d41cf8482221c31681590d82081c4ba416199ee001437d8027104e1fb441787fd02c2240447c84e702df165400484090bb20d3410c4161800a009c37c855b0262089c0a7ccd9029e05bc2fa81cf192230540b08d0a844f089c2fa8496804f009c5194229848218b4103ce07194504b600286f9071a04b2013c027003204ac01380191682081c47582f711fd081e37c8005071a04c42e98cbc825723ec09589fe804f29e437c855907f6009c28a853e81c3165402a86af0c76392c70d8207054e038417987ab045114fe37c8559000a2a2c547853f0c7604c46d28cd9011e0eac0a7453f800a240c2ba88fe87f7001437c82f5871a35ba113c497029e176c0e7857a807f378c6b74027800a1be42ac8d6f071a009c120862d1baa0fec01f8cd9044e221c6518974844f04c447e403f84820564360816f068d009e0028cf70df620a43fc8a8b004e0fac8118a88804f1be42ac8a79000a1be46b7838d1b0a33dc37d882f0ffa015401f8595044e10041ef85d90baa36743048d41004e33641a684e70011089e26d846c807f0ccc33e82a504720c245d58d1b1aaa36ac01f82f51a661eb4129822686af0d5c37d440b8b2a192420585d480ab165432580548a7b0a0c811453b93b6395c57145198d5e3b6c725414d8cc6286a013c14d029e009c06382a28a1f25bc4b1821112d5140e3a887fd0c7608446d0893c89f3299c5318a650422293226cc32309b10b0e37c82c2898b3fe473e44bd9ff23a1225bc14111d10b5e16b8ba8884f03cc5d6435d81822af2083c35d020d1086109874c830b1b2c0c244038642300a15cc0850571076627481d887cb143c29e43cf93a227aa1dcd001185d084636e82108497092c2104357905220243fc82fd8b22408c431828387d608843f7880f1e29099e093850318fd01761c6800500b9086e6ad8d63086635aa0e3c3790b360904680869300a23b4a03fc5db1dba053202cc1a31869006600c8cf500b101f613382f90505016600c82390d961be448383231102316402c8aeb0fde3b5c2e28c9f07ca0c2436286eb0e79016600c8637047231644408323120e17e415286cb000a1be40ea81c70cfa0c2403e82c703fa028c092821b01fe03f416e85591ac233946858cd91aaa070c0ef807f135a037402c8da31c8212dc37041c7803208e42fc80050352071a132c637013a1dea0d4cc591352266c4b386cd0daa06a409287290efd071e00c88810df2071a10dc6f1024a17fc5be80ff01fa35840ef821b1bd5071e39e86cc835318dc0518051058e12941738e248217049407f8f190efd02565e383b080730a940528c4f00721d9404a40bb85ba35ba058ce7b1e2e20ba03ec631171a1d8a00ccb91003101762ad8d6e80330064262807c8033017400c837f038e00641bf805d120e0c8c20184d91bee37f40158029002e169470681a905fa052c06380cb0cbe099c0d78dc3169e162c2b2401980ba099402e86cb000a1be400c8323003e02c44b3899b0e0218bc41387630e2a36e405d85591ade26b41ab8e2309b6135c346856f1306042c35d85650ace37c41dc410b86461b2c21e8427136235b205dc01f0de213a41e78e170d8a157c25e40b1803e14dc16e810b1809006605880bb04020062088c079022113962c884f880bb017420ec01f1351017602e841d098b) (ReplayFast.packedGroup 6 0xd1c45986c1102905660ac897882cb166c40a4159801200fc54180fb89d210ba070c05b041100fe004803f01c2001437c80fb0a82226425840fb8daa2e5c2c88ea51b8d0386004803f01c204ac36a800513463a942a340e1801215c401f4031806200b201fc03f071200144448221007e038437c8ca10a8100fe0ac895302b203ec07086d5007e001437e882f111208840b2841d0c6632846a589830a0626920b2c6d50dfa20a43d98e1d104e0aac4d2859509f621d20acc0fb01c2059400f8a1d0a320aac50c40fb81c203ec4a986d5000a1bf441487b31112387411081590b1a117207dc0e10d92002437c805b056e03ea070c00501c20e240988b9681c303844a980e1000a06a44d140e181c2285c0b2c03f0daa001437e88330f9620a43d98663003d05363e7869c82570dfc1c1403f807e25e202dc4db16820fdc3168424807f0d6c002803f00b6007c53c86d50df629cc41387ed105e1ff40b782ab1515016e01f80050daa0d6c37d8827001229e42738b411516165443a8a01023e007c800824705d23d2436083251bda0a7201fc0050daa0d6c37d882910121fe454485912046016c4314009801200fc49040098012126c01f88d3003e00fc09588d282631b5437e88290f66066c70e412b8daa04c40048d350256002400286fd105220240b2845a82630014098803f0299066e280889c829b053447641678dfa20a440481658b2222741418dc6829b1b5437e88330f9620a43d98662826323f401fc549001100e610484db170100c60d18d051665009e60c8b87055900260048a5b0012259c01880190012001401f802714661c0441787511396297472b8a58804f00fc0188039004d00fe00f8031006b08e47264031803e0014004870110521be41c6803f10121fe400282fd14ad002600489a7003e00c401380350073001437c82390b8a0be431b80230fde02943658333064609146fb8b371c660a5c39e802d00721bb41d58df50abe2d7460c40318062002400286d50df620cc3e588290f660532093ce19172900d600489a7003e002401a89a680bb14bc0924035861227d418480050daa002437d88270f7620a43d986f9071a286c18e8bbf04420a14127834e80632a34004c0310012006401a80270df226942b18515033626b202ac79b04a1002601a80310daa009c00286f9071a1bec417875103a2059409880091ade049c63f84b317b2368431c8d970abd002600286d50df6209c6dc882f0ea220a43d9805d00aa13d44dd80091cae24d202ec9a9134a266c02e8406826300d400286f9071a00c436480270c5a312c098859b0de235f4121812718fe213c0b34131806a1be41c68027000a049c63f8bb90ac623240028d6f0df204c42af41d1800a1b5437d88290f6600d44a788851c3900d6018803503ad002618e8e1d1d7e13ec004893280ab00140e88e1d1d7e13ec02a41d7803e059600281650061074628f8b6d1459059637c838d007f00fc085403582ca007a018c6d5000a00c40eb80350df620bc3a881e303a200644bd89b31286395c4d741e3800a1b540eb86fb105e1d4401a803103c606a44a98019134a250472b89a883c700d44bc41d7806a075c4d141d1800a1b5437d88290f6607420ebc0350daa009c00281e3003222fc0eb89ad0ac626920f1c6d50df20e3437d88290ff2099c81141d78262030201ac01f006300c44d181d7006a00640188b050a322c020ebc03504720064018830903ae17144d785631369075e70f803483a340a470e8954839f157c691412d871a042e2af8d6e806b1014018cdb30daa001445f854711be073c00c8031025a00d46d9810b105d073e0d4803112a506a66d988270daa0c74272419b8abe266c16d8f5d04a904c643487330b02266c3a182d103ae1f3a085c9a9134a18dc0e84035886220a4404882f04720c245d58631051e36ac1a98f07050a0a1c31c83d10aba11ac2308d33006a3652031cc7b06a5017623b825480631b541ab40278062009c52d40578d9612f439487148063009c56c802700ae2482013c005004e018c018805d0032088c37d882f0ea204c40cd81a90216001411186fb105e1d441138a5909ce1bec41387ed105e1ff42ca840b09ee10240048e2d0c8e192c2ec8219041a072c12b87f30f2d06a637c820912cd066e098800500ba006411186fb105e1ff441488090062018c31a8251033609040e7850e833729045228e4b1a3a0b9c14788ae8263001402e801904461bec41787fd10521fe40188063026209440cd8bc914ad066e00f89608263088c16188bf09f1042e52089c51cae2912018c063004e00146d9882f0216017400c81310482066c01881a9083a078c00f899683c71d4472b89d8835336cc41387ed105e1ff441487e702de2694273890715d63164087811b0a0a39fc734416f89ce1b540b74031800a007c018419b80ba04c4120810b1b6620a43f380050c6a40040b28dd50b820fac35f86c10b3e3d240878505096e139c07f89910ad6159c0d4819a839f400431a82cc8063262c4c388d1006225fa0b2d0010c6a0904166413180ba006408580270daa1be4031855b000a348c16188bf02ca073c494813115c1073e00282c31b6620bc3a887fd0a76084420e41658df2348c1998db3105e001411c8039039e078c098c131029d00e668d85c5007209d41028d32825b)) (q (ReplayFast.packedGroup 6 0x4e61b480030a8204e4090895903220d940ca8d6e8273000c09c854112b21c440b78d6d03220d946938195955a03620c8c2c3156105be6f884bb0946026c2714163823e215a09cc0030d962cda090c121027211242258c14827330342288d9e820f07d408f810681df0c8c63783991845037615e8e7280070de40018df6801b3cc44cd400380060de4022827d048208e43a5800d1f5a03ac0c880ef10b5003600182390e96003406e89828117022c24181c881bb02a4120822701ba03642a0855500ea0114314813902c6059e1ff83d90941058e6cf8d85093e10cc6f88d948273138c05f84bf0126072206ec075008a241c0e488530125000e00686cb001e06541bc828d01ba09040068379000608fc0c881391c222a7a06ec00d06f2000c120823f032204e406e8485153d0376001819506f2090411f823903221d5c06e83cc827300341bc800302ce08fc11c81c702de04e40b141c79be210ac2168fb111c600a40658623024a108209cc22f032a000c1bc81390ab505be0b3872b0006155c29c8d6c82cf06541bc828d00063a4c00685a302ce071c1bc823f032205bc161898c83230ffc01481251b3505be0c88239047e000c749855b02c637c41bc849f0eae05bc6cd41918442000c749855b001a168c0b381c706f207ac06e815f032207e20cac3791bee0c4c1bc80030482075c2ad85411a460f0c006800303ae065417f831106260de40f582410ab6057c0fc81e303e107e6161890c83e3156c15e806d1be20904626849f0bbe10f20f1cd790d22396c62641d786f2000c11a419584de0904189837900060dc40f1855b0a82348a001c00300b70de46fb4003801a1b2c007822f09a20de40068003051604e42aa854100b6083448381f903e2072412382e080b70de4117813904822e7c02d413986e23a4c0e840038786000a02dc0d90445000e1bc8139032a0cf43658241000613841b08c9d045e134416081d700b615046b689828273155402dc983001a134448381c904a20de4749805b0ee204e2128c6910125091e7868092829f053c60a423798b618720c8c8d911aa236c46686d50f9905e630e861f01163a3a025c37d0e720f32006c00d009605e42a5837902fb37e41a44179809600341bc8ba0824336146c0845717e9012e11c89d7001a0dec025817901530dec39d81211b35012e1bd800d17420034054837b0e760cf47b4854b195207c40be8ef50a82088c02589aa81530dec1a186bd0152041c0f885550321041e1bd810682f30d240bc8f22832338ac0c842358e72377a113c37b0e1a3fd40c086bd1ee1003600689a6829f053c648420586fa1c320b3c36502cd06467738190801b003437c82050a82156c002822386f235ba10ccd85182a35b4225872b1b3d055e1eb806c829f055c0a742118052005c092420d86f6155427042098c660fd47a642078d96241c1918dae840b00341bd80050df2349c00686f90aa900361d9800c83d701fc190812a83c70e7c19086f304b5075e19086cb1d9e3bc46f941678d96059a0c5c2cf07b208dc1ff41078686041c0c541d185c20a2a0dbc8090c15066e3b0904882cb31cc24f405b80b6059422b844917c105965f5844b1ab504e609c816482df206c5b980a682cb2fac6b5843f1ac50036006816482cf0e2c20186f31795059644089d682b303646ba400d93560dec386837b200a056404787730e720dec0a98ff50d7a31e41a1817d030205c41e68cfd17da32fc15e80d7038a30fc00681ea82b30dec81f41318ada266a095c3410686013c6f0412182f23f6207dc051198e0386014812481bb37fc59d405b9ad62f942288d58807f1b941c08706807309a45de4009807e296c06e803f00121be401c89671a6e28cc5a0805b14b2297428c8e4b05da272a01cc0dd007e00240028967003e29544b386f9007202945878d1301c2092411a8e55005903864b3870110661f2c2e282e7076a28ca06ec03f000a1be406e853714ae29540d58d3709fa2b7401b80e081bb0014004803f01ba259c52b859117fe06da070ca5910de298206ec03f000a037452b89f9176a164a06ec03f0012001406e896714aa03ec0d540dd8e0220a440487f912ce295c2c8853d036d00fe01f89a7003e00fc4d3803f0daa002400286fd10521ecc06e8f4515e90376087811f111900fe070803f01ba056400289a910aa2502070c01f007f00240b38121000a002401f80dd02ce038436486d50dfa20a440487b30df226a44a9899b161e3b5c70e84e90e7a043c37682551d66335423b8481201a00b40b289a481c3059c00480e1023e05ba070c159001200fc07d80050daa1bf441987cb10521ecc3318a1281bb04c40ac803f001204ac37c80e1000a066c06e89528337266c12a85790885037644480dd04421514650898281bb1b5437e88290f66222470e8221021e35f406e887103350376444831d0daa1bf441987cb104e1eec6dc83b51a622db46a6856310760374327864d040a22c440f419b8442066c4d041a981120214162419b9d6612da098c00902ce001400f81310daa1bf441487f90336268a098c0050261059e0048cf5000a00240ac81670263254c4d181310351059e36a86fd10661f2c41487b30cc6059c3968a1683373a944314121a00205bc090811907720fd40e4416f848e18dc1a3816f0d822fc20b7c2472002) (ReplayFast.packedGroup 6 0x33d409c800316fa029c02783f107d216a409840a7920e02d409c8d9b09b200a41918cf50006029c35c86e702ae060403a816d02b614cc01d902d176204c40afc29f0085055e00180b5027233d448384d9014e366c0158b7d024200a4191815702b600ec2b28529032633cc60586a51cda052a0adc1df1705055e0908907016a1364001813919ea029c6cd802b16fa00a4191852102ae159401d4157920e02d426c802b024204e40a8c1771335048648380b509b200a467a83230272000c04584810296031c01d40a7920e366c0158b7d06461b2c34f8df502421b143ab85a9029602dc38a80a70c5e376c0b141498ca6197c0a5413f85da0f5209cc23f1f75013e03c8c930aa61434220804f079634ac0ff80f304d504ce1468161051104c600489aa823f1f446b0404f818e013c04840b59db202d4191822a81bb155c2af86e71c5102d66fb823f06460d0c092810301fe0032054cb33192a0d52027c0c7016a0c6201dc1af1ac1008639e8e6280070e6c0108003009e00ec67a84d106f2241c26c8df71b360e6401483231c1a06bc240839701b9016e28588071615013e1ca8907004213642d4802b09a2000c0278f6d00b602a410385170ded016e010805b015103761f880dc80b7000c48384d9082a04fc015816b05c2000c268802b005201e41bc828b00b60ac2054c02118be266a027c3791b3637dc483802109b200ac62f8cf50646134400180790d96153c2a9811f07320e5c02782e10dee02a434f80dc809f105c027411f8c521b2c1e24107913222f2070c5a90085016e268800305fe1adc23c402186f200846cd404b92220baa010c3950041010e2418ee48043000c616805b0472241c11780e11936007c2d4839900420cf41708379020e010c00186cb023e3db47fa804b03a202a435d81b1018a118c1f486130725047e1cb86f71bea1a7c62e8b5d0939041e02d8239120e08bc0708c9b047e2df400f81070916217a083c0e100b608e44838043045e326c00f811b0732052401082e1000610541bc81070a6639bc0494107803e16a420a80a90906335a054c46905150086483805b01c21dac08d800300860cf41178239047e0de4365900501a2105c0108559003e0e64083839707e202a2084c20b0acd041e20b8df51b1100865be874f0de2041c01085e481bb1d5c5ae80dd093d038602d823f024a03fc19e82391336383407f81031e6102a607080770152370420d846c81c30a2c2f18470815301dc786818280f7116c60388648087241c02d800304fa0bfc18880430ed60e640668413009f0fc4551404380b60c444838043186a040c07f804f18521304263813080db2fac67d815b1979013e02d8907008630d4117823f05fe09f4001804f08e211cc247810916b9013e02d8907008630d40818239009e01b42c28e4713ad01b602d8907008630d407f810304720c444eb8c29133612242b6406595e617c4578404f809e148402d89070086181461a404f80b608e44838043186a08bc11f80ff067a1b2c4eb8393118218441e2404380b608fc07040419f5a01ec021834880070de41ca80a900ca317c48383dd002e00a4054804f00060104036807b016e0c441e687110e6a37dc0de8239003e05ac1c88e8f046d02a62a5804f1bf201b4054834880cb047c02780030d96241c6df82410d260c3c35e86c1026606040b6853100ca170a099c0430265047e4408d9b0006013c6fb8151045e09f40228221120e37e45be83cd0e221cd408f86b9027201d40c0811908ce05b40ab841f1851055e0278045000614cc6ed8157031601aa0abc3e9098630a209cc6f10e962e9c03d80b9027203842144139827203640b3821a82730b0c5668ac315a2142c55d411f809e37dc0228907000608bc5be833d0d96047c0c0846702da3bc4298411f8d96013c6fb8045120e000c1178b7d067a05445d3807b1d1202e40b5811f0852157c298411f9bea40bc09c404f92b2013c1778156809f241c0278379023e092c1208208823f057c483832300060de402783430236048c1a086cb072e047c10b8090823f13ac3b54053823e014a0b1d02f093d057e1898157920e0c8c02783790686048c08d81b300061b2c1ee84b902a230140e7404f86f2000c02781518dce3fd2027c395009d03be2d486bf03923a3c2af8300809f2564483815106f20c8c1a0822f03a2000c1bc832306820d0c0278dbf01b2055c0e4822f1ed20c4415e80ef04a2022c73640ef81de40b461441578abe30146b7415182d6000a09cc49d093e1c4431b81651ce5048629a81710a5501962488064823f055c1ff405380a6048422c844d08a62fca08acd6d0ec2417c0cd41078b4601fa075c6250d4101fe08a84b90059014e0908053089e111c608405397ee11546c1400380a60de40018227046901b6075817c80070de402980030aaa01b408f811b024637e45d3804100f60c441e68711094a12840c58df680db0de4029800307160d241a1832700da07040a8818f008101b60fa80ea80a7000c02981070aad014e1028959000604e41bc805307ea2c3c125405382720de42a0805b00a625641ff802500520f6c03681851a4501b603f813900b6014c00183ff07b20f5c1ed816312b207e403684991af23f4439a816e80ff1b2c001837902c601fc0af83c7166d05be6e2856512310576612815d1855)))) (q (q (q (ReplayFast.packedGroup 6 0x24140fd8543027e0f9203dc09100a200046fb822100f502460288049120e37dc11f83a70ce613642d486290116024c3108121097e148a000c0490002000c36583a7003e1be401040018006001c0008049064201446fb8d9b080608bc08180ff18de3cc44ce8977127e267c4d086cf0fc5001e1d380488003012401e832100a21b2c1a289071bee366c26c822f02320e9c00386f3174a09a400c80d11de2203400085ef0c7239044d040078006014402483451b360e9c6fb822f0442241c26c803d06421b2c0038bd101560a3c2d482eb04061bec41487a312ee24fc6d4899e800f01241a2890700a237dc1178b4f1b3604641d3822109b200f419086cb000e1bd474189a51346269c3688546800f1b2c4d482030df6209c6dc8007090215942b789b5157e26ba003c6fb104e1fb441487f90b6e1c0c2a385bb0b1a0fac24087570aca0fa4731856f0802001c573407f87d6133470840738d7e37ea035cbdd1335015636886d514b101461b380498006002401886cb1ba6241c01886cb00a2012403583dc809300c402a8c5900920884001832300a237f47218af1180e2bca02ac0510d9600c448383230246046c747806114aa1b5457b86cb120e0c8c091811b1d1e018457889df067e01cc2fe82ed00aa345464d86390125018603081a700021b12039c9070246046c747833f0646000c3658a890bfa015464d806b9cc60166393809280ab32cc15082750726069c0da80e313bd01460a589a31352259c36a87e31281012613888008077194c2d18d7e806b121481581d88063024401a803100aa00ac1c08031014e000c0048907029200c411c8c59012218c418482c70092047c05380350646241c015837f0702000c36582110fa204942d68d611796032437b8d4f0596157c05440318646241c048803b045200ec00f800300760244191805900a2196404a82a10c2e024431289070006136c24e83f907e2037401840598076014400183230122196404a861700560e041bf86cb0c4a157c01a80cb120e3b54346849d0942108c757809b0dee22ec0ef853280a300ec483802b06fe000c04980dd18b20164683403b806a000c028806b1ca600ea035c0771a9d00ee00180910c4a00ec02883230cb2025430b84db0f0e01aa01dc0030646014431c802b06fe032c1c081fd180a157c0398c5904fe04d401d407380560dfc00180510646024432c80950c2e00d46d5833f01f601cc143869118ea127a039c74b0876127a028c02b00a201fc048807302ae3162039c07f006a0244015837f00060cfc00a82e100ee01ca028c00300560dfc19180cb01221894028833f022a266a028c09100fe000c015837f0646316426d8051133501fe01a8323120e0244015800302a201fc120862d07a6312c07a407f80560e04001807f026103d6170807702b603d203fc02b012201fc0a8c27f0aba10ec62c407f800600ac1bf8323070201fc19f81fd019630142af813511a5045611f890708be30d4747852c80ff3164015838100060244312803506460dfc07d82110abe01fc2158115130502ae637815b184501fe06582110abe34b430d8f5d0a66077c0558d60806b02440a8803502a201fc00f407398b20c8c48381d518de056c3e887cf00e5056e06382a3178d0546001802b070204c403fc02b00fe05441c089aa80ff00ac04887670ca601fc0ab8c590b4635fc1bf838101ba156420b83d90bd209e4238415784f60b2a0a8c5a30122194c03f8d7f096a00ac1c0837f05ba1bfc41987cb029638bc165414b800625e203fc02b06fe024432987670b46370c13a827118b2394c03f809301b901fe07d869b092601fa08fc297023d05267938af8823f08e41918003012a0be472e40dd8646241c0158003067e048c08d8c9b1d1e0372053c323000608e414d80a70101037665982a104be0252065cc6b03b63582028c4851c22051c028811e811b11a4046407380e60a1a053c2f901290246015838100061cf43658e630e7a2cdc098408d88d6129203fcd53133500fe6e2839c805700ac483832307ba3da400f803f012501de0658b88808313ac4db403f80560c8c7b4801f008200fc312887e807f000c0a880410c7200ac48383dd06463da400f85a91bee08fc11782210d96199c334803f0dca1c441038df50d3e3b4414784a3011a295457d89df0db60ad438d8db90f410106020802b06463da400f890707ba37dc001807f0292189432c80771176067c1c982df1d3901de03b8315012101fe01580030d962d52020c02b120e0f741918f69003e16a46fb823f045e3dac00186cb0296037403f81210082029a03fcde900fe155a0a8ceb905ca2e220a5c32300563dac7b4801f1bee08bc48383dd00061b2c5aa81490c4a0b8459b84830d1a1a3c250809b0e3d037641c8e2901ba1af47b5413b8be21a1a09ccb9b1a05048605b80b90cf102d616c8318814f2cbc33c813b012100ee49388f31abe2492015c3230d96241c05a84d900563bc41f08121005233d400180a70126052c063803b02a2149c2b240a78056241c05a84d906461b2c26480a703be0f8c2c540a7920e02d426c802b07c204842b2899a809f2b1456885f306b900ae0908907016a13640158cf50272000c02780a702a300a4191803b09de15942c580cb0996024c0a540a783be0542027c121120e02d426c802b1b36) (ReplayFast.packedGroup 6 0x26b4055894081b317f42f98afe80db00142d786010182035c31485fd17ba12146da8d3900d9035e32a8b7a81771b4c36a80bb138d019e1cd80671359032e4248d36819321dc05a40bb844a0aca033c3b300cd02d62428c7100bf1afc02f40ab8776254a054ce630d6a1acc39b8f290c720c2a032c06512a5029e3128fca812318e430d408b9c5e0202039c889063a2bbc68c83b51c46353432181cb188621aa036c5f30bfa225c21a89cd13e501ae3128b3c80cb206449f404f8df2013c300831e80c322d476140418b4e0102023c78f008d017e6538e471d3501761d38e7480b3039c15c40578c560a6c7898bc71e1a08da028c5bb1ede28645888e7b1052140458b404d8df235141dd83ce809735f42848269199a0a2407680b4802300445b4804c808707343bd820080830cac10f403f851e1aba019c48518e100c637888c080570f4c002402396ba1292010c47f0199006e14f80cc803319b433580cc802b30540348c4e8007121479885690d7e1c9439b40018002000c4838323002a0d9c379826917b638ac42280fd045e08fc10a8d8f030a05c40198de915f100560188e3f0085000e00186cb00320e0400d801502720f7419180410332014200ac01900361b9c1c086cb120e0c8c6fb8d9b045e08fc5be8015004213642a880a68043006400a86cb00361b9c1918907070237dc1178d9b047e2df43628199065e01743e88393178a143430c80fb0ead0056365801900360c8c1c08199065e00c46ee87310aa2398c00a401b80320e043658907064637dc6cd819900361ba41d380211c420f7408d8df51de21a7c02540218032006c1d386e9070237dc11f822f064606646cd89070d9600ac706815b015603fc0108b4f0902306c01185648057006400d86e9070237dc11f83230332366c48386cb0c5200ac26c808b103a1d5c38a402b8006006400d8bcf074e1ba41c08d9b1bee08fc191832f0056100c09587d103fa09cc0818f3115ee2464032806c8043006419786cb045e08fc5a785ad192e1b1200dc019070240fc01840198d96241c19180430bf22114117823f00420bac00c801b1d1e007a00cc9070086211411f822f0d960c8c01082eb06ce38ac5be86f5077a17e400083a700320dbc05585ad07ce306c8168ef10eae353c38a862f165a08443ec854f02b100660218907108a08fc117802106ce38ac5be800100e61f4400c402180860d9c2fc89070d960084317803f1daa0f7400f80930906195c34684a10136025a01fc04306ce17e401083a70c5e211411f822f1c560c8c4838057015638340ad8b4f01fe0abc240803e80af010c01083a7108a08fc117890700ae1364049865700b20e945a7858b1e5101660008af880af010c1b388451c56000411f81250fa2040c00c4021808617e400186cb00d60e9c010801e804705cc6e28e9480333cc457c40158dda0c8c48386cb003200541178c35168e008a00ac3230d9631640ea821100be0052021c031000201ac021863700ae2be2021c06b003e01ac36580310c521c544838061008601643b54043800601ac1918dfd00c208fc4838d0703463a3c61a8391008501861918031120e00043658c5915d6046c747806115f101ee31787330caa3b7c2bb814c80d700044d5405f89d216b45ca40518b52007a025c6e9179e363c00f82730b522f1438587110aae188420c861a8093159c0ee81088067241c5a7402b80560c840958362802b0054055402382b6007c70681af003313b4093400782861f3a000c003000217e401880091d0e000411c8df7004600640034023800217e470f80308033000400185f9001208e4006c0a51775001e00080030bf20024018806b000600042fc80090c560dfc0fe86f9000e008c11c82a5066607542ac82dd00320a0413a803318b208443dc83f9005a1f44081800c80671be42c380d90432346c6858d33182a03ec019875b01ae053c3a383c88033000400185f9001208e404040078002000c2fc800904720f4a000c00104822114000824100060f4c004400180a2000400380190ca618945b5876300561bcc1348350800f000402886cb00920c8400389071bee366c706822f047e03fc016815b00961bd48178c1b074618bc2bb849c8097001c024832100a237dc117815b1b36383407f8907047e00b400083a70c5e007c0558481169e00fe01f8564800f00040288d9b120e01ec11f822f000e012419086f90d96017c02580a901de3a3c13784db01fe1a6c2e6839280bf1be4028805f009200f404840a9847e08bc19086cb0dea012c1b185a9028a241c61a40918ab202ea02fc007009201cc339807b047e08bc0008625120e136404585a90126057c32b83a50aee03342c5805f133501ce03989070052136203dc0511bed01ce1a283210d961db448382611d1e0baa02dc0731731001e000862500920eb432a87331dbe0ebc2bb869680030004024832100a21b2c00386f304d200642d18b1500b60fb451d405b803209a437986cb0b462c5419086f9190a241c6fb8c3517f21502003c0010092014400186cb00f6001c02d80910dea37dc6cd823f003e0172048c8730121016e03d80010a6e012419080510d9619cc1a289071bee366c26c822f01562d3c02d86f5014f3bc43ec405b80f601240288007000200f41018df704420cdc5cb805b1b69024637c825d0a4a)) (q (ReplayFast.packedGroup 6 0xb0c2fe800d05762162006c06700120064000805f00aa029423d800d1cc22edc045400d8032019c004800d00a9017e2d786f90032019c0048001002a1804161807902a6015405282a508f60dac2d180710b8a01b413a809d1002017c39e8ed680e302941168d9918e20be4038406d80f202943f785c500fa12bc14c8071055a3c5426a8e7907e20fe40364071814a11fc2418b691bb2008c036c19d0059015600c80670012000400a805500da013202ac001002a17f457b4015802a00640338065014a1be41c6800900e212146a982ad00aa04b42328d6e80e3021400a80670df204b403386f9002a01941c68009010201c2045c7491b3102062d18b591ade3b5c2ac88430e7901c603386f900ca00541c68009003201c4110808a80e3029431487ef053235bc04681328007000c026406580d6019c00480190006024200ac01500e2015600c80670df2002402a86fd010a02042428bdd1faa40b41548ef91d3e1cf45fe81a50152171458e806519e1015637c86cf0daa01540d58d3710922982042ca55142613fc77b408190661f2c41487b306b60e2433181aa80e300540338009003201c4026806a80e3019c00486f900e21b5402a80cb017501c603380090dfa20a43d9806917ba01aa034c38903562f04564401582a6019c00c86f901021cf405582a5014a3b5c00a8b63013a2d240348b3f00e2021200ac079002902ae040806b0123019c00c8009009b3ccc35f804c8103019c004862900321be42d7808110a2024405280ab0cca183c69c8da701260a5423f8047022e047401640ab802a01c40428d2304fe0a042e240859efe06047b94015814a0a940a98015013a0212040c153003210c403c808101220a940528b61013b061c718409180ce002400c800300d5022e60385931431000e31480031b923cca040c07902a6006404082a5014a02165f58069187902060338009003202040358003834e000a040c01916b22cda035c9df1032284a033c001001d019624183f10b52383a007c065001e001423d80190b5e01ac052862910ba019c730406b80ca020400780050c0217cc616806b1a6a274c52089cd14110206032800f0bfa216400780650bfa28742fe8a5d0bfa2734423811311cd019600c854d001e17cc30085fd0b5e0b0c0328db5027a2c32032c3850032003c2fe85af0c020b0c0fa8065021e29744238a1c80f7068c08b81ba80eb18a423f84bf093901964568110801f0e6c0078065078e0efc5ac8ed680e739ec37e86d514c1019e0fb81ef0c6e0294182885d20160a54066847f1e2a0ab426a8e3901262d6a032c019001e02940de8391060a402a02fcb450e822d2a007c00f003e0062028c0931f120a8401640219e1a0082011c11d0f4d003e0078629003216bc01180510d660312028c1f5043a07dc0f780211e1a0efc16b88a90c523b9415087591b5612742888284804718a400c85af00461acc70985ab0b460b841e083c5050a03c41264023873200640118fd3070a003c02f801b00f2019401086391e1a34bc7d2805110321efc4f640518dfa20bc3fe80511439019604d831109ba03da028c0210c723c3468a8a1900a20b9c2c788a080bf008c1c28019009a003c380882900be019405b80b901360c4403a8047021e0a344e082211ae50196007802300be00647e9804d004218e43df89e080bf1c04417875100323f4c02686291032017c05b80b9013638541888075008e06e407b811d0722133450a8eef02f1017e02680210c721efc57d4023805e0e64011402f8df22e4c40c854911d9008e00c821d009a1be40078629076616bc38088270f76017c05b809b1c2a0c440e08e61034631ac72f864500460b0c2af806511c227244e08cad02ba00bc36a831d104a0d3a032c3ef015900863148f890c360794010405f8032013457d821d0c5230a43df847f0121013624287370fe2069c0a38ea0801f006400786f9185a153400d855f16c5006e37c804d1639006600080190b5e006c033800900ca017c743841080bf01cc02f80670012006400d86010b5e0b0c032807b0bfa03642d1884313d236d44e6407b88f602d403640658032006c03285fd133d01ce00c85fd0036256a032c0190036019c2fe847b0012121405a805f12b626fc2fe8065189a18e45698225129101962d7841080bf006400d85fd12dd016606b80c08037019c004801b0ca6168c540873700b2136c34d82e700be25945098cd1044a24fa02fc0670012006c32985a30e6e25da02cc0670012168c39b80190c02260200dc35f0033019c004805f00b2259c4a986d50dfa20644448829105e08843fc8751003225240328629090a006c69c83eb0b6a251200dc4850c5238446a98eb7099a03a434286391bde15fc30f857d00350066314829b1776028c04e80e1010a33fc5e38339003211fc30f405980ce002402f807b0116019c0048889044201cc14d80811776038404280a319fe01dc02c407390321b5437e88330f96209c3dd8db900e624e2045c6d50dfa20cc3e588271b72253c4ae895b076a2db460f82ed0c72255c059893480f7253403388190012257c49b89711cf6164c41982210f96022a039c94b10c2252460f807280bf019c004805f01560a6c77083ab075211fc03d40ab9336019c00480c900bf019c00480ab13363b7c32a805f0e6d02ee05d89f68157) (ReplayFast.packedGroup 6 0x2e7c4a0804502ea00842868010806b26a458786c7133618cc38a8731135a0dd401a89a50c821b5c0a0817b12f2319417382ed12821fdc7848043047a0b1c35f81ad092a15aa03fc00112a500de4cd86d11c9604dc01b807f134d021e4cd8e571b42013602689a68053277c57883771505005e00b8ef3010e3dcc07f823d096d005e3cf80170052029431a823d0352010c08b8b8e80530fd42cf8d3e802f0c3402c86c9161e2edc045808d1d4e000400b848d00861ca4576401780b218d4014801707ea34a410080c702523b8a046c30d00b21b245aa830d00b22edc04581410119022e15680f3011502361868b0f008601645db848d00b22edc05286c9034a13c457681bf0e8a109c0e981010dce30647c986c50b7a1712045c2ad1e2a0fdc27140898d7e1b0408640858d923fba03dc14100f60b8a041c2a1052e007a040c3fd18a6343a03ec6ab102d01d601e83ba80e700143d7406f9b762ae2036c2311b5d01ae2c982c880d303c461b81e502a9019631d813a80bf0a6c31582f9060a08dc360809480b70fdc2ce8ccb168218cc31080750ce900ce2ce803280b30c141814057807a1efa021c5a1005a092425b401b8a1a2f140088711003608ec04f81bf0086070202ac6c70e623b5a025c051009500e6377803917f209a433f82e280a718b46258359028200b2028c24304d210dc6458cc505c5013e2cd81411975013631c80498b3a1cda01dca8305da277a01ac6e90e0e1c448088d4b0b361b1c1349041162a0f5c171402f87ea0ff46454025844a142a011c329074e3cb41d1802300ae0c1c04c40238b52068c7478cf1013e2eea00dc2690002006c41b8645051100861348021020a012437486c70d7e1b0c51d402184d22f7a00dc32d01fa004a00ac5510e2d004e1348bda802309a421b8e97191633c40a28bda801b022415f40078032001c052800d00ce00241848d98800f003400384df09b6006403380090b5e004423d86010be601640268aa10b461d9c010849316cd00460008064800f003403380090df216bc0038013004616bc03380090026003430080590be611ec0038011176e005400d86530e921a6a00ac0670b5e0024009800d0c0201642f9800700222edc00c80150f26194c36c8dce8027001c000802f00ce1be40008007071a003400481971ade156403380090c520064681803500d50046003800d00ce002437c85af0022004c011c2dd180a00ec24340138b5e019c0048011001a180402c80190026013454f401b809e21e453a401380ce1be42d78009002200343008059032e17cc0008007071a19f400c80130ab212d46b48cf90dfe037c41987cb002a1e4c32987670db21a6c6b8847f05ce0b4c25584cf0fc21e2c0e183b503d100560268af28027006403380090c5216bc006860100b217cc23d803b006a004c69786ff10661f2c41487b3076a0b9c34d86391912020c4998ebf1455004e2f98067150d00460038001005e019c37c8001000e0e3408580670df20004003838d001a19f40048629003216bc2228d6f19f635ac2ac80df0a0e00ec008807d00bd0046218846908c6356c6b184a90fbe1032003c00d00ce002400c85af002207b401180068023004429b8001001a019c004862900321be42d7800708f618042f9819700b2004c1e785411a8a34dc58e8035041e2a82009c079002214dc003847507e211cc00c8067001218a422285af001a180402c819708f6004c00a802d19fe01b2009c53700ce020400c400780220004006806700121be40098541000e006a009c06700120044000800d0c52006406b8073032e20a43d9806900d6016c01a4011801a019c00480190b5e004c0f68011004718040cb80590761004600c80670012003400981ed03e6000431485af0046004445d86970d361f3c02880a1201d00460438025017a02fc0088eb680a3019c004800d1176024c2d783ff0109008e0f680d7032e0ec2009c00d0032019c00485af00aa0234028808b001a006403380091ade008c140817f0aba03ac00981ba8047003402a808b02a619f400c85af0046014c037408d8c521ccc77f408b80aa003400c806700121be42d78555000e022c028c47b0c0217cc03d80231d1e014431c8653009e357c520408b8df201542aa850702a6022c0c0818902ea33ec6b58c7f197a037c0e280f90eee1e240f3408b80aa003403380090c5200642d78023011a0ffc01280930906194c250805f0136022c5f4408d80020212045c19f1175021603380091c2201aa003c733014e19542c08edf000d01560a9800d0cfa019c0048629003210c403c819700aa3c944118085007601bc23d85f3006a2bca037cc151b3e036c037875f0f82134a042c47b0103002406b80810ca61d9c20d869b092a2d7c3e74081832e2e24135407d890a01aa02ac067001a002406b8197003201f423d85f300aa2fa40cf83b080ab18a422280790102168c32987670d3611fc3e7819f00aa06ea040c629088a16bc02f848515e5017e000805f051204cc6d585ab1d8901f6033800d0012035c2a78197003201e42188153000201f45f4801900ce0ec40d0806a80fb19f45f58d6b01b601bc3af87c1099e12ac25484a71aea358c6b3865307bd01c6050884c80db0a8404a405f849a084c75a4055822e0142008c01107fd005608b818c801b16bc00080150c02))) (q (q (ReplayFast.packedGroup 6 0xa006cecd0005002629b8bcd10de3012001c00d002a000c00480070045002600680150012004c5484009801a005400186370042002c48983290012000400b829b004a08842e283a70e7a372c01381a71cea3bcc8168748804f2bec57b80b115e900961d3802480130ca40058009074e005c14d800b095a00962c9806b14422b7450d401780161fbc1c98221034e164c50940099226029471982450012009c11980830fdd002626b84df012d000e005801700422a2458380030016005c57881a7074e3bcc58481e11a61000e0058017160e2bc400180088043008454880250027000450f8af90016069c1d38f4506523bcc08783a5072607841db87c50f660cec1108012804b0084011caf91522002c52f81a71e8a3bcc08781e10002287c3da8e1c804300f40058021002e001c5784021800a000c00540158016006c4ef400d8016003400a801b8006007a00ac00d1ec2015400a801b0016069c01084c51e3631dc3618e488043002c1498297034e21dc31b8ef303a639244498013066201c4013401b90ee0054005851300ee077c6ec900a802b002c00a86c70ac21cc443b80228033168c5e94015803208f4116823b0016015443b8b4f06ea30c402e885f002a006c1f340198016069c1d38329074a0e4c009c5c504ca0b4c23e8dcd055900367b089df150601547568af715f6002c00b8af1014a18dc0068af5002622e478b84cd0f92033c71e83b4802718f4005801715e20004509801300320b9c1da80d30d11006631e85c5201608841478c83106a0c5c4054013899a1a0c15683b508ee06dc3e2400d95ee2bec005801715e2029431b8bbb0536366411082e7076a1f143e487c30ff21d446dc86a30b722dbc00580a51b320b9c14d86890c72008c382805e8017002c00989a3003226ac0068f61135100360108639001a26b44cd86410c7a269469d89a68043002c00989a3003226ac0108979001a26b4766894102f618bc4d480011d26254c01289a4804300344d6800b12ce2db401089410db6004c4d1802f134e20d4147800112a62b4c0b48c64805f002c00689ad133621dc4b380b512822db4010c83f0f66004c4d1800b12ce2f0403f40138d9218cc00980211ece26aa010c0130c661b240108f1d135100860058967001a26b436d899b0042010c7114021801a26b40058967107e21043d9882b0002254c73d8bbf044200aa009c00d135a002c4cd801313560024242804900b618e44c187bf0c0601844d4401392f2002c4b3800112a600344d686330db6266c43b8f611352004400989a5183e190441f884115a631943d987bd04420b9c1768e1d1a3217044a0810f025e02241c88e5c802718cc00589670556352c4a0822105da3342006c00d1352002c4b3899b0026268c36486330e2a1cd4398897913561b540048033009219944a08639134a0bb42fb8d148027004c1cd8978802700044a9800b003226ac36387310e2a18dc4a08967001a321c4d4401182820b8c25b400d8e66003469089a2801b002c00c8f611355002e0068f61135600f40058941002226b45ce89a3103201fa008c011001a3d844d586cf007a39ec4138db9006900464cd800d1ec226ac005894110d22ebc000895300ea014c4d1400b933621a400889ad016a002a008c011134600347b089ab007a21a43178e1f0dde0eb44a983090b26088413283af0cc1002e00889a3134e16440068f61135618bc03982210016004c0518b70801700444d1899b001a3d844d5803d1cf6209c6dc882f0ffa20a44048591005e26945f786470042093c005860c805f0a5c0204013933600344348f61135600f473d88271b7220a4404882f0d9e2d3c01089a50026034401780358ade1c72017cbaf1335008613b83f28027266c0068869065200444d18f61135600f431786f31b5e1c3c18480628023266c0068f61135600f443486c9173a26b473d88271b72004c4d38011134a1a542cd81410b420ff45a78ce28027318c2ce8c6d05321dbc1fe8b4e802300347b089ab173a26b43238056801b00444d5803d0026269436886fd104e36e44d4800d183e26b2006c011135600f400989a50da21bf44178751105226a40008953001a250435589a3010e0e844bc400d802200044a989ab007a004c4d286d10dfa20bc4d4899b0c6e00844d180370b2601941738221134e003405a4021802226ac00989a50da200f44d4899b0d9238044bc80351c96013468a40138002254c01089a9002226ac01e803f134620644a086370b2608840d4802f134e02c4009403f8c662c3c5a08d4b00a2013a010c36d004100be05a899a804325e400889ab1352266c01089a30d9218cc58787150e7a1bbc01a803f0b823e3c1fe802f00d900fe2ce859b134e392c4d24035802226ac4d4899b05ce0bb44a08033055608f472e89a7007e2692010c011135600f44d4899b0002254c40c85931282088431b81a9074e26b473d882f1e2e02d44d34013874e26b2008c00112a60dd401a89a31352266c1b8903f12f221dc4d683290022004c4d286410be235d403e808f016a2502009c375207e21dc38b801304d20e941d18289183a05d4816802080230dd481f89ad06e225e400089531336088428589a5002600441da87c50f861ecc6dc83350d4e1c74021cf650ade3a6c4d3401193360dd481f887706e225e438b82e705da) (ReplayFast.packedGroup 4 0xf4c1378b14801f001400182a500760004509803d1982323431c864115e23334579400d801e2f3c0048afb00060a940058af90002284c03a8af119a6007a004c009007a0032004c009001b24c40078af88013002400182a5001a1ccc001801510323c7c57840098006005440c86f9000a0a9400b86fd0e021b44010800915e22bcc5878b4100960dcc60240218a6e1be416e8b970a82041c1b9803900f20fdc0a087b8801314dc37c8bcd0012219200bc8330f96000c00282a5001e2a0c57b803b076900560008003054a002c00d8a1280271b7c3208c64801f002c00182a5003500160018005054a003600d800a800b002c62e80011426000c002817b15f200345798a2315e2003c01e8818801b0004509817b15f200140018c0915e20214057802b15f6103c57b4005800a05ec57c400584420004509800515e2003c01e8592800b1be411080011426002c006847b000a00f45f18a5507ee1ffc60281f500f500360008a1311120e5452a4003801a0e54001400d8026000c005801500b2003457c806715e1004e001839b0016069c43b800b002a000c7798b530026005c17d8c26802f10e444982ac8027000c00a86370ace1ad4062400d801a000c1c380d513ce1b1c39c8ed513d2004c4f2863b1d4e278c2f890150dc6023c6ba40139d26)) (q (ReplayFast.packedGroup 3 0x6004834b000a000c152800b00360034578800715f23d8457b803b000200a2006c0090016000c152801b15f61b6c0028a831d5a18a4364859d1e3e003457b873d0076004c00e8c6515e618e48088093018601bc5a883fd006100367b08cd2801300240058003054a006c52a400980060a940058009001a006c00182a500162bec00f8af7001e2be41ba800500060a9401d8a8300220054578803f15e6190436b8c64802b003c57c83750dd21c2c36385f115e609a42d18019162a0ca4618851d1de213ca008caf7001e2be40028003054a00ec0008a131506004457886ab1d7900461ba86e90d8e2c3c2ce80111a92) (q (ReplayFast.packedGroup 2 0x7c00182a50016006c002800100120d2c0058e4f15f2001c578800f001a030a007c00500060a94005800100120d2c7278af9000e2bc45ce8af700761b5431c86651a2a17dc579400d8542079478f859d116a1b2431480930c3611fc0068cff005a0eac1c8872306722f2c04d804701c900360408069071d) (ReplayFast.packedGroup 0 0x58003054a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30152 : (runProg 6 (evenMask 217) (s30152,get4 s30152 0) p30152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h84 h93 h94 h95 h102 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30152 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z809 u112 112),(R (R Z5345 u48 48) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1765,Z6866,Z1765,Z1765⟩,Z2680⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4324,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),Z5623,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1902 102),Z7145,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2888⟩,⟨⟨(R u65 Z421 65),Z4833,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R (R Z5838 u48 48) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u42 Z2151 42),Z7463,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z587,(R (R Z4994 u14 14) u45 45),Z587,Z587⟩,⟨(R u84 Z1435 84),Z6741,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2444,Z7808,Z2444,Z2444⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R (R Z5402 u48 48) u112 112),Z864,Z864⟩,⟨Z1803,(R Z6899 u116 116),Z1803,Z1803⟩,(R Z2770 u125 125)⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4622 u45 45) u48 48) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1067 93),(R Z5682 u45 45),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z7200 u116 116),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R Z2930 u116 116)⟩,⟨⟨Z480,(R (R Z4885 u48 48) u112 112),Z480,Z480⟩,⟨(R u121 Z1265 121),Z5855,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2221,(R Z7594 u28 28),Z2221,Z2221⟩,(R (R Z3237 u31 31) u61 61)⟩,⟨⟨Z629,(R (R Z5035 u14 14) u45 45),Z629,Z629⟩,⟨(R u95 Z1586 95),Z6764,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u121 Z2542 121),(R Z7846 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),Z5449,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1826,Z7009,Z1826,Z1826⟩,Z2830⟩,⟨⟨(R u71 Z327 71),Z4674,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u94 94),Z5699,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),Z7265,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z529,(R (R (R Z4930 u14 14) u48 48) u112 112),Z529,Z529⟩,⟨(R Z1336 u94 94),Z5998,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2251,(R Z7683 u116 116),Z2251,Z2251⟩,Z3318⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5200 u45 45),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u95 Z1639 95),(R Z6804 u116 116),(R u95 Z1639 95),(R u95 Z1639 95)⟩,(R Z2608 u116 116),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4055 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5493 u48 48) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1851,Z7050,Z1851,Z1851⟩,Z2859⟩,⟨⟨(R u7 Z344 7),(R Z4776 u45 45),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5802,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2075,(R Z7358 u28 28),Z2075,Z2075⟩,(R u57 Z3034 57)⟩,⟨⟨Z557,(R Z4954 u14 14),Z557,Z557⟩,⟨(R u95 Z1386 95),(R Z6646 u116 116),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2334,(R Z7751 u28 28),Z2334,Z2334⟩,Z3372⟩,⟨⟨Z758,(R Z5291 u45 45),Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z6840 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2658,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z819 1),Z5358,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1773,Z6870,Z1773,Z1773⟩,Z2735⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4442 u48 48) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5632 u48 48) u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1911,Z7155,Z1911,Z1911⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4844,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),(R (R Z5842 u48 48) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2194,(R Z7481 u116 116),Z2194,Z2194⟩,Z3120⟩,⟨⟨Z592,(R Z4998 u14 14),Z592,Z592⟩,⟨Z1439,Z6745,Z1439,Z1439⟩,⟨(R Z2451 u112 112),Z7819,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z886 u20 20),Z5409,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1814,Z6939,Z1814,Z1814⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u7 Z306 7),(R (R Z4650 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,(R (R Z5687 u48 48) u112 112),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z7220,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z490 u106 106),Z4889,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5860,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2234,(R Z7610 u116 116),Z2234,Z2234⟩,(R u95 Z3247 95)⟩,⟨⟨Z638,(R (R (R Z5039 u14 14) u48 48) u112 112),Z638,Z638⟩,⟨(R u95 (R u93 Z1594 93) 95),Z6782,(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,(R u121 Z2550 121),Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3947 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,Z5453,Z909,Z909⟩,⟨Z1830,Z7018,Z1830,Z1830⟩,Z2837⟩,⟨⟨(R u71 Z331 71),Z4702,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z5703,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z7273,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z540,(R Z4934 u14 14),Z540,Z540⟩,⟨(R Z1340 u94 94),(R Z6062 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u42 Z2258 42),(R (R Z7695 u28 28) u116 116),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3325⟩,⟨⟨(R u7 Z716 7),(R Z5214 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,Z6812,Z1649,Z1649⟩,Z2613,Z3617⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4096 u14 14) u48 48) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z952 84),Z5498,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1859,Z7075,Z1859,Z1859⟩,Z2864⟩,⟨⟨(R u71 Z364 71),Z4782,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1184,Z5808,Z1184,Z1184⟩,⟨(R u121 Z2121 121),(R Z7409 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z571 u28 28),(R Z4960 u14 14),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1423,Z6720,Z1423,Z1423⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7759 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3384⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5295 u48 48) u112 112),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1706,(R Z6845 u28 28),Z1706,Z1706⟩,(R Z2662 u116 116),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R Z5383 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R Z6876 u116 116),Z1791,Z1791⟩,Z2752⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4486 u48 48) u112 112),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1044 u29 29),(R (R Z5636 u48 48) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1953 102),(R Z7168 u116 116),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2914⟩,⟨⟨(R u42 Z450 42),(R (R Z4869 u48 48) u112 112),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u84 Z1225 84),(R (R Z5846 u48 48) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2202,(R Z7510 u116 116),Z2202,Z2202⟩,(R u126 Z3201 126)⟩,⟨⟨Z596,(R (R Z5021 u14 14) u45 45),Z596,Z596⟩,⟨(R u95 (R u93 Z1487 93) 95),Z6753,(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R u57 Z2512 57),(R Z7825 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),Z5434,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1818,Z6964,Z1818,Z1818⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z318 71),(R (R Z4655 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1099 u54 54),(R (R Z5691 u48 48) u112 112),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1993 7),(R Z7238 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2949 121)⟩,⟨⟨Z503,Z4896,Z503,Z503⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5867,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2239,Z7624,Z2239,Z2239⟩,(R u126 Z3291 126)⟩,⟨⟨Z679,(R Z5043 u14 14),Z679,Z679⟩,⟨(R u95 Z1604 95),Z6787,(R u95 Z1604 95),(R u95 Z1604 95)⟩,Z2564,Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z928,Z5478,Z928,Z928⟩,⟨Z1834,Z7038,Z1834,Z1834⟩,Z2848⟩,⟨⟨(R u7 Z336 7),(R Z4739 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5707,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2054 u38 38) u48 48),Z7280,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R u57 Z3020 57)⟩,⟨⟨Z545,(R Z4940 u14 14),Z545,Z545⟩,⟨(R (R Z1364 u28 28) u31 31),Z6202,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2278,Z7714,Z2278,Z2278⟩,Z3335⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z5251 u48 48) u112 112),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u1 Z1666 1),(R Z6816 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2629,Z3644⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4120 u14 14),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z998 84),(R Z5590 u45 45),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1868 u116 116),Z7100,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2869⟩,⟨⟨(R u71 Z368 71),Z4796,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1202,(R (R (R Z5817 u45 45) u48 48) u112 112),Z1202,Z1202⟩,⟨(R u121 Z2128 121),(R Z7421 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3058 121)⟩,⟨⟨Z576,(R Z4965 u14 14),Z576,Z576⟩,⟨Z1427,Z6726,Z1427,Z1427⟩,⟨Z2418,(R Z7765 u28 28),Z2418,Z2418⟩,Z3413⟩,⟨⟨Z790,Z5302,Z790,Z790⟩,⟨(R u102 Z1739 102),Z6857,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2667,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R (R Z5398 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,(R Z6881 u116 116),Z1796,Z1796⟩,Z2764⟩,⟨⟨Z287,(R (R Z4596 u48 48) u112 112),Z287,Z287⟩,⟨Z1056,Z5642,Z1056,Z1056⟩,⟨(R u102 Z1962 102),(R Z7192 u28 28),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R Z2926 u116 116)⟩,⟨⟨Z469,(R (R (R Z4876 u45 45) u48 48) u112 112),Z469,Z469⟩,⟨Z1232,(R (R Z5850 u48 48) u112 112),Z1232,Z1232⟩,⟨Z2212,Z7542,Z2212,Z2212⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R (R Z623 u14 14) u29 29) u45 45),(R Z5026 u14 14),(R (R (R Z623 u14 14) u29 29) u45 45),(R (R (R Z623 u14 14) u29 29) u45 45)⟩,⟨(R u95 (R u93 Z1582 93) 95),Z6759,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R u57 Z2525 57),Z7831,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z5440,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1822,(R Z6994 u28 28),Z1822,Z1822⟩,Z2825⟩,⟨⟨(R u71 Z322 71),(R (R Z4662 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z5695,Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z7253 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z519,(R Z4924 u14 14),Z519,Z519⟩,⟨(R (R Z1312 u28 28) u58 58),Z5872,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u42 Z2244 42),(R Z7641 u116 116),(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z700 u110 110),(R Z5048 u14 14),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z6791 u116 116),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,(R (R Z2585 u54 54) u58 58),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4026,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5489 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1838,Z7046,Z1838,Z1838⟩,Z2855⟩,⟨⟨(R u7 Z340 7),(R Z4748 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R Z5798 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2062,(R Z7288 u116 116),Z2062,Z2062⟩,(R u57 Z3030 57)⟩,⟨⟨Z550,(R Z4948 u14 14),Z550,Z550⟩,⟨(R u95 Z1374 95),(R (R Z6562 u28 28) u116 116),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z7743 u28 28),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3351⟩,⟨⟨(R u71 Z746 71),(R (R Z5278 u48 48) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z6832,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2637,Z3656⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4286 u48 48) u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1004 84),(R (R Z5618 u48 48) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1893 u38 38) u45 45),Z7121,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,Z2876⟩,⟨⟨(R u1 Z389 1),Z4826,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),(R (R (R Z5821 u45 45) u48 48) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z7449 u28 28),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,Z3071⟩,⟨⟨Z583,(R (R (R Z4984 u14 14) u48 48) u112 112),Z583,Z583⟩,⟨(R u84 Z1431 84),Z6731,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2439,Z7798,Z2439,Z2439⟩,Z3427⟩,⟨⟨Z801,(R (R Z5320 u48 48) u112 112),Z801,Z801⟩,⟨(R u102 Z1751 102),Z6862,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2672,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z810 u112 112),Z5346,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1767,(R Z6867 u116 116),Z1767,Z1767⟩,Z2683⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4342 u48 48) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),(R (R (R Z5625 u45 45) u48 48) u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1903 102),(R Z7150 u116 116),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2897⟩,⟨⟨(R u65 Z422 65),Z4835,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,(R (R Z5839 u48 48) u112 112),Z1217,Z1217⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z7466 u116 116),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3116⟩,⟨⟨Z588,(R (R (R Z4995 u14 14) u48 48) u112 112),Z588,Z588⟩,⟨Z1436,Z6742,Z1436,Z1436⟩,⟨Z2446,(R Z7810 u116 116),Z2446,Z2446⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z869,Z5403,Z869,Z869⟩,⟨Z1805,Z6910,Z1805,Z1805⟩,(R Z2771 u125 125)⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4623 u45 45) u48 48) u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1072,(R Z5683 u45 45),Z1072,Z1072⟩,⟨(R (R u102 Z1975 102) u110 110),Z7201,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u57 Z2939 57)⟩,⟨⟨Z483,(R (R Z4886 u48 48) u112 112),Z483,Z483⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5856,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2223,(R (R Z7595 u28 28) u116 116),Z2223,Z2223⟩,(R u95 Z3244 95)⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5036 u14 14) u48 48) u112 112),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u95 (R u93 Z1590 93) 95),Z6773,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R u121 Z2544 121),(R Z7849 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),Z5450,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1827,Z7011,Z1827,Z1827⟩,Z2833⟩,⟨⟨(R u71 Z328 71),Z4681,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u94 94),Z5700,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),Z7268,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z532,(R Z4931 u14 14),Z532,Z532⟩,⟨(R Z1337 u94 94),Z6002,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2252,(R Z7690 u28 28),Z2252,Z2252⟩,Z3319⟩,⟨⟨Z705,(R (R Z5201 u48 48) u112 112),Z705,Z705⟩,⟨(R u95 Z1640 95),(R Z6808 u28 28),(R u95 Z1640 95),(R u95 Z1640 95)⟩,(R Z2610 u116 116),Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4060 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z5494,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1853,(R Z7051 u116 116),Z1853,Z1853⟩,Z2860⟩,⟨⟨(R u71 Z361 71),(R (R Z4777 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5804,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u112 112),Z7388,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u121 Z3045 121)⟩,⟨⟨Z564,(R Z4957 u14 14),Z564,Z564⟩,⟨Z1391,(R Z6694 u116 116),Z1391,Z1391⟩,⟨Z2336,(R (R Z7752 u28 28) u116 116),Z2336,Z2336⟩,Z3373⟩,⟨⟨Z764,(R (R Z5292 u48 48) u112 112),Z764,Z764⟩,⟨(R u65 Z1701 65),(R Z6841 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2659,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z5360,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,(R Z6872 u116 116),Z1782,Z1782⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4482 u45 45),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5633 u48 48) u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1914,(R Z7156 u116 116),Z1914,Z1914⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u65 Z431 65),Z4846,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R (R Z5843 u48 48) u112 112),Z1222,Z1222⟩,⟨Z2196,(R Z7484 u116 116),Z2196,Z2196⟩,(R Z3121 u116 116)⟩,⟨⟨Z593,(R Z4999 u14 14),Z593,Z593⟩,⟨(R u84 Z1440 84),(R Z6746 u116 116),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2452 u112 112),(R Z7821 u116 116),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),Z5411,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1815,Z6942,Z1815,Z1815⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 Z314 7),(R (R Z4651 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R (R Z5688 u48 48) u112 112),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z7223,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z491 u106 106),Z4891,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 Z1276 121),Z5861,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,Z7614,Z2236,Z2236⟩,(R u95 Z3256 95)⟩,⟨⟨(R u93 Z641 93),(R (R (R Z5040 u14 14) u48 48) u112 112),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u95 (R u93 Z1595 93) 95),(R Z6783 u28 28),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,(R u121 Z2551 121),Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,(R (R Z5474 u48 48) u112 112),Z910,Z910⟩,⟨Z1831,(R Z7020 u116 116),Z1831,Z1831⟩,Z2838⟩,⟨⟨(R u71 Z332 71),(R Z4734 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5704,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z7274,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z541,(R Z4936 u14 14),Z541,Z541⟩,⟨Z1341,Z6086,Z1341,Z1341⟩,⟨Z2262,Z7707,Z2262,Z2262⟩,Z3326⟩,⟨⟨(R u7 Z723 7),(R (R Z5215 u48 48) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1651,Z6813,Z1651,Z1651⟩,Z2619,Z3619⟩⟩,⟨⟨⟨Z163,(R Z4098 u14 14),Z163,Z163⟩,⟨Z958,Z5500,Z958,Z958⟩,⟨Z1862,Z7078,Z1862,Z1862⟩,Z2865⟩,⟨⟨(R u71 Z365 71),Z4786,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,Z5809,Z1196,Z1196⟩,⟨(R u121 Z2123 121),Z7416,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3055 121)⟩,⟨⟨Z573,(R Z4961 u14 14),Z573,Z573⟩,⟨Z1424,Z6723,Z1424,Z1424⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7761 u28 28) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3385⟩,⟨⟨(R Z783 u48 48),(R (R Z5296 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1712,(R (R Z6846 u28 28) u116 116),Z1712,Z1712⟩,(R Z2663 u116 116),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5390 u45 45) u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1792,Z6878,Z1792,Z1792⟩,Z2755⟩,⟨⟨(R Z270 u38 38),(R (R Z4488 u48 48) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1051 93),(R (R Z5637 u48 48) u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z1954 102),(R Z7170 u116 116),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2920⟩,⟨⟨(R u42 Z456 42),Z4870,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u84 Z1226 84),(R (R Z5847 u48 48) u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2204,(R Z7520 u116 116),Z2204,Z2204⟩,(R u126 Z3204 126)⟩,⟨⟨Z597,(R (R (R Z5022 u14 14) u48 48) u112 112),Z597,Z597⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6754 u28 28),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2516 57),Z7827,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,(R (R Z5436 u48 48) u112 112),Z895,Z895⟩,⟨Z1819,(R Z6980 u116 116),Z1819,Z1819⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨(R u71 Z319 71),(R (R Z4657 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5692 u48 48) u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z7244,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2951 121)⟩,⟨⟨Z514,Z4897,Z514,Z514⟩,⟨Z1288,Z5868,Z1288,Z1288⟩,⟨Z2240,(R Z7628 u116 116),Z2240,Z2240⟩,(R u126 Z3292 126)⟩,⟨⟨Z680,(R Z5044 u14 14),Z680,Z680⟩,⟨Z1606,Z6788,Z1606,Z1606⟩,Z2576,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4014,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z5480,Z932,Z932⟩,⟨Z1835,Z7040,Z1835,Z1835⟩,Z2852⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4744 u14 14) u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5789 u45 45) u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2056 u38 38) u48 48),Z7284,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u57 Z3021 57)⟩,⟨⟨Z546,(R (R (R Z4945 u14 14) u48 48) u112 112),Z546,Z546⟩,⟨(R Z1365 u28 28),Z6422,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2288,(R Z7716 u116 116),Z2288,Z2288⟩,Z3337⟩,⟨⟨(R u71 Z740 71),Z5253,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z6822,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2632,Z3645⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4226 u48 48) u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z999 84),(R (R Z5591 u48 48) u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1869 u116 116),Z7104,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2872⟩,⟨⟨(R u71 Z369 71),(R (R Z4806 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5818 u45 45) u48 48) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2131 u106 106),Z7440,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z3059 121)⟩,⟨⟨Z577,(R Z4979 u14 14),Z577,Z577⟩,⟨(R u84 Z1428 84),Z6727,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2420,(R (R Z7766 u28 28) u116 116),Z2420,Z2420⟩,Z3422⟩,⟨⟨Z795,Z5304,Z795,Z795⟩,⟨Z1741,Z6858,Z1741,Z1741⟩,Z2668,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R Z5399 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,(R Z6883 u116 116),Z1797,Z1797⟩,(R Z2766 u125 125)⟩,⟨⟨(R u102 Z288 102),Z4602,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1058 93),(R (R Z5673 u48 48) u112 112),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1963 102),Z7195,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z2927 u116 116)⟩,⟨⟨Z472,(R Z4880 u45 45),Z472,Z472⟩,⟨Z1235,(R (R Z5851 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2213,(R Z7562 u116 116),Z2213,Z2213⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨(R (R (R Z624 u14 14) u29 29) u45 45),(R (R (R (R Z5029 u14 14) u45 45) u48 48) u112 112),(R (R (R Z624 u14 14) u29 29) u45 45),(R (R (R Z624 u14 14) u29 29) u45 45)⟩,⟨(R u95 (R u93 Z1583 93) 95),Z6760,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R u121 Z2535 121),(R Z7832 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R Z5446 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1823,(R Z6997 u28 28),Z1823,Z1823⟩,Z2826⟩,⟨⟨(R u71 Z324 71),(R (R Z4666 u48 48) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,Z5696,Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z7254 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z522,(R Z4925 u14 14),Z522,Z522⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5958,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2245 42),(R Z7645 u28 28),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u126 Z3305 126)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5050 u14 14),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6798,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2586 u54 54) u58 58),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4030,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5490 u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1840,Z7047,Z1840,Z1840⟩,Z2856⟩,⟨⟨(R u7 Z341 7),(R Z4749 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R (R Z5799 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2068 102),(R Z7290 u116 116),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u57 Z3031 57)⟩,⟨⟨Z551,(R Z4949 u14 14),Z551,Z551⟩,⟨(R u95 Z1378 95),Z6602,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2292 u106 106),(R (R Z7746 u28 28) u116 116),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3352⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5279,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1694 65),Z6833,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2639,Z3661⟩⟩,⟨⟨⟨Z189,Z4289,Z189,Z189⟩,⟨(R u84 Z1007 84),Z5619,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1894 u38 38),(R Z7126 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2877⟩,⟨⟨(R u1 Z398 1),Z4829,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R (R (R Z5822 u45 45) u48 48) u112 112),Z1210,Z1210⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z7451 u28 28) u116 116),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z584,(R Z4985 u14 14),Z584,Z584⟩,⟨Z1432,Z6733,Z1432,Z1432⟩,⟨Z2440,Z7799,Z2440,Z2440⟩,Z3428⟩,⟨⟨(R Z806 u112 112),Z5321,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1754,Z6863,Z1754,Z1754⟩,Z2674,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5355 u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1768,Z6868,Z1768,Z1768⟩,(R Z2689 u20 20)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4350,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5626 u45 45),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1905 102),Z7152,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4836,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R (R Z5840 u48 48) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R u42 Z2160 42) u58 58),Z7469,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,(R Z3118 u116 116)⟩,⟨⟨Z590,(R Z4996 u14 14),Z590,Z590⟩,⟨(R u84 Z1437 84),Z6743,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2448 u112 112),(R Z7813 u116 116),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,Z5405,Z882,Z882⟩,⟨Z1808,Z6913,Z1808,Z1808⟩,(R u126 Z2800 126)⟩,⟨⟨(R u102 Z293 102),(R (R (R Z4624 u45 45) u48 48) u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1076,(R Z5684 u45 45),Z1076,Z1076⟩,⟨(R (R u102 Z1976 102) u110 110),Z7211,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z488 u106 106),(R (R Z4887 u48 48) u112 112),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u121 Z1270 121),Z5857,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z7605,Z2230,Z2230⟩,Z3245⟩,⟨⟨Z632,(R (R (R Z5037 u14 14) u48 48) u112 112),Z632,Z632⟩,⟨(R u95 (R u93 Z1591 93) 95),Z6780,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R u121 Z2547 121),(R Z7851 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z5451,Z907,Z907⟩,⟨Z1828,Z7012,Z1828,Z1828⟩,Z2834⟩,⟨⟨(R u71 Z329 71),Z4683,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u94 94),Z5701,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),Z7269,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z535,(R Z4932 u14 14),Z535,Z535⟩,⟨Z1338,Z6014,Z1338,Z1338⟩,⟨(R u42 Z2256 42),(R Z7692 u28 28),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3321⟩,⟨⟨(R u7 Z710 7),Z5210,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1641 95),Z6810,(R u95 Z1641 95),(R u95 Z1641 95)⟩,Z2611,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4094 u14 14) u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),Z5495,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1855,Z7069,Z1855,Z1855⟩,Z2862⟩,⟨⟨(R u71 Z362 71),Z4778,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5806,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2083,(R Z7393 u116 116),Z2083,Z2083⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z569 u28 28),(R (R Z4958 u14 14) u45 45),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1421,Z6716,Z1421,Z1421⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7755 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3375⟩,⟨⟨Z775,(R (R Z5293 u48 48) u112 112),Z775,Z775⟩,⟨(R u65 Z1703 65),(R Z6843 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2660 u116 116),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),Z5361,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,Z6874,Z1787,Z1787⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z247,(R Z4483 u45 45),Z247,Z247⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5634 u48 48) u112 112),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1923,(R Z7161 u116 116),Z1923,Z1923⟩,Z2912⟩,⟨⟨Z436,Z4847,Z436,Z436⟩,⟨Z1223,(R (R Z5844 u48 48) u112 112),Z1223,Z1223⟩,⟨Z2198,(R Z7486 u116 116),Z2198,Z2198⟩,(R Z3123 u116 116)⟩,⟨⟨Z594,(R Z5000 u14 14),Z594,Z594⟩,⟨Z1443,Z6749,Z1443,Z1443⟩,⟨Z2507,Z7823,Z2507,Z2507⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z891 84),Z5416,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1816,(R Z6944 u116 116),Z1816,Z1816⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z316 7),(R (R Z4652 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,(R (R Z5689 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z7224,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z492 u106 106),Z4893,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u121 Z1277 121),Z5864,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,Z7615,Z2237,Z2237⟩,(R u95 Z3257 95)⟩,⟨⟨(R u93 Z644 93),(R (R (R Z5041 u14 14) u48 48) u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u95 Z1597 95),Z6785,(R u95 Z1597 95),(R u95 Z1597 95)⟩,Z2556,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3974 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,Z5475,Z915,Z915⟩,⟨Z1832,Z7021,Z1832,Z1832⟩,Z2839⟩,⟨⟨(R u71 Z333 71),(R Z4736 u14 14),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),Z5705,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z7275,Z2030,Z2030⟩,Z3018⟩,⟨⟨Z543,(R Z4937 u14 14),Z543,Z543⟩,⟨Z1355,Z6138,Z1355,Z1355⟩,⟨Z2276,Z7708,Z2276,Z2276⟩,Z3328⟩,⟨⟨(R u71 Z733 71),(R (R Z5240 u48 48) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u94 94),Z6814,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2620,Z3620⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4099 u14 14),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z969,Z5502,Z969,Z969⟩,⟨(R Z1865 u116 116),Z7079,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2866⟩,⟨⟨(R u71 Z366 71),(R (R Z4792 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z5810,Z1197,Z1197⟩,⟨(R u121 Z2125 121),Z7418,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3056 121)⟩,⟨⟨Z574,(R Z4962 u14 14),Z574,Z574⟩,⟨(R u84 Z1425 84),Z6724,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2347 u125 125),(R Z7763 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3388⟩,⟨⟨Z785,(R (R Z5297 u48 48) u112 112),Z785,Z785⟩,⟨(R u42 Z1720 42),(R Z6847 u28 28),(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R Z2664 u116 116),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z5394 u45 45),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1793,(R Z6879 u116 116),Z1793,Z1793⟩,Z2758⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4494,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1053,Z5639,Z1053,Z1053⟩,⟨(R u102 Z1957 102),(R Z7172 u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2924⟩,⟨⟨(R Z461 u14 14),Z4871,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1227 84),(R (R Z5848 u48 48) u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,(R (R Z7529 u28 28) u116 116),Z2207,Z2207⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z598,(R Z5023 u14 14),Z598,Z598⟩,⟨(R u95 (R u93 Z1580 93) 95),Z6756,(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R u57 Z2518 57),(R Z7828 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,Z5437,Z897,Z897⟩,⟨Z1820,Z6985,Z1820,Z1820⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z4658 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5693,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z7250 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2952 121)⟩,⟨⟨Z515,(R Z4921 u14 14),Z515,Z515⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5869,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2241,(R Z7630 u116 116),Z2241,Z2241⟩,(R u126 Z3294 126)⟩,⟨⟨Z683,(R Z5046 u14 14),Z683,Z683⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6789,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R (R Z2581 u54 54) u58 58),Z3566⟩⟩,⟨⟨⟨Z88,(R (R Z4022 u48 48) u112 112),Z88,Z88⟩,⟨Z935,(R (R (R Z5481 u45 45) u48 48) u112 112),Z935,Z935⟩,⟨Z1836,(R Z7043 u28 28),Z1836,Z1836⟩,Z2853⟩,⟨⟨(R u7 Z338 7),(R Z4745 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R (R Z5796 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2057 102),(R Z7285 u116 116),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u57 Z3022 57)⟩,⟨⟨Z547,(R Z4946 u14 14),Z547,Z547⟩,⟨(R u95 Z1368 95),(R Z6542 u28 28),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z7728 u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3339⟩,⟨⟨(R u71 Z742 71),Z5255,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),Z6823,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2634,Z3649⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4246,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1001 84),Z5593,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1870 u116 116),(R Z7105 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2873⟩,⟨⟨(R u71 Z370 71),Z4807,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1204 u20 20),(R (R (R Z5819 u45 45) u48 48) u112 112),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z7442 u116 116),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,(R u121 Z3060 121)⟩,⟨⟨Z581,(R Z4982 u14 14),Z581,Z581⟩,⟨(R u84 Z1429 84),Z6728,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R Z7768 u28 28) u116 116),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3424⟩,⟨⟨Z796,Z5315,Z796,Z796⟩,⟨(R u102 Z1744 102),Z6859,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2669,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R Z5400 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1799,Z6884,Z1799,Z1799⟩,(R Z2767 u125 125)⟩,⟨⟨(R u102 Z289 102),Z4614,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1060 93),Z5679,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R u102 Z1971 102) u110 110),Z7198,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z2928⟩,⟨⟨Z477,(R (R Z4883 u48 48) u112 112),Z477,Z477⟩,⟨(R u57 Z1239 57),(R (R Z5852 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,(R Z7590 u28 28),Z2217,Z2217⟩,(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,⟨⟨Z626,(R (R Z5030 u14 14) u45 45),Z626,Z626⟩,⟨(R u95 Z1584 95),Z6761,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u121 Z2538 121),(R Z7838 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),(R (R Z5447 u48 48) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1824,(R (R Z6999 u28 28) u116 116),Z1824,Z1824⟩,Z2827⟩,⟨⟨(R u71 Z325 71),(R (R Z4668 u48 48) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,Z5697,Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R (R Z7255 u28 28) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z523,(R Z4928 u14 14),Z523,Z523⟩,⟨Z1322,Z5962,Z1322,Z1322⟩,⟨(R u42 Z2246 42),(R Z7648 u28 28),(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R Z3315 u112 112)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5053 u14 14),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u95 Z1637 95),Z6799,(R u95 Z1637 95),(R u95 Z1637 95)⟩,Z2596,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4038,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5491 u48 48) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1845,Z7048,Z1845,Z1845⟩,Z2857⟩,⟨⟨(R u7 Z342 7),(R Z4750 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5800 u48 48) u112 112),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u102 Z2069 102),(R Z7292 u116 116),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u57 Z3032 57)⟩,⟨⟨Z553,(R Z4951 u14 14),Z553,Z553⟩,⟨(R u95 Z1379 95),Z6614,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2293 u112 112),(R Z7749 u28 28),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3353⟩,⟨⟨(R u71 Z749 71),Z5283,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z6835,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2655,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4291,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),Z5620,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1899 102),(R Z7133 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2878⟩,⟨⟨(R u65 Z415 65),(R (R Z4831 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R Z5825 u45 45),Z1212,Z1212⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z7452 u28 28),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z585,(R Z4987 u14 14),Z585,Z585⟩,⟨Z1433,Z6735,Z1433,Z1433⟩,⟨Z2441,(R Z7801 u116 116),Z2441,Z2441⟩,Z3430⟩,⟨⟨(R Z807 u112 112),Z5340,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u102 Z1757 102),Z6864,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2677,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R (R Z5356 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,Z6869,Z1770,Z1770⟩,Z2719⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4436,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5627 u45 45),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1908,Z7153,Z1908,Z1908⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4842 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),(R (R Z5841 u48 48) u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2189,(R Z7472 u116 116),Z2189,Z2189⟩,(R Z3119 u116 116)⟩,⟨⟨Z591,(R Z4997 u14 14),Z591,Z591⟩,⟨(R u84 Z1438 84),Z6744,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2450 u112 112),(R Z7817 u116 116),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),Z5407,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1813,Z6935,Z1813,Z1813⟩,(R u126 Z2803 126)⟩,⟨⟨Z294,(R (R Z4649 u48 48) u112 112),Z294,Z294⟩,⟨Z1077,(R Z5686 u45 45),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R Z7217 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z489 u106 106),(R (R Z4888 u48 48) u112 112),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u121 Z1271 121),Z5858,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,Z7607,Z2232,Z2232⟩,(R u95 Z3246 95)⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5038 u14 14) u48 48) u112 112),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u95 (R u93 Z1592 93) 95),Z6781,(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R u121 Z2548 121),(R Z7852 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3895,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z5452,Z908,Z908⟩,⟨Z1829,Z7016,Z1829,Z1829⟩,Z2836⟩,⟨⟨(R u71 Z330 71),Z4686,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u94 94),Z5702,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),(R Z7270 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z538,(R Z4933 u14 14),Z538,Z538⟩,⟨(R Z1339 u94 94),(R Z6022 u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u42 Z2257 42),(R Z7693 u28 28),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3323⟩,⟨⟨(R u7 Z714 7),Z5213,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1642 95),Z6811,(R u95 Z1642 95),(R u95 Z1642 95)⟩,(R Z2612 u116 116),Z3616⟩⟩,⟨⟨⟨Z141,(R (R (R Z4095 u14 14) u48 48) u112 112),Z141,Z141⟩,⟨(R u84 Z950 84),Z5496,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1857,(R Z7072 u28 28),Z1857,Z1857⟩,Z2863⟩,⟨⟨(R u71 Z363 71),Z4781,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5807,Z1182,Z1182⟩,⟨(R u57 (R u42 Z2086 42) 57),Z7407,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4959 u14 14) u48 48) u112 112),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1422 84),Z6718,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7757 u28 28) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3382⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5294 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u65 Z1704 65),(R Z6844 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2661 u116 116),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),Z5362,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,Z6875,Z1788,Z1788⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R Z268 u14 14),(R (R Z4485 u48 48) u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1023,(R (R Z5635 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u102 Z1951 102),(R Z7165 u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2913⟩,⟨⟨Z440,Z4848,Z440,Z440⟩,⟨Z1224,(R (R Z5845 u48 48) u112 112),Z1224,Z1224⟩,⟨Z2200,(R Z7488 u116 116),Z2200,Z2200⟩,(R u126 Z3200 126)⟩,⟨⟨Z595,(R Z5001 u14 14),Z595,Z595⟩,⟨(R u95 (R u93 Z1484 93) 95),Z6751,(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R u57 Z2509 57),Z7824,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z5431,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1817,(R Z6957 u116 116),Z1817,Z1817⟩,(R u126 (R u102 Z2812 102) 126)⟩,⟨⟨(R u7 Z317 7),(R (R Z4654 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5690 u48 48) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z7225 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z493,Z4895,Z493,Z493⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5866,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2238,(R Z7616 u116 116),Z2238,Z2238⟩,(R Z3258 u125 125)⟩,⟨⟨Z647,(R Z5042 u14 14),Z647,Z647⟩,⟨(R u95 Z1598 95),Z6786,(R u95 Z1598 95),(R u95 Z1598 95)⟩,Z2560,Z3550⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3976 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z5476,Z917,Z917⟩,⟨Z1833,(R Z7032 u116 116),Z1833,Z1833⟩,Z2840⟩,⟨⟨(R u7 Z335 7),(R Z4738 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5706,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u38 38),(R Z7276 u116 116),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u57 Z3019 57)⟩,⟨⟨Z544,(R Z4939 u14 14),Z544,Z544⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z6194 u28 28),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2277,(R Z7710 u116 116),Z2277,Z2277⟩,Z3333⟩,⟨⟨(R u71 Z736 71),(R Z5250 u45 45),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z6815,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2623,Z3642⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4102 u14 14),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z997 84),Z5589,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1867 u116 116),(R Z7080 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2868⟩,⟨⟨(R u71 Z367 71),Z4794,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1198,Z5815,Z1198,Z1198⟩,⟨(R u121 Z2126 121),Z7420,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3057 121)⟩,⟨⟨Z575,(R Z4963 u14 14),Z575,Z575⟩,⟨Z1426,Z6725,Z1426,Z1426⟩,⟨Z2401,(R (R Z7764 u28 28) u116 116),Z2401,Z2401⟩,Z3390⟩,⟨⟨Z787,Z5299,Z787,Z787⟩,⟨(R u42 Z1726 42),Z6856,(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2665,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R Z5397 u48 48) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,Z6880,Z1794,Z1794⟩,Z2761⟩,⟨⟨(R u102 Z286 102),(R (R Z4594 u48 48) u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1054 93),Z5640,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1960 102),Z7189,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R Z2925 u116 116)⟩,⟨⟨Z467,Z4875,Z467,Z467⟩,⟨Z1228,(R (R Z5849 u48 48) u112 112),Z1228,Z1228⟩,⟨Z2210,Z7541,Z2210,Z2210⟩,Z3211⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5024 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u95 (R u93 Z1581 93) 95),Z6757,(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R u57 Z2524 57),(R Z7830 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z899,Z5438,Z899,Z899⟩,⟨Z1821,(R Z6990 u116 116),Z1821,Z1821⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z4659 u48 48) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5694,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z7252 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z517,(R Z4922 u14 14),Z517,Z517⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5871,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2242,Z7631,Z2242,Z2242⟩,(R u126 Z3301 126)⟩,⟨⟨Z689,(R Z5047 u14 14),Z689,Z689⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6790,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,(R (R Z2582 u54 54) u58 58),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4024 u48 48) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5488 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1837,Z7045,Z1837,Z1837⟩,Z2854⟩,⟨⟨(R u7 Z339 7),(R Z4746 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5797 u48 48) u112 112),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u102 Z2059 102),Z7287,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u57 Z3029 57)⟩,⟨⟨Z548,(R Z4947 u14 14),Z548,Z548⟩,⟨(R u95 Z1373 95),(R Z6554 u28 28),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7741 u28 28),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3341⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5257,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1689 65),Z6831,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2635,Z3651⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4278,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1002 84),Z5594,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,(R Z7116 u116 116),Z1871,Z1871⟩,Z2875⟩,⟨⟨Z386,Z4810,Z386,Z386⟩,⟨(R Z1205 u20 20),(R (R (R Z5820 u45 45) u48 48) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u42 Z2138 42),(R Z7448 u28 28),(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3069⟩,⟨⟨Z582,(R (R Z4983 u14 14) u45 45),Z582,Z582⟩,⟨Z1430,(R Z6729 u116 116),Z1430,Z1430⟩,⟨Z2438,Z7797,Z2438,Z2438⟩,Z3425⟩,⟨⟨Z798,Z5318,Z798,Z798⟩,⟨(R u102 Z1750 102),(R Z6861 u116 116),(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2671,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R (R Z5401 u48 48) u112 112),Z859,Z859⟩,⟨Z1802,Z6894,Z1802,Z1802⟩,(R Z2769 u125 125)⟩,⟨⟨Z290,(R (R (R Z4621 u45 45) u48 48) u112 112),Z290,Z290⟩,⟨(R u93 Z1064 93),(R (R (R Z5680 u45 45) u48 48) u112 112),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R u102 Z1972 102) u110 110),Z7199,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R Z2929 u116 116)⟩,⟨⟨Z478,(R (R Z4884 u48 48) u112 112),Z478,Z478⟩,⟨(R u57 Z1245 57),Z5854,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2220,(R Z7593 u28 28),Z2220,Z2220⟩,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u93 Z628 93),(R (R Z5033 u14 14) u45 45),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u95 Z1585 95),(R Z6762 u116 116),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u121 Z2541 121),(R Z7844 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z5448,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1825,(R Z7000 u28 28),Z1825,Z1825⟩,Z2829⟩,⟨⟨(R u71 Z326 71),(R (R Z4670 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),Z5698,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),(R Z7256 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z526,(R (R Z4929 u14 14) u45 45),Z526,Z526⟩,⟨Z1328,(R Z5990 u28 28),Z1328,Z1328⟩,⟨Z2250,(R (R Z7650 u28 28) u116 116),Z2250,Z2250⟩,Z3317⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5055 u14 14),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u95 Z1638 95),Z6802,(R u95 Z1638 95),(R u95 Z1638 95)⟩,(R Z2607 u116 116),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z944 84),(R (R Z5492 u48 48) u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1846,Z7049,Z1846,Z1846⟩,Z2858⟩,⟨⟨(R u7 Z343 7),Z4775,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R (R Z5801 u48 48) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2072 102),Z7328,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u57 Z3033 57)⟩,⟨⟨Z555,(R Z4953 u14 14),Z555,Z555⟩,⟨(R u95 Z1384 95),Z6638,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z7750 u28 28),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3359⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R (R Z5285 u45 45) u48 48) u112 112),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1698 65),(R Z6837 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2656,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4306,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),Z5622,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1900 102),(R (R Z7135 u28 28) u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2885⟩,⟨⟨(R u65 Z418 65),Z4832,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),(R Z5829 u45 45),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z7461,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z586,(R Z4993 u14 14),Z586,Z586⟩,⟨(R u84 Z1434 84),(R Z6738 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2443,Z7802,Z2443,Z2443⟩,Z3437⟩,⟨⟨(R Z808 u112 112),Z5343,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1762 u106 106),Z6865,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2678,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30152 ok30152)
