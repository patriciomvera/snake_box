import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s19787 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080947480969527320) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 1080992560946430038) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16040845519) (lf 3309863)) (node (node (lf 6346382602072256233604) (lf 1026906483659030556) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 127555697967112) (lf 16040468655) (lf 16040468655)) (lf 123710025113761) (lf 3482023)) (node (node (lf 100066162565254) (lf 7084369478396991160372) (lf 100066162565254) (lf 100066162565254)) (node (lf 9150449853405433594008) (lf 738678305724858400) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 16175177957) (lf 900819990092513334)) (node (node (lf 35736342700049) (lf 8855446061760190873654) (lf 35736342700049) (lf 35736342700049)) (node (lf 98530627489893313900199942) (lf 127556101013566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2105533) (lf 15436144742))) (node (node (node (lf 2483101701) (lf 125354526933016) (lf 2483101701) (lf 2483101701)) (node (lf 15637881009) (lf 9150639026026098540640) (lf 15637881009) (lf 15637881009)) (lf 132506252353737) (lf 3211583)) (node (node (lf 1695919) (lf 8855464061865049227292) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 1044949471886704648) (lf 16174686383) (lf 16174686383)) (lf 15839592677) (lf 9060401163)) (node (node (lf 828750302635278472) (lf 8486403092794760036404) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058221) (lf 1071944679627096096) (lf 12685058221) (lf 12685058221)) (lf 132507192090799) (lf 12885426187)) (node (node (lf 7084274890716363292816) (lf 1035933474257289280) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 48933703852101) (lf 1071978769453793374) (lf 48933703852101) (lf 48933703852101)) (lf 3318163) (lf 8264843990133075312664))) (node (node (node (lf 1122439) (lf 8855211860285916020764) (lf 1122439) (lf 1122439)) (node (lf 11745452195) (lf 630578720528236552) (lf 11745452195) (lf 11745452195)) (lf 66526963769417) (lf 3293511)) (node (node (lf 14026940557) (lf 819749695953223724) (lf 14026940557) (lf 14026940557)) (node (lf 20669964338) (lf 7305631311597431685142) (lf 20669964338) (lf 20669964338)) (lf 130857387475110) (lf 774704900767711243)) (node (node (lf 103914654638221) (lf 125356405981236) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 101166210547750) (lf 175926223028256) (lf 175926223028256)) (lf 132507192074449) (lf 704523)) (node (node (lf 55528894341157) (lf 131954281152576) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175256455500754599946) (lf 111056580591684) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3293453) (lf 8264952076524132401176))) (node (node (node (lf 614411) (lf 8486322014807327686684) (lf 614411) (lf 614411)) (node (lf 6936768500368374268044) (lf 6272631650169745866760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15034212558) (lf 3514795)) (node (node (lf 1482909) (lf 1008900880974135340) (lf 1482909) (lf 1482909)) (node (lf 101167352037526) (lf 7305766419586253045782) (lf 101167352037526) (lf 101167352037526)) (lf 1630363545429098570) (lf 1008900883859898412)) (node (node (lf 12819112095) (lf 8633977046484216512566) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933327044768) (lf 93464394498090) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8121147447) (lf 15033171975)) (node (node (lf 15369281669) (lf 128656283091016) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 127557308186704) (lf 7449747535) (lf 7449747535)) (lf 3162395) (lf 8855301930079440338968)))) (node (node (node (node (lf 286739) (lf 1026904284635807768) (lf 286739) (lf 286739)) (node (lf 12416589991) (lf 1053965465221333082) (lf 12416589991) (lf 12416589991)) (lf 12396716465226540187664) (lf 3440941)) (node (node (lf 1187975) (lf 10469687324) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 891787497708224520) (lf 12819226791) (lf 12819226791)) (lf 123709957996704) (lf 3252619)) (node (node (lf 48929945346057) (lf 8486322028001467220020) (lf 48929945346057) (lf 48929945346057)) (node (lf 12752224426) (lf 792721501253402656) (lf 12752224426) (lf 12752224426)) (lf 15906676909) (lf 1026920779927552054)) (node (node (lf 87046201075363972919787536) (lf 8855464076158700388406) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127007486189767) (lf 130854232637508) (lf 127007486189767) (lf 127007486189767)) (lf 17249018081) (lf 15704580202))) (node (node (node (lf 4630814725) (lf 128653061865496) (lf 4630814725) (lf 4630814725)) (node (lf 1044936280432230564) (lf 8634112179761805312100) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 52232775720983) (lf 3350935)) (node (node (lf 2214731789) (lf 8855491083462813499420) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 1071984263790706696) (lf 106114751766673) (lf 106114751766673)) (lf 1892455) (lf 702645113813434392)) (node (node (lf 10404368998033136959498) (lf 98962087002164) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356211743) (lf 7674737337554715590692) (lf 35738356211743) (lf 35738356211743)) (lf 1080995317913796782) (lf 1008916274136809483)) (node (node (lf 8265006124671624741008) (lf 1026926274868363328) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 128107132035271) (lf 7674737351848366751806) (lf 128107132035271) (lf 128107132035271)) (lf 3514795) (lf 8855139800492854706200))) (node (node (node (lf 1122313) (lf 7379508363183486566428) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 675614715459846152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12691792317210438467608) (lf 3244363)) (node (node (lf 11879587985) (lf 8633895976193365557292) (lf 11879587985) (lf 11879587985)) (node (lf 12416622757) (lf 738672808166719510) (lf 12416622757) (lf 12416622757)) (lf 136904835915977) (lf 85770967400476)) (node (node (lf 2214846491) (lf 131953475846196) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421857) (lf 891803990382641190) (lf 106115691421857) (lf 106115691421857)) (lf 132506789224625) (lf 131948912263179)) (node (node (lf 10773348927598900822020) (lf 1026930672914841672) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906513099) (lf 15569977412) (lf 15906513099) (lf 15906513099)) (lf 3244303) (lf 7379517368183718068248))) (node (node (node (lf 1663115) (lf 864776896133988380) (lf 1663115) (lf 1663115)) (node (lf 8707709974640019669132) (lf 828753600028393480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 123160269275294) (lf 3539301)) (node (node (lf 30238247673875) (lf 1080958476085805100) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953526455) (lf 891795195497594902) (lf 12953526455) (lf 12953526455)) (lf 131407546245291) (lf 1053936877918584843)) (node (node (lf 14966579355) (lf 1008906378532274230) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 891809487940780080) (lf 5033746499) (lf 5033746499)) (lf 2039929) (lf 1053967664244621323)) (node (node (lf 8412526040113556504708) (lf 128649974726742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 130857453863000) (lf 6375989319) (lf 6375989319)) (lf 3440925) (lf 8265042148516679974936)))) (node (node (node (node (lf 1106053) (lf 10201284632) (lf 1106053) (lf 1106053)) (node (lf 15637880999) (lf 15435874394) (lf 15637880999) (lf 15637880999)) (lf 15101206735) (lf 3244337)) (node (node (lf 1302667) (lf 1116978477548650524) (lf 1302667) (lf 1302667)) (node (lf 35737416605713) (lf 999873890375729160) (lf 35737416605713) (lf 35737416605713)) (lf 6913040483) (lf 3449251)) (node (node (lf 10330573015638421454856) (lf 864790090273521716) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12752076954) (lf 127555698163744) (lf 12752076954) (lf 12752076954)) (lf 62129856929871) (lf 12214255623)) (node (node (lf 106113677893785) (lf 126456051843126) (lf 106113677893785) (lf 106113677893785)) (node (lf 126457663250566) (lf 127556637884486) (lf 126457663250566) (lf 126457663250566)) (lf 17248821441) (lf 16644104312))) (node (node (node (lf 1155205) (lf 6715389547731715719196) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 131956697071716) (lf 1400875) (lf 1400875)) (lf 12618104419557713690646) (lf 3522881)) (node (node (lf 3288473609) (lf 6715425585324827770924) (lf 3288473609) (lf 3288473609)) (node (lf 8855301943827497320592) (lf 891789696731480076) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13208400242012121219142) (lf 900803497418096664)) (node (node (lf 18143888236557) (lf 12080300084) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575599) (lf 1071984265669754916) (lf 12953575599) (lf 12953575599)) (lf 1076488969238724782) (lf 1080973870792310856)) (node (node (lf 2885984291) (lf 8412724209487914467392) (lf 2885984291) (lf 2885984291)) (node (lf 127557309112518) (lf 999903577189843006) (lf 127557309112518) (lf 127557309112518)) (lf 3227913) (lf 774702704831594520))) (node (node (node (lf 9740205138888510980100) (lf 8486313007608072929308) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 1044917586049024008) (lf 26941055082509) (lf 26941055082509)) (lf 6107521051) (lf 3342673)) (node (node (lf 3422740499) (lf 864785692227010604) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 1044926383081701398) (lf 34638307581975) (lf 34638307581975)) (lf 16175145189) (lf 810742499986800684)) (node (node (lf 2080595991) (lf 864791190053584950) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 8191246172719034187814) (lf 141300197744801) (lf 141300197744801)) (lf 9445818464106941382832) (lf 737291)) (node (node (lf 99517413499043) (lf 13422477384) (lf 99517413499043) (lf 99517413499043)) (node (lf 13960298636) (lf 8191291226307494019142) (lf 13960298636) (lf 13960298636)) (lf 3162391) (lf 8412535036313332006936))) (node (node (node (lf 9887652990688889487364) (lf 8486367050803601473564) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 792708305771692040) (lf 4228259887) (lf 4228259887)) (lf 53332690018337) (lf 3441003)) (node (node (lf 47832447000599) (lf 8634085127377715462188) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622839) (lf 8191291199919214952470) (lf 16711622839) (lf 16711622839)) (lf 130857723322538) (lf 11543085067)) (node (node (lf 8191210140627843104918) (lf 1080963973643943990) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459221259681833026) (lf 8191246178216592326704) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 25233924184) (lf 1117018060974129252)) (node (node (lf 10847144907794593103878) (lf 1117015860944044118) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14027448519) (lf 3326241) (lf 8855337958876459368472)))) (node (node (node (node (lf 1335435) (lf 9150593950447406153752) (lf 1335435) (lf 1335435)) (node (lf 12416491657) (lf 8486529217773582450784) (lf 12416491657) (lf 12416491657)) (lf 14027399313) (lf 3424565)) (node (node (lf 1433735) (lf 9150593952646429409308) (lf 1433735) (lf 1433735)) (node (lf 11216124826914795126800) (lf 8191246156226359771144) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1876069) (lf 3187075)) (node (node (lf 12416393367) (lf 105565196386356) (lf 12416393367) (lf 12416393367)) (node (lf 1548445) (lf 1044943975939096608) (lf 1548445) (lf 1548445)) (lf 13503521126143398363182) (lf 105562176667712)) (node (node (lf 123708011454621) (lf 136351656640566) (lf 123708011454621) (lf 123708011454621)) (node (lf 40136939708425) (lf 122058139484248) (lf 40136939708425) (lf 40136939708425)) (lf 3219847) (lf 6715317487938654404632))) (node (node (node (lf 73735) (lf 8264916049926136627228) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 136355548954736) (lf 129204361732267) (lf 129204361732267)) (lf 53332287348761) (lf 3227973)) (node (node (lf 5436219409) (lf 8855247897879028072492) (lf 5436219409) (lf 5436219409)) (node (lf 3691405347) (lf 999876089399148556) (lf 3691405347) (lf 3691405347)) (lf 130857454854342) (lf 1080947482513244184)) (node (node (lf 88521223397517) (lf 12080332852) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144030826654) (lf 101166210383910) (lf 864796144030826654) (lf 864796144030826654)) (lf 202317723713584) (lf 126452897726550)) (node (node (lf 11476983971) (lf 125357211287616) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249747592) (lf 108857557303364) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3178765) (lf 6715425574329711493144))) (node (node (node (lf 1138699) (lf 7379517370382741323804) (lf 1138699) (lf 1138699)) (node (lf 1351106279510409228) (lf 7305631303900850290696) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 794653) (lf 3342681)) (node (node (lf 1253509) (lf 8265042159511796252716) (lf 1253509) (lf 1253509)) (node (lf 105015642742935) (lf 891813891356016662) (lf 105015642742935) (lf 105015642742935)) (lf 16175145161) (lf 819749693805658123)) (node (node (lf 6375596055) (lf 8633941017687197483062) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 1071947978161979430) (lf 141300197630113) (lf 141300197630113)) (lf 811059) (lf 1035951068658057312)) (node (node (lf 11611185285) (lf 9150593976835685220424) (lf 11611185285) (lf 11611185285)) (node (lf 1695823) (lf 1071965570348023878) (lf 1695823) (lf 1695823)) (lf 3293463) (lf 864774697110732824))) (node (node (node (lf 11611021453) (lf 900805693153017884) (lf 11611021453) (lf 11611021453)) (node (lf 7449468967) (lf 891813890416492552) (lf 7449468967) (lf 7449468967)) (lf 6510223393) (lf 3342703)) (node (node (lf 100615985504407) (lf 126455380754476) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622837) (lf 828753601236353050) (lf 16711622837) (lf 16711622837)) (lf 16175177963) (lf 1080962874132037643)) (node (node (lf 18143888220177) (lf 1080963973643976758) (lf 18143888220177) (lf 18143888220177)) (node (lf 56629748359235) (lf 1071984266475061296) (lf 56629748359235) (lf 56629748359235)) (lf 17181909176) (lf 15301959780)) (node (node (lf 15503515811) (lf 15301640278) (lf 15503515811) (lf 15503515811)) (lf 14966972619) (lf 3162407) (lf 1008889885857857560))))) (node (node (node (node (node (lf 155653) (lf 1116976278525362200) (lf 155653) (lf 155653)) (node (lf 11879637157) (lf 15704342614) (lf 11879637157) (lf 11879637157)) (lf 1712209) (lf 3162411)) (node (node (lf 647199) (lf 1035913683047989276) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1071957875511640072) (lf 11745452199) (lf 11745452199)) (lf 141302345490593) (lf 3539313)) (node (node (lf 1253401) (lf 819754093999734836) (lf 1253401) (lf 1253401)) (node (lf 12819341483) (lf 828753601639006240) (lf 12819341483) (lf 12819341483)) (lf 1974509) (lf 100064618528822)) (node (node (lf 53330676293657) (lf 123157516910646) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 108863999754308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941693) (lf 15435874315))) (node (node (node (lf 4630585349) (lf 8634112137980363456536) (lf 4630585349) (lf 4630585349)) (node (lf 15637815433) (lf 128657893703776) (lf 15637815433) (lf 15637815433)) (lf 132506252353681) (lf 3244351)) (node (node (lf 7600842271574581133446) (lf 125354795368476) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 999873890375893000) (lf 12953460909) (lf 12953460909)) (lf 129757943210148) (lf 123154362793995)) (node (node (lf 1269787) (lf 8855337974269622157364) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 828753601907441700) (lf 12684992669) (lf 12684992669)) (lf 131407411994831) (lf 109960223178824)) (node (node (lf 8264866511433774596240) (lf 1080969471202082880) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 44535120437257) (lf 130857454469230) (lf 44535120437257) (lf 44535120437257)) (lf 3350935) (lf 8412417942723020161048))) (node (node (node (lf 1237127) (lf 94568469331996) (lf 1237127) (lf 1237127)) (node (lf 129204361715875) (lf 6051207670890045292552) (lf 129204361715875) (lf 129204361715875)) (lf 53332287234073) (lf 3342663)) (node (node (lf 10805715081) (lf 8264961094718503436332) (lf 10805715081) (lf 10805715081)) (node (lf 169328347856932) (lf 720658409657204758) (lf 169328347856932) (lf 169328347856932)) (lf 15638257893) (lf 810733703893778460)) (node (node (lf 12684861581) (lf 8855473082258443518004) (lf 12684861581) (lf 12684861581)) (node (lf 175926222913568) (lf 999900283486847014) (lf 175926222913568) (lf 175926222913568)) (lf 141303419363537) (lf 1138774)) (node (node (lf 55528894275589) (lf 136352327729216) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175328513094792527882) (lf 114355115524164) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3326221) (lf 8486313005409049673752))) (node (node (node (lf 1155211) (lf 8633895967397272535068) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486564) (lf 738665110243147784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 123160269275294) (lf 3391845)) (node (node (lf 1482885) (lf 1026915279752052780) (lf 1482885) (lf 1482885)) (node (lf 104465886920854) (lf 891795194289618966) (lf 104465886920854) (lf 104465886920854)) (lf 1630363545429098538) (lf 1026915279751708683)) (node (node (lf 14966595743) (lf 8855337975369133785142) (lf 14966595743) (lf 14966595743)) (node (lf 9445602263833815416992) (lf 891806190613872682) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7986798679) (lf 15033491552)) (node (node (lf 125906229502117) (lf 131954818023496) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302214727) (lf 1071971067906162768) (lf 5302214727) (lf 5302214727)) (lf 3195163) (lf 105563317338136)))) (node (node (node (node (lf 548883) (lf 1035911484024766488) (lf 548883) (lf 548883)) (node (lf 11879637129) (lf 1117015860944044122) (lf 11879637129) (lf 11879637129)) (lf 12396716473473078771728) (lf 3457325)) (node (node (lf 1302673) (lf 1026906483659063324) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 909801896486141960) (lf 16040583343) (lf 16040583343)) (lf 140752589668512) (lf 3375481)) (node (node (lf 48930482233353) (lf 8855256909476329340980) (lf 48930482233353) (lf 48930482233353)) (node (lf 12752224410) (lf 891813892027105312) (lf 12752224410) (lf 12752224410)) (lf 1941677) (lf 1053942375476805643)) (node (node (lf 106113677910173) (lf 125356540198966) (lf 106113677910173) (lf 106113677910173)) (node (lf 113263121064070) (lf 936857586492899398) (lf 113263121064070) (lf 113263121064070)) (lf 17249018049) (lf 15704342539))) (node (node (node (lf 9463472261) (lf 131951596797976) (lf 9463472261) (lf 9463472261)) (node (lf 1044931881714614408) (lf 8855473108646722584676) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 48934106488855) (lf 3408193)) (node (node (lf 3288473613) (lf 128653330300956) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 828744804203675660) (lf 12953460881) (lf 12953460881)) (lf 56631493189671) (lf 774702707851493400)) (node (node (lf 10671595675) (lf 1008905279020646452) (lf 10671595675) (lf 10671595675)) (node (lf 11732417495893667069982) (lf 891802892078989348) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 8855513644349823500462) (lf 1026930675263766600)) (node (node (lf 8265006124671490523280) (lf 1035933474257322048) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 114912455614601) (lf 891817185730150462) (lf 114912455614601) (lf 114912455614601)) (lf 3547567) (lf 85772107743256))) (node (node (node (lf 40133852209157) (lf 810733700605444124) (lf 40133852209157) (lf 40133852209157)) (node (lf 1417261) (lf 7305586267904576503816) (lf 1417261) (lf 1417261)) (lf 12691900403601495359512) (lf 3178833)) (node (node (lf 14027071633) (lf 8855256905078282829868) (lf 14027071633) (lf 14027071633)) (node (lf 103366442524836) (lf 828753600967917590) (lf 103366442524836) (lf 103366442524836)) (lf 16712016103) (lf 1026906483658555403)) (node (node (lf 2214846487) (lf 136351522422836) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 91265371242534) (lf 106115691389089) (lf 106115691389089)) (lf 9445818464107210014928) (lf 136348502523994)) (node (node (lf 11611185315) (lf 1053952271081717832) (lf 11611185315) (lf 11611185315)) (node (lf 14027415693) (lf 130857453862980) (lf 14027415693) (lf 14027415693)) (lf 3260687) (lf 819738700836945944))) (node (node (node (lf 1155085) (lf 864776896402423836) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 747672309497905160) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14966964382) (lf 3359079)) (node (node (lf 47830433718291) (lf 11543429164) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115288719513) (lf 8191246163922941165590) (lf 106115288719513) (lf 106115288719513)) (lf 130307900137643) (lf 1116987274648551468)) (node (node (lf 12819095703) (lf 1026920777310191670) (lf 12819095703) (lf 12819095703)) (node (lf 6644359235) (lf 96762929381424) (lf 6644359235) (lf 6644359235)) (lf 206716307161176) (lf 1080989263955099748)) (node (node (lf 1368103) (lf 131948912263254) (lf 1368103) (lf 1368103)) (lf 7449731143) (lf 3178785) (lf 8412616101106624823320)))) (node (node (node (node (lf 1138821) (lf 8412724187497681911832) (lf 1138821) (lf 1138821)) (node (lf 15637733513) (lf 15704342618) (lf 15637733513) (lf 15637733513)) (lf 16174948559) (lf 3309873)) (node (node (lf 1433739) (lf 10469720092) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 127552476184584) (lf 62126769446957) (lf 62126769446957)) (lf 7181475939) (lf 3473785)) (node (node (lf 1261056276323049480) (lf 8265006135112823734324) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 1581245) (lf 891800691847757856) (lf 1581245) (lf 1581245)) (lf 62129856897071) (lf 12214919222)) (node (node (lf 123705863938201) (lf 8855491097756464660534) (lf 123705863938201) (lf 123705863938201)) (node (lf 1646665) (lf 111063023157322) (lf 1646665) (lf 1646665)) (lf 1157561459784024256) (lf 16643981323))) (node (node (node (lf 11074117765) (lf 7379472334386467536924) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 136354743648356) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 103367511432038939215052822) (lf 3547567)) (node (node (lf 5435957257) (lf 7379508371979579588652) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 76971720081420) (lf 3691421747) (lf 3691421747)) (lf 13208400242012121219110) (lf 83571944112152)) (node (node (lf 2214830093) (lf 1008905279020679220) (lf 2214830093) (lf 2214830093)) (node (lf 12953575583) (lf 828755801064947750) (lf 12953575583) (lf 12953575583)) (lf 1974385) (lf 1117002667811340360)) (node (node (lf 2886000675) (lf 8634085138372831739968) (lf 2886000675) (lf 2886000675)) (node (lf 114362699792520) (lf 1071984267414585406) (lf 114362699792520) (lf 114362699792520)) (lf 3260681) (lf 8264916047727113371672))) (node (node (node (lf 13490069641) (lf 8855247889082935050268) (lf 13490069641) (lf 13490069641)) (node (lf 1351106279510458404) (lf 6051252706886319079432) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 52232909840411) (lf 3359063)) (node (node (lf 10537345157) (lf 105564659515436) (lf 10537345157) (lf 10537345157)) (node (lf 65424633159703) (lf 792716003695263766) (lf 65424633159703) (lf 65424633159703)) (lf 16712016101) (lf 810742494416699403)) (node (node (lf 4228112411) (lf 8265006136212335362102) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171377) (lf 936839987864404006) (lf 106115557171377) (lf 106115557171377)) (lf 9445818463007429755056) (lf 1138778)) (node (node (lf 125905692565667) (lf 1053952271081750600) (lf 125905692565667) (lf 125905692565667)) (node (lf 129756332376204) (lf 1044949476047454278) (lf 129756332376204) (lf 129756332376204)) (lf 3211543) (lf 8486322012608304431128))) (node (node (node (lf 9887652997286160605194) (lf 8633941003393546321948) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7449485359) (lf 7305703361494888349704) (lf 7449485359) (lf 7449485359)) (lf 53332689952801) (lf 3457387)) (node (node (lf 84022336846697872777953286) (lf 123156845821996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 999881586957287446) (lf 136901614297241) (lf 136901614297241)) (lf 1071986469458493610) (lf 900818890580885556)) (node (node (lf 1318945) (lf 12214517814) (lf 1318945) (lf 1318945)) (node (lf 1459205866317692932) (lf 936845485422542896) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 141303956185273) (lf 15301640199)) (node (node (lf 10847144912192639614982) (lf 15033172054) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14966989007) (lf 3195173) (lf 9150485864056349065240)))) (node (node (node (node (lf 89069703970948) (lf 123155503644696) (lf 89069703970948) (lf 89069703970948)) (node (lf 15637880997) (lf 8634103170363527299168) (lf 15637880997) (lf 15637880997)) (lf 16175079633) (lf 3473717)) (node (node (lf 1695879) (lf 123155772080156) (lf 1695879) (lf 1695879)) (node (lf 11216124835161333678096) (lf 1044943974328483848) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 55531981545509) (lf 3219847)) (node (node (lf 10805780617) (lf 900818887292551220) (lf 10805780617) (lf 10805780617)) (node (lf 12953559221) (lf 936836689329520672) (lf 12953559221) (lf 12953559221)) (lf 13503516619794991923246) (lf 1026926277485690944)) (node (node (lf 106113677861009) (lf 109964048269376) (lf 106113677861009) (lf 106113677861009)) (node (lf 48933703852103) (lf 15570763864) (lf 48933703852103) (lf 48933703852103)) (lf 3227907) (lf 7084252369413516525592))) (node (node (node (lf 188423) (lf 8412490002516081475612) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 5903588682303826657288) (lf 11611234467) (lf 11611234467)) (lf 66526426882121) (lf 3162439)) (node (node (lf 9731940489) (lf 98967589650476) (lf 9731940489) (lf 9731940489)) (node (lf 3691405331) (lf 1071984264059142156) (lf 3691405331) (lf 3691405331)) (lf 130857454854310) (lf 1116976279532273688)) (node (node (lf 10537361549) (lf 8412724202890844700724) (lf 10537361549) (lf 10537361549)) (node (lf 1581121) (lf 891813892429758502) (lf 1581121) (lf 1581121)) (lf 202317723467824) (lf 131950455947350)) (node (node (lf 93469629776035) (lf 8634112159970596012096) (lf 93469629776035) (lf 93469629776035)) (node (lf 127557309112456) (lf 999907975236206660) (lf 127557309112456) (lf 127557309112456)) (lf 3195149) (lf 7379508360984463310872))) (node (node (node (lf 106507) (lf 819740899860201500) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 7674566185375712411656) (lf 97318390292621) (lf 97318390292621)) (lf 1826911) (lf 3211615)) (node (node (lf 1482905) (lf 8633977040986658373676) (lf 1482905) (lf 1482905)) (node (lf 855785096552431766) (lf 101165136805910) (lf 855785096552431766) (lf 855785096552431766)) (lf 16712016073) (lf 900814492534374444)) (node (node (lf 6375858207) (lf 8855301946572114755638) (lf 6375858207) (lf 6375858207)) (node (lf 7121298999747529801888) (lf 1071984265803972646) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 203417570787378) (lf 1053965465221333003)) (node (node (lf 15369347237) (lf 123158724870216) (lf 15369347237) (lf 15369347237)) (node (lf 5436465227) (lf 1044957172628963398) (lf 5436465227) (lf 5436465227)) (lf 3326231) (lf 864774697379168280))) (node (node (node (lf 10537246853) (lf 8412616103305648078876) (lf 10537246853) (lf 10537246853)) (node (lf 7449600047) (lf 936849886690279432) (lf 7449600047) (lf 7449600047)) (lf 53332287299617) (lf 3408241)) (node (node (lf 86871620378758) (lf 128654404042796) (lf 86871620378758) (lf 86871620378758)) (node (lf 12953526425) (lf 101165405241370) (lf 12953526425) (lf 12953526425)) (lf 15906726117) (lf 1116991672695062580)) (node (node (lf 35736342732825) (lf 12214550582) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630151028807) (lf 891817192172601406) (lf 56630151028807) (lf 56630151028807)) (lf 16712007864) (lf 1053968765702455398)) (node (node (lf 15503581351) (lf 1053968763756265558) (lf 15503581351) (lf 15503581351)) (lf 16040714443) (lf 3211559) (lf 1026904284635775000))))) (node (node (node (node (node (lf 286725) (lf 10201251864) (lf 286725) (lf 286725)) (node (lf 12416508069) (lf 16107044950) (lf 12416508069) (lf 12416508069)) (lf 62127843434569) (lf 3195179)) (node (node (lf 81605370723245044590002182) (lf 1053928081825906716) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 7305766411889671651336) (lf 12819226795) (lf 12819226795)) (lf 141302345375905) (lf 3359091)) (node (node (lf 18143619768329) (lf 8264961099116549947444) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819341467) (lf 7674593220167616217120) (lf 12819341467) (lf 12819341467)) (lf 16175177901) (lf 100061329932299)) (node (node (lf 87045020344130017658339344) (lf 8486529194683838267446) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768226848774) (lf 12348751940) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 17181802684) (lf 1080992560946429963))) (node (node (node (lf 2483134469) (lf 8855473066865280729112) (lf 2483134469) (lf 2483134469)) (node (lf 15637880969) (lf 131956428636256) (lf 15637880969) (lf 15637880969)) (lf 8855446076609906933904) (lf 3277119)) (node (node (lf 1187857) (lf 8634112140179386712092) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 127552476348424) (lf 11879686289) (lf 11879686289)) (lf 15839568036) (lf 136348502523915)) (node (node (lf 10404098780955983101962) (lf 9150485879449511854132) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1564735) (lf 747687704002871332) (lf 1564735) (lf 1564735)) (lf 131407411994799) (lf 1008916274136809479)) (node (node (lf 8265006124671624773784) (lf 12885606464) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 48933166948361) (lf 891817184522174526) (lf 48933166948361) (lf 48933166948361)) (lf 3449251) (lf 8486204919017992585240))) (node (node (node (lf 1368199) (lf 6715425576528734748700) (lf 1368199) (lf 1368199)) (node (lf 15772016811) (lf 6493929528659879837704) (lf 15772016811) (lf 15772016811)) (lf 66526963769369) (lf 3162443)) (node (node (lf 11879456905) (lf 8412535047308448284716) (lf 11879456905) (lf 11879456905)) (node (lf 20669964324) (lf 8191075027137100775446) (lf 20669964324) (lf 20669964324)) (lf 136905372803303) (lf 819740903148535836)) (node (node (lf 846764701413228684) (lf 126455917625396) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421881) (lf 127555698212902) (lf 106115691421881) (lf 106115691421881)) (lf 132507057856721) (lf 125351037190155)) (node (node (lf 10773132750418740527108) (lf 109957203279944) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15772278987) (lf 127557308121156) (lf 15772278987) (lf 15772278987)) (lf 3162383) (lf 8855247886883911794712))) (node (node (node (lf 1269899) (lf 8855256896282189807644) (lf 1269899) (lf 1269899)) (node (lf 8707655931444491223180) (lf 7305649318299359805448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15034212510) (lf 3424613)) (node (node (lf 98966516727940) (lf 1035922479141011500) (lf 98966516727940) (lf 98966516727940)) (node (lf 106115288719541) (lf 82469278220310) (lf 106115288719541) (lf 106115288719541)) (lf 1630363545428901930) (lf 1026915282369413164)) (node (node (lf 10671579287) (lf 109963377180726) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 101166881636400) (lf 4765294659) (lf 4765294659)) (lf 7986798647) (lf 15033171979)) (node (node (lf 125905692565637) (lf 136352864600136) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 127558247759960) (lf 6375989323) (lf 6375989323)) (lf 3244315) (lf 900803494129762328)))) (node (node (node (node (lf 548899) (lf 1053925882802683928) (lf 548899) (lf 548899)) (node (lf 15637815463) (lf 15033172058) (lf 15637815463) (lf 15637815463)) (lf 101553901350691461298454544) (lf 3178801)) (node (node (lf 1433745) (lf 1053928081825939484) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 936823494653018120) (lf 1450033) (lf 1450033)) (lf 1153045214564843680) (lf 3408249)) (node (node (lf 1261056276323049494) (lf 100067638165556) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 104466222497946) (lf 101165807894560) (lf 104466222497946) (lf 104466222497946)) (lf 1957999) (lf 1080963973643681803)) (node (node (lf 123705863954589) (lf 8634112154473037873206) (lf 123705863954589) (lf 123705863954589)) (node (lf 126457260597382) (lf 108863999901766) (lf 126457260597382) (lf 126457260597382)) (lf 17248952545) (lf 1117024658043895920))) (node (node (node (lf 1122437) (lf 136349643374616) (lf 1122437) (lf 1122437)) (node (lf 1044936280432230536) (lf 126459138850916) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 52232641372183) (lf 3440961)) (node (node (lf 5435957261) (lf 131951865233436) (lf 5435957261) (lf 5435957261)) (node (lf 16174817457) (lf 828753600296828940) (lf 16174817457) (lf 16174817457)) (lf 61029808136231) (lf 819738704125280280)) (node (node (lf 86871888846986) (lf 1035926877187522612) (lf 86871888846986) (lf 86871888846986)) (node (lf 1432179319744348190) (lf 936838888352776228) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 1080995317913600174) (lf 1035937874518523976)) (node (node (lf 1335331) (lf 1053947873035239488) (lf 1335331) (lf 1335331)) (node (lf 128106595147913) (lf 8191246185913173721150) (lf 128106595147913) (lf 128106595147913)) (lf 3178761) (lf 6715389545532692463640))) (node (node (node (lf 9739988966106397196292) (lf 810733700873879580) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 675614716802023432) (lf 26941055131685) (lf 26941055131685)) (lf 6376087627) (lf 3211601)) (node (node (lf 14027202705) (lf 100067101294636) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 7305658333195195957270) (lf 1499191) (lf 1499191)) (lf 15638257865) (lf 1116978478555529244)) (node (node (lf 4228128799) (lf 7379562420672666271798) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 7674737338654227218470) (lf 106115691323553) (lf 106115691323553)) (lf 8892402629997261095088) (lf 737287)) (node (node (lf 12148056227) (lf 1080973869248593992) (lf 12148056227) (lf 12148056227)) (node (lf 15906513037) (lf 909835982286176326) (lf 15906513037) (lf 15906513037)) (lf 3293455) (lf 819738701105381400))) (node (node (node (lf 80999653353768227677749252) (lf 8265006121918684200988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 7305658325498614562824) (lf 3288719403) (lf 3288719403)) (lf 1843297) (lf 3457383)) (node (node (lf 30238650343447) (lf 1008900880974168108) (lf 30238650343447) (lf 30238650343447)) (node (lf 136902151184567) (lf 1044943975268007958) (lf 136902151184567) (lf 136902151184567)) (lf 131407411765419) (lf 11543085063)) (node (node (lf 14966579351) (lf 1035927976699150390) (lf 14966579351) (lf 14966579351)) (node (lf 55530236715075) (lf 7674737344151785357360) (lf 55530236715075) (lf 55530236715075)) (lf 25233924214) (lf 1080989262411497483)) (node (node (lf 56628540203047) (lf 737366) (lf 56628540203047) (lf 56628540203047)) (lf 7449862223) (lf 3244321) (lf 8486403077401597247512)))) (node (node (node (node (lf 1335429) (lf 8634085116382599184408) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 16107044954) (lf 12416589989) (lf 12416589989)) (lf 15101206729) (lf 3375413)) (node (node (lf 1695883) (lf 8412724189696705167388) (lf 1695883) (lf 1695883)) (node (lf 62126769446929) (lf 7674737322161552801800) (lf 62126769446929) (lf 62126769446929)) (lf 6778806339) (lf 3506553)) (node (node (lf 10805780631) (lf 8486367063997741006900) (lf 10805780631) (lf 10805780631)) (node (lf 1548469) (lf 87966836359200) (lf 1548469) (lf 1548469)) (lf 61030076833871) (lf 12214255627)) (node (node (lf 106113677893777) (lf 128655075131446) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453701) (lf 114361558040656) (lf 44535120453701) (lf 44535120453701)) (lf 3187075) (lf 6346382606463792283672))) (node (node (node (lf 1351813) (lf 774704903586414620) (lf 1351813) (lf 1351813)) (node (lf 10994736874783047434250) (lf 136354877866086) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 53332287348809) (lf 3178821)) (node (node (lf 3288604689) (lf 810742496698466348) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 891789697939456012) (lf 3557187619) (lf 3557187619)) (lf 13208400238163494748198) (lf 1008889888475185176)) (node (node (lf 1279039888305635340) (lf 1026919677798596660) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819292335) (lf 828759099599880230) (lf 12819292335) (lf 12819292335)) (lf 62129856716849) (lf 13422878792)) (node (node (lf 3422871587) (lf 123158187999296) (lf 3422871587) (lf 3422871587)) (node (lf 1044949476249747592) (lf 909835981346619460) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3293449) (lf 8412490000317058220056))) (node (node (node (lf 13490135177) (lf 98966515908636) (lf 13490135177) (lf 13490135177)) (node (lf 1351106279510458380) (lf 828750301493461000) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 794715) (lf 3178841)) (node (node (lf 12147990681) (lf 900814489246040108) (lf 12147990681) (lf 12147990681)) (node (lf 11437512784544503578646) (lf 855785094336987158) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15638241481) (lf 819749693805658119)) (node (node (lf 6375596059) (lf 8412580088802280210486) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 999890383050309670) (lf 141300197695665) (lf 141300197695665)) (lf 974947) (lf 1026943867054456843)) (node (node (lf 125906229436579) (lf 1117002666804461640) (lf 125906229436579) (lf 125906229436579)) (node (lf 15839346828) (lf 999907975236354118) (lf 15839346828) (lf 15839346828)) (lf 3227927) (lf 8633895965198249279512))) (node (node (node (lf 95118293082253) (lf 8855301932278463594524) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 792708307113869320) (lf 4228243499) (lf 4228243499)) (lf 6510288977) (lf 3285391)) (node (node (lf 84023517438318590189256710) (lf 8486529189186280128556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526453) (lf 127553415872534) (lf 12953526453) (lf 12953526453)) (lf 129758144315562) (lf 98965106901044)) (node (node (lf 18144022470681) (lf 1026920777310224438) (lf 18144022470681) (lf 18144022470681)) (node (lf 11953940559313576148996) (lf 999895880608448560) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 17181909224) (lf 15301927012)) (node (node (lf 11745419427) (lf 1035953265466703958) (lf 11745419427) (lf 11745419427)) (lf 16040730831) (lf 3227941) (lf 109961363914776)))) (node (node (node (node (lf 1089541) (lf 8486529178191163850776) (lf 1089541) (lf 1089541)) (node (lf 15637717129) (lf 125359358771296) (lf 15637717129) (lf 15637717129)) (lf 15101206673) (lf 3522869)) (node (node (lf 1433759) (lf 8486529180390187106332) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 909801897425715208) (lf 11879702701) (lf 11879702701)) (lf 195719848542276) (lf 3416479)) (node (node (lf 12416458905) (lf 900818887560986676) (lf 12416458905) (lf 12416458905)) (node (lf 12953559213) (lf 999887084515426336) (lf 12953559213) (lf 12953559213)) (lf 132507192090855) (lf 1116998269764829248)) (node (node (lf 123705863905425) (lf 105559156768832) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120453641) (lf 130854232637528) (lf 44535120453641) (lf 44535120453641)) (lf 3252619) (lf 7379400274593406222360))) (node (node (node (lf 319495) (lf 8486276978811053899804) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 630578719186059272) (lf 129204227498147) (lf 129204227498147)) (lf 48934106505241) (lf 3227975)) (node (node (lf 10805715085) (lf 7084369473998944649260) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 6051252714582900473878) (lf 1482805) (lf 1482805)) (lf 127558852591782) (lf 10201653272)) (node (node (lf 10805813389) (lf 123157382692916) (lf 10805813389) (lf 10805813389)) (node (lf 35738356162593) (lf 909828290939273254) (lf 35738356162593) (lf 35738356162593)) (lf 132507192107241) (lf 136348502523990)) (node (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 127556636950596) (lf 1663051) (lf 1663051)) (lf 3244301) (lf 810731501582188568))) (node (node (node (lf 221195) (lf 8264961085922410414108) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 720650713075810312) (lf 103915460010125) (lf 103915460010125)) (lf 53332690034775) (lf 3318163)) (node (node (lf 12147990661) (lf 109962706092076) (lf 12147990661) (lf 12147990661)) (node (lf 104465954168998) (lf 999900282413105174) (lf 104465954168998) (lf 104465954168998)) (lf 9150666052579048063176) (lf 94567060389932)) (node (node (lf 10805829787) (lf 105565330604086) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 101166478983210) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8121147495) (lf 1080987063388209163)) (node (node (lf 12148056197) (lf 125357748158536) (lf 12148056197) (lf 12148056197)) (node (lf 5436465223) (lf 999910174259609674) (lf 5436465223) (lf 5436465223)) (lf 3408153) (lf 8412580072309605793816))) (node (node (node (lf 11610988677) (lf 109961632350236) (lf 11610988677) (lf 11610988677)) (node (lf 11879702699) (lf 101164197281800) (lf 11879702699) (lf 11879702699)) (lf 12986944728738332016672) (lf 3441009)) (node (node (lf 100065759912070) (lf 131952938975276) (lf 100065759912070) (lf 100065759912070)) (node (lf 16711688377) (lf 999900282681540634) (lf 16711688377) (lf 16711688377)) (lf 1941739) (lf 12080701492)) (node (node (lf 53328528777241) (lf 8412724203990356328502) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687899719) (lf 104465953390654) (lf 56630687899719) (lf 56630687899719)) (lf 140754200363192) (lf 1080990363466727526)) (node (node (lf 15503646887) (lf 1080990361923141718) (lf 15503646887) (lf 15503646887)) (lf 14966972615) (lf 3227943) (lf 1035911484024733720))))) (node (node (node (node (node (lf 548869) (lf 1008889885857890328) (lf 548869) (lf 548869)) (node (lf 15637733541) (lf 16643981398) (lf 15637733541) (lf 15637733541)) (lf 12396644407632502259728) (lf 3391789)) (node (node (lf 1187979) (lf 1080949679992782876) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 855758701897170952) (lf 16040452267) (lf 16040452267)) (lf 140752589668560) (lf 3391859)) (node (node (lf 48930482233367) (lf 8412535051706494795828) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819194011) (lf 747685504979615776) (lf 12819194011) (lf 12819194011)) (lf 1941733) (lf 1026920777309929483)) (node (node (lf 87046200935750735069642768) (lf 8634103147273783115830) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768159698950) (lf 15570763844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17249018097) (lf 1117021359509012586))) (node (node (node (lf 4630618117) (lf 8855491081263790243864) (lf 4630618117) (lf 4630618117)) (node (lf 828759099600830600) (lf 136354475212896) (lf 828759099600830600) (lf 828759099600830600)) (lf 52232775721031) (lf 3309887)) (node (node (lf 1140957193) (lf 126454307012636) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 1071931485487562760) (lf 16174686381) (lf 16174686381)) (lf 129757943210148) (lf 1105931)) (node (node (lf 85232590831888008332066826) (lf 109963242962996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211759) (lf 999900283352629284) (lf 35738356211759) (lf 35738356211759)) (lf 1080995317913796814) (lf 1008916276754251848)) (node (node (lf 8265006124671624773776) (lf 1008911876090445888) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933703852041) (lf 104459510775870) (lf 48933703852041) (lf 48933703852041)) (lf 3482023) (lf 8633778871607937433624))) (node (node (node (lf 1630343) (lf 7084360458003596869660) (lf 1630343) (lf 1630343)) (node (lf 15771984035) (lf 828744803935240200) (lf 15771984035) (lf 15771984035)) (lf 66526426767385) (lf 3195211)) (node (node (lf 14026940553) (lf 8486322023603420708908) (lf 14026940553) (lf 14026940553)) (node (lf 12685090997) (lf 1044923084546768918) (lf 12685090997) (lf 12685090997)) (lf 16175145191) (lf 85771235803164)) (node (node (lf 1302559) (lf 128654940913716) (lf 1302559) (lf 1302559)) (node (lf 106115691421873) (lf 1071957877524906022) (lf 106115691421873) (lf 106115691421873)) (lf 141303419314385) (lf 128649974726667)) (node (node (lf 10773348923200854310916) (lf 1008916274136924232) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128656686538890) (lf 122052099637316) (lf 128656686538890) (lf 128656686538890)) (lf 3211535) (lf 98966247473176))) (node (node (node (lf 1400971) (lf 100066027552796) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486540) (lf 738665111585325064) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 123160269275294) (lf 3457381)) (node (node (lf 1237015) (lf 1053936877918928940) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 7674737329858134196246) (lf 12416639157) (lf 12416639157)) (lf 1630361895557480490) (lf 1035922481355735084)) (node (node (lf 12819095707) (lf 100061598629942) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1071957878195994672) (lf 5033730115) (lf 5033730115)) (lf 7986667575) (lf 15033524320)) (node (node (lf 125906229436549) (lf 123151745499222) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731147) (lf 1071978764487606360) (lf 7449731147) (lf 7449731147)) (lf 3391773) (lf 900803494398197784)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080947480969560088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 15301640282) (lf 12416508041) (lf 12416508041)) (lf 14027448521) (lf 3211569)) (node (node (lf 1695889) (lf 1080949679992815644) (lf 1695889) (lf 1695889)) (node (lf 62126769446959) (lf 74772696825864) (lf 62126769446959) (lf 62126769446959)) (lf 140752589553824) (lf 3424633)) (node (node (lf 1261056275853262856) (lf 7379562419573154644020) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12617859226) (lf 999900283084193824) (lf 12617859226) (lf 12617859226)) (lf 62129856929895) (lf 1116992772206690358)) (node (node (lf 123705863954585) (lf 8855473083357955145782) (lf 123705863954585) (lf 123705863954585)) (node (lf 1035941177416278150) (lf 999907981276201030) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 17248952513) (lf 16107233392))) (node (node (node (lf 11074084997) (lf 6641602571436743295004) (lf 11074084997) (lf 11074084997)) (node (lf 1044936280432214152) (lf 128658162139236) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 12618104422856315822150) (lf 3473729)) (node (node (lf 2214731785) (lf 136349911810076) (lf 2214731785) (lf 2214731785)) (node (lf 16174686353) (lf 101164465717260) (lf 16174686353) (lf 16174686353)) (lf 65427854647335) (lf 864774700399067160)) (node (node (lf 1286173) (lf 1080962874132316212) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 999889283538681892) (lf 12953575607) (lf 12953575607)) (lf 1080995317645164718) (lf 1053952273028038728)) (node (node (lf 2617548835) (lf 12885639232) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035209) (lf 936853182003937342) (lf 128107132035209) (lf 128107132035209)) (lf 3211529) (lf 7379472332187444281368))) (node (node (node (lf 79791760533807327459983364) (lf 8264952078723155656732) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 8191029983444245594120) (lf 26941055131661) (lf 26941055131661)) (lf 6376087579) (lf 3244369)) (node (node (lf 1812127763) (lf 7379562415175108132908) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 747680007421476886) (lf 30239992635415) (lf 30239992635415)) (lf 132506789388489) (lf 10469212171)) (node (node (lf 6375612447) (lf 864791189785149494) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744817) (lf 891803991590617126) (lf 141300197744817) (lf 141300197744817)) (lf 9445818464107209818288) (lf 1106010)) (node (node (lf 15369281699) (lf 1117002666804428872) (lf 15369281699) (lf 15369281699)) (node (lf 15839396042) (lf 936857580050448454) (lf 15839396042) (lf 15839396042)) (lf 3326223) (lf 8264961083723387158552))) (node (node (node (lf 9887580933094851559428) (lf 8412580074508629049372) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719399) (lf 747672310840082440) (lf 3288719399) (lf 3288719399)) (lf 53332690018385) (lf 3391851)) (node (node (lf 47830836387863) (lf 11543461932) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 936831191771381782) (lf 12416639129) (lf 12416639129)) (lf 130857723322570) (lf 11543830572)) (node (node (lf 14966841503) (lf 1053942375477067830) (lf 14966841503) (lf 14966841503)) (node (lf 55530236715013) (lf 891809489148756016) (lf 55530236715013) (lf 55530236715013)) (lf 206716307161176) (lf 1080989264223535204)) (node (node (lf 10846928735012479320070) (lf 1080987063388209238) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14027448523) (lf 3277089) (lf 8633977029991542095896)))) (node (node (node (node (lf 1335431) (lf 8855446045267516456984) (lf 1335431) (lf 1335431)) (node (lf 15637815461) (lf 16643981402) (lf 15637815461) (lf 15637815461)) (lf 16174948553) (lf 3391797)) (node (node (lf 1302663) (lf 8634085118581622439964) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 891787498916200456) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7181492323) (lf 3539321)) (node (node (lf 10268893321) (lf 8855301945472603127860) (lf 10268893321) (lf 10268893321)) (node (lf 1548461) (lf 891800693055733792) (lf 1548461) (lf 1548461)) (lf 61030076833839) (lf 900825487650652224)) (node (node (lf 123705863938193) (lf 131953610063926) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964805) (lf 127557308973136) (lf 48933166964805) (lf 48933166964805)) (lf 3195139) (lf 6641530511643681980440))) (node (node (node (lf 1105927) (lf 774704903854850076) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 136355146301546) (lf 11745468587) (lf 11745468587)) (lf 66526963769431) (lf 3195205)) (node (node (lf 5436088337) (lf 8486313016404165951532) (lf 5436088337) (lf 5436088337)) (node (lf 3557187603) (lf 936825694213242892) (lf 3557187603) (lf 3557187603)) (lf 131407277777095) (lf 1035911486239457304)) (node (node (lf 10805813403) (lf 1053941275965472820) (lf 10805813403) (lf 10805813403)) (node (lf 12819292319) (lf 855785095410728998) (lf 12819292319) (lf 12819292319)) (lf 202317723713616) (lf 123154362794070)) (node (node (lf 11476967587) (lf 8855464081656258527296) (lf 11476967587) (lf 11476967587)) (node (lf 127556839325832) (lf 936857579513495620) (lf 127556839325832) (lf 127556839325832)) (lf 3326217) (lf 94568200896536))) (node (node (node (lf 7379382255801213173892) (lf 7084369465202851627036) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351104630041640972) (lf 720650711733633032) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 745501) (lf 3277145)) (node (node (lf 1286297) (lf 900814489514475564) (lf 1286297) (lf 1286297)) (node (lf 105015777091751) (lf 101165136642070) (lf 105015777091751) (lf 105015777091751)) (lf 16712081641) (lf 819749699241558060)) (node (node (lf 4228112407) (lf 8486367065097252634678) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695649) (lf 127554489614374) (lf 141300197695649) (lf 141300197695649)) (lf 974899) (lf 1026943869671735392)) (node (node (lf 12148121765) (lf 13422510152) (lf 12148121765) (lf 12148121765)) (node (lf 15839395980) (lf 127556637098054) (lf 15839395980) (lf 15839395980)) (lf 3277079) (lf 8855256894083166552088))) (node (node (node (lf 10537279629) (lf 105563585773596) (lf 10537279629) (lf 10537279629)) (node (lf 4228243495) (lf 101164197117960) (lf 4228243495) (lf 4228243495)) (lf 6510288929) (lf 3309935)) (node (node (lf 84023517546408279781031942) (lf 125355869110316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416622745) (lf 1071984264730230806) (lf 12416622745) (lf 12416622745)) (lf 130857655943338) (lf 98965106933812)) (node (node (lf 35736342749209) (lf 1053942375477100598) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630279) (lf 127555160703024) (lf 1630279) (lf 1630279)) (lf 140754200363192) (lf 15301640203)) (node (node (lf 12282290339) (lf 1080989262411497558) (lf 12282290339) (lf 12282290339)) (lf 13893198023) (lf 3309861) (lf 83568924213272)))) (node (node (node (node (lf 872488965) (lf 8855464059666025971736) (lf 872488965) (lf 872488965)) (node (lf 12416589961) (lf 126458870415456) (lf 12416589961) (lf 12416589961)) (lf 16174948497) (lf 3522871)) (node (node (lf 1695903) (lf 8634103132980131954716) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 936823495189987336) (lf 106114751783085) (lf 106114751783085)) (lf 195719848542244) (lf 3383707)) (node (node (lf 12416393353) (lf 8265042163909842763828) (lf 12416393353) (lf 12416393353)) (node (lf 12953559197) (lf 127554086961184) (lf 12953559197) (lf 12953559197)) (lf 132507192090831) (lf 12886007872)) (node (node (lf 123708011454617) (lf 1026926274868330560) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933166964745) (lf 127558248497246) (lf 48933166964745) (lf 48933166964745)) (lf 3293443) (lf 702645110525100056))) (node (node (node (lf 581639) (lf 8633850931400998748188) (lf 581639) (lf 581639)) (node (lf 15772000427) (lf 7305541231908302716936) (lf 15772000427) (lf 15772000427)) (lf 66526426882073) (lf 3260743)) (node (node (lf 11879456909) (lf 7379517379178834346028) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856932) (lf 828750302432985110) (lf 169328347856932) (lf 169328347856932)) (lf 1071984270166769830) (lf 10200743947)) (node (node (lf 12684894365) (lf 8486529193584326639668) (lf 12684894365) (lf 12684894365)) (node (lf 175926223028272) (lf 936849888703545382) (lf 175926223028272) (lf 175926223028272)) (lf 141303419363561) (lf 1106006)) (node (node (lf 55528894275619) (lf 128655746220096) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 1071965570347876420) (lf 58829979639883) (lf 58829979639883)) (lf 3260685) (lf 810731501850624024))) (node (node (node (lf 352267) (lf 8412535038512355262492) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 1044923083607244808) (lf 130303739076749) (lf 130303739076749)) (lf 105784551419033653416149022) (lf 3490145)) (node (node (lf 1286277) (lf 94564040491052) (lf 1286277) (lf 1286277)) (node (lf 104465954168982) (lf 127555698081814) (lf 104465954168982) (lf 104465954168982)) (lf 1925227) (lf 94564040146955)) (node (node (lf 10805829783) (lf 900819986804178998) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545760) (lf 891806189405896746) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8121147479) (lf 1117015861950873696)) (node (node (lf 15369412773) (lf 126457259802696) (lf 15369412773) (lf 15369412773)) (node (lf 6376005711) (lf 999913472794493008) (lf 6376005711) (lf 6376005711)) (lf 3490073) (lf 8633941001194523066392))) (node (node (node (lf 11611119757) (lf 1008892084881113116) (lf 11611119757) (lf 11611119757)) (node (lf 12819243183) (lf 999900281473581064) (lf 12819243183) (lf 12819243183)) (lf 141302345490641) (lf 3457393)) (node (node (lf 819742003801809030) (lf 136350985551916) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16711622809) (lf 891797394520850458) (lf 16711622809) (lf 16711622809)) (lf 15906726061) (lf 12080021515)) (node (node (lf 53330676293661) (lf 8486511180285328752694) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687948871) (lf 999903583229689918) (lf 56630687948871) (lf 56630687948871)) (lf 2105581) (lf 1117019160485757030)) (node (node (lf 127005875298467) (lf 15435874390) (lf 127005875298467) (lf 127005875298467)) (lf 16040714439) (lf 3260711) (lf 1053925882802651160))))))
set_option maxRecDepth 524288 in
private def p19787 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2411a415382a6049264cc2cd06710cce19980a287e709fc0b783f2992f140c2c24c9589ea14b2646c47b080d31fe1b283808a3f147c0514c7982d6010c64a4c5d88023172608c28b1821317e1f8838a8d33097c05e869884bf151c2a2858484bb097c12e8584836706cc62f4c738b62014260ec0b1074e307262fc603046918562ad861498bb0a2c2974c5b87e20e42132c16b01fd0986132858304c1314e27e8584989713fc1334c4582aa1832620c04d1896314a60ec53507c2102234fc28b06711a7613786858156009412886848d3716bc2dd806e8d33323421246918bfa07ba344cc5f070516660aa85988d0b016c62d45b980b616e2340c03d1889165601f85948cf3052c6204677816631fa33ac3df18b919ce0a58c728ccb016c63c4661874e3072028c03900a1013601c804c809f00e4027412580ba04920f7c03d03dd01c602d8070824f0174093412980ba04a21c1c03f07050f0e03083c2870300fc1c04387807e0e1a1c2c03f070907ce01e81f281eb00ec07a40f3807603ca1e0c061078101be02d806e80e7016c039423580be08d2322c6910cc9181e34e86068bcf1a742f3400f8d12003a2fac6890be9183634c860c8c671a6432246318c6618c230ec6330c39197e330865e8cdb1a04339466b8d0219b2333c6810ccd156e34f855a8cbb1a7c33546298c5219e232cc6290cb1194631486508caf197433b45f78cba17da31bc6750cad17be33a85ee8b2f1a6c2cb45f38d3618da2cdc69b0be5156e342855a801f166c00745978b2e003a0c2c0af00720612629c0cf0076314a141c0670505079e02381e684030114100424980ce092207fc04301fd0406021810080af010402b408180c6020207ec04301f903ee02180fa825b0194096438d808e0e321c7c047071d2fae0228bea992b0a2c6314c938a0e16120c2c1850099324612b8c8f8c36182e340860a991b0f34605435786ae161428382f503d1322e1908c598a16098a302cc590c092fe62c8831d17f1172e2e5832c8723011c1c8462782c611aa1b0c65d0c4d0d6e1b0858106b5322620b83ce8bc31a642f0460183de167e007859f0c010a6e1438530810b021429a829a83e300f40f843f3819a0fcc05145b98b7201c2643c2a10145321662785ac8d071a0c31986310685320e17782dc8b8f021464185c68c8f1a6c3234c838d36191c1e045d5810a175407a43c780d20f1a640c64b080d31fe1d1840698fb14d42044c7b85a2313263cc01f00e101b62dc806c8b9f173c04245c5810a171434c85ad00a131b62398c6c8c1b1714042429b8c1a0a6a622cc4503e118ee31d86990c6a0dca2e5c5cb01091a1e34e86870ab531d601c8c7498ef16c43084c7580420132639c105015e09bc6264c5d88e61032626c0390bb2197430081ef0012001462645d9807216d42ec8c5c8b97172c312c6750c49167600780850b3a165a638c0a1084918e634486388c8718a432145b98b720212637c5c7010930360428c0d080d31b6042840d181b30342e24c6198d20d0a0c2cc61030931ae2d885bc8467017c1194c698d1e18b22d0c5a10ca1167e32e859e8d1f1a4434745cd8b9a0212633cc37057d319622a8a228cff02f433f4c6387ea028a2fcc0bb0bf1180e34c86028bfb1a242fe4c618bda16c634485b081ef00ec04285d501ed315602d825100e130e661b856c983700b460d483d987215b22ddc69b0b7519060cc83628b73171434c85b88bf3018c01580808b4720f442881c11139168604285a30b9d16562fc86010b2a16842d6864118a917262e4808498ab3154028463d8d1218f262fc6010cba190262ec04d000603ca62dc06d052e16ec62cc69b0c1d315e03483ef014517562ea86890b91184e2d0861298ab001c1c1467f80c604f433f45d18d3217422ccc03b0b31310601d8021015e04140268085188216b2624cc490bf1314e0a880f298a31a642fc45e38d36178a627c6990c75167634d85c68b33033c04285c50b8e17242ca85990b3a17ac2f185d5030e049c22e80f4989b03cc0268c4b8ba2312634c85ac982701a46094c478b421802337c69d0cdd311630080850b421732621c4d5094118363068c418d32171233fc031010115de17885768b4f169c33f461f87fa11aa2d5c5ab0c3d30fe03b83d6987b15742b54c3b8ade30e61608c378d1a185e34e86168b4b1a3c2d2862d067d30d6146833e9867158c1be842e898b161c2624c3189b615ea617c1830681177e15982c08b5316a42ef44c5898a15d2329c69f0ca5186634886188a7b14f42c24c2d852a06041a1428385060922615c5890ae930a60db830e984f0c2c1878067036e0a141244c2580d20fdc1e34c238b1215f2610c317061d307e045808f08cd30761cd8a9a8717011c1c54c1b8082030c08d8056983318fc2ebc6750bad305e18a82ca982b011c1fb838a98270fe41e34c118802028a607c16308c506ae2c5857c834b06ac04581a4981b1a643254c0b890a1612604c47f0b0911962c8858488c3119404f8460980f058c2408c0587e6119a0f3c3f107560e2a0eac1e703aa006a601c50b18030c8c2c24bff863e16125fec56d093e2fee34686638d3a198a5fcc50b0b092fde0fe82e097eb05940b382de97e7157c21f856e97e31624179857897df15842b74bed852614ea5f5c1b905060802129c29304a5) (ReplayFast.packedGroup 6 0x7c416687168df706cc1cf8d491a8e2f7c1c986ad0136022402286fb084a2d4c10d8b2d004206bc1108b73016209bc34286bb009a328c17d82ef0b5a1c5c62881f08d0b01145a9826f00862bbc04b80890206041458d81a3035204bc09e833b0d0a2ada37dc1b31a921ab4263877f06fa1cf20d9c6ad1ac606ca352c4590d9906ce6a38d491ad22f7c1c986ad013602240238bcf084a347c2a48bd916de35b43bf821b09a22cac0d98b17023a352c12f41b38042011c0228b4f0d4a02c413c804315d2041433c86bb009a145417b85ad0f0e06cc37d823f16c535b60238045169e2f3c2a48b6f00862ba42b8868d0d2a185c32f847d0ce61164167825f05820b1c18c86c29ad32f7c1c986ad013602240238d63179e131c2124d499a8e2f7c6a883930d5a026c044804717a610946a48d690882110c35d80d7023a1b3458c817f0e3a35ae2c78d289ad3011c5eb4d51873e026c6a88be49acf185c1624d479ace2f7c1c9809b012e02240238d6b1a8e2e645ca84251a92151c2c2813f0626054a6a3c0471ad635a46a38bdf0726026c04b8089073e2e2c5c784251a92035c2a38d2902a535ae5cd839f1721351e5ef83930d5a1aec2208d469ad32f7c1c981030886351e5ca8d471735359e0218d6708862b6c0828b0c9acf1ab402380430082048435d8441171a0e645c24d5b82860202217c557085d2f7e6ad83a70136025c2348bde9acb0ce45d54d5b8d5a356c6b1c441086a1cf26adcd5b0082011c54b4d618a1601fc1eb4d5f869606a26aec0411549356e1ce839b0136025c0208d5988d22a8a6abc099012e0d1419c4d55858e0c7c3b8c0d706011bee37586fb03821dc2642c4910939001600680051909354e28084a09963135c39d40e981da03a42ce4be38a1216125efc04700822a8c1ce8bd497a30d946584a6d808e0114020839b074e29b2562c615057d19a63348cec949f011c0208aa7095a2a5a393cc7705311c5e04b804700862bbc5e782d1095a2ebc34f8be28d5b354c35646b58d6a1c5c39b84430e451c5e21c843d0e4d1ad635a86b1086a1aca262c09b0112131426484248d5b2f4417e80450e2e2d540218af30e7e293c5e88099012e02245ef81a9163a041417886ad05a20ce45d847178e7e2f446aa8d5705fe293c021804715d60e7c04b808903522b1438b80470082136c1db4d5785fa2f426aacbd105fa1cfc2158a4f02122f445ef82f1008e025c0228b5101321ab4168833917592f7e17f8bd0949f011c02180411546293c2158a9897a301046a98a7f1aa63552578c043008e026c044842517be2bc45e8839f08561c8a6aac043008e2e645c78add073e10ac39184db173d354e04d8d51812e11a26a7ca7d020e291a6a6c105161d352e04b808903520c7c0d14d498136022428184249a8f025c04481a903460c7c04d825f0849351600880170a0e142c0f44d438c2e0b0238bc7270d62060c38b4b0b808e010c0208ad914f204145854d41808a010c1704d1f8136022468f468184de1a022cac59503e134fe18b830a9a7b0d941cb83809a7709e40f84c73880e31cc327402b805602ec02b4d3987820dcc31c86489a6f023c04685309a6b056c13d832c8aa300ec0ac85cc822b045407d454d8a9a15fc2a84d33999a15c2698c2e906bd34be07d82e299df0c4c6774d2d877a1382695c58d0836123a694c3130b09316e1db8c5b0775349e17885789a4b124c24e45559a4a199c24f85550ab2319c2b64d258c361a4c161c2c30aae15b2691c16119f5099e191850b00fe099a690c06900ce13d266fc493093e19a666f86689a3f15042124d1d833e0d8a68dc1df094534562818d149a33127c68bc6670c35195e17d82f501c916ae18f806300ca16aa28cc3e70a32195c2e64d1580d2018c20d83d29a27124c24f45ab8332051216ac56105aa15bc2d586969a2310941e94605803e18140274d0f80c601940a24a3b815602d451d41c5835e0712686c0c902c6028a1c7c3ff071d342e01780569a132fa45ab84ad17ad341e5fd856c9a0b32e42714d038b4e1a4a680c491092e261a67fc453078133f62df806e824b05440924cfb80ce0a140514cf989fa13c267bc5970b5d18162d785bb0cc9175601d85d4846709b414b8605046533d60b2810099e70fdc1c74cf18c3218b2677c32f06110fce1b183f3091d33b6248849e99d7075c1654ce98b123312673c285067133962c38c9699c713e42c24ce1819606a266fc61d057d133e26784a099bb16342c24cdb8b1a10842474cd98636161266bc19906bd335602a83ba99a7163c156836299a317cc3264ccf8582155c2b744e580c2017c2724ccd98d20d02665c197031a028a664c29304a9331e27e8cc586321612661c3170b09330611f84f0997f08fc1844cbd836e092265dc06100be32da65cc68f0ce132de24984e6996b160c1e741538196054a642c383190a0142659c0ab004e16e2658c02307320e0c642804e96d332bc5b783a516d132be1cc839f16d532b628583d4995713ec27a4ca980fe051213fc27f0561329e0b081a0994b302c0d2434f87e20e3a1a3c347069e1612651c1af18ea31240f74ca187fa0e4264fc3df0c193276021816b01450d4e1a98584823304640724c9b89fa13d2301c319061d17860538235803e01320a9c481034d04960678124801309d42f0860302a6)) (q (ReplayFast.packedGroup 6 0xe4c04d8089084a1cdc299844119621cf252dc47114b529ae5258a59085211c439b4a658082109c39b847114bd1a9e02380410d4e295c531ca7914fa0e5c53b4a57808e295c5c683a51705295e1cc839f170906ce02381b314ae0e7c530c39d1729295e5c68a41874e2e2a3c7c04101d235741cd8aa08d4f0884353823500822a943c3c0830da3109c39f46a7808e010454d869d808e0d121c3cc6b00e10d165de83a517ad08d61cc839f179103a61cf80e8830b010c0208a5d153e2934239842d0e6d03a61ce8be0810703a40c2808307320e7c5c282211791020e0748185073e0e741c38083046a0d145ca813f091d0d161c380e9030a08d41cf8399008a010c1a28b15170a2b945a58caf015e04140a5867304de31ec1668d57174d0d16240813f173108d60418235073e0e6404c8045008600dc00b8585178e2b945a58caf09020f24058826f162a2f040a5850b09fa0f341f1824915661a745b04235873e0e640c4c39d178506160748047030a06241d283a7176d06260238bcf07462ee20c2c047046a2f5c0748043008e08d457483870d4e120458b8105015e2e340c28bb900460134021804715d2120458b814b020a02bc0228b4f0132025c2d985ef03120cec1108b6f0ce60cf41668d64846b0e1c07486a70902010c020823502422c2c35e423581d20e940238bbd01d20e941c386a70902020c0c28047162608d41108b68846b011c0218ae3029604140578045169219cc16682d1174a1b4419d8345031216142f683cd0b6208d455846d1808e01145a4826f0132025c01b80170d3e2efc36885850792142c27e83cd176a092455883e716be1a7600f869c8da3011c00882c706320c5c18180e50b721b445af824f15611aae14986aa8e3b1e34149871c8d4f011c5ea83a51775020e02380830f0e1a9c3c7847f16e208845ed478f808e12ac1108b6d074e2dba3c3c39d073e1e3c23f8be10f0e2e523c7cb9917ca08845ba4083808a020c1ce8399073e1e3c5e385910132025c021848308fe2c6c5778673059a0b4419c8bae8f1f2d5423f8b528107011c02286a701062d4423f85488d4f2e345c783a708fe2e2a041c08304de1e3c05880470d4e2f54595847f043612aa353c109074e1a9c0ab8c7a8d4f164404c8097008e290419c82ef0d79020e137878f0162164404c8097008e020c3538a6302120e9c65182cd05a20ce452046a784de1a9c33c478f808e010c5748aeb074e11fc573408384de02c42c880830f1e298452b871e94c3164404c8097008e2984531810918f6328c64c8a4094c72f542418b1694c3011c0218ac109062baa52bc26f0162164404c8097008e010c19e8a4106720b343398ca302162ba2520cba908fe2eb23c7c58d080a1e3a074c047008203a45208a97152a0e845444a49950a0bbc19c4a418082290454f8395151d290602081f187360e5c546413f823a0044163813f01c906ce023804114f229f41cd8a7a81d30e1c07480470086010424081f114f2291c53e8a55024206ca307c2990b36183a51eca9b072e2a4a36bc5050b0907c61c380e90902011c0228043008200dc36b8a3d152e29345378a5d14ce2a3c0a58029154a088453a80b5149230240f88a41062e16e20f8c26f035e09440f845b9811200446ad41f18b7201c41bd85bd0bfa07c2524c045008229bc1378047152e026401b80170792142c27e83cd153a092452083e314c128f61c380e90dae120423f8099008e010c0208017147a292c52c8107153608845398a490b0a142c27e83cd049228fc38b86ab05ee1b42524c041008e29941638317063201040238a9b044229cc044801101ca020451f82510da128f6240804300820e5c5248a5714c62a4c0a5822114e202d45358c09062e022402080110dde09446ad8a3c94d701040228a6b04de298c04c8037002e0f2428584fd079a2a2c1248a3d07c61c5c01285b894c31c5c2dc46d785923514604821b0592004400b84a1062e07a2368c6d105fe0bbc37586d70eb3158461c85de8e2f093c1288a608d5b1cec38c82930db903a60238041154603a454c469d849e16e21c3c69d030a0e4c04d8097070e0e7435687591aa211a42638af08d5b0df439b43878136025c02083871ab11a7604d8097008e0e1c2318bd48353025c0448047023a068c0d4812f027a0cec34e8ab4870f061435683870ebd1bee34686170bbd15260238045169e29b45a644af96560e9c59444ab97a60e9c5eb438788761cda1b5c4ad04f2172431e838700160dac07b82d3059e07262b5855b0d1506ce083842b0d6506160e4846d030a011c02081b3152d072623686ad1ac506ce0c2809b012e01042318aa301d30e5c54840d184de00dc63785cd0d02165c62384af095603440f7855b01d21a2c2b586ba830b35246a38bdf072606cc1cc839f0df615c434686950d2e198c30b865f0c6211f422c821b0d5a01140218ab7030a15245b581c9164a2b24162825f0ce60b1c1668d550d850726022804316962b940d7826f004202bc0828673009a0b3c2d685af058231442cd81c9190a07c20c2c0af008a010c5778b53165a04140a58021035e01340c285ad0676314438b833f1a9709dc63d4ab7815e026c0448045008610945778b53165a04140a58021035e01340c285ad0676314438b878784422dca38bc04516a6010c577826f0ce6) (ReplayFast.packedGroup 6 0xce41844b2d9a0e349254ec5011539223622a888c83930acc0e44b2983fa0b72592c2a704cd2a7654e83c69633233447580f10f6d2c4e124830894e70c3c539812c85db33bc19782ed03720b7236ec37d08761b742b7465d8cba1a2a36ec6930cd612c22b2c5650db92c2e248855d17f9156e15985650ab52bfe20d871695e30c9461a4aef855a0d72575cd1705892b9e04e81a095cb0704536ca6d17dd2ad62c38ab495c70a1c1844acd8836152a560c2af190d2ade0bf817b0f812ad626b8576956715742b64ab18a1a153a553c2b3057d2a761f783fb09a2152a54cc313065e0c2a548c58707de0fec26b854a951b0fbc2434a8b8abe2692543c4d109412a16096830e94ef11544d74a73866e0c22538c30902ce04b2536c2b318cd29ae1f783c68fd710ec3f54a6587de1092531c08f078d204e0bf817b10251a6618e869894b71aac2b74a5980d2006a52bcc370ae1293e265857a94970f1c1f783d68cc319844374a4980fa0f1c20983d6947f027c19c4a3b82fe1e9a3eec2e905b51e3e00187348f0f000c399472f80061cba3b4c0a1078d1d7e6b0828d08060f2239bc5890b091c66630856e8e2f163424346f5854e09aa371c09b078d1a9e03f83230d4e1282356c41b0b1a1ab236ec2b30c2a177a36bc16502591b4663385708d6b0cdc16f46af8c320b12356c2a70a9d06160c283428d57359c34646a784be0f5a351c37d09611a860db84a48d3b15ac2af89308d330a8c13544a38986128a342c6fb17dd07960f284a48d030574051467580061bca332c1db094d19860be87dc8c77133425f45f589a2129a2eac1830f2d16e6152826a8b370a1c29645998ac224322cac0b318e50de60318378860b13fc1824345804a315211ac2350689071601081c48afb02b40374357816e19d21aac3db06ad057e0b48354822b057c08a4549816228ea0a9c16302a5151605386648a5305a40964033806607a2293c21f044a1532002c4ad000913162008287014512be0e08256895712ac37184fb0dd112ae28484ff0ed1121617f857c88e715fc2bc4467862a0c22205c4fb09450f2629d8d030ae10f0618a830a800b00142ca439d93be143c4f0438f81d22a843308aa481d303a42554379808202ec608436b835e09dc0f7435786ce0f02141c4b7071d06e60dc828286ab0fe4233435386460d2e2c686d6867b149c0508528860b08fc13143038b3617ea169c3a1004e0f741b282d30c7634f2169c3a1004e02b421c837319a2101a167c4ad1a7506ce2de85f5038d06a60ac842d01e906166348570827f0a4c1a1411d82ae352a068c57f07ad020e349857080db0d541a9404d8b42102a025c1af03dd00de2af856e8007020c22d804500860104353804d0366000c02583e90f1e00dc53a8a9f149a29bc05c826f085a1a8410d855114ce311c0d781ef059a0b44543806d027e121a036c0970112061408e8d5e806f012c3c7845b072601041cd8427006e1ad439b811d14b5012e023804108b6010c54a8a9714962a6c23784290e6e00de24384890ae6047439e84470d65000e0d9845b008e010c0018037074e2b9c08484290d660bfc08e873d0912110439b4037808e12ac2a4845b00862f3c5b78ae901660f7c1378159043612bc010803703522c5c23986a30cf100de04b8089008e00dc24384890b2204740d0812f027a2ad402d825100d9000e0d9845b008a010c1f480e9073e0e745a98aef16e6086c0ac842d0162000c59686a10206012c0d786850d02121c1bc857301a10136021833d009a0e641cf8ae501060d5c026c083008e0114021804d169e0b3c566404d867a011c021804d15d20e94571404d81061a9c023804d16de0b3e214873e809b020c0ac86a7067a0dac026845b0726026c04c8047006e005c13782cf0212041458b8a7118160d145dc8699079232b455a8bcd09fa0f941248cb3049e2d8a167c26f067a02c404181590d4e0dac026845b189a31ec16682d3059e0c0c21486b305fe0bdc39e883d0de90c0e0238bab14e204fc2458585023a0d2c35783030a8a0d12181c50b0d561ae209fc099012e164419c404d8726026c0448047008a010c2128485098a347c0268b6f15d22d3c5ec80b104de097c0ac83ed027e2c5c0828c7b17560c5c18183050b722d8c57f8ab500be04c42cc404d8726131468f848501360224212801104be04fc163804d0d3a1754081831901c91a761f4804500862b3c5ac8b07085a086c13986a10cf22c922eac39900862b94001c3e9006e056421686a1000501361cc8b6a800702c4137860d0baa16b4001804c898b08d434e44858726011c1cf86b5090a1cdc5368471023a2c62242c43508760bfc3af436b94ae0cf6023804114c61a9c0418393067a0dac35a811d090a109c5368a64890b011c021804114d50dae1c980470086010453a8a97149a0fa40ac842d154a1a84020804514de010c5268047152e026c0448425006e097c68f813f154e293c52e8739016a13141b5873c867b020c023804300820cf454b8a4d06af10b439f433d81061a9c19e8787008e010454d433d88b629c412f845b14e2026402380430082004400b86d114e6292c214833d0b0a122c28584fd079a1b74356824906ae28fa19ec099012e011c02085730b22121439e871914b2111c19e8a490d650d5e1ab871694e3160409f848a94db))) (q (q (ReplayFast.packedGroup 6 0xfe2226c4930106070446943f980360f660fb81ba85af000c36d41ad846231aa026c07714420132080c1c10589013606b804d00ee0384642894b020204ac09d8a4b024b15fc4788c6682030c641878145046201ac62688fe809b01340808077031a03ec0cb8adb026e0b3418c812f061621b41878afb066a06b40dc812505622d042f28b6504de1a42080c077031a065c18c813d026e309c16b841107ae0f442bf83f9090d01360708c8500ee11b46448771089a24dc23581010142023c1ec841108020fe419c82b116fa2d9456d8b0d17262e545ce827b02ae02d401d80610a6a0132226c077142e1dc4644848914d62e642268b9299130c6403b8c87831a04dc5ec4c8580ee1624693848c98f701dc639c5891a4d123603b8589091a319c095846b082204dc2474c6b877a139a634c08d01160ce2246c07706322f645b6818d0919319e09b848a89c3124c2704c6588420ee262ac59103320c641978d30986f0bd46694c35921a24c43e38bc181e22b6a5b1ca2100ed1b46368855901052a760ee82ca891b12340a24a218b1a06aa246c585079a12323f4c5890fd11a8e28786a285af2eb4185886d05ae2eba49bc31902562db2478c46b0822123a435c08f08d51f9620e8411014501de3f28077143a24dc03bcbc1153a21ac03b8a210fca23c2435ca9d11e62d8c2498bc1153a21aa608c50319112fee18c8309061606e40958d2e97ef10fc40d4bc1953a038449e4b63953a01dc5134a9d88aa2a72041c083093d2bbe1748ac58b1e2bba54ec8ef158a2a740e08a1313da124c2af8bfc85db07041764ac581c224e254ec455153923e615988f8953b01dc50b41dd839a077400d4a49826e309a511c8bb0392233250fc2fb19a524ae303862a8c2b163c0d540838cce020a0e4c5610391138e118850d09c5159e2b58bfb1a2506ae2818cc480ef06ac03b87e5143906ae03b81ab14450bb61598ac48357159c176849300ee03840d588f28acf01dc070856714920cdc19289b506323394479893d144a070414980d701f60cfc315866319da24ac50f456791e6124c0d5c98313e624f40e082b30ace185455340778fca2a745b1807705da1154477897b03820acc33481ab14212d8e070893a83570bf40d54a77877a0f422bdc2ff0af501de03b89378fca2a7203bc0d700ee04ac07d831919ca2d8c070893b038229dc22a8811142a060c14983430c56198c30b8ced154e28444bd892b85e22fda03bc0d700ed23e60e08bc08fd3136c2ba407780ee0c641858325061e06e43f280e11256304203bc31919ca118418c830b01c201dc63287e9061e06e447c892b866e315247cc319061e08c41858bd902c205140358c4d186e23e447d88fd0a1e31823f4c33d12561fa449b8be7186a2522632c319061e06e42658b7098c3124c271407786320c3c0dc8077013e2f6462ac0fb05e20b8203bc31910da03841858325061e08c400b87e500ee0cdc0b0814500d63154608c94108aa26a44ba88090566304249bc455126d315649d8b63189b07043578256986f19c430c82c108aa0acc4bd4c358a1e2512617c2b30382337a341c6830a7530466178cf10581177630b85dc80ef0f1c67d807708320f42605c55f118118be2d3862e97bf0ef41e74bdb85e215ea5ecc30f19ce0c2a5e6c2930a7109f613e8308899f14042674bc783f212f25e1cd050ad92f0664882be977f1a743458945124e24c43298c329777018c0348087012a34425dac0030d612ebe00b81bb0482028a5d6c065003221b25d5c5610aba26425d4c1cf09492e9e24b850f09c5271e25e84b903f614b2495c92b0f7610e448d492b888610d43de47e99272117449847c18fd21f0421f892a8fd3111421b87bc8fcb141c18c84a5184e04ec5254441888a10dc22087e48e3b1c7421f8447138d1c763f4843b0ff11bae38e86ea9497292c1ea4ba5818210925c1c293067d2a1e2808a8696e707f426184ba96e312f425d83ff87fe0e2a5b6c16f06152dae2838cc496c711544774a4986320c2418581b902562922357c6af0c1106ae26581aa876b17e41da4a5794ae0b12478c8f114362d860e08554951b00c40404a09951a1a845b0488d941211644464a099412115c44b4b6198ca284a464c5df11912a462ef898694b3141466146a18d42140c54883c694930b8c16e82f301f5236622c88d89417287422c88a28d432a343508a1708aa289a44cc031017e0202448c8911416115c44c489188aa116444846a18d422a3449dc939126b115449e493380f60f5a436c30f06160a14124484d926a115449d47698ed2213c22b89328ed3115422c884c8dc725f422a89748d431a845b0876910da140c52486e314b208ec592486d951a124c436845511de07045fe888b8abe27b2436c49311e621ae0e08bfd0abe27ca3b4ca8d0ed11a865468b610d411a9e435845510d91a8635087690d4e222c54ec455141d222e50e86a78a061a9a3b4c89b08aa224a350c88b16c611542818a9d141e1da43504b6983fe13025b1c503153a0f1c05086a114392a7653583190a060f5c09d830e91172a74445845511292d86546845716bf11645064a8d951a0f1a54ec503153a16041e380a1013e1a845424b598a0635aa5a8cbfb0ad52a362c68a8c969b34641624913908e11644894b4b866a0c22350c6a1049116962d2856c9693) (ReplayFast.packedGroup 6 0x129238bc50d0e2d1a9635287629a9313f428580769a8f15fc6a2c3cf07aa34fe06080809a7b0b6c0b28310894714240ed84a2995f0f7c0ad860c993f02d469e4a8f816e327a27ac33d0a5e0fec27a45f78c9e101a2dac02307462a3a0e3c1af00422a3c0e385f70b6931266578021189134f613985c89a770b440f74d319a7e06e41884d2f8b6e194433b4c6d829e31b2693c0230b290ea61d48c5e8e4f0f743934d1f815e042c0274d1b8bb619642244c7f872a31fa1c2c42d07090f0e1ed836707853126624805098db0f7c6364d198a6a0a6268bc14d04e2183213ac05f04ea172254fc16d01f52a3e059805083132a7c0c48a8e953f0e541cc8a9e9a23228c22b8a0e957f1414153826294ab2c3452a8109157d2fbe5f7898a9a1f124425a4d07862e341a302c0a70c09147628e84ba8017002c1c04d079842059c1844d05837a0c12681c0c7126d33ee2838d1a99ef141c3f74c7780c6019463b4cf1837a128a675c06300ce15fc2c0826899cf0c4c3394c958a16330a279cc9509e5337e1918d0e99a7019c0328c208a0314046b54cd180d2018c1e84ccd8262061a186c06700ca0c4c1864b5f80ce019418a830e96a32d4469249a796be224a353c6a708b2115c4d34cab80ce01a465541d383a61a22660cd6114d6288a131c32103ae098a65fc2b7058132ce1e283ce996307ac11341b5835e06d415f4caf835e07ca61cc56118722a9a656c559057d328e6278654993306642454c97847e33ba31acc4f0c690aa605982a88a970a042a543bf877e206a042c0b901092f0e24b850f1785324626185070941323606181a2850310041404b6d82d22db263ac2b505810a5e14b8c74986b0f8461a4c898bf616ec1a244a78a0e129a642c2e70595310e20d83ce91a7019c14388d287d713ec621400587d60012564c0a700a1173e0a680b70b9d29d624380cb091514ee25e852e83672d7429d4025804a09440d9834485170a2c2964a679a9e042c0828ada948b2914085810515a529165338a449487290c0858ac894cf041c53a4a4394ce041c5214c7d8b2234a263dc0cf01e9090e292824309e131de18f8144852f31dc14b4c6f88561122635c36907c60e0a119c01f009d02161398084836306c4126823298cf2cec1688b7a969b0bc461847d9805a03921fbc3f7072105fe3ec818302fe1e7a3ecc7d902fa21a250fca1f136a1f8c0be8876943f287c44d817b1035287e0c1817f0f551c9e1cd8c8c8e2f13ec278466d8056089a32dc0b10e4e01420c8c191063e287a204c3db0811117e2108716824f117c09385e30cb50b9618d82e485d70bac0c8835a85cb0b9416546678926199c3368b4d093d318e2568b90986f091411b8076986b02e463e45c580721712617c3e91a792fee1f1836907010d261a883490b09166e276859a959304145644bbf96820b445be4bad8162014231dc047008a18ea5cec4590ec507b60f684b2972b2b746a68a7e8e9f1d3c3b14b7786320c2a167c3eb035e0b3a3a7c4550e9d1b2622a84590d912dc622c86c496d3100c1d94b6583220bec090458f8b1e325a29cc53916bb340c2b647dd865e1f725abccf700a12d3663081bd0462098a524c317197d167e27f8cc086d706bc2cf836a8d3b13e434e4a2380fe32b24e5c31b186d079628581e48d13141c252437982de0de2182c31706090d1605583448a33018428c42cf895a1a2416742a98746008c027429f85520a7c0514937805a015a47ec32119d523c6190858491a7032c631486b999a15b2140c2811a191ffe04e809f0a591fbe031806907a91dc611a8aa48a9b2e642168b8c85430a84290854c8c07019403386028e3b07f45b846ed8632337234ec51d09e119ce0328067061d17965ae8b65049e2aba0b2c16501f515f6013857c81ff059407f453185c20b740b580fa891b022c435444d851614c2220cb1f154a2ddc57a867316ad0fe6220871c877f204422e8804866713fc11f832300fe076c134433186620cca080c31914920b2a041c083009a01dc34883bf07f204021dfc04d00ee1a4408080e1089a0efc249848c820301dc0268691020231ec4f28a07087a035c416448d83822ff42ab8cde824b07045a64101809a01dc0808691024a113646e843b11d50496026810101c204921fcc9e10876280a092c0770d22035c09243bf924e10ec4984125824a0efc4e584470ffd0efe1df84470f7a30bc3e543bf8926257c48d82ed8ac20bb2092c43b087e1fbc3e48c2f0f750406070848d146e04044a5404d81060132080c8ff185e2662041c077063216442c28199091e122c1e68937024a0512026c07714420134080869d07f20efc2498083038223f21fcc69d0bca01321dfc49301be035c03b869106322eb42b885550d1a1a5c0e181c1037e198c30b866f0c62349465d8bfb089a0c941a0833f058223743db86ed07f223bc14a828f056e0db40bb82310b2e139c1df8c6e8da315844cb4101809a1a7407085710da21a3430b810111f51b4624980830382288a34ec04d01c21dc406f80d700ee1a4418c8bad12321a7434b863117f60c9419b8335068219d40b9801b0fca122422d846b08020ff45b48bbe8d231054348857f07ae0f3c09e86d08ee301342b480e101ae0c0407e8c348da3304c2444691891e121c09e8c1307a1179636881c111f50fe60e081bd0dde)) (q (ReplayFast.packedGroup 6 0x14bc02280431a12102c3348ad1095a2bda334c42b0e7d102e023804300822a6c0848aec8327047435e409783260474059871f008e010c020840b0ed61aec26c82210f1a025c3758668812f1c7c0c9876b0166086c110811d0d76025c0bd86fd0d99025e0c9876b081602cc10d8221023a1aec05980970112011c021804100221bf40d080e505ce0ecc39e870f082a03c43b1843915851dae26d840a8cd329145b486828817102c0c980b300061e1c39582f905e2088410d86750e020acc33481c10db61bf4377c11d00220392205c193076e13542698786876f011c02083b70f1d064e08e80b30006157437787890ed615b434b863103262ed43958775081608540ed8b8f05ad102e0228041081608ac5bd872e8eeb02cc10d80030d121caa0c9c19309aa1bbc3ba4b8f8e3e010c0208293148a04fa5bdc28d0d851e2637780030f121cac6a984d909a21caa5aec047008231923b5c003008e0104398876b09aa0eda377c6ef16ba2dea5c5c43f02f635d23c4c04700821e225bdc11d0006004456a87310cea2d8436d8b7b1ac203925bdc41b0e9d2dc620a874e96bb02cc17380b3012e03841638ab3825a2f623c4c4d9076d1bbe38f8ab30d1a198c24c85690952011c02280410a6633b40de8b71051a0a4c11584dd0766100c5ae850f0dde0c143c44b718aba000c37b873495ab15343a7411d81660bbc08e46c38aba1b0a435c2a70df91b0e28785388d4b14345e6411d823a1e3a0c9c04700820eda08ec0d701660bdc17f8193008e01041d984150d4a15842b6868d0c2e177c08e86c28e270a3437ec32300fe142c13546f7808e01045b481b28c5b2c1c1688ac28327064c2a6c415034f011c02083b283271d8c06b8b7082a7075c11340b38e261af405980970112010c020812101ae069a059c0b30e7d047622b86f6816702cc06d86fc816736742af804100861e3c090819302e6011c435811d02a602cc2a64153808e010c56c8adb084e2b7208ec0470082054c1d940b38e3e05cc31680450e26011c020842b085229e459d8b8f02a62e2c059811c8c5b011c021862d16f62b52435c71f064a21aa3a5c4570e9536766ce87909b3f02bc05887188e2736743c88099012e01140218713059a0ce46cf8da1977e2b6a6cfc43f0e7d1c4e6a0871298cf10fc3914b7d808601040908043008229545da4ae195c2011c0228c6705a210ac5a04ae180862b8456a842b16f92b86023804500862b826cec78f09b63672570cc6715c13676611874e9a13011c0228d089b3710543b14d99862a1bd26cbc247061d365642c8ae510911c0e2af85610e052ece51a8bb29b27060438c80b1022510ce22d843297eb144420285368d030194340408587c202125ebcbc917ae0e545f04bcf97ea04b25b7cbcf0a6a2dba6bdc55f1af536462858d4e96f710ac5bd4d8f87c214d42064d8d891e058c243457789a615da0d8c55d0a1e2acc5e18b0b0a721a4c0d885a7017214da5e1c55d178534161468d049b17111c21d880098970c5c11f8c4a898b019c2624c4580ba31126c4c42902a1361e045809f084932e61898308987b30f465c8ba69b0b0104016801a983313745cd48bf91aa1ebc45f8d691165276660c81508b93017c13685c88fe70fe44ec84390fe5273e1fc8803139e110c4f843d9847a0f626c1c23d037513061c584c08beb160c2fa455786861c6431585571a85360622b87a09aff018c1304d7d8f2e115c3df49b393662152667c1cb03b2006a4d9c457127118b61a0862b0c5a185c3478cce912f01f40724815835e322413b47df8fbe26cc44b817b102917d60ed85f49af715844b94d7781b2006a544c149151134ee6638d7684ef09dc69d438587d20e12687c55d1a1d32662c88c988ccb142c3324c7f87ba31fa242c4d70909333617f8a4e98f7045c3ec4233814e08ca564c01f1591166e1fd859a985f109c6174bb9826e35925dbc4fb09412a562af86dc8d43137c3504a89815233320a8c15118f5299e1d5811f823e340a51dc48f0afe0f3a0f8c28709da32f20c4ca3b03120e7c0f84a3b9476299c1d283a11529299e5db83a7151128ee5338bb88fbf1f7c0be818310e51f7e51d87de9af314345b94c018a0a30026bbcc0300ed35d60788d569ae713341dd4d7183fe06ea6b7c5890af1335e2658c2a87e7164418f83f319ad35b6200852c85c707f464182e302ca0c2a66cc39519b1199626a86649ad71354253459d85fe308a075c0ef01d616725e0c43f1781336624884b094cf299c5e7420184022fac1844a35946a28e42878a368aa7164466c454b8a96154a6b4c0f10bb9359e12381ba95d72bac676428996062b2c0828a6884030a2410048d991b220ca67fc4fb09492d762ae8b5d0a6d32b60e086630c2e32b424f4111807600e40884ca38296061a573c08d15cd11c61f48471084e0e046518448889b0f9467f41458062051214dc29b089a0c220f1c1e30a1135960ae812c8bbb04342ee85de9ac716346714d5f943e069458644858b0e121237ac50319b91ad628281d90de903e607c86b48a3f148428f4d5d882e0f5a6adc03505c935660bd8d329aaf15c408685a90d29355620d85529aa315fc2c1835c9a9f10541eb4d4d88aa115c44d4cd78b220c7c66b4a6783120e8c54b4a5594ce2952647c2b318750afe64782be9a97143c29b45098a12) (q (ReplayFast.packedGroup 6 0x14da296c3f50a591c5e0b3869e8e1f116440d43b58a06105c60883d707ee0ed237bc6f712191c0e0bd87ce8e0322f40e089548def23340e0898a883f105c20f8c108de70c842828abf03ae0a9c5f5826b045608a417b802a8ddf218422c897e8dd700ac115422f860200ac11746e790be11644be46db9436116444f46cd8d0a262a364c19900ed077e0ef86888d8b073c25346bd8b222ffa35dc3f7079d073e0f081cf0035107e61283b08827107c20980a28d6f19a428186b718851ae60bd87188d6f143469646b388fa08aa358c2a706091aa6153823f04cd1a8e189832f15dd1a0619a8337014519d6071801a8cd316342818acc8bbb16342ee465f888e274232bcc9d0241190e43f845713cd190632089f3088a2012320c43717ed18ee138865b022518be31789ef087e205a317c445086e200225ec86f08ae26a20ffc1ff0979182e19782e916510fce27e8c7c85f70bec1f945ab85f616aa292c5250bcb21f422b89d68a4b2594292868d0c2e03842ef89268bbb140c6aa45cb864632a22d5c5911a390fce0cc85ab07e63262292c56d0ac22592291c5230a4a028a2c5c17b0bb90a3e600828e8aa7116448f428f86320a3a176c49305d905f60be84391ad115360bd813e8343023c04f81a08a97290c2a58b0102122af22a5ca4314a514ee49287bb087e246a29cc9d50fce10fc4e2453783f206ea134c32304d1131658589208007000c262451f80061a02288c003199d12b60018d7687e7000c1f9447f8006152a23ec0031581116e001851e8817000c62b43b78006234a14fc003053d0a0600182808663000c198438380061f920eec00303b90dce0018d2286c7000c68643538006332a0eac00303a9028e00180a2869b0c641a98d6300990b7e0b282de868f3254663808285af06f468942cf8836140c57f8c13079d0ab65b088d6852b182c129823109e101ae0358a7684d3142c03f82688367114c4e2419f8cf62f3206ec849038221ea04dc8cf0f5e22fc0bd88328133000c54e4097827e18bc5e6407580ea312a044c7f3139d01b6118871680c708ec00dc0030035011e0a68539036609ec1f080b70b95011600180630035010e09e80e48083000c06e801a8007025c00182fd012e000c00bc58b0af1004624b86a280072b5400b8003012e0044020819916f9005e3c380990705000e04b82f50cea000c17487010f0e005c15182d700220c7c020859100861612020c787012e005c15180990ec6010417a82e900da000c5da82d70cea1c04222804395ca026a020c0990d7a000c00b809700221e1c15186db00820d1c07086f30a0e2d8439540418ec61e1c2228043008a0b6c380804500863682008c0110132039404b82f51a820264008809705ea022400b82a30102011c02180410006067c35d873d0e1e03c456c8a471556007c56485af0be62b5c0d3c36506e5067e04c8097002e0ab41468703033e0e0c0d386f70d71069e04c83830e06005c04b82ad051a10fc37b873a833f1c0c001856f0d2a16a40cf87010d8a15345ce419f8132004404b82f50112005c1518081033e1aa4359809700862b6c5578ae1069a04cc586419f812e0bd400b80430082295404b804502e60d345df810c832710fc6ba41538b22067c1af40998e9e064c17d8096802f025c021804101322d940d38b710f22005c1db4099802e004407282cf03261d3a00bc45b012e0c6c17a859106c6067c008808902a60a540408099002e11f4205824908fe1d2c366447f8706179416b447d834e105422dc76301c21b22205c09709fa154a0d3c1a70f1d0ede1c18097008a010c00186750e460edc3ee8700876f157c64743838706111c21d86b28707319c35842cf812e004432b42958b220c7c320428f99c601da0a9c097008a010415181528327025c0218041033e048208ec50f179902ce00f85948137141c3954097823a02cc001871f0136022404b8193076e0884205845b176a1cb410d8383059e100c21287230abe2fcc21f81b30d260a4c14782950b4e1b6c29b850b0dfa12b4377847d08fe23c222dc71f0166000c04b8193076e102c08e84db0436133435b877f059e100c39c855f17e610fc0d986930d2a0a3c14a85a70cbe14dc256845b08f912b60238043008212b454b842d149912b60238045008612b45a78ae9165603c462444ad808a010c002842d159d11f6023804500822a8c5aa800517a9116e201811d0d6e1c7c22d8d9b030611f2205c731099a1df21c1c4cb099a1cca167c003012e0edc1c182cf0e72133439143838986135439642cf876e1c7c059855f0ada1a4c2d3822100060b3c1c18bcd034e1cbc36d821b06090e0e16783b70166157c2b686970c62088404b811d0a1a0e0c31d86b7171e14341db80b30442025c10d863b0dce0c143bd4383876e02cc2af856d0d2e18c4110811d00062ed4397821b171e0c1436d42cf876e02cc2af856d0d1a198c1108097023a000c02380450082069c5da872b087e344c596840b0a222dbc1b28383059e190c5378b530b6e16d2205c0b3076e08842b686970c6204745da8b8f076e02cc2b6868d0cde0884001872b0db6086c63084e104620ef45118c8b0ddd0ede0c983b70132011c02284bf013614ea1dbc0970f01064e04b83b70006131c26c872c812f000c04b81930e6a2d743a741938326025c04c84a90136) (ReplayFast.packedGroup 6 0x287c5808b09160e2974561826f05a202146998296810b00f40e381a503ae0c8407e800f175615ac346866f157e0a9c15e8beb0162141450f8ac316121bcc1a5824b0d2a16a4478853f0a8e10bc0df8b2102222c6c0768cbb010910be0bd862d1ab10d2e3d58889143e064a0e3c50506423372058c50504d600ac299824b069606943ef8b0116122c1c52e826f038a02c4307403d8ad2071c180803d03b6003c5d5856b0d2a16a434586530d2619ac35b866d0aae125c130896312b6242c43289710fae1c341be86dd1ab205ec61d842f0a2a34d428b810d1b260d842a845578ad20c040ed89090fa621844ab817b0226155c024828d062e074c10082268cdb19b434289488cdb076c2b586930cd60984342894484c3125c5e1850f0d8608c4259828d04c207ac33646b7928e1a144ca41c783c600f20dfcb0116362c341088225160e29740e383a3162900f60078bab0ad61a4c335868d0c2e149435b803d0ed21c9c075c5df128d00f62b4800f09ba1adc1808525175615ac349866b0d1a19bc30b86630eea265424a8d131a4a32ec1b780eb12b6242c4328971131e1f5c65f837d1ab200f468740eb975615ac34686631a4a0dbc3378cbb1a26125434b86310d2a16a434985a70cd62fd438189090fa621844ab896d037e05ec6168d590686043413880ea8eeb15ac34686630ed634943ba877b0efa0df43bfc38d17211df624d892e8ef7126c4a147758ad61a343318d250d26169c33587030e6225123b5c685128d126e536849b03911ade00786b68ed326244c28987002225aa35bc32103ae14942b484dd01c60c6c02b838d0ee1198635b88130cc226c23afc9b70022267a393cbab0ad61a4c33589f91462004451647038a1e33646a546e7904e22a45c58a00817302e46c7436b816e1c9a075c03b01d500f601e836a82ab00e45ab412782aa049a368c019175d02d605a8d168ac7053c547429781620a5a002c279000900462b180108d731a3433786630acf124c160cd13037a06b2007c0470ad20c042b38c910da21ae40078685131615c434686170582156452b81bd0cde01340d6c269035a288a368c6d1008e2502368c00f0da2013236ac3a317d91b46660800e8d73324402386b9001d12561b6849509391ae64a38a570d0a06f44c38993009a1d7c37e46b790de1e8c0c18894801f011c00784cd0ad20c045cd45d58baa116438145d590ba060c3cc44e392262adc2ea884e801f011c2b48301001e138c5cd84c7098614943b486b90d0a14dc37344e399221b4427184c70ed615c4346866f0d0a1b544b5855f1876156435b476b808e1b442cc856b0d1a19bc27184c712821b5624986b689c71b440078525008e15c434b863109c61a1429b8989118a1f444aa854d10bd14de2b886970c621a4c2d3868d0cde198c5b08d131a4a32ec0df88cb117a1eb441886d51182070c1b68bf5185a35640bd85368e63124c0e444e38ae21a5c31884e30e57240448588b10f72153442244e38ae21a5c318885512321f1c271817b027e22ea35cc5710d1a185c35c46d1808e251c00785710d1a185c64886b991922d845484567898e2e6a29bc5571aae09c4075400f8a4a011c25186d10ad215c4346866f0c2e198c18b86b91af60c0407e8adb0076159c52b8c3b0d0a31d415b898b037a092c0e18d2519760db4007872b0a6e16f46c2803114fa151455745678946011c4a08567037a1cbe285872b0e2300c452546d1928e1a140b088628d73019c0488a848d6b163452c462f970e2e441ca8b9682030c5c08045b9928e1a144ac87d50d72218a233c07d0d690c6e28580790b71011e02382f583ae2d7c071872a82c3115c40689e912ee064c0bd89ac8203341c5a44047808e130c67d4047808e2d7c3974047808e035418d82f513962b140b08c17020204b461340d5808e366402384c700ee03540d28a1f163d0f06263841e81ab011c263841f07f1011e06d84670e76011a04ccb5f0131011e07080470da215b434685e701aa28c4317899312b61f5c46588650ace35640bd83250e320f041288123026918be45689c11056138e0bd8193140907364568459144903563178d8b0a4a133439c4047808e138c1738c17062a0b9c0e680d5179e21b2271c04708cf0b9c0fe8530808f036c27185250ed62d7c3988d7b0ad61a5c318804708ce23ec5178829137e04fc026817b1155011e38a88cd0e222574149813f008e0cfa233c0e100d735ec2b586970c621a542d4868b0ca61dd45a8806b0fc62694078810f073210c2035cd7b0ad61a5c31886930b4e1a34337860700d6210c58c87b702f6355a035cbed0526100c19f832508ce08c465b806b04a91dd641088f713721534451476b8876111c402476388ae25ea3a7cd4d134d1d2e42f845712e91cfe418845911851cf6078843089c70384271873b96be1cc2271c4cd0e761ce4271473b862a2d7c0ee8c8489c7133444686a716be038c00d81dd03f206ec25d82310a1a138c3718c610ce219bc347867b0ada2f3460544e38ac215b434686630cde282c5af8d13092606f4071801b03f206ec27184ba8e7310541d883bb184a17e41e8473581fa2f02399c78519761db2398c2f501311cbe17b8099862a0262396c23b03751cae29b801a8e471c8c4c045ab863a0a8c2d5472388aa1164447471f8a16225c52545378476))))) (q (q (q (ReplayFast.packedGroup 6 0x441be890b044f13443bf41119756076c5438261132d03ce0798111044e22f45b08954844f125c5d5856b0d2619ac0ac837d096a1a3430b8a950a2a145c0da81ef0bfe311c312804d0e0e23140e4ca9506fa15ac3458653186610c42a88d35052216920acc96b16c22302088c04d120d03ce24b8bab0ad61a4c335868d0cde198c08885330392257412584970d16194c349866b0d1a1a1c15b82b5044e0df454a8c33096a10c428b815903de17fc2fe85d70c4a18440798d350b4a34cc0c08298844f19bc33182c112d5072633786630582241a088c2c10ed103de035899481db01ac00789908137076c284406b8a4a0094007806b01c204444df8919092e2eac15e856a80d703b454381c500d6026c24b80f7001e2eac2b581c9057a1a4c33580111291072624b8bab0ad61a4c15e85a70cd624bc08e822e81db0714035809b01ee00940078b630ad20c045d5856b0d26169c33584dd03920044076804d01e2207a0e4c04d037d07160708024837f238c08e89f682471a1449f41118d0a245207bccc1004903b607e8ade8137003c5d5856b004a038437d894480d7009401ec00f175615ac346861701c203aa012c00f175615ac349866b0d1a185c2b4803d00d60c0404d80ed022200944a68901117a255c4a78b6100220b144aa895b037a02c626884a6804b026c4b2800f00d600f404d8bab0ad61a4c3358569060203b40888025016213445cd40b18ad20c0422c80b10fa21eb45b087b881632eac2b5868d0d2e18c434a85a90d2619ac30b817b1ab20d0c1468271016232fc61d82c51b26044c0868559037a01240ab822703d6048c25a837d06f61c1407b4123918e2d844c240b1920a140c0584025801e2eac2b586930cd600f403585690602026c076868d02221a5c318872b038a125c0df8687056a00943e580110fad009624c8bab0ad61a5c31886950b521a3430b85e702f635641a18325058a044c1468025037a012409a8227024634c20dfcbab0ad61a4c33585370ed104462b48301175615ac34a85a90d2619ac3468617128e26343ea895912de258461d817b06fa0b142dc81130ab212d40de828d009232c2076cbab1062211442d886110c621640888b6106fa125c42f84b5096213441c68c62813701ac0078bab0ad61a4c335876b037e026c342890f150e244448a8011122d026e0df800f175615ac01e806b01da1dac0e4809b150e1a4c2d382970fda04743f842978d2e18c434686170bbe05ec09f8922839306fc076803d00d6003c5d5876b150e15ac349866b03920a5c24b82bd0f8a00443de42978d0a1f0a0e4c56b0d2e18c4349866b0d1a185c2ef817b039208bc09f8193125d08be45a8011117107264a1813f116d06fe03581bf0d0a24620dfc0ed045e03b401e806b001e2eac2b5868d0c2e1dac34b86310d2a16a4337866303920a5c28181bf0f8e1cc441041bf892e15ac34b86310d2a16a4349866b02f635641a1828d037e0b4408642978ad20c0460c41c9839214cc14b87c30e62207214bc5df116e24fc0428d1283931a1445b89430a9a1f0a076c06b01da1a1442340ed801e2eac2b5806b11560a5c24b80ed057a2122076c0ed001e2eac2b5806b115600f414b84970d26072415e8a8710a50af62ad868a81db15a40358301115603b40d28b0d0cc21cc427142978d0a2142076c00f175601ac455803d01da0a5c4ee8d9501350a5e15e84970ad61a3434b86310d16194c349866b03920a5c2c6841b0a060df454a84b50a1a153c146833f079e0b4421986a0857b2204398884a852f22844208cad10a501ae0ef806b0e9d08be22c845713ce2e2c403406b807a003c03589951b322eac2b586930b4e19ac34686630a4a1da46928111045e255c381895a845f2eac2b586930cd6169c34686631a4a1a5c3188457038a1c0c4bc41c5918e1f4c2a6898e8223219442d801110c101ae01e800f038a3664035408582f635641a1811106520c9c148824d196e1464630406b975615ac34985a70cd61a343318525045e01ac4de875f1a4a021438187e0810b15ac34586530d26169c335868d0cc634943818085134501ae2928bab0ad61a4c2d3806b052e0af43da811d103d0af62b586930b4e19ac34686631a4a1c0c4154297975615ac34684570a4a1a5c31886950b521a4c2d3866b0cde198c0bd8d59068604441948327052e28c434b86310d2619ac008813f11c50a5e6898d251976125438182970522093465b8c6107ce171a14bc19311d101ae5d5856b0d1a1a5c31886950b521a4c2d38663052e01ac412429782f60a5c47a813f14550a5e69281930226239436a89fc845f08bc4378871036221d2117cbab0ad61a4c45388ad0393169c335850f00222f3441a41c59b3200f40078bab0ad61a5c3188525038a26fc41481c782f60d0c37382930326239a0e2c56b0d16194c3d388a5110a02161be873c807b003c2b4803d0a0a0a9c04285f503b6134413586f3045d02162b48085060207140d28b0d0fbe198427184930392175435341c58d6a00f2058c58d120e2424481849301622a520dfc58d016212ca076c8510e622272058c41b1561021601e82a70a0a092c00782bd03ae2afc1908beb04d600ac0e381a5010a287c5808b09160e297413781c50606012a042c00f007a0a9c1908abf17d6075c07e81c70a0a09ac01581a50496) (ReplayFast.packedGroup 6 0x3a042c23b008f0c3c683812c801f011c414800f087e280c023c047010a03b43cc84570f9903b60428047001e1f2c21b87cf08761a443e44085810a003c023843f10b6115c4b34085801e011c21f8447088a25a4348895e80a306f46b54047810a011c02885610ada1a3430b81df01ed01460238085001e0384028869101e6035661c806b837a1a22023c085001e0354076800f00d6021406a810f0ac2044c2b6868d0cc6011c0de8d131041011e07180ef0e7210541658047044a0ecc1fb8ca11a8e121a087c5610ada1a3430b80f78bbe35f206ac08500d6003c07080510d22020c3f587fa810b003c035843f088e111406a80f70ac215b434b86310d1a185c2b4808511aa043c43c817b0bbe04fc29d8d991399043e07085df12350216007806b087e111404280d501ee15842b686970c621a3430b85df099e1a440878111024605ec22b813f13d5048e36381d50d11044646f84571069043e425892f0a9a22d207bc0770c850356007843f0ac226742b6868d0c2e177c48880e108ae21a2042c00f088e1494007806b010a0384087856101ee15b434b86310d26169c21f816101de1bd406a89fd11ca1534441410f801e02140708445087e190a042c00f088e10fc0358569010a235429d82ed13910216007810f087e1a44042410f80a2003a07bc00f087e01ac07b80e1022103de48888d105da267a035c0f703c6043c660800f00d603b6076856908ae14e421d87f680d7043c035882082271c3c3d084370f3d043e07b81e3001e111c292800f087e27e4035c0f7064215842498bfd037a038c165804700d503de660871e81e71eec21d87bc81db1e7c21d879c810b15842b6868d0c2e177c0ba40518ac215b434686170bbe1f0201ecc13141100960eb886a8043060c38983428023340c1cc8a80801f00440768025132a009401e874b007a008404280250022003c5d5856b0d1a198c68981bd00a203cc39c841501de0b2c11283b3072230940d08a3a81df10542c08cb51826121a028cbab0ad61a343318d130d2e18c434985a70cde1bbc028873f0baa04741a1824d196e0ef4608872280a30c841258bab0ad61a343318d251a2600a40de83930d2e18c434a85a90cde1a4c2ea850b06860d0414682711916199c118850f196e196c1de811318221f5a010c085004a00441c9800f175615ac34b86310d2a16a4349866b0d1a185c01e8051120e217c38387d112d626140bd8d591b2603dc1a18113058a0434138802101de1712028c03d0ad20c04042802500220e4c0078bab0ad61a5c318868d0cc6344c69280291736039438f84d9005a00c43958a7d155e2d846cf838700a100f60088691004a1b8c03b800f175600f2042c025001e2eac4ab89591a020214070885708ae2542042c56b0d1a198c4aa8d13037a255c33789010e0206b442b84590362254c35a895a804b00440078085004900f635c856a804b043c0128077007a043c012800f175603842b5868d0cde198c0918497057a0b0442641238ad61a3433786630ace048a01ec03d0049043e01286910021021626a8084804b004401280ed89aa003c042cc5b094e08645cd40258022003c5d5802502aa03b408884bd0ad61a343318d251a2600a43378cbb0d2619ac07b808507261a542d480fd036205dc08784570fb505de3cd887501e205e2088c86908ae2672076c0ed001e00440128155175605dc088856b0d26169c07e818108ae2e2c404418190761e8c08e80f1114205e626c8af482232eac2b586930cd603dc04283930d2a16a42d3868d0cde198c6898d25197600a40c081110f5611643d9811d02f2205a0c0c56b0d1a198c692849b1a2600a43378cbb0d2619ac07b808507261a542d485a70222060422b87bf0f6204746cc880e83031e5c3ca811d062a1bd43d441778ad61a4c2d3817702f206fa0bbc56b0d26169c34686631a4a126c0bb818108b2238408e817913dd060641a811d110e05e626c83b482ef05840bac84b08ae24a20b0c16108ae237c08e8d9913d5058641a811d1b32221a0aac15502c221ca0aac00f002203b4501815502c21e9a0aac0fd175615ac34b863101e21cd457a84d90442071c4548ad3052620fa076c00f002203b438f410f81e2064c087817502f21712088c0f10326043c0bb81810b8903de24b851506fe12c2042c4970a2e07b2012c011001e2eac01280f701e602144388457135502162b5868d0cc619bc34a85a90d2e18c40428111113a207447a817b08b204fc18a8a190dea28aa088c56b0d1a198c68984931a4a00a43c183930ad61a3434382bb057204443d28457101504462b586950b521a2c32980f1032610c4087818106ca0552042c8e51342220c3fe89f502f6344c09f808481ef15a418080f702461cc439a87c281ef1a1449640f3801e0044076c8fd01c601ae0eb8b5f00d60844396801a80d7316c00d820f0e59009645289bb13f62e2c411401180d625940358025001e2eac2b586930cd615a40e2830101da03dc0798111129e00441be822712b504460078bab0ad61a4c335802500d615a40e2830101da03dc07981110b4e09841be822700d603b407b8497001e2eac2b586930cd615a42d38025038a0c04079811104c20df425a8a950a2e08bc3468617036a07bc2ff8625188e145400888cb0e1a0722130c8c1023a2a1c4b8422f9206)) (q (ReplayFast.packedGroup 6 0x9920ccc22b063e163c11581f5010606646a48349061a06540c5809d047e166c65c41f583ea16441a3822a83eb08ac18f80df18ee07d4107808283eb0c9413b82350d1a07d4320893b05660b546568b1884ef035c11542358ae215b42b0823484cb0a8c133426382d633e2130c523013908fe27e8c9b076e0f3a04ec4fd19f213bc61b809c841f083c00d41f583ea243211ac983086e25ca115c02504561d644d9422b8ec6219a10fc4911529083e123830884032d844d941af848e06ba0fdc415090e123c609867f07a10556286815483eb2d8446641e383c6115422b883883c723b422c883683bf2924578830483bb0ccc6604045806201120ebc0b718d9010e0188042831f13fc11f859f1a0e148c0f1416783ee359a0b0c161087e10ec3fa41618cbe201208fc2ef1735025e189832f19de06e404b410188d23014200854e81ff063c0ce845a81df284450981611429038e07d8ce114a902860dd801a813b0f140514099847e06ba008cb91170e00443174097846a0c2a012cb5f03ba009460b404181de0f3a012c2e701c60384012873b012e010418a829b013e2aca020c73b008213e418a80970a4207e427685850a860f3a04bc041012e03fc01283b4812f01046cc80990592026417c873b012e010408f80ff004a0c545af82f7013a028400a800f1566027c1e3810081432fac0fa409d8402028404e86b2823f047c2934097812e010207fc0411b32026417c873b05ee010426c8097062a003c07f8166812f13e404b400594ba2c245908b07162e2c542a48399000906be538830e812f2d7c27882470ce9009602081af004a06bc020809716c506be0d78041012e0f020e4c5031ab906be0208d990e76025c18a809905ee003c07f82f902cf02240e4409d813a09240b341018112069407f8ab308c20a640458b5517ba2f9c58e8b2f15e6015c13c806107ce19e4551409780821a7412381fa8083077c39d809905f20bdc0d78041012e038e071823b03f5038e0eb873b02020a746454097801e28e4107800f146a20b447f89c3012e05ec04188ae8083038c18a8b5f0e76026416480411ace091c0fac1f503f1038e39d831516be038c559816702d7091c00d40ff81fe2f640b5830a841300c417641af85ea06ba0fdcb5f0ce907260d28a1f070e2b0a0d7c099059207240d781fb0411083e0078a3283f71cec18a8077190e07ec2668099041e014c10f84bf051614b46b68488843f2d7c18a838914ce01042448b6d0da1083e39d8315190e1334115827d05820ee4244838908d508260d781c9099a1cec18a81fb071e12ea0fdc1fb037207e6184833902cf0c240b3830e8393038404c82c7059206bc17c82090e7613f40e483d71a4217e40fc86748413026417c82090e760b1c0e481ae841335cc0d741c9882a0af20d7c0e101320be413f84dd05ee1cec104800f067a28d418a81c9155200ac10f8219041e2aec5bc8b3116b6099401681af19122bdc02b827718d20c0a0e4c73b04fe026417c8209001e279451a833d09ba2f2c1d281c88413026417c827f05ee0824015811f06f6137414b83208413026417c827f09ba0dfc1048beb056200c4131837b1a7e13f4130426389fe098a1bfc09905920be413f84dd04560dfc44c825b053a0a421bfc09905f209fc158c4dd05620dee29289e4856313f41ea8cf3038909fe070873b01320bdc13f802d058e0dfa13fc0e106f507e60fc8d8284fb033413f827d05610dee1ce839f06f6317c4e383f509710286050834b16250e761bd809905f20e7412689e4873f02645af82c90cea07e46b3439d8a4a0dec1c8c24d18be07121c3ca07070e20b21c7c7ff15650e1e078899886f7026410d821116be19d46b3837a86ff015c0458ab28393003c0e4437b96be0c5439d867503f22acc04f87ff0981044e22d811286cf29941ea428b81420a2c571434b814228fa194c08d011e14ba193c53f0a790c865eb8321178a0e6c5de432187420e5c5e9430389ba2eca176c41509fa0f5a168ca0f0597115450e42c1813a022c158426581fe099418542bd8b26314a15dc39107650ae63228559093d0ad623082b4856f143c51642b585322e62082ca811622041456f4299944e285c22e8a06852f33cc1e8429189fa078a0e2c1c50ee109361268291074a0e84550429195260e9c5e24261879e33cc1c7424d97922f841d18aa4846b059416d41ed89fa0f520d8c1b103d906fe60c808981120fe40df422f968204245654227982a0ffc27b41ed971a298453e41e389ea13c20eacb1f154a041457a41c9946a0cf45f441c7873a278a0e2c235147906fe0df8443086a200a0dfc819087a27c20d8c1b114f60e6c53c41b1873e29020c9c06907a1060e26a86c4830319742b64179891a12220bac44708761fea0acc055082a05620aac66f17be1382076c50501d903ce65b8c6106ce0f9c69c40ed854e07f426386eb04d5003e076899501e6003c06d815501da262a0aac0ed02ea055434686630dee344a0bbc41d091d05d6042800e82b333541d9850b099a1aea0aac56d0abe05642cc40ed81da0552079c0f3001d05861188c3c82ab003c2b0856d0d1a185c2ef80d71365021606b83170ce6021425641238cde06b2089c47d0a9d04462a98848821f136420f40f799ee074c25640f38a0e33dc5d484ac81df0fdc1d940ed81b6) (q (ReplayFast.packedGroup 6 0x2ac59f83df019229a40628b3504e209b459b8b330072193432385bb00e62cf41b4844d019901ce052808d09da0d145918cbd04960c1c0988072819302ac59f83df041a02942fb801f041a16c414b4071968e01c459a80c514d20324581803f041a02ac59f808b02e6075c1ab864f0b6208cc08180fb0511075e0388b35018a29a40558b3f07be083405285130bee0834045863d0b620e141198acb020603ea0b9cb0300b602ac59f83df041a02940a7c563190101c602d803f01562cfc1ef820d014a09cc29a80b903ae19343258b030b7632bc62280c3166e2be4534801f00e102ce05d8a6901562cfc5a1820d16720f7c693400181562cfc5a183df00022ab405d8a690072193c2d880b280032d0c000814f167a05cc53480c5166a09cc1368b47166613b461242ab8b622b22098c13115f1053e0558b3f07be083401c864f0c9a16c4323814f166a02fc06480c5155a2c0c534801f052f347c5a0414f81562cfc138826d166e2ccc59c835508a60332059c5b5167100060558b3f16860f7c0598aad017602f401c8a69160602ac59f820d014a0a5c0004039841a02ac59f80a5080d000601c864f0c9616c42b18001009d02ce0558b3f16860f7c106814f1606030c0598a68853729a40b9c01f01562cfc1ef820d0b29053e5a1814f00b602ac59f83df041a02946068173041a02ac01c8a6900a61224392420d81562cfc5a080cb87422ce2060c4ed182502ae06080c7155a29a414d85e1018e29a405580cb168103361838af881970e9459c40ab8b5e16ec0638a6901822ab400f80cb1606033459a80a5015605340a48b3700e22be2055c5af0b760a6c1068b47018e29a40608aad019a2cd405a80aa845b04bc098812d15f104062948af8816b18141a2824b049e2c8c0f88b3281572cf4055822d167502ae5a085ad189e16c41068b47018e29a401c80c1155a016c0658b03019a2cd404583e317f631ac05a80ab084e12a459b8b33168634dc62e84e90a86108c080422d841a2d1c06380cd045a150425b83288537031c53480cb16060a5e0858b40841b2d0459c80cd166a09cc0638a6900720304556801f00b6032c58180a5074a347c2d6820d16860fb40a7860c80e301c4127830716650836045808d010e0e0c60f420b80fe36420c2c20b08f211d40c2420b879211dc341419d8476091c0414177833a05da0cdcd210a45056e1c9838c820b0054072409d80ee012e174832f020a3544025860b0d4633bc122809c820b0c4c082835918a5041602582e90626182c3518cef048a0cbc1af857f013b13bc14b83ce80970ba43518cef15320cbc19d859b056216440af829b013a066c1ac804b020a02741748a99065e0ad2082c2cd041a082c5d18b8116222a040ad8d35015e1b5c1b081050bb22b7a025c2cd16fe2e845938b0f029a09ec19586230bfa012c5a1820d173d066e54c82e919de0914197819a813b0cbc15e8a990256339c158859119de1a8c2cd82ab01390a6e6778c970576085c01a8bb705350aee15d832f057b0bac0f242bb95320ba46778245065e0aec0cdc35b03ca066c1e2851e85770ba454c832f04060ad636b82da856333bc2758d28854b09a411d8264833f32b40cf42a18ada15744ef429f8316003a084c1070212297a126c24d069e071214dc1b7004a07a20aac41b0b1a140c0aa854e8533164464940ab815617220d4c3db0ced002e2e88c4f085a0fa400581a884cf008c02782a9015e2c120dfc17f0ff10076298801d03ee09941fc81e51abd038e1c68b8c803b007455a8089056900760fe81bf17b607dc00d80df03ca07dc00d801d08c207f426e8213059a00c42bc84730b020f5c1338a731b0e0d9c07182d9060e02941df8a7f15ba310457e429787ea14ba0f2c2e9065e0c4c13341d383a6079400d4277882a121c0fd8d8d04ee11aa147c3f7069e0f3a145c5890aed07863448ba903c2006a0e7c1cf0d1109fe0bd887e84cf0b7c185418f884216341338cda80eb292419a818f054a01d213ec08917c909de27e83c508220f3a104c20901c9099e23f845e84cb037c00d41f983fa07e2121c8dd0382249a11fcc1507a9026618b80988473072c1ec4235811e106415d41f9898e14720d5c635034d065e0338d7e82b307dc2984113804a36440ac889681a708d408984170836062c00784fd045615a43018197198a150c0698088832f08ac0c58319004a08d40898569032e0c0412f8b9a832f08ac11a8113032e150c0d541978456062c007860301a5050618c84fd1266083a089c2350282062c00784fd04563374695818d032e044a0a0c22b0316003c27e8933046a07e4150814083f3062c0078235045613f4499828f0c0614fc13141418632180c0b581f8822713f42c0814107a601a41e28112846b09dc11c823f046a10540b0423984ee08e40b0823e847308ac0c5800f09fa08e411a423d99be037c00d8511047a09a211fc18b001e13f42b4822b04ee08fc1328d210632037c00d8243048e07e2132c0250602126460c423f846a10540c5800f09fa08ac11ccd4f079e04f40a183c509122db42354235831615a42c9800f09fa331411540d381a6098a0c5c025031507d620c8c3e833313f41e283f5079d062e11581f5032a062c0cc850b144635843f783ef08160a7c133823914d507d6115819901be31dc660801b047a) (ReplayFast.packedGroup 6 0x4e40ae84ad034500fe20a827701a22a3433f8178807708e42564039868a04a409a4035835e12b2018c04b031500be01a80e4805b09045a540278a060f3a00fc04b128d002e20e8c3e8013141c06c80f7149602045318d44800f00c409d80e4800715740c084b2800300e40058b3b00022b2c0018115091205b430f4003801601ca000c00b16762ce45a080010742010c59f400181ce002c59d80090072001c57c8003000229a4016802501ca079c24483fd00aa0e2a000cb0316722d04004803908da007c0008049005e04842d985ef15122ab40188a8d11fa0392001cb39001200e4000803f1686120c0b18481167e013c534803b004e2ab41f08a8d168e097400181bb0089013e016811b004a039201fc00715f22d0401c846d003e10a468d8d88800f2ee401f8b43168210a40058b3b167200e4236801f160612240278a69005e001c2d9404f8756274201fc0090a5100be0118d1e80172ce45a08009007211b400f8397005e2b2c2158c6f0caa1744005815102022d0a017cb3906ca2d041cb801f022a2c0c2388b43153e045c5348023015e00bc027403b803e2d041d382330b6e19442d985ef0b5e16ec0538009007211b420383df07c20f6c5a18b47167a14a403480b515f22cd454480711605009e01c846d003e34bc1544009803e2ce401d8b3f004e2ab409e8b0302762be40a4803908da04bc05b81870bda16c41548a690be219442f581430dea2d042448a3b07420dac2038b3b07c22d1c1bc859b166e2ccc00484df184900ee59c8027155a04f4581813b15f2052401c812f08da007c01d8a69004602bc0c385ed0b62013c1d28b408077009c556813b15f2050c018812f007200045a0803b0756015c08b8acb019e11b41e583cd167a30245a1845308520f94093403b96822ce40138aad02762be40a1803916760e5c1e58415079a2cf46048b43084e06ca013cb390072009c05680a701522cfc5348b03082a306a013cb41025e01bc565802714d2045c01f4027804e007c1d2803a80df021c215842916762d0c1fe8027025e00e4236801f00de16fc2f78ca30c4e2c0a043c027025e33f4097803908da007c2eb85ef02a2328c57c8137160500ee11980a70d3500e601d8a6900722cfc5a0808701662cec59c80bf003e0aa42db86510352029201dc039167e2d0404380b3167602ac56580cb0076306c58180b708f6052c3948b4504460a0c59a8b4701720f8413985a081572d0401c8b3f01962d0401c8b3f010e02aa059cb4100722cfc1cd808713a210ac56580ab822a2c0c23d89da810f2d0401c8b3f0726021c59c80c116760ecc05580b301762ab2055c42b0156045c56540c1803e0eb453482a90b6e194405f81a9167a0fdc25b8b4707c219da05dcb39010e0e4c5a08039167e007c05d8b3b075a29a415485b30c6e112405fc47b08de2c0c5a183fd181d02ee59c8393168200e459f801f06ee31fc1d9863f0c6e112423d846f16062d0c08d8163027a3232059cc7f004e06aa043c08700723352055c42708562d0c54f8aca814b305459e4087803e11841df8b42807300e4039cb3b00870ea45a240399682007c0218b0316720e5c1b2847100722d0c2078463028e05bc0b4816d05b62be456580cf085603d42e985db0be619641b880d30895010e5a0801f1672301c5dc811516862be4565842913b230ba01ccc5f16760e5c4e8842b084e2b2c5a1816d180900be01c85ae803f007c581802f14d20454117402f805e2cfc0818d03075e2d12017c02f003e2c0c0818025008500be59c8aad015a00bc1c9839507462cec5348b45043a088c5918b3504a20d1414185c1168e184c1398d18805f2ab4201802f00e6064c5348027003e2c0c03885b50b2a16bc2dd84590af901ce0178a69166a2ab415585bd0c92193c2a28345186a092c1278b23168e2ccc0db81f1050e092459e84df078500be5568087005e2c8c5a2802700e6088c59a83450b7a170c31c8651186a2d1c14181a71675021e55681030002015c5a28073875a2d041698b3a80e30f841ef8b4705022d0a00fc01f020600fe29880fc807317cc0d3401f9682041c56540078c6e1122000cb391682001c534801f155a02f4581810b01562cfc23d80bf166a0004106803904ce16dc32880b903522d1c59e8c15194212dc1dd401f800e29a4045803f1672021c0478001011a007c5818363166a001c5348b41041a02ac59f82330c0a16b42db824b04a2093c319865116462ccc60e8cbd168e137c27683c3167900fe08180fb045d007e0038a69003e2d041068d1f0b5e16ec01f4007811602ec0618aad160608b405d8aad01562cfc59c80071676031459a820d0afa170c3288c35168e2d141d68282800f02ac59f83dd01862c0c5a0820d01160dac327864d0c7a16ec0388007070210ac565811701f501c605d8aad01862c0c01fc0a5011608b40374039817a2c0c05f8b35017629a40558b3f16760f7401f820d014a023c046802317a2013c25485ad0b6e16c43198651007214cc29a8b4718ba14ac59b84df029a09d41e18b3309da2cf201cc0ab167e02f458180bf166a0f7401f820d014a10242068b3d08da057c57c805d0292327c2e48b4701822cca000c0ab167e2d0c000846f168100065a18001167602cc55680391606030c14d403980b600fc0558b3f07be0834052814f00e2)))) (q (q (ReplayFast.packedGroup 6 0x87c01b8d0f04f20dbc1b681b50c01000602e85710d26169c01089af00be284c0008a11023a016c4774001807201742b886930b4e00844d78001141e128c5b986a511dd000600184a9004a24e402e85710d1a185c00e803905de07f400081b5059a07cc2fd805f1426198c3a68d13092a070c035405f8006007401c82ef059a009449c805d0ae21a3430b86630e9a017c25481fd000206d40f985fb00c2283c01b849506de01ae65f859680c3130c5db405f804a24e43a9805b11de2d8450784fb03c1016e00e80f700ba14cc00e803905de15a41c98c188073009449c856912f6016c61c806b141d008600e805d0042064450a80390042064450a805f037a062c3448a0e80bf009449c803914da25ea01cccef0c16012c01c40218ae21a3430b802512720084553897b0d4633bc305804b01dd00e61188a11187a284a010c025127206f43448a0f038223bc2d5874e803b009449c805d003a285c01089af0ae21a3430b85df058a25ec0de82e9008601ca010c01d142e0094408893900ba00e4506874f004206f452b402180ba1a245078b610ae223bc34b8631004100e60128939003a285c408805d111615bc34686950d2e179c30b85a90c62017c44985df02f632fc38c810d0682296c0ab8271065a18842f185bb0071017e00e8a17004a0174445856f0d1a19bc33189390ea61a1452d897b037a1a245078cad069a23bc03a856714250076012893913da204402e875300be283400e897b01e205f40388893141e0d1c07e8adb0ae62bd202fccd718e627b4508837d102201744bd80f101590176043805d141e017c50b82ff09a6308c030405d80ba021e408843d13d90176043805d12f5021e02f8a1717e20186506843513d9017e21d89ec80bb0b3402d802512720bfc5278a110922159202dc0d3142d00de4bd805b142e27b4445843b006e1a34331849d0ab220f202dcbf105e628344f6843517090166012893880930a1403383730cad00c6189886c80070174001868d0061000e001805d006315b42af87408007034430b80490005007e27e83c5033213ba001c031003e0164001801519fe0994303805b00be018425786df08ae1b02030c74508ae1b2a001cd4300b200c40b582b30ab200c402c8cff00c2000c00d406180ba034c383400380ba00c402c8d671ae2098c0f587830a1a000a00fc01f0d2e18c430b803103be01260de82c4806300c402e878b009232ea018c78b00ba00c4024c6710d1e025a018c05d003e0cec00780310f0613946bc87768063018402f849709cd007e02e801f0ada01742b0871500ba15743c1860b0e41007e390868d0cde007c0248b5900ba1db401887328093009434686170092140437c85df0e19012635183130532033c3ae401f8e42007c024831d00ba062c3bb8be30b221d940ee80c4809301740c5868d00921ddc337805f174e1e0c283873b19e2185c30380c9010e1b62064c05b00be095a024c68d0c2e0124385802501d5012602486f0810f2a9c369404980ba062c346860700b6017c12b81bd00921a243a2404988aa1a241f98754803f0174346866f0e42012465d808716c2009400f40878e421a34024866f19760324066805d0096251c0438554819b01646ad82e503a2006a064c05d00621ba2024c68d0eee03243bb83130096012425580cd08ca1d6a066c04b08aa1d1a065c1db00850126346804b19de181c02e856900b6017c12581b904aa095c14681bd05d2182c6b5804904510326337805d00be2f0c2728d790f05025e014857080bb0174064872080bb017404b86f080bb033402e84590ec901763c980d100ba1afc5f8859d09a61c543bb805b00be23e202ec0d1019a1e4c02e805b00be05ec0658c4d026a17a430c85df01b62ad4543870681b71c34145876c81a3009437f4097819a1e4c22c80970ec903363678793019a1d4422a87648197016c02f80ca819f11543a440cd8b120c646498589068e1dda065ccc9125604fa064c0170f25031622c86ce81872d84012893a817f30dc209407b89fa0f3c1eb807b017d03060128b611279025603380690126025427940bf80d2006a05cc1d5021202e205ec1bb04c902ee60a8c5f07a102360468c70817329440858ac6802f0bf400b40b5838a097c0c440ad82b603f45744029815a00a406b869102c102ce3fa843f13a100be0de8122805300bc05680b3087600a443e80a1822600fa014c43b087e115c01489d3101a021401f402988ae157c2b6868d0cde198c21d843f165a344c01480f304622044115843b01b6028401f82ad123902862af80d90ada1a343318d13037a142c3f784ad03ee0282059c88908ae27b2017cd110012009401740af887627e2056c74f198201da055cd13128d02a627e83090e2e13c200ecb4d17b60bc4269801c805f00bc34440a7854e0552052c7b7012f162464a4087837a010a040c4f9031d01ce025809680e333dc0e7406f80ce05aa008c3930021008e18c834719262772006c9dd00de27742838a87094a128426182170436081c10e81c7067a00045418b671712008c5d6826f0b5a16bc62885f303de00341ba406f9956073a036c6811491015e129806d1799013e02781c10526096416286170c5604cc09f404f83821aba024cb590d121372021c2a3032e0c7454c8cef065e0ba411d8d5106ba0d6c34c8591017a) (ReplayFast.packedGroup 6 0x124009804109fa00d468a8094806b059c256401381ae08ac0de8049004a004c177804f01862d8458580350002160c2c080d908ae05dc07c826303362142027c1bd004a035c2aa8039105d012606b822b093215a4003800100820b3c1778029183207f417086d715f611442278b9318262e62020c0c303c500f6003804c8063099411d81cb04d100260c483b30019001e01280090fd2001a004c031001100ee301801a8013001c618800705fe001c3ec8017007a03f40008009099200ec22a8d808077069405c400989b6316a003c009000e00c66a487ef04ca037c6a481f50fde0c6401e80311496018401d82471b2e0cc40544031863201fc09d8d9700ed001e004831901ae1a4420a80e105da01ec0038d968013028401e80090a0e22440698a0a8013224401e80d3001234a4024800e801300f406980010012133c0204009807a034c2c9804f1416002401281051496001c3328030809f00f4069804987d6282a020c05d009d00fe0e08aea807b021c3f7803d007e00a4036805505de035c08f8053095a292c26681f7151a01046418511081e01240dd406d80da0094043803f0e220392036c03f021e00fc348808703ca2d3403b8593198500fe04387ef00f21064207806d007a01e420a840f08320fac04387ef00d200fa03cc0870fde0f3c1e28097010e1fbc1eb83cf078a021403c806c810b0214012820907d600f401fc00108aa282c06081e2807b00f401f80870fde018404bc1f500d100fe01e8025010a082401f4085810e1fbc02a82ef01b212b402981f704720b741708a8d1a8a0f5c1e28c79009213c201fcb4d112100f60438b4d007e330c04281e5007a1a4403f81c90b2500f60128087007e02140f28b4d1986044c01e8592807f025c348803e812f2d3403b8890807b00f46084087810e13f45a6850b0afe07ec69d8890810f142c27e857f03f6021c06185071a76282a043c50b09fa15fc0fd8d3b03c5014e02984191ae608d203ac23f07e22e92026c07101a601d44dc8075001e0034043898b00ba23dc16880af0ef22fbc34986970b4e18c418c8d6314622e0c0268bec810f262c6bd8075004a003c0438941187234142d2408780ea003c1928a4880eb021c0c5800d02ea062c3668074810f021c03a818b001a025c3ac843b12d5025e0c586850e95021e0c582fb05a101d60c5873b128101be221800c80d708e4132406986321a041848b77048a04ac0514061881e32ca02fc4ad059e34ac07f801504c50176166822a809f11544be404d864a100c0a0403782de0ce2011c023056e28a2011ca2f0a1e28c2006c023001a000422b845510fa33a44ed402f88aa0002011c025124e00dc28588dd005e266c2bf804d13c6013c011887c809b160c672800c806f141c4ee402f802e0036012892713ca00dc006802e808700a4026402f805e179201cc457000100be4ee829f00421a344f08493004a15540178242801b279401c849901aa003201bc0370132010a01bc03700ba010e4f280430a4901764f285250c0601d201bc07113ba2794069807113ca017402f89e5004a277401b81110aaa06f435888d8806f27944ee80370fea0184419845711ad01862c684f91a2a106c24780ff0d59017e4f2807100ba017c27c860300c20cdc19a8413126601bc59288dc80c30c641858309028204ac05f405f93ba00dc06b87f480bb0084346802513ba030c65680370f8e035c42484571239006603380691935004e00c8013195607a202dc019002607a202bc50b0e6d00ee18c820e804300942b6855f007627cc22a8020807700ec2b6855f1262015c475857100521d0c11c8265022500ee2b6855f1262015c47587430ae200a401d816080af016c2b6855f140a15c40148b6113f2015c3444051829a0f8405b832d06c2014202dc5710ada15742af802903f227fa02cc6e101861d5a02bc1bd00b2182433e805700962a2c355856c80b3186434782c28007000c2e7405180061732021c043059a0032021c025124e2d8446e4037806e13e466e804300a2070c0e081f905421a5c31886950b52012c2998103063202cc18b88cf106605ec6ac863b0685014624c803709f2010c0128051123a115c37680dc80a313e42c68050806f00e402c8043006e040c0e088dd062e03b202cc2a10d1a010c0128243014e2782021c555007300944934037804a06f401c8043006e1a341504043807206f42c6802509f2010c2aa8051804a330c459404396c2131201cc1bd03f2009401b868d012d00de33180ab1a2632b435a88da803b0afc129400193da00dc506801d142e00044eb802112f6136c01c881101e210e407e8af48073007450b800113ae136c2bd4037803a285c615801d142e000426d89d68043007450b8001169a275a00ec059003a23bc0108b61141d008601082c50c3a1a5c445856c8043000402889d6803b0074507875303a5007600089d7003a082c089401d941a155400e89af037a1d3c37e828d054e061450a401d8aaa06f4021818a8003000450b801d199a284400e8001142e0bfc02e89ed07260df40714001803a01742b8868d0cc600e41778001142a00dc47782a7004228440fc84c703fa128c509822905ae283a01bc001142a009449c8b61150e283a010c00300720b34012893900ba15c4349866b0d1a185c00e874d197e03dc4f68a0f06fa)) (q (ReplayFast.packedGroup 6 0xd42c0803d007600e42bf8d8700ea2eec5e38265025a012a01ac03d0069000e1128002807b00f400140578442000a02ac21b0005013e5978af316ea2ec455c881516a900c610880028023004400140218042000a013c03100ae013c13f4003800e009c00084550005013601d8a74806f117400140178076013402a801706e6122a00bc017006d008e00b8022801702940054059802e329a02bc017037d015600b834a80a7005c0d04051802e2b9a027c01702fd013600b8c688097005c5ec40498aea002a01ec573001500ee2c4800a8073161c0054033802e21da018c017134900be00b8338805b005c0d2401185fe002a006c57f047d000e0058003090a002c00b800313e6009449e89b5103600a455a898301e2162c67283191135000e0128017144a00bc50e89b5127a1d8400888f3033e0a4c656862b0cf604fc19f8bed04f600340018629024a1244249851a802300b43b38511002100be01681dd003a2edc03b402d8072226a014c029100a010c40d4029808e01bc4f940279ade002a010c2f10015007e26d800a803b134c005401b818e0d9a00bc01700150066265800a802b135c0054013862e015c005400f982a01d41e7400b803601c4007800100421184003800b1a76164c00980770632007400a8019064e007a00ec60304c9002e00780010042001c230800b003a007e06b827c803b004c0078077013a18546a4800108c20084017800719ea04ac301821b043a1374130819501ae2e5401e400b801e0004016801d0042002c00384610382035c0448b2e803b1cec00f400f801e00b400580130dda1af401480270106009400e801e805b004c016400f8afe004c27e800e805f004c03b83191b2e00bc0a2803a805f0c642c283510615004e0188bf9009204ac019804b002600bc34f859e8097137c660403386320c2401880490256180c019404986320c2c025808b013e0122025c0310c063084019c2370a1601fc1c183d6806300cc01840498256341c1b985ca8067300c2c380328063001c2858bbb0061008e634834b08490086010845d00450036202800c808f10f40064043886a003200cc01904c500760e0819f0a1a13c41188253003a0ae4304401b8072006a020c3b106420032019c0330d6a009402040338d6a1aa40194041806611845048a228017002c519403d801620b2019c00b112100b600588fe8053002c4e14027801628e2011c00b140d00860058a26803f002c4a5401b801622ba009c00b146d003e005808316d628ca005c01f001e02c400580131a21003e0238007003e006c00784c7071a087410d80230019006e00f8a870036009402d400f808e003c00d801f0bba19a420d8027055e085410181f107f6017c3408d3c801f002c016801f150e0174009804d001e1c2426c8080803f01c40168013004226e4009801f1461008600d801311ed007e01e80130ee6010200dc007007a006c0ed801f001a004c0ba80211736081c2984023883606c2010c01b03b6001c006800b007a004c00f817503b20b340128205042a086c10c802102321102010c01b03b6001c006800b0026007c0ba821904362a94285802d03420e2c07483171949007e00d81cb19a612b200dcc950b020c6c675809b007a007c11c8021000e00342b484ad003624dc1c8846709b9008601e801f047233ac2c080070a1607f4256871d003614c403e822104d5007e00f8ceb0e5d007e28585810ad2026c003800b007a0a3c00f84dd0052003401280490169007e01e8007005200340e2811f0085002e005800100e2004c16540118646142c03f86fd1ac20c6c15383668017002c008850b00fe1bf46b087ef053a10441a9823d14950046510801f00e2004c47b803300e2004c0088007009a008434b86310d26169c18c804b17062f3419282e30282008a025c071005a004c4dc403380e200b400989b9003e100c0388013000e013401086930b4e2fb447b401f802601c4518401180e2001c02680210d26169c016801319a21c6c3728d1508062fb43b7400b81ae002c06b8007001a0864015821d01760042005c00b000e013400f81fd0e3a086c298401f8a0601c4003800d0ad213741c8400b80e2001c026800d004a1fbc023800b01ae342c025801f149600cc0ac821b0721007e003804d003e01a2025c7ef0a21011e0de8007009a00843468617004a00041628934805b00b402581dd008e01341f586c918ee060a025c02d000e013417480cb00960cbc6778a9903720ad2016cb59005a2fe400982d0805b004c027803d009600b4677860b04621b6c5168bc30399013e01e804798aa0272020c2cd00421a4c34b85a70c622f345f6813f170609ec028402d85d200b201ac24d0019004e009831719a601042858555037a00d41358c5900fa018a01ac0410aaa06f40098cd3006a0a9428583171496096c023404998f6010c177811f04260b82021c50b0056292a020c0d300421a343318025006a02ac0de866f128e004c24981ad136500d601a8099002500d60698013005f334c035402d865e0c4c0a980728027004c06181e30932004c069802d005e0164012893d0aaa06f40b38264805b004c03b80408027034c01a80430c060c646b18013000e0c64132819d02ce07dc0168c29044e0a440b281ff04360b8201ac0350002115c4214035804a0802009c0d70456) (q (ReplayFast.packedGroup 3 0x32540088025001a041402283d503da160c436400d8016001c69d400b80320e34008802101fa015401880030012002c18c80bd04ca09041c18017031a2db40958170801700640068011002a009400981050016016402980511aca0c44297824909fa00940008015003a115c451884313660704162861b115a0a54019400b804a000400180190022008407e8055003a002c2a584570b46003c24888a280171f1c0058821007e115c3d2400f9366210c09288a2801b022c047846b0099001e003803b007215fc008800f0056003400d8034801b0044007802b001900d601e8040801f00d401d80390afe003c00440358042) (ReplayFast.packedGroup 2 0x1000e0122000c01f00420004049809100ce01940178310800300641c680150006002c0068001025a361c0044001801e0004008800d001600641c6802101fa01540188057002a000c0048d87011a0f2c20580230012361c6028329000a00dc0278043008e206a002c02d004e00a4002400f800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19787 : (runProg 6 (evenMask 217) (s19787,get4 s19787 0) p19787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h84 h93 h98 h102 h106 h107 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u105 := (R (R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110) u122 122)
  have u123 := (R u121 (R u105 Z2956 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u73 := (R u105 (R u74 (R u65 Z422 65) 74) 105)
  have u10 := (R u74 Z440 74)
  have u41 := (R u105 Z2083 105)
  have u109 := (R u121 (R u106 (R u105 Z2115 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2117 105) 106) 121)
  have good : Claims4 f s19787 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4873 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R Z5811 u107 107),Z969,Z969⟩,(R u71 Z2023 71),Z3505⟩,⟨⟨Z294,(R Z5023 u107 107),Z294,Z294⟩,⟨(R u71 Z1165 71),(R (R Z6846 u28 28) u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2489,Z3830⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z5314,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,⟨Z1443,(R Z7407 u108 108),Z1443,Z1443⟩,(R u126 Z2809 126),Z4322⟩,⟨⟨Z775,Z5491,Z775,Z775⟩,⟨Z1787,(R (R Z7739 u28 28) u52 52),Z1787,Z1787⟩,(R u126 Z3203 126),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4893 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1014 84),Z5848,(R u84 Z1014 84),(R u84 Z1014 84)⟩,Z2073,Z3608⟩,⟨⟨(R u71 Z332 71),Z5044,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1215 84),(R Z6876 u52 52),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R (R Z2607 u98 98) u113 113) u122 122),(R Z3939 u107 107)⟩,⟨⟨(R Z597 u108 108),Z5358,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 Z1544 126),(R Z7485 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2855,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z805,(R Z5620 u107 107),Z805,Z805⟩,⟨Z1829,(R Z7767 u28 28),Z1829,Z1829⟩,Z3326,Z4744⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4934,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1060 93),(R Z6727 u108 108),(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2259,Z3649⟩,⟨⟨(R u71 Z364 71),(R Z5213 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z7195,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,(R (R Z2665 u113 113) u123 123),Z4055⟩,⟨⟨Z692,(R (R Z5407 u63 63) u127 127),Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7593 u28 28) u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2910,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨Z882,(R (R Z5651 u63 63) u127 127),Z882,Z882⟩,⟨(R Z1893 u38 38),(R (R Z7804 u98 98) u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3378,Z4792⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4961,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,Z6794,Z1123,Z1123⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),Z3763⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z5278 u107 107),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R (R Z1391 u89 89) u123 123),Z7258,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,(R (R Z2740 u54 54) u61 61),Z4228⟩,⟨⟨(R u71 Z739 71),Z5450,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1657,(R (R Z7663 u98 98) u108 108),Z1657,Z1657⟩,(R u57 Z3022 57),(R (R Z4669 u63 63) u127 127)⟩,⟨⟨(R u84 Z906 84),(R (R Z5704 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1987 7),(R (R Z7844 u52 52) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3441,Z4835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4877 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1001 84),(R Z5819 u109 109),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z2053 u38 38),Z3530⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z6856 u98 98),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2502 u108 108) u110 110),Z3854⟩,⟨⟨Z555,Z5322,Z555,Z555⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R Z7440 u108 108),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,(R u126 Z2816 126),Z4348⟩,⟨⟨Z783,Z5496,Z783,Z783⟩,⟨Z1797,(R (R Z7747 u28 28) u98 98),Z1797,Z1797⟩,(R u126 Z3302 126),(R (R Z4718 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4900 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1018 84),Z5853,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2196,Z3613⟩,⟨⟨(R u7 Z336 7),Z5051,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R Z6883 u52 52),Z1222,Z1222⟩,Z2613,Z3974⟩,⟨⟨(R Z625 u29 29),(R (R Z5382 u107 107) u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1559,Z7547,Z1559,Z1559⟩,(R Z2873 u127 127),Z4487⟩,⟨⟨Z809,(R Z5626 u109 109),Z809,Z809⟩,⟨Z1850,Z7777,Z1850,Z1850⟩,Z3337,Z4748⟩⟩,⟨⟨⟨Z141,Z4940,Z141,Z141⟩,⟨Z1072,(R Z6756 u98 98),Z1072,Z1072⟩,(R Z2264 u42 42),Z3665⟩,⟨⟨(R u71 Z368 71),Z5218,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u74 Z1328 74),(R Z7211 u108 108),(R u74 Z1328 74),(R u74 Z1328 74)⟩,Z2700,(R Z4090 u109 109)⟩,⟨⟨(R u7 Z707 7),(R (R Z5416 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1635,(R Z7605 u98 98),Z1635,Z1635⟩,Z2923,(R Z4639 u109 109)⟩,⟨⟨(R Z888 u20 20),(R Z5674 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1953 102),(R (R (R Z7813 u52 52) u98 98) u108 108),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z3385,Z4801⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4982 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R Z6808 u28 28),Z1127,Z1127⟩,(R (R Z2452 u107 107) u127 127),Z3783⟩,⟨⟨Z496,(R Z5282 u107 107),Z496,Z496⟩,⟨(R u84 Z1425 84),(R Z7274 u108 108),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2749,Z4239⟩,⟨⟨(R u71 Z746 71),(R Z5474 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z7705 u98 98),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3071,Z4679⟩,⟨⟨Z915,(R (R Z5792 u107 107) u109 109),Z915,Z915⟩,⟨(R u7 Z1995 7),(R (R Z7851 u52 52) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3454,Z4842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1005 84),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R u102 Z2058 102),Z3547⟩,⟨⟨(R u71 Z324 71),(R Z5034 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1196,(R Z6860 u98 98),Z1196,Z1196⟩,(R u57 Z2509 57),Z3861⟩,⟨⟨(R Z571 u28 28),(R Z5343 u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R Z7451 u28 28) u52 52),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,Z2828,(R (R Z4365 u63 63) u127 127)⟩,⟨⟨Z796,(R (R Z5502 u63 63) u127 127),Z796,Z796⟩,⟨(R (R Z1817 u97 97) u107 107),(R (R Z7752 u28 28) u52 52),(R (R Z1817 u97 97) u107 107),(R (R Z1817 u97 97) u107 107)⟩,(R u126 Z3306 126),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4922,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1023,(R (R Z5861 u63 63) u127 127),Z1023,Z1023⟩,(R Z2213 u41 41),Z3619⟩,⟨⟨(R u7 Z340 7),Z5193,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1232,(R Z7009 u98 98),Z1232,Z1232⟩,(R Z2634 u52 52),Z4002⟩,⟨⟨Z654,(R (R (R Z5389 u63 63) u107 107) u127 127),Z654,Z654⟩,⟨(R u93 Z1581 93),(R Z7566 u52 52),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2877 u127 127),Z4502⟩,⟨⟨(R u1 Z817 1),Z5632,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z7791 u108 108),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,Z3353,(R Z4776 u109 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4947,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1088,(R Z6762 u52 52),Z1088,Z1088⟩,(R u46 Z2304 46),Z3696⟩,⟨⟨(R u1 Z401 1),(R Z5238 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,(R Z7225 u52 52),Z1358,Z1358⟩,(R u84 Z2705 84),Z4190⟩,⟨⟨(R u7 Z716 7),(R Z5435 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,Z7615,Z1642,Z1642⟩,Z2929,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨Z895,(R (R (R Z5679 u63 63) u107 107) u127 127),Z895,Z895⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),Z7824,(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,Z3422,Z4807⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4986,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1137 7),(R Z6831 u98 98),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2461,Z3805⟩,⟨⟨Z503,Z5294,Z503,Z503⟩,⟨(R u84 Z1429 84),Z7284,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2767 u113 113) u125 125),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z754,(R Z5478 u107 107),Z754,Z754⟩,⟨(R (R Z1733 u38 38) u42 42),Z7715,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4686⟩,⟨⟨(R Z940 u20 20),(R Z5800 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u71 Z2010 71),Z3475,Z4846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4887,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1010 84),Z5838,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u102 Z2069 102),Z3566⟩,⟨⟨(R u71 Z328 71),Z5040,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u20 20),Z6866,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2560,Z3866⟩,⟨⟨(R u74 Z575 74),(R (R Z5351 u63 63) u127 127),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z7472 u52 52),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R Z2850 u63 63),(R Z4434 u107 107)⟩,⟨⟨Z800,(R (R Z5508 u63 63) u127 127),Z800,Z800⟩,⟨Z1822,(R (R Z7763 u28 28) u108 108),Z1822,Z1822⟩,Z3320,Z4736⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4930,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,(R (R Z5872 u63 63) u127 127),Z1053,Z1053⟩,Z2249,Z3635⟩,⟨⟨(R u7 Z344 7),Z5205,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1250 57),(R Z7031 u108 108),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R Z2660 u113 113) u123 123),Z4038⟩,⟨⟨Z680,(R (R (R Z5396 u63 63) u109 109) u127 127),Z680,Z680⟩,⟨(R Z1604 u127 127),(R (R Z7589 u28 28) u98 98),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4602 u107 107)⟩,⟨⟨(R u65 Z849 65),(R (R Z5642 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1869 u108 108),(R (R Z7799 u98 98) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3372,Z4784⟩⟩,⟨⟨⟨Z194,Z4954,Z194,Z194⟩,⟨(R (R Z1102 u30 30) u54 54),Z6786,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u62 (R u46 Z2364 46) 62),Z3732⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z5251,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨Z1384,(R Z7250 u28 28),Z1384,Z1384⟩,(R u84 Z2711 84),Z4195⟩,⟨⟨(R u7 Z723 7),Z5439,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,(R Z7629 u108 108),Z1652,Z1652⟩,(R u57 Z2946 57),Z4654⟩,⟨⟨(R u84 Z902 84),Z5691,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1977,(R Z7829 u108 108),Z1977,Z1977⟩,Z3428,(R Z4829 u107 107)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z4993 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1148 7),(R Z6841 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u46 Z2469 46),Z3825⟩,⟨⟨Z525,(R (R Z5306 u63 63) u127 127),Z525,Z525⟩,⟨(R u84 Z1435 84),(R Z7322 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 Z2800 126),Z4303⟩,⟨⟨Z769,(R Z5485 u109 109),Z769,Z769⟩,⟨Z1768,(R Z7732 u52 52),Z1768,Z1768⟩,(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R u84 Z947 84),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u71 Z2018 71),Z3498,(R Z4869 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4874 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z997 84),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2030,Z3517⟩,⟨⟨(R u7 Z315 7),(R Z5024 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z6847 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2490,Z3832⟩,⟨⟨Z546,(R Z5318 u107 107),Z546,Z546⟩,⟨(R u93 Z1475 93),(R Z7413 u28 28),(R u93 Z1475 93),(R u93 Z1475 93)⟩,(R u126 (R u102 Z2812 102) 126),(R Z4334 u107 107)⟩,⟨⟨Z777,(R (R Z5493 u63 63) u127 127),Z777,Z777⟩,⟨Z1788,(R (R Z7741 u28 28) u98 98),Z1788,Z1788⟩,(R u126 Z3208 126),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4894,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1015 84),(R (R Z5849 u63 63) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z2076,Z3609⟩,⟨⟨(R u71 Z333 71),(R (R Z5046 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1219 84),(R Z6878 u108 108),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2608 u113 113) u122 122),Z3947⟩,⟨⟨Z599,Z5360,Z599,Z599⟩,⟨(R u126 Z1546 126),(R Z7491 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2863,(R Z4478 u107 107)⟩,⟨⟨Z806,(R Z5622 u107 107),Z806,Z806⟩,⟨Z1831,(R (R Z7768 u28 28) u52 52),Z1831,Z1831⟩,Z3328,Z4745⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4936 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1062,Z6750,Z1062,Z1062⟩,Z2260,Z3651⟩,⟨⟨(R u71 Z365 71),Z5215,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z7198 u108 108),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,(R u84 Z2696 84),Z4058⟩,⟨⟨(R u74 Z695 74),Z5409,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7594 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2912,(R (R (R Z4620 u63 63) u107 107) u127 127)⟩,⟨⟨Z884,(R (R Z5652 u63 63) u127 127),Z884,Z884⟩,⟨(R Z1894 u38 38),(R (R Z7808 u98 98) u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3380,Z4794⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4962,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R Z6798 u98 98),Z1124,Z1124⟩,(R (R Z2449 u107 107) u109 109),Z3776⟩,⟨⟨(R u106 (R u74 Z486 74) 106),(R Z5279 u107 107),(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z7265 u98 98),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,(R (R Z2741 u54 54) u61 61),Z4231⟩,⟨⟨(R u71 Z740 71),Z5451,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1658,(R Z7669 u108 108),Z1658,Z1658⟩,(R u57 Z3032 57),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨Z908,(R (R Z5706 u63 63) u127 127),Z908,Z908⟩,⟨(R u7 Z1990 7),(R Z7845 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3443,(R (R Z4837 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4878 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1002 84),(R Z5821 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z2054 u38 38),Z3531⟩,⟨⟨(R u71 Z320 71),(R Z5030 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z6857 u98 98),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2503 u108 108) u110 110),Z3858⟩,⟨⟨Z564,Z5324,Z564,Z564⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z7446 u28 28),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,(R u126 (R u102 Z2818 102) 126),Z4355⟩,⟨⟨Z787,(R (R Z5498 u63 63) u127 127),Z787,Z787⟩,⟨(R (R Z1813 u97 97) u107 107),(R Z7749 u28 28),(R (R Z1813 u97 97) u107 107),(R (R Z1813 u97 97) u107 107)⟩,(R u126 Z3303 126),(R (R Z4719 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4902 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1019 84),Z5854,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2198,Z3615⟩,⟨⟨(R u7 Z337 7),(R (R Z5053 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),(R Z6907 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2629,Z3982⟩,⟨⟨(R u93 Z628 93),(R Z5383 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1574 u29 29),(R Z7548 u108 108),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2874,Z4490⟩,⟨⟨Z810,(R Z5627 u109 109),Z810,Z810⟩,⟨Z1851,(R Z7778 u108 108),Z1851,Z1851⟩,Z3339,(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨Z156,(R Z4943 u107 107),Z156,Z156⟩,⟨Z1076,Z6757,Z1076,Z1076⟩,(R Z2266 u42 42),Z3689⟩,⟨⟨(R u71 Z369 71),Z5219,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z7217 u28 28),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R u84 Z2701 84),Z4099⟩,⟨⟨(R u7 Z710 7),(R (R Z5417 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R (R Z7608 u98 98) u108 108),Z1638,Z1638⟩,Z2925,(R Z4642 u109 109)⟩,⟨⟨(R u84 Z891 84),(R Z5676 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1954 102),(R (R Z7817 u52 52) u98 98),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3386,(R Z4804 u107 107)⟩⟩,⟨⟨⟨Z247,(R Z4983 u109 109),Z247,Z247⟩,⟨Z1128,(R Z6810 u98 98),Z1128,Z1128⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),Z3784⟩,⟨⟨Z497,(R (R (R Z5284 u63 63) u107 107) u127 127),Z497,Z497⟩,⟨Z1426,Z7275,Z1426,Z1426⟩,Z2755,Z4246⟩,⟨⟨(R u71 Z748 71),(R Z5475 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1675 1),(R (R Z7708 u98 98) u108 108),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4682⟩,⟨⟨Z917,(R (R Z5793 u107 107) u109 109),Z917,Z917⟩,(R u7 Z1996 7),Z3469,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u102 Z2059 102),Z3550⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,(R (R Z6861 u52 52) u98 98),Z1197,Z1197⟩,(R u57 Z2512 57),Z3862⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z5345,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7461 u98 98),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2832,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z797,Z5503,Z797,Z797⟩,⟨Z1818,(R (R Z7755 u28 28) u108 108),Z1818,Z1818⟩,(R Z3315 u127 127),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4925,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1044 u29 29),(R (R Z5862 u63 63) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2214,Z3620⟩,⟨⟨(R u7 Z341 7),Z5196,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R (R Z7012 u98 98) u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2635 u52 52),(R Z4014 u107 107)⟩,⟨⟨(R u46 Z667 46),(R Z5390 u109 109),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u93 Z1582 93),(R Z7568 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2878,Z4506⟩,⟨⟨(R u1 Z823 1),Z5634,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z7796 u52 52),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,Z3355,Z4777⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4949,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6779,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2310,Z3716⟩,⟨⟨(R u74 Z477 74),(R (R Z5246 u63 63) u127 127),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1361,(R Z7244 u108 108),Z1361,Z1361⟩,(R u84 Z2707 84),Z4191⟩,⟨⟨(R u7 Z719 7),Z5436,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1643,(R Z7623 u108 108),Z1643,Z1643⟩,Z2930,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨Z897,(R Z5683 u109 109),Z897,Z897⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z7825 u52 52),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3424,Z4808⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4987,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1139 7),Z6832,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2463,Z3806⟩,⟨⟨Z514,(R (R Z5297 u63 63) u127 127),Z514,Z514⟩,⟨Z1430,(R Z7287 u108 108),Z1430,Z1430⟩,(R Z2769 u125 125),Z4266⟩,⟨⟨Z758,(R (R (R Z5480 u63 63) u107 107) u127 127),Z758,Z758⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z7723 u108 108),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z3115,(R (R Z4689 u63 63) u127 127)⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5801 u63 63) u107 107) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u71 Z2012 71),Z3489,Z4847⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),(R (R Z4888 u63 63) u127 127),(R (R (R u65 Z34 65) u73 73) u97 97),(R (R (R u65 Z34 65) u73 73) u97 97)⟩,⟨(R u84 Z1011 84),Z5839,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u102 Z2070 102),Z3568⟩,⟨⟨(R u71 Z329 71),(R (R Z5041 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u20 20),(R Z6867 u52 52),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2570,Z3868⟩,⟨⟨(R u74 Z583 74),(R Z5354 u107 107),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u126 Z1539 126),(R Z7479 u108 108),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2851 u63 63),Z4448⟩,⟨⟨Z801,(R (R Z5597 u63 63) u127 127),Z801,Z801⟩,⟨Z1823,(R (R (R Z7764 u28 28) u52 52) u108 108),Z1823,Z1823⟩,Z3321,Z4738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4931,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1054 93),Z6716,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2250,Z3642⟩,⟨⟨(R u71 Z361 71),(R (R Z5207 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1251 57),(R Z7036 u52 52),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R Z2661 u113 113) u123 123),Z4042⟩,⟨⟨(R u74 Z683 74),Z5397,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1606,(R Z7590 u28 28),Z1606,Z1606⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4610 u107 107)⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5643,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z7800 u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,Z3373,Z4787⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4957 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z6788,Z1105,Z1105⟩,Z2401,Z3752⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z5254,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R Z1388 u89 89),(R (R Z7253 u28 28) u108 108),(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R u84 Z2712 84),Z4206⟩,⟨⟨(R u7 Z725 7),Z5440,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1653,(R Z7632 u52 52),Z1653,Z1653⟩,(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),Z4659⟩,⟨⟨(R u84 Z903 84),(R (R Z5692 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1981 7),(R Z7830 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3430,(R Z4830 u109 109)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z4996,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1149 7),(R Z6843 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2472,Z3827⟩,⟨⟨(R (R Z541 u73 73) u107 107),(R (R Z5309 u63 63) u127 127),(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,⟨(R u84 Z1437 84),(R (R Z7358 u28 28) u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u126 Z2803 126),Z4306⟩,⟨⟨Z770,(R (R (R Z5487 u63 63) u109 109) u127 127),Z770,Z770⟩,⟨Z1771,(R Z7734 u28 28),Z1771,Z1771⟩,(R (R (R Z3121 u108 108) u122 122) u123 123),Z4694⟩,⟨⟨(R u84 Z950 84),(R Z5807 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2019 71),Z3500,(R Z4870 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z998 84),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2036,Z3519⟩,⟨⟨(R u7 Z317 7),(R Z5025 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z6849,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2500,Z3833⟩,⟨⟨Z551,Z5320,Z551,Z551⟩,⟨(R u93 Z1476 93),Z7418,(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R u126 Z2813 126),(R Z4335 u107 107)⟩,⟨⟨Z779,Z5494,Z779,Z779⟩,⟨Z1790,(R (R (R Z7744 u28 28) u98 98) u108 108),Z1790,Z1790⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4711⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4895,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1016 84),(R (R Z5851 u63 63) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2081,Z3610⟩,⟨⟨Z334,Z5047,Z334,Z334⟩,⟨(R u84 Z1220 84),(R (R Z6879 u52 52) u108 108),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R (R Z2611 u98 98) u113 113) u122 122),Z3967⟩,⟨⟨(R Z620 u29 29),Z5361,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1553,(R Z7497 u108 108),Z1553,Z1553⟩,Z2864,Z4485⟩,⟨⟨Z807,(R (R (R Z5624 u63 63) u107 107) u127 127),Z807,Z807⟩,⟨Z1833,(R Z7769 u98 98),Z1833,Z1833⟩,Z3333,Z4746⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4937,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1064 93),Z6753,(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2261,Z3661⟩,⟨⟨(R u71 Z366 71),Z5216,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z7199,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,Z2697,Z4062⟩,⟨⟨(R Z702 u110 110),(R (R Z5411 u63 63) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1633,(R (R Z7595 u28 28) u52 52),Z1633,Z1633⟩,Z2916,(R Z4627 u109 109)⟩,⟨⟨(R Z885 u20 20),(R (R Z5672 u107 107) u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1900 102),(R (R Z7810 u52 52) u98 98),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3382,Z4796⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4963,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,Z6799,Z1125,Z1125⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),Z3778⟩,⟨⟨(R u74 (R Z487 u73 73) 74),(R Z5280 u107 107),(R u74 (R Z487 u73 73) 74),(R u74 (R Z487 u73 73) 74)⟩,⟨Z1421,(R (R Z7268 u98 98) u108 108),Z1421,Z1421⟩,(R (R Z2743 u54 54) u61 61),Z4232⟩,⟨⟨(R u71 Z742 71),(R (R Z5453 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z7693 u28 28) u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3033 57),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z909,(R (R Z5707 u63 63) u127 127),Z909,Z909⟩,⟨(R u7 Z1992 7),(R (R Z7849 u52 52) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3445,(R Z4840 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4879 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1003 84),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2055,Z3545⟩,⟨⟨(R u71 Z321 71),(R Z5032 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z6858 u98 98),Z1182,Z1182⟩,(R Z2504 u110 110),Z3859⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z5326 u63 63) u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z7449 u28 28) u108 108),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2825,Z4359⟩,⟨⟨Z788,Z5499,Z788,Z788⟩,⟨(R (R Z1815 u97 97) u107 107),(R (R Z7750 u28 28) u108 108),(R (R Z1815 u97 97) u107 107),(R (R Z1815 u97 97) u107 107)⟩,(R u126 Z3304 126),Z4722⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4903 u63 63) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z1021 84),(R (R Z5856 u63 63) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2207,Z3616⟩,⟨⟨(R u7 Z338 7),(R (R Z5055 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1226 84),(R Z6961 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2632,Z3990⟩,⟨⟨(R (R Z647 u73 73) u109 109),(R Z5385 u107 107),(R (R Z647 u73 73) u109 109),(R (R Z647 u73 73) u109 109)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z7557 u108 108),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,(R Z2875 u127 127),Z4494⟩,⟨⟨Z811,(R Z5628 u109 109),Z811,Z811⟩,⟨Z1854,Z7779,Z1854,Z1854⟩,Z3351,Z4769⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4944 u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1077,(R Z6760 u108 108),Z1077,Z1077⟩,(R u46 Z2297 46),Z3690⟩,⟨⟨(R u71 Z370 71),(R (R Z5221 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,Z7220,Z1341,Z1341⟩,(R u84 Z2702 84),Z4114⟩,⟨⟨(R u7 Z713 7),Z5431,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z7613,Z1640,Z1640⟩,Z2927,(R (R (R Z4645 u63 63) u109 109) u127 127)⟩,⟨⟨(R u84 Z892 84),(R Z5677 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1966 102),(R Z7819 u108 108),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3388,(R Z4805 u109 109)⟩⟩,⟨⟨⟨Z268,Z4984,Z268,Z268⟩,⟨(R u7 Z1132 7),Z6811,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2454,Z3789⟩,⟨⟨Z499,(R Z5285 u109 109),Z499,Z499⟩,⟨Z1427,(R Z7276 u52 52),Z1427,Z1427⟩,Z2761,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R u71 Z749 71),(R Z5476 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1715,Z7713,Z1715,Z1715⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4683⟩,⟨⟨Z935,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z935,Z935⟩,(R u7 Z1997 7),Z3471,Z4844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u102 Z2067 102),Z3563⟩,⟨⟨(R u71 Z326 71),Z5036,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1202,Z6864,Z1202,Z1202⟩,(R u57 Z2515 57),Z3863⟩,⟨⟨(R u74 Z573 74),Z5347,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z7464 u98 98) u108 108),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,Z2837,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z798,(R (R Z5505 u63 63) u127 127),Z798,Z798⟩,⟨Z1819,(R (R Z7759 u28 28) u108 108),Z1819,Z1819⟩,Z3318,Z4734⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4928 u107 107),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1049 u29 29),(R (R Z5868 u63 63) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2247,Z3632⟩,⟨⟨(R u7 Z342 7),(R Z5199 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),(R Z7018 u108 108),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2637 u52 52),Z4022⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z5391 u109 109),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R u93 Z1590 93),(R Z7578 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2888,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u1 Z825 1),(R (R Z5637 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1867 u98 98),(R Z7797 u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z3357,Z4778⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4951 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6783 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u62 (R u46 Z2351 46) 62),Z3725⟩,⟨⟨(R u74 Z478 74),(R Z5249 u107 107),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R Z1364 u28 28),(R Z7248 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u84 Z2708 84),Z4193⟩,⟨⟨(R u7 Z720 7),Z5437,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,(R Z7627 u108 108),Z1650,Z1650⟩,(R u57 Z2939 57),Z4651⟩,⟨⟨Z899,(R Z5685 u109 109),Z899,Z899⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R Z7827 u108 108),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,Z3425,Z4809⟩⟩,⟨⟨⟨Z287,Z4988,Z287,Z287⟩,⟨(R u7 Z1143 7),(R Z6835 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u46 Z2465 46),Z3823⟩,⟨⟨Z515,Z5298,Z515,Z515⟩,⟨(R u84 Z1431 84),(R (R Z7288 u52 52) u108 108),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2770 u113 113) u125 125),(R Z4278 u107 107)⟩,⟨⟨Z759,(R Z5482 u109 109),Z759,Z759⟩,⟨(R Z1735 u38 38),(R Z7727 u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R u84 Z944 84),(R Z5802 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,(R u71 Z2013 71),Z3491,(R (R Z4848 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4889,Z35,Z35⟩,⟨(R u84 Z1012 84),(R (R Z5842 u63 63) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u102 Z2071 102),Z3570⟩,⟨⟨(R u71 Z330 71),Z5042,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),(R Z6870 u108 108),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3875⟩,⟨⟨(R u74 Z584 74),(R Z5355 u109 109),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u126 Z1541 126),(R Z7483 u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2852,Z4462⟩,⟨⟨Z802,(R (R Z5617 u107 107) u109 109),Z802,Z802⟩,⟨Z1825,(R (R Z7765 u28 28) u108 108),Z1825,Z1825⟩,Z3322,Z4739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4932,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R Z6723 u98 98),Z1056,Z1056⟩,Z2251,Z3645⟩,⟨⟨(R u71 Z362 71),Z5209,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1288,Z7188,Z1288,Z1288⟩,(R (R Z2663 u113 113) u123 123),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R u74 Z689 74),(R (R Z5402 u63 63) u127 127),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1614,(R Z7591 u28 28),Z1614,Z1614⟩,Z2905,(R Z4614 u107 107)⟩,⟨⟨Z864,(R (R Z5646 u63 63) u127 127),Z864,Z864⟩,⟨Z1871,(R (R Z7801 u52 52) u98 98),Z1871,Z1871⟩,Z3375,(R Z4790 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4959,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R Z6789 u108 108),Z1119,Z1119⟩,Z2402,Z3756⟩,⟨⟨(R u74 Z483 74),(R (R Z5257 u63 63) u127 127),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R (R Z1389 u89 89) u123 123),(R Z7254 u28 28),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,Z2713,(R Z4218 u107 107)⟩,⟨⟨(R u71 Z733 71),(R (R Z5442 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1654,(R (R Z7648 u28 28) u108 108),Z1654,Z1654⟩,(R u57 Z3020 57),Z4663⟩,⟨⟨(R u84 Z904 84),(R (R Z5697 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1984 7),(R Z7837 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3433,Z4832⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5001 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1158 71),(R (R Z6844 u28 28) u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2479 u64 64),Z3828⟩,⟨⟨(R (R Z543 u73 73) u107 107),(R (R Z5311 u63 63) u127 127),(R (R Z543 u73 73) u107 107),(R (R Z543 u73 73) u107 107)⟩,⟨(R u84 Z1438 84),(R Z7359 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u126 (R u102 Z2806 102) 126),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z771,Z5488,Z771,Z771⟩,⟨Z1773,(R (R Z7737 u28 28) u108 108),Z1773,Z1773⟩,(R (R Z3123 u108 108) u122 122),Z4698⟩,⟨⟨(R u84 Z952 84),(R Z5808 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u71 Z2021 71),Z3501,(R Z4871 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4876 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1000 84),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z2052 u38 38),Z3528⟩,⟨⟨(R u71 Z318 71),(R Z5026 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z6852 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2501 u108 108) u110 110),Z3835⟩,⟨⟨Z553,Z5321,Z553,Z553⟩,⟨(R u93 Z1487 93),(R Z7419 u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u126 (R u102 Z2815 102) 126),Z4347⟩,⟨⟨Z780,Z5495,Z780,Z780⟩,⟨Z1791,(R (R (R Z7746 u28 28) u52 52) u98 98),Z1791,Z1791⟩,(R u126 Z3301 126),Z4714⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4898,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),(R (R Z5852 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2194,Z3611⟩,⟨⟨(R u7 Z335 7),(R (R Z5050 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),(R Z6880 u108 108),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R Z2612 u98 98) u122 122),(R (R Z3971 u63 63) u127 127)⟩,⟨⟨Z621,(R (R Z5362 u63 63) u127 127),Z621,Z621⟩,⟨Z1558,(R Z7528 u28 28),Z1558,Z1558⟩,(R Z2872 u127 127),Z4486⟩,⟨⟨Z808,(R Z5625 u109 109),Z808,Z808⟩,⟨Z1836,(R (R Z7772 u98 98) u108 108),Z1836,Z1836⟩,Z3335,Z4747⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4939,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1067 93),(R Z6754 u28 28),(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2262,Z3663⟩,⟨⟨(R u71 Z367 71),Z5217,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u74 Z1326 74),(R Z7200 u52 52),(R u74 Z1326 74),(R u74 Z1326 74)⟩,(R u84 Z2699 84),(R Z4088 u107 107)⟩,⟨⟨Z705,(R (R Z5414 u63 63) u127 127),Z705,Z705⟩,⟨Z1634,(R Z7596 u28 28),Z1634,Z1634⟩,Z2921,(R Z4635 u109 109)⟩,⟨⟨(R Z887 u20 20),(R Z5673 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1923 u97 97) u109 109),(R (R Z7812 u98 98) u108 108),(R (R Z1923 u97 97) u109 109),(R (R Z1923 u97 97) u109 109)⟩,Z3384,(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4965 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,(R Z6802 u108 108),Z1126,Z1126⟩,(R (R Z2451 u109 109) u127 127),Z3780⟩,⟨⟨Z493,(R Z5281 u107 107),Z493,Z493⟩,⟨(R u84 Z1422 84),Z7273,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2744 u54 54) u61 61),Z4234⟩,⟨⟨(R u71 Z745 71),(R (R Z5473 u107 107) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R Z7696 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3034 57),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨Z910,(R (R Z5789 u107 107) u109 109),Z910,Z910⟩,⟨(R u7 Z1993 7),(R Z7850 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3452,(R Z4841 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4880 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u102 Z2057 102),Z3546⟩,⟨⟨(R u71 Z322 71),(R Z5033 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1191,(R (R Z6859 u98 98) u108 108),Z1191,Z1191⟩,(R (R Z2506 u108 108) u110 110),Z3860⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z5340,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R Z7450 u28 28),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,Z2826,Z4362⟩,⟨⟨Z791,Z5500,Z791,Z791⟩,⟨(R Z1816 u107 107),(R Z7751 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 Z3305 126),(R (R Z4726 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4921,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1022 84),(R (R Z5859 u63 63) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R Z2210 u41 41),Z3617⟩,⟨⟨(R u7 Z339 7),(R (R Z5056 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1227 84),(R (R Z6997 u28 28) u108 108),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2633,Z3998⟩,⟨⟨Z652,(R Z5387 u107 107),Z652,Z652⟩,⟨(R u93 Z1580 93),(R Z7561 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2876 u127 127),Z4498⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1863,(R Z7787 u108 108),Z1863,Z1863⟩,Z3352,Z4772⟩⟩,⟨⟨⟨Z163,Z4945,Z163,Z163⟩,⟨Z1079,Z6761,Z1079,Z1079⟩,(R u46 Z2299 46),Z3691⟩,⟨⟨(R u1 Z398 1),Z5235,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R Z7223 u108 108),Z1355,Z1355⟩,Z2704,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z5434 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1641,(R Z7614 u108 108),Z1641,Z1641⟩,Z2928,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R u84 Z894 84),(R Z5678 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),(R Z7823 u108 108),(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,Z3390,Z4806⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4985,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1135 7),(R Z6814 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2459,Z3803⟩,⟨⟨Z500,(R (R (R Z5291 u63 63) u109 109) u127 127),Z500,Z500⟩,⟨(R u84 Z1428 84),(R Z7283 u108 108),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2766 u113 113) u125 125),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5477 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1728,(R Z7714 u108 108),Z1728,Z1728⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4684⟩,⟨⟨(R Z938 u20 20),(R Z5799 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u71 Z2007 71),Z3472,Z4845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1009 84),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u102 Z2068 102),Z3564⟩,⟨⟨(R u71 Z327 71),Z5038,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),(R Z6865 u108 108),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u57 Z2518 57),Z3864⟩,⟨⟨(R u74 Z574 74),Z5349,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z7470 u108 108),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2838,Z4422⟩,⟨⟨Z799,(R (R Z5507 u63 63) u127 127),Z799,Z799⟩,⟨Z1820,(R (R Z7761 u28 28) u52 52),Z1820,Z1820⟩,Z3319,Z4735⟩⟩,⟨⟨⟨Z88,(R Z4929 u109 109),Z88,Z88⟩,⟨(R u93 Z1051 93),(R (R Z5871 u63 63) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2248,Z3633⟩,⟨⟨(R u7 Z343 7),Z5203,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),(R Z7027 u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2645,Z4030⟩,⟨⟨(R u74 Z679 74),(R Z5393 u109 109),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u93 Z1591 93),(R Z7588 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4594 u107 107)⟩,⟨⟨(R u65 Z843 65),Z5640,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z7798 u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z3359,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨Z189,Z4953,Z189,Z189⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6785 u98 98),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u62 (R u46 Z2358 46) 62),Z3729⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R Z5250 u109 109),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨Z1372,(R (R Z7249 u28 28) u98 98),Z1372,Z1372⟩,(R u84 Z2710 84),Z4194⟩,⟨⟨(R u7 Z722 7),Z5438,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1651,(R (R Z7628 u52 52) u108 108),Z1651,Z1651⟩,(R u57 Z2941 57),Z4652⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R Z7828 u52 52) u108 108),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,Z3427,Z4810⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z4990 u63 63) u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1146 7),(R (R Z6840 u28 28) u98 98),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u46 Z2467 46),Z3824⟩,⟨⟨Z519,(R (R Z5302 u63 63) u127 127),Z519,Z519⟩,⟨(R u84 Z1434 84),(R Z7292 u52 52),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R Z2771 u113 113) u125 125),(R Z4282 u109 109)⟩,⟨⟨Z764,(R Z5484 u109 109),Z764,Z764⟩,⟨Z1765,(R (R Z7728 u52 52) u108 108),Z1765,Z1765⟩,(R (R Z3119 u122 122) u123 123),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u84 Z945 84),(R Z5804 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u71 Z2016 71),Z3495,(R (R Z4868 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4891,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1013 84),(R (R Z5846 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u102 Z2072 102),Z3579⟩,⟨⟨(R u71 Z331 71),Z5043,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R Z6874 u108 108),Z1210,Z1210⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3881⟩,⟨⟨(R u74 Z586 74),Z5356,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u126 Z1542 126),(R (R Z7484 u52 52) u108 108),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2854,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z803,(R Z5619 u107 107),Z803,Z803⟩,⟨Z1827,(R (R Z7766 u28 28) u52 52),Z1827,Z1827⟩,Z3325,(R Z4742 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4933,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1058 93),Z6724,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2252,Z3647⟩,⟨⟨(R u71 Z363 71),Z5210,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7192 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2664 u123 123),(R (R Z4047 u63 63) u127 127)⟩,⟨⟨(R u74 Z690 74),Z5403,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7592 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2909,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨Z873,(R (R Z5649 u63 63) u127 127),Z873,Z873⟩,⟨Z1885,(R Z7802 u98 98),Z1885,Z1885⟩,Z3376,(R Z4791 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4960,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z6791 u52 52),Z1121,Z1121⟩,Z2423,Z3762⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R (R Z5277 u107 107) u109 109),(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R Z7255 u28 28) u52 52),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,Z2719,(R Z4223 u109 109)⟩,⟨⟨(R u71 Z736 71),(R Z5445 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1655,(R Z7660 u98 98),Z1655,Z1655⟩,(R u57 Z3021 57),Z4666⟩,⟨⟨(R u84 Z905 84),(R (R Z5701 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1986 7),(R Z7843 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3437,Z4834⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5022 u107 107),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1163 71),(R Z6845 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2488,Z3829⟩,⟨⟨(R Z544 u107 107),(R (R Z5312 u63 63) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1440 84),(R Z7379 u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u126 Z2807 126),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z774,Z5489,Z774,Z774⟩,⟨Z1782,(R Z7738 u28 28),Z1782,Z1782⟩,(R u126 Z3201 126),Z4702⟩,⟨⟨Z958,(R (R (R Z5810 u63 63) u107 107) u127 127),Z958,Z958⟩,(R u71 Z2022 71),Z3503,(R Z4872 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19787 ok19787)
