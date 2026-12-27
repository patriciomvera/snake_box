import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s33048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 7969930297422576746566) (lf 90117)) (node (lf 1035923583015338118) (lf 136348502573176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175202411205714526218) (lf 810742497369554988) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132507192090855) (lf 936857581996605510) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 106507) (lf 12885426187) (lf 106507) (lf 106507)) (node (lf 11216124835161333678096) (lf 1053925882802733080) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1761367) (lf 8855274923874838855732) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 7969885227341442498568) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 98965107228724) (lf 14161191059) (lf 14161191059)) (node (lf 4362510361) (lf 105558217064476) (lf 4362510361) (lf 4362510361)) (node (lf 1728667) (lf 1116992771199762486) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 7969786154746709934100) (lf 3375389) (lf 3375389))) (node (node (lf 1279055281468424212) (lf 117657073008716) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362575921) (lf 131953878499386) (lf 4362575921) (lf 4362575921)) (node (lf 131407143526567) (lf 1080992560946430024) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 7969786164642314584102) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204359) (lf 963853892201398296) (lf 8781695128555888640080) (lf 1204359)) (node (lf 8633913991695816810634) (lf 10201235480) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12249124497688531337228) (lf 8855274919476792344620) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856913489) (lf 7453115184498247565320) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 94567463469188) (lf 16644104312) (lf 94567463469188) (lf 94567463469188)) (node (lf 3959857203) (lf 786460) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 1116991671688036404) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 6124985642184786214924) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 810731505810817156) (lf 1053942375476805643) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 1117019159478976540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609909481630) (lf 963872580610621498) (lf 122609909481630) (lf 122609909481630)) (node (lf 3309867) (lf 7969741119849947774998) (lf 3309867) (lf 3309867))) (node (node (lf 12819095707) (lf 126452897726548) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 786504) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642313) (lf 1117024657037197388) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277145) (lf 8560226090190170095654) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9463472261) (lf 105557411463179) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 810731502253277208) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 94566456295468) (lf 13893198023) (lf 13893198023)) (node (lf 1085498367650955440) (lf 6272586614173472079880) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1433739) (lf 963864884028997643) (lf 1433739) (lf 1433739)) (node (lf 93091568025196665124454420) (lf 94566456066076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 1035926878798266420) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 7231799293808627335180) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118209782210711) (lf 1053944576715079738) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 11543756844) (lf 4362575925) (lf 4362575925)) (node (lf 15772442787) (lf 1053947873035124800) (lf 15772442787) (lf 15772442787)) (node (lf 3309881) (lf 7969885235038023893014) (lf 3309881) (lf 3309881))) (node (node (lf 11208532131) (lf 1053959967663112203) (lf 11208532131) (lf 11208532131)) (node (lf 118211393151171) (lf 15435874388) (lf 118211393151171) (lf 118211393151171)) (node (lf 109412288176133265261609002) (lf 131949851967572) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342697) (lf 7969849220534656024624) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1237127) (lf 131950724382748) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 963853888912949272) (lf 11879702699) (lf 11879702699)) (node (lf 14027440272) (lf 1053936879261270060) (lf 14027440272) (lf 14027440272)) (node (lf 2023651) (lf 7674638242969750470664) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 98961147199499) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 963870381587218460) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 9150449851752004452406) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 8560081960708442816524) (lf 3162383) (lf 3162383))) (node (node (lf 119307280507029) (lf 5637734411) (lf 119307280507029) (lf 119307280507029)) (node (lf 96114251527134608588390430) (lf 12214403126) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 56631493189671) (lf 6443139144) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195205) (lf 7969903251635556663322) (lf 3195205) (lf 3195205))) (node (node (lf 12148056227) (lf 136348502524000) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745223) (lf 128658296356966) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584194637) (lf 1117024657037197408) (lf 7584194637) (lf 7584194637)) (node (lf 3506545) (lf 8560181067388035842110) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 8560262136579375169606) (lf 155659)) (node (lf 1400875) (lf 774702701744455704) (lf 1400875) (lf 1400875)) (node (lf 129206509461699) (lf 810742499382820908) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192058031) (lf 1071971068376105040) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155211) (lf 622603) (lf 1155211) (lf 1155211)) (node (lf 132504104607919) (lf 8855491081263790243864) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470535) (lf 864790089602433076) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986667575) (lf 7674755336560062316552) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 864791188308672523) (lf 12013756563) (lf 12013756563)) (node (lf 1405158271735988248) (lf 1116998268757737500) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 14161633435) (lf 963870384271835190) (lf 14161633435) (lf 14161633435)) (node (lf 3490077) (lf 8191246162823429537812) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 128649974611979) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 12885524544) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 131949851967560) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 8191210143922015158310) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 1080947482513244184) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 131951596797976) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 864785691555921964) (lf 6376005711) (lf 6376005711)) (node (lf 62129454063665) (lf 7674512142180183867400) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385035) (lf 1032203) (lf 385035) (lf 385035)) (node (lf 12148170915) (lf 16643981340) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631447) (lf 1053941275965358132) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712007896) (lf 7231790286609372577804) (lf 16712007896) (lf 16712007896))) (node (node (lf 47830836387863) (lf 1116992772206690358) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911276715) (lf 100067101294636) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556818512) (lf 102263037689914) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211569) (lf 7969759134248457289750) (lf 3211569) (lf 3211569))) (node (node (lf 14966841503) (lf 131950724382804) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 16643981384) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361844068098120) (lf 1080981565829988436) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3318163) (lf 8781650069469870669862) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 5100503051) (lf 10000375941) (lf 10000375941)) (node (lf 96768634421388) (lf 8633895965198249279512) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714439) (lf 1116987273641558060) (lf 16040714439) (lf 16040714439)) (node (lf 958547) (lf 7010510420318724866056) (lf 958547) (lf 958547))) (node (node (lf 1695879) (lf 1080958477897957420) (lf 1695879) (lf 1695879)) (node (lf 99517749035156) (lf 98960878764060) (lf 99517749035156) (lf 99517749035156)) (node (lf 48934106603545) (lf 1116991672091082804) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 7969687071156861091852) (lf 3318163) (lf 3318163))) (node (node (lf 7896026205551489900678) (lf 102263037575179) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094074909) (lf 12080185396) (lf 4094074909) (lf 4094074909)) (node (lf 15637979301) (lf 1116998268757901376) (lf 15637979301) (lf 15637979301)) (node (lf 3506491) (lf 7969930271034297679894) (lf 3506491) (lf 3506491))) (node (node (lf 11476983971) (lf 1080981567642140758) (lf 11476983971) (lf 11476983971)) (node (lf 963883583311200390) (lf 1032276) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407411962059) (lf 1080981565830070358) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506539) (lf 7674737344151785357360) (lf 3506539) (lf 3506539)))) (node (node (node (lf 40133852209157) (lf 8455946251) (lf 40133852209157) (lf 40133852209157)) (node (lf 11745452199) (lf 1080947480969412632) (lf 11745452199) (lf 11745452199)) (node (lf 16107839632) (lf 819754093060210740) (lf 16107839632) (lf 16107839632)) (node (lf 1859763) (lf 7674701293364533772296) (lf 1859763) (lf 1859763))) (node (node (lf 1187977) (lf 963869285364187188) (lf 1187977) (lf 1187977)) (node (lf 855784546461073558) (lf 1116992771199516700) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426767385) (lf 1053942375476953142) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 7674737324360576057356) (lf 3293455) (lf 3293455))) (node (node (lf 10268876937) (lf 9060483144) (lf 10268876937) (lf 10268876937)) (node (lf 106115691405471) (lf 12214599734) (lf 106115691405471) (lf 106115691405471)) (node (lf 108203214782563847118798886) (lf 8456405064) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 7674611236765148987428) (lf 3227975) (lf 3227975))) (node (node (lf 12148056197) (lf 1053968765970890854) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874309) (lf 131957099724906) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856929895) (lf 1080990362862747750) (lf 62129856929895) (lf 62129856929895)) (node (lf 3375481) (lf 8560262132181328658494) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 7969930299621600002122) (lf 548883)) (node (lf 90068884478223274941366282) (lf 1116976278524887064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 8486322023603420708908) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913796782) (lf 5534653800828964536328) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1155085) (lf 786443) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 12080021532) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151126) (lf 8633941016587685855284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 8781587002582412951560) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 100064886882358) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 136347495497756) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 1035927978309894198) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 8560262109091584475156) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 136347495530507) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 126456722931776) (lf 5570617411) (lf 5570617411)) (node (lf 8781695141208057757862) (lf 1053959967663112268) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424597) (lf 7674728331454972461094) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 229387) (lf 1597603) (lf 1597603)) (node (lf 59926403964965) (lf 6715389545532692463640) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731147) (lf 9150449846254446313516) (lf 7449731147) (lf 7449731147)) (node (lf 13577312604388730732592) (lf 7010438362724686807048) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 647215) (lf 819749693805658123) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 837764092583575580) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 98962489638964) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007725) (lf 7969660049559096819724) (lf 1007725) (lf 1007725))) (node (node (lf 84023517546404981246148614) (lf 864793387331960843) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466155454618) (lf 11543347244) (lf 104466155454618) (lf 104466155454618)) (node (lf 1892579) (lf 102263037788218) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 7969849206241004863510) (lf 3375413) (lf 3375413))) (node (node (lf 12886196376) (lf 9060728916) (lf 12886196376) (lf 12886196376)) (node (lf 1630279) (lf 786508) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 136347495694420) (lf 16712081641) (lf 16712081641)) (node (lf 3473761) (lf 8781505956480817807402) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221666949) (lf 117653515763723) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 8633913979596758794264) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 1116987273641623596) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 7969741112153366380552) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 819754091852234763) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228309031) (lf 1053941275965161500) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882121) (lf 8633913996089433210934) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 8560027917512914272268) (lf 3383707) (lf 3383707))) (node (node (lf 1677910037) (lf 105558753935371) (lf 1677910037) (lf 1677910037)) (node (lf 35738356244511) (lf 12080382004) (lf 35738356244511) (lf 35738356244511)) (node (lf 15168209060) (lf 1116998268757999680) (lf 15168209060) (lf 15168209060)) (node (lf 3277119) (lf 8560262110191096102934) (lf 3277119) (lf 3277119))) (node (node (lf 15235113123) (lf 117656200593419) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 131955757547606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130857656139978) (lf 8855491115348650704982) (lf 130857656139978) (lf 130857656139978)) (node (lf 3260783) (lf 8560262124484747264048) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9740205143286557491204) (lf 12080701492) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040452263) (lf 1080947480969445400) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 819754094670823476) (lf 14430134467) (lf 14430134467)) (node (lf 958549) (lf 7305793433487435923464) (lf 958549) (lf 958549))) (node (node (lf 1712273) (lf 1035926879402246196) (lf 1712273) (lf 1712273)) (node (lf 1107989974220062870) (lf 102260219002908) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16644776150) (lf 1035927976699068470) (lf 16644776150) (lf 16644776150)) (node (lf 3277079) (lf 6272568606372032331796) (lf 3277079) (lf 3277079))) (node (node (lf 972861642219094152) (lf 128649974579211) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864796144299327662) (lf 136351656640566) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 128108608643239) (lf 117656200593480) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408201) (lf 7969786163542802956324) (lf 3408201) (lf 3408201))) (node (node (lf 10846928735012479320070) (lf 1080992560946429963) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 16107159664) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574799) (lf 1117021358905032810) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473785) (lf 7969885260326791331908) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 10201653272) (lf 8560262142076933308496) (lf 1138821)) (node (lf 129205167038635) (lf 102264782405656) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 837764093523214380) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 6272523563778688778248) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 95117487743109) (lf 15436177510) (lf 95117487743109) (lf 95117487743109)) (node (lf 1080969475564880016) (lf 589852) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441748119) (lf 963869282075738164) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 8560289124092278980616) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190675) (lf 963870385144250422) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638576115739) (lf 117654187327516) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364418591) (lf 864793387868880954) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326247) (lf 6272631657866327261206) (lf 3326247) (lf 3326247))) (node (node (lf 1302679) (lf 117653516222475) (lf 1302679) (lf 1302679)) (node (lf 14161584323) (lf 12885934144) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 126452293746764) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 8191246172719034187814) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 98965375057948) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 810731500642664472) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448523) (lf 94564443029548) (lf 14027448523) (lf 14027448523)) (node (lf 132506789224625) (lf 7969669054559328321544) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302673) (lf 94567328710700) (lf 1302673) (lf 1302673)) (node (lf 1482805) (lf 1035922479140667420) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 8486466143189543338036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826438225983) (lf 6051207673089068548108) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118207768879251) (lf 102263910203450) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575931) (lf 126455380754476) (lf 4362575931) (lf 4362575931)) (node (lf 15772475619) (lf 105559559307328) (lf 15772475619) (lf 15772475619)) (node (lf 3178809) (lf 7453367393773962166294) (lf 3178809) (lf 3178809))) (node (node (lf 1335331) (lf 117654187327499) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 16643981388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930564976683) (lf 126452293746772) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359079) (lf 7969930282029413957674) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 126452897726492) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 864774697781821464) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 1116987273641721900) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 7231889363602151653384) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 864790088797028363) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 837769590141796380) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 864791189650931766) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 7969759128750899150860) (lf 3260681) (lf 3260681))) (node (node (lf 1677893641) (lf 1053947873035026443) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705591) (lf 136351522422836) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616135) (lf 1116998269160849472) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408193) (lf 8560036932408750424090) (lf 3408193) (lf 3408193))) (node (node (lf 1315075282931302404) (lf 128649974775819) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 40136939708425) (lf 15704342624) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071985919098699946) (lf 1080981566769725526) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3375473) (lf 7969876249829001691198) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79174032212100) (lf 12214255627) (lf 79174032212100) (lf 79174032212100)) (node (lf 11215908654132681342992) (lf 1053925882802634776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308436063486623812) (lf 837768491569725492) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147495) (lf 8191237149027105013768) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 1080962875944468532) (lf 1812127763) (lf 1812127763)) (node (lf 8120623157) (lf 1080966172666970140) (lf 8120623157) (lf 8120623157)) (node (lf 16644776088) (lf 963870381587464246) (lf 16644776088) (lf 16644776088)) (node (lf 3195163) (lf 7969669061156398088212) (lf 3195163) (lf 3195163))) (node (node (lf 12550660251) (lf 9329164360) (lf 12550660251) (lf 12550660251)) (node (lf 860289795624386718) (lf 12482936890) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 135805324288199) (lf 8456503368) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244363) (lf 7969930278730879074340) (lf 3244363) (lf 3244363))) (node (node (lf 88859811120685952352403462) (lf 128651317035019) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 810742495758942252) (lf 57730333745161) (lf 57730333745161)) (node (lf 110620845065368920025317422) (lf 765688910319009804) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3375485) (lf 7969930296323065118788) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 8191291226307494019142) (lf 155653)) (node (lf 1035927981061849222) (lf 136347898544139) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 8633886968994110799916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090831) (lf 936859781019861066) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 221195) (lf 12886040640) (lf 221195) (lf 221195)) (node (lf 11216124835161333661712) (lf 1080947480969609240) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232775721031) (lf 9150422829054728552500) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 8191246156226359771144) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 98964502642699) (lf 10403111059) (lf 10403111059)) (node (lf 8120705077) (lf 105558753935388) (lf 8120705077) (lf 8120705077)) (node (lf 1663131) (lf 100064014532662) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 7453367392674450538516) (lf 3391773) (lf 3391773))) (node (node (lf 1279055281468424204) (lf 6443073547) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1441187619047702576) (lf 136351925076026) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 127008828350631) (lf 1117021358502264904) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490125) (lf 7231979452087373643814) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335431) (lf 83571944194072) (lf 8781695132953935151192) (lf 1335431)) (node (lf 8633913990596238000266) (lf 10201333784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 9150422824656682041388) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 7674476113383164837896) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253969) (lf 16643981323) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 15435874332) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 98964502806580) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712122600) (lf 6272559594774731063308) (lf 16712122600) (lf 16712122600))) (node (node (lf 98966046916740) (lf 1053942377691824182) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550600218) (lf 1117024657037197340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690018385) (lf 102261024423994) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326251) (lf 8191102048734865047574) (lf 3326251) (lf 3326251))) (node (node (lf 14966579355) (lf 126453166162004) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 15435874376) (lf 15235375299) (lf 15235375299)) (node (lf 1621357445551800392) (lf 117654187327572) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3342681) (lf 8191327237512327004198) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10000343173) (lf 9060286492) (lf 10000343173) (lf 10000343173)) (node (lf 96768634470564) (lf 9150395792063801491480) (lf 96768634470564) (lf 96768634470564)) (node (lf 14966972619) (lf 94563637755948) (lf 14966972619) (lf 14966972619)) (node (lf 132506722107568) (lf 7674539163777948139528) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1695883) (lf 963864887586111532) (lf 1695883) (lf 1695883)) (node (lf 99517816152213) (lf 819754091852234780) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 9150639001836842729524) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 7453160222693544607756) (lf 3187075) (lf 3187075))) (node (node (lf 6715326495144419672198) (lf 1080966172666970123) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575917) (lf 100067638165556) (lf 4362575917) (lf 4362575917)) (node (lf 15638225093) (lf 1080969471202000960) (lf 15638225093) (lf 15638225093)) (node (lf 3359035) (lf 8191246163922941165590) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 1053959969877868630) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 15704342612) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133265261412394) (lf 136347898544212) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359083) (lf 7305793455477668479024) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 136347495137291) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 83569326751768) (lf 11879702695) (lf 11879702695)) (node (lf 131955422773392) (lf 9150666019036560490540) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023635) (lf 7969786148149640167432) (lf 2023635) (lf 2023635))) (node (node (lf 1187981) (lf 98965375254580) (lf 1187981) (lf 1187981)) (node (lf 135802505322663) (lf 100062001020956) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769417) (lf 100061195862070) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 7969849200743446724620) (lf 3211535) (lf 3211535))) (node (node (lf 10268893321) (lf 9328820296) (lf 10268893321) (lf 10268893321)) (node (lf 96114251522628260181950494) (lf 12214435894) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029808136231) (lf 128649974677576) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227973) (lf 7969930273233320935450) (lf 3227973) (lf 3227973))) (node (node (lf 99517413499013) (lf 136348770959456) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 131956831289446) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194605) (lf 136347898544224) (lf 7584194605) (lf 7584194605)) (node (lf 3359091) (lf 8781541996272953114686) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3408255) (lf 8781623065464292442182) (lf 286731)) (node (lf 58827831877675) (lf 819738698689249304) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772278987) (lf 7084369473998944649260) (lf 15772278987) (lf 15772278987)) (node (lf 131407411994831) (lf 1044953869060997208) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269899) (lf 1106004) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 9150638986443679940632) (lf 106114751766673) (lf 106114751766673)) (node (lf 65427317907527) (lf 864790090139303988) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130791) (lf 7969903241739952013320) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 864791193341919286) (lf 14161240211) (lf 14161240211)) (node (lf 11511308769138041061400) (lf 105561572507676) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 122059885199514) (lf 1053942375477149750) (lf 122059885199514) (lf 122059885199514)) (node (lf 3522845) (lf 7674755343157132083220) (lf 3522845) (lf 3522845))) (node (node (lf 2080595991) (lf 128652189450316) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 12885590080) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 136347898544200) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342673) (lf 8560145025396877279270) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 1080947480969019403) (lf 1597579) (lf 1597579)) (node (lf 33538393350187) (lf 136349643374616) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449747535) (lf 864785692092792876) (lf 7449747535) (lf 7449747535)) (node (lf 13577312605488510992464) (lf 7969660047360073564168) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 385031) (lf 1138814) (lf 385031) (lf 385031)) (node (lf 12148170899) (lf 1032220) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1080962874132234292) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 7305577262904345001996) (lf 1040507) (lf 1040507))) (node (node (lf 47832447000599) (lf 1116992772475125814) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276699) (lf 102266124582956) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556769360) (lf 102261024522298) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244337) (lf 7969786155846221561878) (lf 3244337) (lf 3244337))) (node (node (lf 12953313433) (lf 136348502523988) (lf 12953313433) (lf 12953313433)) (node (lf 11953832472922519257092) (lf 1032264) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175145191) (lf 1117010363385823316) (lf 16175145191) (lf 16175145191)) (node (lf 3375457) (lf 7969786166841337839658) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 9328754716) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 9150404799263056248856) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 94564443127852) (lf 16040845519) (lf 16040845519)) (node (lf 958515) (lf 7231871349203642138632) (lf 958515) (lf 958515))) (node (node (lf 1433759) (lf 1116987273641295883) (lf 1433759) (lf 1433759)) (node (lf 12148048020) (lf 98961684070428) (lf 12148048020) (lf 12148048020)) (node (lf 53332287348809) (lf 7084387493895012302902) (lf 53332287348809) (lf 53332287348809)) (node (lf 3350935) (lf 6272631652368769122316) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551422750854) (lf 102263910547514) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 12080218164) (lf 4094009373) (lf 4094009373)) (node (lf 15571108036) (lf 105561572671552) (lf 15571108036) (lf 15571108036)) (node (lf 3522875) (lf 8560226081394077073430) (lf 3522875) (lf 3522875))) (node (node (lf 12013854883) (lf 1117010364392734806) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 14362083414) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962027) (lf 1117010363385905238) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539307) (lf 7969885249331675054128) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9739988966106397196292) (lf 9329164316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226795) (lf 1116976278525247512) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 819754093328646196) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 7969849198544423469064) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 963869282075574283) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974220161190) (lf 100064014286876) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103971162662587912732344344) (lf 1116992771199664182) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326223) (lf 7969930265536739541004) (lf 3326223) (lf 3326223))) (node (node (lf 14563877013) (lf 6443040779) (lf 14563877013) (lf 14563877013)) (node (lf 106115691372719) (lf 126456051843126) (lf 106115691372719) (lf 106115691372719)) (node (lf 108203214755541699262988326) (lf 117654187327560) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260743) (lf 7969759141945038684196) (lf 3260743) (lf 3260743))) (node (node (lf 810742502000967812) (lf 1117019160485757030) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 136355146301546) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574827) (lf 1117019159881777254) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408249) (lf 8781623061066245931070) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 8560226109981379395658) (lf 548899)) (node (lf 90068884532267569981440010) (lf 94568200896536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162635) (lf 8855256905078282829868) (lf 59928820162635) (lf 59928820162635)) (node (lf 8855513644349823500462) (lf 5682227753418909384712) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42333143965709) (lf 1138784) (lf 42333143965709) (lf 42333143965709)) (node (lf 864788446912544912) (lf 12214255644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511405016791359471638) (lf 9150449850652492824628) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781943) (lf 8191327221019652587528) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 100064618512438) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638710399003) (lf 8456306716) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690001951) (lf 8855491097756464660534) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227943) (lf 6125012669280108625942) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 8456339467) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 128655746220096) (lf 6644359235) (lf 6644359235)) (node (lf 9076843046387410583718) (lf 117656200593484) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473749) (lf 7969876236634862157862) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7158066364012550996100) (lf 1138716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 774702704428941336) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 864785694911365164) (lf 6375989319) (lf 6375989319)) (node (lf 132507192074449) (lf 7231799291609604079624) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81605370723245044590002182) (lf 819749699509993516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 864785690750451740) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 1035926877187506228) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007677) (lf 8191020978444014092300) (lf 1007677) (lf 1007677))) (node (node (lf 84023517546408279848181766) (lf 102263910105146) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466155389082) (lf 11543412780) (lf 104466155389082) (lf 104466155389082)) (node (lf 1925347) (lf 1053944575842664506) (lf 1925347) (lf 1925347)) (node (lf 3424565) (lf 8191210135125922136086) (lf 3424565) (lf 3424565))) (node (node (lf 12886196368) (lf 8456405003) (lf 12886196368) (lf 12886196368)) (node (lf 56630687899719) (lf 15435874380) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355549880550) (lf 8456503380) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490145) (lf 7305793452179133595690) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 117657073008668) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 9150422813661565763608) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 8634040091381441675308) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 8191102041038283653128) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 819754097556504628) (lf 1187857) (lf 1187857)) (node (lf 4228309015) (lf 1080962874132037660) (lf 4228309015) (lf 4228309015)) (node (lf 48934106505241) (lf 9150422830154240180278) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 7231889365801174908940) (lf 3178761) (lf 3178761))) (node (node (lf 1677910025) (lf 963875879145439243) (lf 1677910025) (lf 1677910025)) (node (lf 69823350956091) (lf 126455917625396) (lf 69823350956091) (lf 69823350956091)) (node (lf 15570862244) (lf 8855491103254022799424) (lf 15570862244) (lf 15570862244)) (node (lf 3309887) (lf 8781623039076013375510) (lf 3309887) (lf 3309887))) (node (node (lf 8338730055520019054755) (lf 117657073336406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 136353804124246) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857656139946) (lf 9150639020528540401750) (lf 130857656139946) (lf 130857656139946)) (node (lf 3285391) (lf 8781623053369664536624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205143287027277830) (lf 12080021515) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040583343) (lf 1116976278525280280) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 8486322028001467220020) (lf 14430134419) (lf 14430134419)) (node (lf 958517) (lf 7453367386077380771848) (lf 958517) (lf 958517))) (node (node (lf 14027202705) (lf 1035926879670681652) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 102261024309276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376728) (lf 1053942375476985910) (lf 14564376728) (lf 14564376728)) (node (lf 3293463) (lf 7010438369321756573716) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 128652189450312) (lf 1269787) (lf 1269787)) (node (lf 864796144299327646) (lf 12214845494) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 135805726957799) (lf 128649974775880) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457353) (lf 8560081973902582349860) (lf 3457353) (lf 3457353))) (node (node (lf 10847144907794593103878) (lf 1080992562758418538) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333810761) (lf 16644030584) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826572574767) (lf 1117024657439916144) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506553) (lf 8560181070686570725444) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 774702701744422923) (lf 8781623070961850581072) (lf 1204357)) (node (lf 129205167055019) (lf 105563317338136) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124497688531386436) (lf 837764094328520748) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1974385) (lf 6493884492663606050824) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 15704612970) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080969475564863632) (lf 622620) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610110881991) (lf 98962489540660) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147497) (lf 5534689831825006821388) (lf 8121147497) (lf 8121147497))) (node (node (lf 99516071190661) (lf 100064618610742) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576050203) (lf 1035945568885194780) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424395685918) (lf 864793388674187322) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162411) (lf 6493992586751244533782) (lf 3162411) (lf 3162411))) (node (node (lf 1564831) (lf 117657073008724) (lf 1564831) (lf 1564831)) (node (lf 15235326147) (lf 622664) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642343) (lf 1080992560946430028) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408215) (lf 8560181054193896308774) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483101701) (lf 100064886702108) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 810731500911099928) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448519) (lf 1053936877918814252) (lf 14027448519) (lf 14027448519)) (node (lf 132507124957392) (lf 8191029983444245594120) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1433745) (lf 94567328743468) (lf 1433745) (lf 1433745)) (node (lf 3557187605) (lf 1053936877918584860) (lf 3557187605) (lf 3557187605)) (node (lf 9076770979996205891734) (lf 1116991671688233012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902529118) (lf 6272568601973985820684) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100615985504407) (lf 963872580610506763) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124085) (lf 128654404042796) (lf 4094124085) (lf 4094124085)) (node (lf 15504007363) (lf 1116998268757803072) (lf 15504007363) (lf 15504007363)) (node (lf 3211577) (lf 7674728322658879438870) (lf 3211577) (lf 3211577))) (node (node (lf 2617548835) (lf 117657073090646) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1032268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 1080992560946430036) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 8560226092389193351210) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 126453166161948) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 864774699795087384) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 1035922480751755308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 7674611221371986198536) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 98965106786356) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 864791188308672540) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 864791190456238134) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293449) (lf 8560054939110678544396) (lf 3293449) (lf 3293449))) (node (node (lf 5972893717) (lf 1080969471201902603) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705567) (lf 12080627764) (lf 69823216705567) (lf 69823216705567)) (node (lf 61029942616103) (lf 128649974612040) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506497) (lf 7969759136447480545306) (lf 3506497) (lf 3506497))) (node (node (lf 1315079680977813508) (lf 128652189450336) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 48933703852103) (lf 16107044960) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584194667) (lf 1117010363788755030) (lf 7584194667) (lf 7584194667)) (node (lf 3408241) (lf 8560172060188781084734) (lf 3408241) (lf 3408241)))) (node (node (node (lf 83572078723204) (lf 12214951990) (lf 83572078723204) (lf 83572078723204)) (node (lf 11216124835161333678124) (lf 1116976278525345816) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12544308436063486623764) (lf 837768493180338228) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147479) (lf 8560172030501967134728) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 1116991672695062580) (lf 10134659219) (lf 10134659219)) (node (lf 4362526745) (lf 1116994970222805020) (lf 4362526745) (lf 4362526745)) (node (lf 1827019) (lf 100062001266742) (lf 1827019) (lf 1827019)) (node (lf 3244315) (lf 8191029990041315360788) (lf 3244315) (lf 3244315))) (node (node (lf 12550627475) (lf 5637767179) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 12483035194) (lf 1581121) (lf 1581121)) (node (lf 135805324288167) (lf 1053968763756265544) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342667) (lf 8560262117887677497380) (lf 3342667) (lf 3342667))) (node (node (lf 127005875298467) (lf 128652189614186) (lf 127005875298467) (lf 127005875298467)) (node (lf 99135754527527676485877828) (lf 810742496027377708) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 110621361578709332567638062) (lf 909808496844292116) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3391869) (lf 8560226106682844512324) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 8560226107782356140102) (lf 286725)) (node (lf 1035927981531652230) (lf 136348771008632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175328513094792527882) (lf 8855247897879028072492) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192090799) (lf 999913474338046032) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 352267) (lf 1105992) (lf 352267) (lf 352267)) (node (lf 106114751783085) (lf 1116976278525444120) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 837768495193604148) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 8560181037701221892104) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 98965375664180) (lf 12013723795) (lf 12013723795)) (node (lf 8120606745) (lf 1035933474257109020) (lf 8120606745) (lf 8120606745)) (node (lf 14967005339) (lf 963870382258569270) (lf 14967005339) (lf 14967005339)) (node (lf 3440925) (lf 7674728321559367811092) (lf 3440925) (lf 3440925))) (node (node (lf 10478020865789331144716) (lf 9328918604) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575601) (lf 12483280954) (lf 12953575601) (lf 12953575601)) (node (lf 135805726941383) (lf 128651317035080) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178833) (lf 7305766428382346068006) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 83569326358539) (lf 8781695136252470034526) (lf 1597575)) (node (lf 8633913991695749628042) (lf 126454038577176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 837764097147093036) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 7969624018563054534664) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385041) (lf 16644137080) (lf 385041) (lf 385041)) (node (lf 12282405043) (lf 15704342556) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415255) (lf 98961684267060) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712122584) (lf 6493920523659648335884) (lf 16712122584) (lf 16712122584))) (node (node (lf 98966248267908) (lf 1080963975187660854) (lf 98966248267908) (lf 98966248267908)) (node (lf 94905178115550791936065562) (lf 136347898544156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401457315920) (lf 1053944574500208698) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457325) (lf 8781397859094644441110) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 128649974677515) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 15704342600) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1621361843598311496) (lf 1035945568885194836) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3277151) (lf 8560262118987189125158) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074084997) (lf 4832067595) (lf 11074084997) (lf 11074084997)) (node (lf 96768634470540) (lf 810731504266543128) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714443) (lf 1053936877918847020) (lf 16040714443) (lf 16040714443)) (node (lf 974965) (lf 6272631650169745866760) (lf 974965) (lf 974965))) (node (node (lf 1302663) (lf 94567328907308) (lf 1302663) (lf 1302663)) (node (lf 12148162724) (lf 837768490630152220) (lf 12148162724) (lf 12148162724)) (node (lf 48934106603593) (lf 1053941277307781172) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 7674521151578461880332) (lf 3227907) (lf 3227907))) (node (node (lf 7895918115861830975622) (lf 1116994970222805003) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575901) (lf 102266661453876) (lf 4362575901) (lf 4362575901)) (node (lf 15638225061) (lf 1116998268757835840) (lf 15638225061) (lf 15638225061)) (node (lf 3391803) (lf 8560181045397803286550) (lf 3391803) (lf 3391803))) (node (node (lf 12013838499) (lf 1080981567373705302) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 16107044948) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288167125515646877738) (lf 1035945568885276758) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391851) (lf 7674728336952530599984) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 136348770959388) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 1035911484024619032) (lf 12819243183) (lf 12819243183)) (node (lf 131955422773392) (lf 1080958477025542188) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023603) (lf 7231979435594699227144) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 98961684070411) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 1035927976698888220) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287234073) (lf 963870381587365942) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 7674728317161321299980) (lf 3244303) (lf 3244303))) (node (node (lf 14563877015) (lf 117656804573256) (lf 14563877015) (lf 14563877015)) (node (lf 106115691405495) (lf 12214501430) (lf 106115691405495) (lf 106115691405495)) (node (lf 65427854647335) (lf 131948912214088) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162439) (lf 8560262112390119358490) (lf 3162439) (lf 3162439))) (node (node (lf 12148121765) (lf 8456503307) (lf 12148121765) (lf 12148121765)) (node (lf 57729259986953) (lf 136354877866086) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315497005) (lf 9150639029324633423974) (lf 7315497005) (lf 7315497005)) (node (lf 3473779) (lf 7969903271426765963326) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548875) (lf 3441023) (lf 8560289158177139441734) (lf 548875)) (node (lf 58827831894059) (lf 83567984214040) (lf 58827831894059) (lf 58827831894059)) (node (lf 15772246211) (lf 819749695013699628) (lf 15772246211) (lf 15772246211)) (node (lf 131407411994799) (lf 1071978764957499486) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1400971) (lf 14362402902) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 1116976278928293912) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 864790090944610356) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 7969930263337716285448) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 100064618414134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058732671000) (lf 128649974579228) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 1826911) (lf 1116992771199860790) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 7969930269934786052116) (lf 3195173) (lf 3195173))) (node (node (lf 4228112411) (lf 131948912148491) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 117660629778496) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394310) (lf 128649974677580) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375445) (lf 8781505954281794551846) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 1116976279532273688) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 10201579544) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 864785692898099244) (lf 5302214727) (lf 5302214727)) (node (lf 13577312605488510992432) (lf 6124994647185017716744) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 385055) (lf 810742494416699403) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 810742494416699420) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068487) (lf 1116991671688069172) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007723) (lf 7453151215494289850380) (lf 1007723) (lf 1007723))) (node (node (lf 84022336846697872777953286) (lf 100064618856502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 105564659515436) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 1053944574500307002) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 7305766419586253045782) (lf 3309873) (lf 3309873))) (node (node (lf 12953264273) (lf 136347495596043) (lf 12953264273) (lf 12953264273)) (node (lf 11953868501719538221060) (lf 688204) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16712016103) (lf 128649974775892) (lf 16712016103) (lf 16712016103)) (node (lf 3408225) (lf 8560081977201117233194) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 5637373963) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 819738703521300504) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1053936877918912556) (lf 1712209) (lf 1712209)) (node (lf 1007735) (lf 7305658325498614562824) (lf 1007735) (lf 1007735))) (node (node (lf 1695903) (lf 1116987274916986924) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 98962489376796) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 837769591081353270) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 7674584201973245181964) (lf 3482023) (lf 3482023))) (node (node (lf 1253401) (lf 105557948629003) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 12080283700) (lf 1564735) (lf 1564735)) (node (lf 15571108004) (lf 963875879816708160) (lf 15571108004) (lf 15571108004)) (node (lf 3162431) (lf 8781587010278994346006) (lf 3162431) (lf 3162431))) (node (node (lf 15235080355) (lf 1117010364661170262) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575395639430) (lf 126458199326806) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407411765419) (lf 8855473100950141190230) (lf 131407411765419) (lf 131407411765419)) (node (lf 3162479) (lf 7969930285327948841008) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79791760533807327459983364) (lf 11543085067) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 83571340017688) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 819754093865517108) (lf 5839167571) (lf 5839167571)) (node (lf 135255098540210) (lf 8560145008904202862600) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14026940553) (lf 963869285632622644) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220161174) (lf 864793387331960860) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103972048137830297584074776) (lf 100064014434358) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3162391) (lf 8560226075896518934540) (lf 3162391) (lf 3162391))) (node (node (lf 119307280490633) (lf 9328918600) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115691372703) (lf 128655075131446) (lf 106115691372703) (lf 106115691372703)) (node (lf 108203214782563847118569510) (lf 1053959967663112264) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293511) (lf 8560054952304818077732) (lf 3293511) (lf 3293511))) (node (node (lf 1368103) (lf 1117019160754192486) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 15704506474) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856929871) (lf 9150666053121420951658) (lf 62129856929871) (lf 62129856929871)) (node (lf 3424633) (lf 8781695118660283990078) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060286475) (lf 8560262138778398425162) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 98966247473176) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 9150404810258172526636) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913600174) (lf 6051162634893771505672) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 42334217805837) (lf 15436144742) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564880044) (lf 12482723868) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511432038939215052822) (lf 864790092957876276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 8560262102494514708488) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801155093) (lf 100064886947894) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064422427) (lf 136347495530524) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825498701855) (lf 1053942376819408950) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260711) (lf 7010456384819777716246) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 9329164364) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 131954281152576) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266164902) (lf 128649974775884) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 7674737338654227218470) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 94567328481308) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 8633850929201975492632) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731143) (lf 94563100852268) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074417) (lf 7305586267904576503816) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187979) (lf 837764092583575563) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 94562832187420) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 1116991671688134708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 892989) (lf 8559955859918876213260) (lf 892989) (lf 892989))) (node (node (lf 84023517546408279781031942) (lf 102259682131979) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816283967642) (lf 117659287601196) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859779) (lf 1116994970625966138) (lf 1859779) (lf 1859779)) (node (lf 3506485) (lf 8781505945485701529622) (lf 3506485) (lf 3506485))) (node (node (lf 105563720712336) (lf 9329164372) (lf 105563720712336) (lf 105563720712336)) (node (lf 56630687883331) (lf 15704342604) (lf 56630687883331) (lf 56630687883331)) (node (lf 1925227) (lf 1080990361923141716) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 7674728333653995716650) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 6442680331) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154468903) (lf 864774696439644184) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 8855401020266358947884) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007699) (lf 8560036922513145774088) (lf 1007699) (lf 1007699))) (node (node (lf 1140957193) (lf 837768490630152203) (lf 1140957193) (lf 1140957193)) (node (lf 3691307031) (lf 1116991671687872540) (lf 3691307031) (lf 3691307031)) (node (lf 66526426882073) (lf 864791188845625398) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 7453250294686092181516) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346057) (lf 105559559241735) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956087) (lf 128654940913716) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 9150639008433912496192) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 8560289131788860375062) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 126452897726560) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 14362329174) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857655943338) (lf 1053959969005453398) (lf 130857655943338) (lf 130857655943338)) (node (lf 3309935) (lf 7305793463174249873470) (lf 3309935) (lf 3309935)))) (node (node (node (lf 684626317392527492) (lf 12080734260) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1450033) (lf 963853888913047576) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 819754096684089396) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 7674728314962298044424) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1053941278180196404) (lf 1204243) (lf 1204243)) (node (lf 4362526773) (lf 1035930175722176540) (lf 4362526773) (lf 4362526773)) (node (lf 136354006220952) (lf 1080963973643862070) (lf 136354006220952) (lf 136354006220952)) (node (lf 3326231) (lf 7305586274501646270484) (lf 3326231) (lf 3326231))) (node (node (lf 85231410240267290920763402) (lf 131950724382792) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299262110) (lf 105565599039546) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407277777095) (lf 131948912312392) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162443) (lf 7969849213937586257956) (lf 3162443) (lf 3162443))) (node (node (lf 10847144912192639614982) (lf 1117021358502264843) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852041) (lf 6715425585324827770924) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324327) (lf 666609718516678668) (lf 69826438324327) (lf 69826438324327)) (node (lf 3187075) (lf 8781541999571487998020) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 837753097467133963) (lf 8560289163674697580624) (lf 1335429)) (node (lf 6862972516324592599178) (lf 10201137176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386380) (lf 8486340038001930223660) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856946281) (lf 7231754255613330292744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79174300680324) (lf 16107233392) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466419) (lf 688156) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 1035926877187407924) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121032793) (lf 5682263784414951669772) (lf 8121032793) (lf 8121032793))) (node (node (lf 83572884127876) (lf 100064887046198) (lf 83572884127876) (lf 83572884127876)) (node (lf 32439015923739) (lf 1117010363385823260) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357382309134366) (lf 9150449853951027707962) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3195179) (lf 7010510428015306260502) (lf 3195179) (lf 3195179))) (node (node (lf 1826975) (lf 9060483156) (lf 1826975) (lf 1826975)) (node (lf 13624729795) (lf 688200) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 1117021358502264908) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424599) (lf 7969930279830390702118) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 102258473926667) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 810731501447970840) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 1080958476085690412) (lf 14966989007) (lf 14966989007)) (node (lf 132507124957360) (lf 8559964864919107715080) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1695889) (lf 94563637493771) (lf 1695889) (lf 1695889)) (node (lf 4094074901) (lf 1080958476085461020) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061472918) (lf 8855473082258443518004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529086) (lf 6493929530858903093260) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118209782161559) (lf 963872584167505978) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124077) (lf 131952938975276) (lf 4094124077) (lf 4094124077)) (node (lf 15504007331) (lf 105561572573248) (lf 15504007331) (lf 15504007331)) (node (lf 3227961) (lf 8781532967083465801750) (lf 3227961) (lf 3227961))) (node (node (lf 2885984291) (lf 1035945571099918422) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 14362001492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 58830516477995) (lf 1117021358502264916) (lf 58830516477995) (lf 58830516477995)) (node (lf 3228009) (lf 8781587021274110623786) (lf 3228009) (lf 3228009)))) (node (node (node (lf 581639) (lf 128649974218763) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 83567984574488) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 8855491092258906521644) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 7969759126551875895304) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 98960878764043) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 100060390408220) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865737) (lf 8486367065097252634678) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 7674638245168773726220) (lf 3326217) (lf 3326217))) (node (node (lf 5972893705) (lf 105562445430848) (lf 5972893705) (lf 5972893705)) (node (lf 96111964126363120197550110) (lf 102266795671606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65427989127239) (lf 136347495530568) (lf 65427989127239) (lf 65427989127239)) (node (lf 3522881) (lf 7969849208440028119066) (lf 3522881) (lf 3522881))) (node (node (lf 99517413499043) (lf 131948912312331) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729796874311) (lf 16643981408) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742797) (lf 1080992560946430048) (lf 7315742797) (lf 7315742797)) (node (lf 3457393) (lf 7674737351848366751806) (lf 3457393) (lf 3457393)))) (node (node (node (lf 83572548509830) (lf 12482723851) (lf 83572548509830) (lf 83572548509830)) (node (lf 11216124826914795126800) (lf 963853889584152600) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308434414017740820) (lf 8486340042399976734772) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147447) (lf 8781532959386884407304) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 1116991671687872523) (lf 10403094675) (lf 10403094675)) (node (lf 8120705079) (lf 102263037575196) (lf 8120705079) (lf 8120705079)) (node (lf 1826971) (lf 1035927976699134006) (lf 1826971) (lf 1826971)) (node (lf 3277083) (lf 7969732111551181389844) (lf 3277083) (lf 3277083))) (node (node (lf 837756402512576650) (lf 9328820300) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362592317) (lf 126456320278586) (lf 4362592317) (lf 4362592317)) (node (lf 128108608413863) (lf 1080990361923141704) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375437) (lf 8560054953404329705510) (lf 3375437) (lf 3375437))) (node (node (lf 127005875364007) (lf 1117024658312331376) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527523827993837576) (lf 810742496564248620) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 110621361578709332299202606) (lf 936830094608564244) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3416479) (lf 8560262135479863541828) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 8191327255104513048646) (lf 548869)) (node (lf 8486322024707295297670) (lf 10200776728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198019) (lf 9150395803058917769260) (lf 13893198019) (lf 13893198019)) (node (lf 132507192058063) (lf 1044949471014486096) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 614411) (lf 1138760) (lf 614411) (lf 614411)) (node (lf 132503030849709) (lf 1035911485635477528) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 864790089333997620) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 8781541966586139164680) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 837769590141796363) (lf 14161207443) (lf 14161207443)) (node (lf 8120705049) (lf 1053947873035026460) (lf 8120705049) (lf 8120705049)) (node (lf 14966939803) (lf 9150548930943806783542) (lf 14966939803) (lf 14966939803)) (node (lf 3473693) (lf 7969885233938512265236) (lf 3473693) (lf 3473693))) (node (node (lf 1279055281468375052) (lf 126453166161996) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953567408) (lf 12885491776) (lf 12953567408) (lf 12953567408)) (node (lf 135805726941351) (lf 1117024657037197384) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211601) (lf 7969849215037097885734) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204363) (lf 1053925882802143243) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 128653061865496) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 864785691287486508) (lf 5436465223) (lf 5436465223)) (node (lf 62129722695761) (lf 5534689829625983565832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 647185) (lf 1106046) (lf 647185) (lf 647185)) (node (lf 12550840499) (lf 16107044892) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 963869282075770932) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905708339416) (lf 7010429357724455305228) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1237015) (lf 1080963973643681803) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 98967589650476) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 193520556818520) (lf 1116994970222919738) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178801) (lf 6494019608349008805910) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 128652189450324) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 16107044936) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044872) (lf 1053959967663112276) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3293535) (lf 8560289140584953397286) (lf 3293535) (lf 3293535)))) (node (node (node (lf 13221568645) (lf 9328721948) (lf 13221568645) (lf 13221568645)) (node (lf 95119165653132) (lf 819738699897421848) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972615) (lf 1080958476085723180) (lf 14966972615) (lf 14966972615)) (node (lf 958563) (lf 6493992579054663139336) (lf 958563) (lf 958563))) (node (node (lf 1433735) (lf 1053936880133685292) (lf 1433735) (lf 1433735)) (node (lf 12148162708) (lf 864790088797028380) (lf 12148162708) (lf 12148162708)) (node (lf 66526426882133) (lf 1080962875072053300) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 6272586616372495335436) (lf 3252619) (lf 3252619))) (node (node (lf 7896026202252887867526) (lf 1116994971498381370) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 105565196386356) (lf 4094074925) (lf 4094074925)) (node (lf 15235326117) (lf 105559559405632) (lf 15235326117) (lf 15235326117)) (node (lf 3473723) (lf 7674755344256643710998) (lf 3473723) (lf 3473723))) (node (node (lf 15235063971) (lf 1080981565829988363) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 16643981396) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176132714901618730) (lf 1053959967663194198) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3457387) (lf 7969876242132420296752) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 9060728860) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 1053925882802536472) (lf 16040468655) (lf 16040468655)) (node (lf 131955422773392) (lf 1116987274044571692) (lf 131955422773392) (lf 131955422773392)) (node (lf 1859795) (lf 7305766411889671651336) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 98965375320116) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 1080963973643681820) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769369) (lf 100062001168438) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 7969876222341210996748) (lf 3260687) (lf 3260687))) (node (node (lf 119307280507017) (lf 117657073008712) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115691405487) (lf 117659958689846) (lf 106115691405487) (lf 106115691405487)) (node (lf 108203214782563847118798918) (lf 136347495596104) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 8781623041275036631066) (lf 3211591) (lf 3211591))) (node (node (lf 11611185285) (lf 9329164384) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852101) (lf 15436071014) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 9150666050922397696102) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 7969930293024530235454) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 8781650087062056714310) (lf 286739)) (node (lf 90067113590792198824411146) (lf 1080947480969052184) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053955576127045770) (lf 819749695282135084) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080995317913796814) (lf 5460866824533992112136) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1663115) (lf 1106016) (lf 1663115) (lf 1663115)) (node (lf 132503030833297) (lf 11543085084) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 8486367063997741006900) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 8560226073697495678984) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 100064618446902) (lf 1220629) (lf 1220629)) (node (lf 1405189058732654616) (lf 131948912115740) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 53332690001999) (lf 8634112154473037873206) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162407) (lf 8191327227616722354196) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 131950724382796) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 12885688384) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394278) (lf 136347495596108) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 7305793449980110340134) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 83571944439832) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 6641602569237720039448) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8486367059599694495788) (lf 6375989323) (lf 6375989323)) (node (lf 13577312605488510795824) (lf 6272568599774962565128) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 647199) (lf 810742500255236140) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 819749693805658140) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 963869282075836468) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 7674512144379207122956) (lf 1007675) (lf 1007675))) (node (node (lf 84023517438318590189256710) (lf 100064887291958) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466155454634) (lf 11543314476) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181492323) (lf 1116994970223018042) (lf 7181492323) (lf 7181492323)) (node (lf 3326257) (lf 7674701301061115166742) (lf 3326257) (lf 3326257))) (node (node (lf 10604445840) (lf 136348770959444) (lf 10604445840) (lf 10604445840)) (node (lf 13222035588) (lf 14362001484) (lf 13222035588) (lf 13222035588)) (node (lf 136905372803303) (lf 131948912312404) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440993) (lf 7969849217236121141290) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 9328820252) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 837753098406936600) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 1080958476085788716) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 7674593206973476683784) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 94567329153068) (lf 1695919) (lf 1695919)) (node (lf 3691405351) (lf 1035926877187244060) (lf 3691405351) (lf 3691405351)) (node (lf 53332287348761) (lf 837769591886659638) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 7969732107153134878732) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 105558217064459) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 117659824472116) (lf 35738356244535) (lf 35738356244535)) (node (lf 127558517031076) (lf 9150548936441364922432) (lf 127558517031076) (lf 127558517031076)) (node (lf 3244351) (lf 8191327228716233981974) (lf 3244351) (lf 3244351))) (node (node (lf 12013887651) (lf 117656804900950) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575865442438) (lf 128657222615126) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 129207851638955) (lf 1035945570495938646) (lf 129207851638955) (lf 129207851638955)) (node (lf 3244399) (lf 8560226095687728234544) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9740205138888510980100) (lf 11543863340) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 83569326784536) (lf 12819226791) (lf 12819226791)) (node (lf 1761491) (lf 7896026217641687826484) (lf 1761491) (lf 1761491)) (node (lf 991349) (lf 8781505937789120135176) (lf 991349) (lf 991349))) (node (node (lf 1450129) (lf 98965375418420) (lf 1450129) (lf 1450129)) (node (lf 1107986125593821334) (lf 102259413696540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043033) (lf 100062001201206) (lf 136903762043033) (lf 136903762043033)) (node (lf 3227927) (lf 8560262104693537964044) (lf 3227927) (lf 3227927))) (node (node (lf 14563877001) (lf 126452897726536) (lf 14563877001) (lf 14563877001)) (node (lf 7084410014100092207262) (lf 131953610063926) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108608643271) (lf 1117010363385823304) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342663) (lf 7674638258362913259556) (lf 3342663) (lf 3342663))) (node (node (lf 56628540203047) (lf 126453166358630) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 136355548954736) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 1080992561886003306) (lf 69826572574823) (lf 69826572574823)) (node (lf 3449251) (lf 7674737355146901635140) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 83564762955787) (lf 8191327260602071187536) (lf 1106053)) (node (lf 129204227498147) (lf 100065759117336) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 7084387488397454164012) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317645164718) (lf 6124949611188743929864) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000834017446539126980612) (lf 15435874315) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080961229026328720) (lf 12885426204) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748167) (lf 98961684234292) (lf 119311441748167) (lf 119311441748167)) (node (lf 1117028512710705334) (lf 8781623031379431981064) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 46732801187861) (lf 963870384875814966) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115755) (lf 136347495596060) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364418639) (lf 1116992771602710582) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309863) (lf 8191048005539336503318) (lf 3309863) (lf 3309863))) (node (node (lf 1302683) (lf 117656804573268) (lf 1302683) (lf 1302683)) (node (lf 13624713411) (lf 136352327729216) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 136347495694412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 7969885243834116915238) (lf 3539285) (lf 3539285)))) (node (node (node (lf 872488965) (lf 98959536390155) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 9150359763266782461976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862223) (lf 94563637723180) (lf 7449862223) (lf 7449862223)) (node (lf 132507191877809) (lf 7674521149379438624776) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187975) (lf 837764098019508268) (lf 1187975) (lf 1187975)) (node (lf 6863008549520194945170) (lf 94563637493788) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191327264458147414166) (lf 963869282746941492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711434936395595836) (lf 8781316788803793485836) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 100615582834835) (lf 102260219002891) (lf 100615582834835) (lf 100615582834835)) (node (lf 855786745484361882) (lf 11543511084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859747) (lf 105558754000960) (lf 1859747) (lf 1859747)) (node (lf 3522869) (lf 7305793441184017317910) (lf 3522869) (lf 3522869))) (node (node (lf 12886147216) (lf 117656804655190) (lf 12886147216) (lf 12886147216)) (node (lf 98530627489893313900199942) (lf 16107044940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084331) (lf 1117019159478976596) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539297) (lf 7674737340853250474026) (lf 3539297) (lf 3539297)))) (node (node (node (lf 73735) (lf 9328918556) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 864774696976515096) (lf 4228243499) (lf 4228243499)) (node (lf 62127843385361) (lf 9150548925446248644652) (lf 62127843385361) (lf 62127843385361)) (node (lf 1007667) (lf 6494019600652427411464) (lf 1007667) (lf 1007667))) (node (node (lf 3288473613) (lf 837768496066019380) (lf 3288473613) (lf 3288473613)) (node (lf 7986405415) (lf 98964502642716) (lf 7986405415) (lf 7986405415)) (node (lf 53332287332425) (lf 864791189114060854) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 7674611223571009454092) (lf 3227913) (lf 3227913))) (node (node (lf 5972893719) (lf 105559559241739) (lf 5972893719) (lf 5972893719)) (node (lf 69823350956063) (lf 131953475846196) (lf 69823350956063) (lf 69823350956063)) (node (lf 57731273482311) (lf 1080969472141819968) (lf 57731273482311) (lf 57731273482311)) (node (lf 3375425) (lf 7305658335394219212826) (lf 3375425) (lf 3375425))) (node (node (lf 10773132750418740527108) (lf 126453166162016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 15435874400) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207784521898) (lf 9150666042126304673878) (lf 129207784521898) (lf 129207784521898)) (node (lf 3342703) (lf 7674728344649111994430) (lf 3342703) (lf 3342703)))) (node (node (node (lf 684626317392527492) (lf 12214919222) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 62126769446957) (lf 83569326850072) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 7084387492795500675124) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 7969876220142187741192) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 1080962874132037643) (lf 1543675923) (lf 1543675923)) (node (lf 3691421721) (lf 1053944574500093980) (lf 3691421721) (lf 3691421721)) (node (lf 136354006220952) (lf 1116992771199696950) (lf 136354006220952) (lf 136354006220952)) (node (lf 3162395) (lf 7674521155976508391444) (lf 3162395) (lf 3162395))) (node (node (lf 10404224882845061103626) (lf 136348770959432) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 864796144030826654) (lf 12482838586) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407277777063) (lf 136347495694408) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195211) (lf 7305793448880598712356) (lf 3195211) (lf 3195211))) (node (node (lf 10847144912193109417990) (lf 1117021359777448042) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 7084360466799689891884) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324303) (lf 666609718919331852) (lf 69826438324303) (lf 69826438324303)) (node (lf 3219847) (lf 7969903274725300846660) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 83568521052171) (lf 8781650092559614853200) (lf 1597573)) (node (lf 8633859947400709554314) (lf 10201169944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124496039062568972) (lf 8633913990591875072044) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856946257) (lf 7305541231908302716936) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 94567664820362) (lf 16107266160) (lf 94567664820362) (lf 94567664820362)) (node (lf 3691421747) (lf 14362001436) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 1080962874132201524) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 6051198665889813790732) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 98966248267922) (lf 1035927978913873974) (lf 98966248267922) (lf 98966248267922)) (node (lf 94905178124558541550665770) (lf 136347495694364) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967038159) (lf 102260219117626) (lf 14967038159) (lf 14967038159)) (node (lf 3244331) (lf 7305658333195195957270) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 9328918612) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 14362001480) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 128651317035084) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490135) (lf 8191291208715307974694) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630814725) (lf 102263909990428) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 7896017195049270280216) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1116987273641525292) (lf 16040730831) (lf 16040730831)) (node (lf 132507124760752) (lf 6125012661583527231496) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1302667) (lf 94567328809004) (lf 1302667) (lf 1302667)) (node (lf 3557072917) (lf 1116987273641295900) (lf 3557072917) (lf 3557072917)) (node (lf 9076798001593970114710) (lf 9150620987438333214772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902398014) (lf 7010438364923710062604) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118209782145171) (lf 1053944574500093963) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 136350985551916) (lf 4094124061) (lf 4094124061)) (node (lf 15772442819) (lf 105558754033728) (lf 15772442819) (lf 15772442819)) (node (lf 3277113) (lf 7674737329858134196246) (lf 3277113) (lf 3277113))) (node (node (lf 2886000675) (lf 1035945571368353878) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 786516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176133265261609034) (lf 128651317035092) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3309929) (lf 8560262121186212380714) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122439) (lf 131948911755275) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 83568521445400) (lf 7449600047) (lf 7449600047)) (node (lf 16107839694) (lf 9150638997438796218412) (lf 16107839694) (lf 16107839694)) (node (lf 111830139851395718072385586) (lf 7305703361494888349704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 98965375221812) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 100061195714588) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972287513) (lf 8855301946572114755638) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 7969786150348663422988) (lf 3244301) (lf 3244301))) (node (node (lf 10268893333) (lf 9060384840) (lf 10268893333) (lf 10268893333)) (node (lf 96114251527134608856825886) (lf 105565330604086) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 57731273252903) (lf 117653516222536) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 8191210137324945391642) (lf 3547567) (lf 3547567))) (node (node (lf 11611185315) (lf 131950724382816) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 1032288) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 128651317035104) (lf 7315742765) (lf 7315742765)) (node (lf 3482023) (lf 7969885257028256448574) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138699) (lf 12483387450) (lf 1138699) (lf 1138699)) (node (lf 91882494649641645491191824) (lf 8634040080386325397528) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308436063486509076) (lf 8633913994989921583156) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800679) (lf 7674737322161552801800) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 1116991672963498036) (lf 12013707411) (lf 12013707411)) (node (lf 8120623129) (lf 105557948629020) (lf 8120623129) (lf 8120623129)) (node (lf 1728715) (lf 1080963973643927606) (lf 1728715) (lf 1728715)) (node (lf 3326235) (lf 7969759133148945661972) (lf 3326235) (lf 3326235))) (node (node (lf 15944730714125) (lf 117653516156939) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592305) (lf 128655343566906) (lf 4362592305) (lf 4362592305)) (node (lf 131407143526599) (lf 126452293746760) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391821) (lf 8781415882289246978086) (lf 3391821) (lf 3391821))) (node (node (lf 819750800901554310) (lf 131949851967499) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 7896017206044386557996) (lf 1663051) (lf 1663051)) (node (lf 110621361574202983892762670) (lf 1071953476190060592) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3441021) (lf 8781623064364780814404) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p33048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c3698769076e4646003806ea31f0b841bc518da0a611725f4cbe317d217d45f8518b80c6098c068518981de03428c3c2d90e2d46162f48d84812f00dc04b5181884a015c1c79180a307015c8c0c3df077145ee8bd80b28f0b1e1422d517f8c360a02878d0f1016545f607180d0a2f71b9436b806e8dd71bac05951798d720d8a18cc5bb08090c4e18c83130fc545de1cb854a8d8f015c36351758dc202ca874d0e903e545ce0a98716a2e30d4c5ae516f8c720a628b5c05722d545b636b872a80e7015c039516b807601aa87cc1890172032c35c85fd06c2186c1bd82988e2f015c89087a90e2e07c4007800521f1448602b86db0de64482387c70f03ed45a635c83608ea31f4c3a851678c720a5a8b2c2270525458e88a86fa8e431ea4390516184ce18628afc061034e127c0a247638fce1d8a3b7c7550edd457631a8298a2b7070c0f546e38dc602ca828c0b308ba4144370515981720a4a36fc6d70dbd455e07c812c841f0c6c10750d780c6435a8aac26506e9454e042820e8e8b1ff43a251518b5a1a8a894c57d079d08fe04480e5047e44a28a7c26303fd453635b87eb0ffa1fea8a5c4bf02ca12d2367c6cf0f29435e13190d6a29311a42935087a22a1c7a3f6c7ef0fd91ba637480b28f1f1e7c3da88108e871ff43c7471b8e36421c13c46d18da21d0a35fc6810a221afa8a3c1a106f101de02f8076a1bb038c86e47f98ff21ada403c809100e4322879c0e921e545160b1807aa1fb10fc068471d816643f438e51438fea1c6a8a0c04500f544fe0df856303f11c4e3f387128daf1f9c36b513d80b202cc8898134a27720243a1513981e206d289bc0cd06f1447638e911d04f940f6870827c8fc7197c35b903d0fc544d689886bea26719bc86491318d6e40f440347ff8ffe1ada894c04b01354446042805b037e44a4108871122171fdc38e470fa2221c4a365c05b22511b263b780b30d961baa361c70f0e2e1b0c36486d30eda442a897c6e501651b1e05986e10dca1b0c36386d30ed2442e885806ea25b1f9c3b4512b8e2e1ea43b65129837e07ca03bc14d00ed449e1c7848d077d41fe0a990de8087010c83f512597d2082c5c05123808a4122377c05901b6054c05986e10dca1b0c36386d30dde448603580030259447e0229054a21b4434059511d8fee1ca288dc04300f54466047911788720342887d10f016544563f386eea2271bbc888c7e70dc9443e373907b02594436374827f0e5b1b24396510b800e0ee286ec08921b9442639c86ed8fea1bb286fc06b0166437c36946fd8fa61bf2883c19b01a144160cd8378a2070e9c2a85089a11209e287ad0f50e1d44060c5812ca1ff1fd4387407580be01d237cc7f70df11d963fa8764a1fb1fdc37150f1a1e21ba287dc0fb02851bc637887d30e2943e6096806b21ef1bb487ac7f50da5439e04690e6a1e7058c03b50f183e243be3648716a1db09bc17750eb90161f163fe87c4a1d31c5c05986c90dd1439e1358220a1cb06fc0f850e384f24386059872721bf1fd437050dd8092026a86dc0bb06f14366031826f21af07040ff50d580c609bc0e082008fbb18b4366c6cd0fb9434e33b86bd206b40d434f50d1803e00c40f54373808e41221b8c37301960dc284ec4e308aa168484e50cf8396073433646cf8d9e1fca866c13d05dd432e33c859f0d3d432633b90b2a18f03c40d950c58d0a0ecc24750c3854a0b1a85ac6b70a5242d43fd50c18d1e1a9285fd0b70a4d1d5e0e380328da31b443ab50bd8d1a13bc35250bb8d061afa85cc2a7058d42de3c790b58ffa1eb2859c6ab0d7d42c638287918fde1e42857c43d01e20342856c5af21571a2c35150a981de0a4a853c48f0f1a1e6640487988e671fbc39950a585220a2406850a384d60872850c269043d427e35586bb0c56201c40487d8a13b1a7c84dc52508d31fb43f787ae88bf117c05e8468a13319c4262846d08f1425e00d802f075d42561988335212702340e1826b043d424625784a70219423e02f80eb00e901ee02f807aa11b423474683dd1d0142368418e8f07c239fa845c27d21131c3c843c7f50e4d1d363fa874ca10b02f406681aea1070fcc1ed8e84a10301941e58691079141fe02f80e902d201da83ec76b20f71f4c378507980ca110483bc3cb20eb15bc2bc866ca0e70a9c16250718186032401941c7838a071c336506f80ca11041e4506d8c76190c133906b88960342784c6610cce12e277dcf0f1df6121c78450698d161a9a833c02f07320e6c09182c30cd94196074819902c606ba831c0e900be05bc03b506182d613e282fc15f20bb03ec08e41b7816e03140d941b1836e02e40d8505b887a119a82cc0cb0365415e02f80eb00f1415602f8078a0a71d94828c7f50f0912f61338616896f12f433184b6a09f06740d7504d8876412e03283950795412602f80ed00f1411e02f843b0795411602f80ed00ed410e21d83c8a08311c4239866b058a40fe0f481e1006540f640487f8a077072410e4235846a40e635b87250fbe200281bc589205940d63f48dc99012201a6d4cda91b5e131c6e44da9899a13646d45033a066177c5f45033967a07945ab50318bc609dc318502f8d5e0a8c1a78339063d40b60e48269040d106e2f0841aa0572e342668b8ea0530bf45b7469f8cde1a7a6cbc45108aa365a813c3b307f5) (ReplayFast.packedGroup 6 0x3ac922c04720a9490e29a8032a48303f491fc19702f948f61f9923b8d3a169a91cc229037a447291bc297019e118a878c08300b6096c0c690f0a373121409a45418a8246e291ac02f01fe04041e8857f8afe1614336523387420e7c33652318ede0eda38ec08504ae0c6c38e522fa1ea07ca8abc2d922ae1bc40f8522da1f20eba915c43b079548a61c2922783360dd2912c6610d45488e22483caa4430a94162516f81e645ba90fc44707a1487603081a501a1486e87f920ca4331b743c5845c834f069c0a1521785aa467290ac61b0bf1484e299854a86df09540df808500b644bc37487130e420dba908c2670525483e1338635052d4836168919ca32f01848cb520b81aa00dc0355209819e118236ac6d503b31c340ec4175863606340ba520786d20342835c1a920d5481608e812501fe0b12901c6170c2a480629c85d6a3ff180c06851fd8eaa1c628fdc0fb029547e602983aea377069403091baa3ef15541e551f5828a00bc1e451f3803601d28f8d1dd063d47be22591d2a3db0e541e451eb859a07da8f4c2e505ba19b28f3c24f0ab6188c2fc506b84e641aa8e0d1c12339479616a9100a3c70a8418f51e1895e0f228efc43b08c1477689d87f8a3b70e5424d83c8a3b30e541d751d787ea01ca845c24f0ab6188c84581f2875b07cc38887190ec21dbc3e083ad0776131c2d251d5891a04d23c2c7b50f09474e1398616a3a314cc2eb51cf872a0f428e6c1bf21fe450c1b7c1f104260b34188836ea39712042aa83d0a3931b5c03751c78892412a8e2c38b0771470e07d8142a3831c5439f8308a35f09cc8c1c44901a14476126911d042145d61398376a27f1bb4880513586220dec1b7471b810a08a40de871aa2670564035512781e206ba888c0e3036543e61cd83990cd943a689886baa1a71fec85dc7b30a494236078846085e31e0c3fd42e985d219941785089a2560ee2841c69d061941e621b90f8a0ef016c844471b849a1c6a833c05b21d11c3e02d870e90131aac89a480580ca41da401c05120cd1b2621686c88d8701743614801873a41e2107c085041d0c6604383188a3b10dc28e47fd80ba44fa3fbc42f224d1fd635591328fdf1664846407980ca01e23f3c065235d1f962139182812f020404b47df84aa44423ebc6ab21a51f5635590ba8fa70fd4841406f80ae01ba035c05700d501c602b807080db015c03645c78d5a171a2e1c6ad0b85171635685c48b831ab42e045bf8d5a16fa0bac08302e907c602d81f0842302141084177810605da1ddc05d07750ee602e83b88807021c20143b780ba0eda1dfc05d077d0ef602e83bc83eb016c0fa41f980b607e20f9c05b03e507de02d81f6826b016409a412f80b204ba098c059026104ce02c8132825b01640964401810e100220dc45308350b0633982c088ff19c423f447d8ce211f223dc67108f5084e0428212880b021c20246bb8d561aea18fc6af063d0c9e3578326864b1abc19243238d5e0c8a190c6af064111e633884788d7b1aac35e46c18d561b023cec7ef0f391f363fe87e48eff1ff43bf47038ffa1c0a00ac7e700291ef63f387bc8e7b1f9c39e47b58fea45d23bac7f50f991d7e3fa87748ebb1d7c3ae474b8ebe1d2a39bc75f0e6d1c2e3af870a8f671ed43d9479f8f6a1e7a3cac7b50f291e0e3da87828e131ed438447c78fbe1f1a3ddc7df0f751e063ef87808ee71f7c3b947c390121f0a3dcc8090f711d563aa87d68f831d543e047a38eaa1e8a3c5c7550f151ea63d487d48f7f1ea43df47418f521d023d2c7d30f491e863e987a08e7f1f4c39f47618fee1d82386c7f70e191ade40286b68ff7200c35b47e58ff61ada362c8010d6d197e3f2865e802b1b1400a51bf8636063412b835ca33b016c8ce510181f201648805129887644a28a7c063229d1afe35586bea143023485050a3811a428a821c0652085416e078905a81430224050503780c640da0ffc06303fd103e047840e840f018c103420380c6080a100c063040108160318204844b0234112421d811a087210fc08d043d08860468220a077023481d4223811a088a1e5c0650795050e0308142829301840a4414b80c2052a03ec05f00f90276044809c8137022404d409f8112027a0a3c061028d0516030814482fb022c0be43cd80ca0f321e7c065079d0f2603283c8a0df0e7483751bd808e418a816c063205946ee13990fc8e371c6c10850fb833201840af90faa37314fc01947258fbe1c928dbc0610332058c0a150f380c206640b190f2a2af063402d82d922ad46d6010802f07950f4603283d08ea71ea43a9517381b645ca8d9c1530316439616a87168ef71d543bd508f808a423a37bc7f50ded4226872820b2111415e0229056a3630afc5ac51978332034238ec71d04251b9e136861881c3016c8cb404181c2010482a40b38dce02ca8d7c0f3087603428d6c0f3235710f406851a98046007403c50f38286006c87951a78c4a116a8d2c5e917e1468e077918aa3431d9436946c980ae021c3649180a253018c8944319871e0c628cfc3df0d8d1c3e38780b2a33b0954872519b81e646623bbc7f70eed4666046826101a1465e16881f88dc3015c05986e10fea1b4c037800521d1465614780d0a32703bc0d7451d8d7214728c8c0572321444e3128be88ed302cc889812e8dcb02cc37086e50fea)) (q (ReplayFast.packedGroup 6 0xb1c335850b0a1a279a425c6af067a19c47b387fb0f66212c08b8f6311c520ee23684c325ae11e408782c71076045c42583a9108d20ee47183a911bd1b7e41986af011e022c49588b3067a1b7c48e89150ce21fec3ca935912324d3496b850d021e142c335883b058e045c4695359817e02d485e81aea69b1abc36f833d0ce2130c4f3d2ff0a4d20ce419891d10de20cc99f82a30cde47c41ac89e69e53023c04691d113b520ce7948832a68b47444d34f299e524d1448a5349817e02d40d753459e5221bc485866f017e02d4044808d23ba269c77884e312c54776047808d23a13ca6437890b1e513bc619e86af0bbe477477853418c0218f2794c4d9067a19bc3578f670d6e1d2c43d808f011a474433780bf016a022444d8ef185460cf410591f1064a0b4c75d8f2902fe3bc40b581aea67f023c04691d111354ca633482c49ecf023c04691d10bbe226a7b1c08f0116043c16385270cd6143428548c7811e02342ee91d1118d3d8635b870b03093d6e39b87969d9320443d985289217242c99f49fba3a227da4c5c6c50d9a18aa4aec7c70e8d24be3ee86c49217242c43f934d26b20cfc87d934912ba24bc1ac88aa92bb02fc013814b011e022c9a2492f8cde1abc047808d11661b7c35b874b064a082c8e8892292174d3443f898b26a6257449783531215262e044808d048a21fc9a6935f1315248e491835913f5262e046808f0186030490185d5017e009c0a58089011611bc28593412652127c7b08ec91eb63d9c7b185bb082a262a9afc0bf004e052c43f934d26b2023c04590fb268b4d049a2846f093e142a9a0d34106b2279c26c89b4a6bb022412280b505314976216925ca6b714c4336535990760d644355285a50a17029a6d34d10654d5e90185d4a6ab44c435e5353811202341468244a3e31abc19e91f0a69b4d3443f5351811e02342ed85e123a2262a9a7c8af0bbe23d2464c8c913e6178c46348c98bb6177c464534da68e0cfc047808d21f60b1c16586690bae4d240f2886f113619bc35791f0a69702fc05a81b2a6930a7415182a1058e234a9a3c87b05f221d29a2c089011a0c6c76c817f1dfd25761a7835912b94d0e3a086da8dbf023c04685df2685025e01b806d0dbe025a9a1d1d112454d0648a84d912394cfe01380bf028605940a592b311491b3e367847aa67b09d4317528da51a1ffa99dd2b508f14ce613481c904014cde07793350382453c3498263052607ac1c282a5058e417c176533584c64cb2999c64f0cb2123a998c6ab0bbe17d43e6880b263947c62ef820b23e1073e0e781d10cd94cbe042824d0dd14cb60e08200a6571484232c0b908c94ca60798464a64f10c41c78563077d4c9607c8768a647021c21787b4a643096c0ca912e82ab0554099451b8a46146a98fc1a1065a05f298ec67f0d794c6e0779106a63303bc0ce80d0a62f11241e753158c724c4e21d8462a623098411e930f83860872403c8070fd14c3620a84111d514c2e31693098d9a1fc2983ceb102aa3a6a982c0f101c63aba92cc42707be49641de53038b7648e2980c04f02414bfe3d987faa5fb16ec2fd52fb811a09ac06852f981ee03e474e476980b21da297bc05300654bd629d92f38d2619b2978c0bd01761852977c24d037a08a410852ed886a15641dc52eb819e02f48d48200a5d3189414052e7833e040c0a552e589364b8e22383cea583110496052e1865a428a96fc5c105370d34104832e852b0a6c05d8294a5bb0d94156832ea5b7372435d4c85990a0d1c61252d995e20d1468d4f2185a63c8296bc46d098611ea966c46d259942fe23684c30a2242fc23d52d589864b4e28886bf25a3149c967c7b310214b3626186bf08f61e4440652818d1e4a02092c0fd02f9047e092801b023d4b2e2f586bca59342c423d52c78e061eb2962c1e505894b0e1358376a55b0ce495652c1873a0f2a95fc6710d8918c636286cd0c614af61cb83aea57716c493d52b98b621aa295bc6690aa14ad63ca87faa5671a3435252b1854e0cd2957c46d0e8611e294cc5db25314ab61a98322a5570a9c16445c38bbe1fe43e185c2a55304f4953c695097d4a96152929aa5471a5417652a1a07208e294fc6c50f8e171294ec6670a9a152c0298399075d4a6e34a813d05d94a662f585c2a52f14cc2e852958e121fea949c41d0b8a4a463e1877ca51f1d0c28887ad0a494a363c8847aa51709ac1ba528983ca41ca943c4530bc21072921c53724854a163e187f8a32b0a1c8ca5283822e0612940c5b10d4549fe89d8700a4fb08642e9527b8a66153293cc7f9054244ec1925277a29a1a7a93ac2a7065d49ce146863ea4e30a84192526f8386087a936c0870102114c20e526b810602041a28182a28f09ac1969146a4d31e04383526780b61db489690ef225e002c0f95265810e10c43da517d811245f2931c01b03d549862b487bb0cbd497e026809c9ebf0c6c1b14f179e2e062c92f4f179e2e3c540c98f5e9e2f06440c681951e2d497e0c7818d1e653b7606e80d501b63b7292ec38f07ca496e1dc9259a34201ba857c19d215d495e02c848d0fee41f409a5255807a036c1f8806ea4a714e42e84fcb807a0f641dc91a100d93f1e7e38fcb07de3f0a7e3c3d907c63f1a928c103236d493e0cf810302f9493631085590bf1492e169812ca4930424153817ca48f) (ReplayFast.packedGroup 6 0x26742668996936f136426389b6a69b158c9a6532580c24c941ec83df1e754e163a187ad0a554d960dd9364a5ff4bfc2955383a2a61c84997538183261234097537ba6f60fac1f89004a6f73fbc1fb8ff2a6db019403186910b254c96030805f1c66496e1e98e369d070f7474150b78a62152a812c20b205d407e2f783552639403e0128017075d40363358665097d400e06d824f0f6a1da4369800300d53f2e7e58ff107f23fca7e5c3ef07e240227d4c3d907ca0f8c7fe4fa787c60f7c1f290189f3f06fc83346cb84aa1b2a7ccc70d0e513d5600883be9e873a2420b8e229d333a641fa83f720113a6680083f920093a4e3f5874308fd3a0e1eb8e749c7714c42a649d58cce198425d49a18b66244e29885508b2b096c8c345918b2a19842c8489d8cee1aea421c18b264920a685b847e9047004c002925a8b5326844118699113a4de4351868b12263a0c4b7890d2702210c06e88290c363a0c03189d51f4e01cc36d87bf0b512756030855f1eaa0b5443b484380c6017c4218e529343268444ec823113a223a4d0d3791341210e030805f1c763a6416a8842934327544d04e8380ca017c749900d07ee3a0a4eac82300be1a8c48989d51d270f7c1ee8e9893ab0194030805f1d06054c7a149a180ca018c030890d13421a8c345891312de3c8c7a1855f1ea92686095896512d31a34351489d8b62221422a889c92bf11b423c491b8d1e246a48fc38b1f95244e06480c50d1a148246dc06500c2017c7498e3b090e3a0a411c8230d4a208c46d806100ca12dc345868f111a221443b889507664e0246dc0c9018a4acc290482391b6208a478c1f90de204d246dc0c5029a4dea42cc0b701921182421c55f123d20a606480c700ca018c2aa861710523e9c7cc85591f5120a6414900d0ab6403a414c55f0ac64092411c8591086130446d84ef104620bc33f85250f56372435d85ef0b6220a246dc84310b2031406485210b62155406480c7016e019403184670c2e3e7c8018563203d21669b68843a6fa13bc26093792156210c489891e9087031406484ef0a424e0426086a30cca19d4345938310860ecc4ea89a10a4a1eb43a1816b25ae2164163811711e1210e260895f12d214943d6874302d64b5c42182c7022e236a9c1c0c50192148403189cf136e26f429287ab1b921aec2b185591f4d4e06032806300c23d0c16a8f98a6ff42ec859537d818a4dee05b81aea17742ec40853798d1e1a8a9bbc23d05254dd60f292b7a56e0b129b8c87710320bdc438491b80c6018415282ee9227243448d891726e2244a9b9c5310b254dc623690c50a4a4dbe3cc87aaa6db16b444a536b83761d9c3b6870d21de1efc0ed81f505f216929b4c01d03fd4d9e36c876b07be0edc003806ca6cb093c83350e582a643929b1c6c303e54d8611282ad06614d7e1c583d5076d4d660dd934d84ba07ca9a2d1c90f114af6023807a8ec71d8c3bc522fa0e20f2a900c57d2659463e06680bd02ca06d28bcc26f231d3e3605e80bb0c313e2686781fe9eff0dfc1404f7d832a097c8bc4f63831603e409a4f5980b2064c3744f5782be051279ac25503f13c9608384ab02953c4e0c881349de30c045ac4ec5888a17241d1840e9d8301840a2802701a137e60318201005203424fdc6790d3d276e34a866c93a7066c97d49238cee1a7a485c54d0a96014c95e42158a6608542e944218d8a1e04210441b8d2a12d2178c2f1083521ee2f4852f0b7d11f60c390b108f920ce02680a08d0f023c0469200856f21fc36f890b0186030405f89fb10f622649a882b710660de430c88ab12460d642f782d51e690ade4ed86a310f62264343887f05461b7c357808f0112009c046802923a224ac44d8247056e21d429785450cda19cc19d846b0fc525f61c382750c59248e36f935301860304309887f12fa276c4fd802903fe242c05f802b011a1a341e883791bf21a84760892313a617a47bf4ec19e3a3e347c28f870bd2121c4e149d381160d6418d8f2113a63c4c2438f569bf302340458f7d1eb20c6c7c549fba6a6227a4edc8a513b61b7a4bec6df26a6227c4be88990b3a221a4bec6df12fa1a2c4ed88a492fb1b7c4be89db92564d1a4bec5990d4622924a5c6df12570224046891d83ca091a48cd22f00dd2456355894a8dbf1b7c43f483b9e6a0b447924833811e023433085d68dbf20cc41d86df135e2334047808d13f62814471c67111bf0a8c1ac91f0907720ec06180b5011200ac00c9359118626ec429899b075e11844c08967012a0ea42278ee491770a5c1c348b991723b142088ec09173105420b8f3a91673ccc16a8f889097114c869483b811200ac00c808d075e20ec4b688c510ae267c4c283a9012a4774769820b13b520ee24088d30d4a130436f86af107620d445f88bb067e19c423688c70ff61e5423c83a9117120ee24088d30d4a130434482a30d5e242c05f80b5011e0224046833d1ece212c45986670cd6175c41d884f134e02541058df91de120ee33892b51075212e7b3833d0d5e25f433887fb0f2a212c96b48b38116023c285850d1ece0cf435286af01120234459884f012a237c6fc820b2689237e26087fb0f661494227896291673d9c35284c1004e00a4338846d0fc61fec29687950cda4b5c15b810f1165234e06180bf011e022c33185210a1522ce7b3808f0116))) (q (q (ReplayFast.packedGroup 6 0x14c42d5854a9b3319dc33c8d98a9071a44336539d8d264e72998c355266143ae2fa948321d64c72a57c289070d426e84d8922a9530ab419b4bf7a90643aca544ac797ee2ab41a18ac6a95b0d041a483471565522e35d948b0a4952ae64a8307148952a62fa867f0d750aee15d87e2a94f02540c354a585f23032a51c68d0cd95286222863aa93f1974160549d803a453aa4dc5110d75526634782eaa92f0c0c574541b89c6325a8b0d1610c851e7e3d9879f0f2a1a0423685112835525634982eea92713bc34686a6a92316c44b4533b8ce24ceaa47d2dd06ca523685093cca9171134a44c5e70c75521e02580a0a90b11b423d54838a5e17d42df4bfb8bbe17745fd548181e60a4a5fbc34b068a2fdaa3fc44d0c8551f6156836506614a8604a92a0a8f702543fd8783083d51561d78550a893012c04e53f9a7f232d4a2a8d48a7f351249fc547986062e2aa3bc2f51a1951d61818bdca8e74a9c20d813d09f14e169c2847ea8e30c0c5c9546f8cc2152aa36c5310b561532a07c439281d51ae1b28386a8d310e42075467869a0e1a94fc5dd253d519695a847ea8c7045c9465461889e4bfaa2fc6910b19517615692f4a8b714444f35459873a515e220840ea8ab0bd46805453847a0e1a9e4d3c9096d375633d8dd4a8a30be45b74b0785f22db2234c52708d21a7a568cb0715a1504613082249aab50446aa544f86820cec68e4121805e007c090544d86062e62a25c303060a295aa24c30305f23362a23cd5906022a32a22c4710065510e34183550d794fe664582fd18d931c66388c8c98ff4fe463f5177874645daa20c1d103861532647cacf068a323a6bcc4d909ba35e2a1fc4d909ba35caa1ec59b13f535d626c84dd1ae950ee078846698e30bf463854398f6614aaa1bc34906822c22a1acad5068a324a15ec791057a11eaa14c5ad0a6250a285bc5ad216d50ce22a92fea53f14bc94f5431a44a152aa17c5ad215550b633f85ef0d7550ae0798298a8531a2c2c65427972a0bd45b7542585ea2dcaa11c34906822c2a6bec5eb0bea35f2a10c25b21c94fb626d93eca83f17ac2fa8cbca83b13342718d5ea83711e424783d30a49506601982b50fdf11cc33647d38fde1f4aa0bc0fb05dd5056239813f254d504e2fa87d6a8230c0c5f5540f888a18faa06c4d908fd502e8cc83868acf0ecc2b345c78a5e17d42e354098a22149aa03c11725ad50163ca87f3124535ee6bd8d80a80717ac3eb540189ae130c6b64ad795ae0d1464a53ff8cde19c465a53fd8bde4c72579c33b06922bca9fdc55f20694a7e356929ea7f30cec1a48af6a7cb1aac3e687eb12453206569833f19012c1e1a48341160d19663a187c508f219642e24c77a7ca31dc19f8ac6a7ef0c1450b4c9199220d241a08b0299232b2c1a28c8a95a32b441a28c9083030604858847ea7eb132c6d353f3851a0e1a9f8c1c904d208929f7c4d709b2130c6b753ed89ae130c53053eb832e06ca93cc33b0d5e49e29f4c33b06920d045764f618ce20d2408b8f60a7cf09b430a53e5868a0ce456253e389ae13646504c7f98fe0cfc5684cc58d561ab466253a798d20bf4650471d831a1c729b3c0dd26cd3dfe1288f7ea5d3037c974532180b64c82995c43d2655146e214851aa4b3037492c52578326495a7afc2571ebd493621a924ca2af096c8ab5235889248d28b9c24f22e51b2606e86c8a26711349d34fcb807244ca741c3e51d053ea67d48fcaa7c3063c0bb4ef1860e3bc28dcc19323714c560799314a637099498d53df833a14828b3c0f322cd492e0c8924aa4db1784936420f84ae083a18cc42d063114760ca851c8ffb09643fe47f780ba1fda9cbc425272d4f760b7938e91a71a344694f5783323d5a8bcc1a522f121ee2ed887aa7b70d543ea5271835245d2863c19d218d01e60758078a0a30cec938503b8ae24142463c5e5118d245635789149f6f09a481d4fb59f6e3ed41ec8e5aa7b3059484253d78ac64d8a938c083010a49c29eac44b27a709b406851db888e476a9e8c4530a494f3e35586c4846f40e411b53cd855a0baa9e5c67b0d3d4f2620d90faa78f098c10253c58382080a9e1c7b5001a0eda9e0c2d5275d4efe174892883eb208c0fa53bd8cd2164a9ddc0db26c54ee616a815301ee00e49dc812d015a028c87ac1f721ea01aa9dcc0390de641ec87786d903ee0294899490d85aa24329dbc66b05dd4ed61538330a7670e2c1dd53b181ce027a9b1c82326c54ebe0dd81f09e6b06fc79a53ad809e048a96cd2d906720cfc58153ab989a178c6dd53a986920d2c6034e278d0a19ec3408dea82b7056c71353a787be4dea8c2cd7b230a35fa6bdc5ef0bd635ea9d2c6930a62163274ccba90b362e8a3f7ce990fdd4e8e07582989f4f0cd411e90948fa73a6474787d31d293a667d38e98a74302c405781f10de204ca9cfc1bb04b607c29cec66d21f24e6e29e8032a06b19dc81a86baa7330e548215397871a10442005395866a0de29c9c575244542860e490a0a723096c168870ea71f03a403e538d807e0fa41d5538b81de06d29c4c08f00c20b9c16f90cf0cda0e8c0194611834a0dda307c60f019e18429c3c219048541463308667219e3be613182008e1b094406f862920a1076e0dd81f103b61c3438849b79c56054c77c44d58992133c26a8db0933b011c03a4997936e) (ReplayFast.packedGroup 6 0x1234421557f9a6a0d3c68b557d898212dc6e5557b8a664a5c2eb81c32aa555e615289daaaef103494b556b96ca1374ab5557585fa2dca7e4c5df17d93f167308fc507b23f22ab9c3d71d0155c691592230c8155be3009296aadb2e749668ba0aad7338c67384d919d555a62f28bbaaa8f190caa3863caacf2ea45e384d717b955965d48bdd089e2ee2a99c6932a8a19b26d9d5331b6533361a98cccaac72e1c1818b48aac30e54917555f872a5542aa0cb73170a0d3c5cc5171aa8245c45af555daaa64a5aa84d509171951e6a3c8b4c9a3f138c68f4f759f823dd41148faeaab7041c3365559817602e41ba55578d2a1fbaaaacb2706062cb2994d3290a99554e2eb8605043930de61c84d9186d456e29985d722b61532aa8c2a9055600caaa2c2af2a89553e7c6863eaa9b30fc62c84d718a1552e06683ca894b1294aa4c4990cd9076e01d81daaa8f10fc2305545856200caaa1c43d08c155061aa835916e954fe13882009ecb3efc7f4831b1ec9400e02d9002aa130c0c5a74db39a3a0d646704db1889e14aa542cdb3150a54246d8553d82ca274c1745475a8ea2d42a9dc69508e60ac43364d39a7c60c0c69c4d8b9722167c5c34d7996a6167c5a44d699b1635e46b454ab827a0ba2a23c41b0d2a325633582ea94b7296ca55944694b7296c6ac8305192952ae18194aaa9cb13e495484f0a4f319cc93c4d51a9ca340269ccd371a76352426b8d509a6f34dc26e84d91a71362e6c58dc309ae378a9f6ca2d06022d6a52fd3ed14bd3bc65cb8ef1145554e67788a14aa6f2e5c5b882fb145554d61838d1b85fa285a66ccd1b06b23362a99c35506a6334aa26cbf3289a2d6a07fc0ff020219b2a92c6772a4954c62d6868b0b2553ae5d48bc7098a2f4a74cce99174d50965ad942517314fbe18293eea8eb51d45c754db837e1c7284fc44f213d50762f092769b9f19e46e7520784ce0a6279dcf371e75427e1d484d71ff13ceea6d8b589e6f5074a754da786ce481a533c5eb213d13266d384c914fe131453344df8d22163a264c4df099235b26d3cda714f2134c6b14e339e7638cc1ef8f36aa5f0bdc51541a78976069c25a4c27868e309aa96c6770cf637626aac0bb01720dda661cd551985511ea238cc8aa5719943525529872a0f32a93c26506ed36fe35586ad1b7d4c2e2f5930b1245159e2f48566aa4b1a043418d06aa470d5489893fcaa431a44336939b8a764e6aa3bd47700651e3e3c78490aa3f049c174551d97160bf45b2551b96b60be45b950cd8d2a4332a8cc4710a76520a65dc47125e932366468cbaa70709349c1551781be1894129903c985b0ec42c64c01985a3002a8ad2d12165535ea6b830105ea285a8c1c0652305544e91983d09fef043c260847a9ad70ea47fc8ff7082a3b9a6afc2f5171d310e1388f8894eb310c2a54a5f94ea357c2678a5e94fb29f46b584c914c554463448490aa1f02f4290550da1f612eaa85c3a9190d54262728d66aa0f03342305505869a49d264dc4df1935540e238903ea6df4dbc293548b8f5a202ca45550188e219b2a7fc79129fa11ea53ec4c509be29f253ac4cb09ca29d2947c4d7251e4262a7ec10f058d53ee27786a6a9f31a8c354868d09e5522e3408511291553de288942ca9eb1ecc3f052c3866a4b0c19847b98f721f62a79c4d913cd53c635586ad1be1531e221840ea87b0ea484c53098d5a1f326c6d4c7261250f2654c1c329a93136298854e8c5f10543174c4380a607aa601cc030bca17746264c039b1a177c6214bfb97f632a460154ef8bd618aa6ccc01d00620eba6bfcd99075235faa76c65126754bce29892f2a7572f042cf8b9c9b6736cc5424c4fa756176c2ef8c4ea9d72d0c17e8b46a9d31a0c35e4db389b6137c6bb4d699b66138c6b442b385660cbaa72cd0d09ae33aaa0dc2f916d134de69b8d46a7c74f8c6508cbb09ae32d29f1d4e527c6506aa72cc9b09ba32c269bc4e31a6d536e5b882f5172d507618182f916bd4fbe1818a1a950b2a1453584d714f5372e6e593ef283a539226acdcb27de536c53d84d51b55372ea7594e91b9553ae6d18db109a23582a74c4c709ba35aaa73c3c90b21372e6bb84c51b9553966d584cb1acd344633b867d0cf23442a71c52f0bd21702a70cbf90686321a65fc5a10b3a32faa6fcb570b422d22654c5e519515376045808d0665536e27384cd09c62982a6cc2b3056a00caa6bca1b05ee2d7a818c45520615356130821e985b0d046164c5d872e103a623cc5d0bbe176c6324c45988a17742ef85db188d534e35592fea9a3113c2718524a63b114c97f52df8a5e17d496f931c98c331842ef85db18c5317e62f85dd0bbe312262fcc5f0bca3672834c5ad20d1533e2d686a6a99b144426690bb1139532e1b293cca99310fc23354c78bde166c3154cdb991a0be41818cdaa98b164c2c794c388920f22a60c2f9182552fe28884cd2069193e2f585bf0c9e1af2a46c36525ba1a54a464d9b89c616849f243a38746152a630cded0bc6317a62ecdef0bc63182622cc451b36179462e52db8ff219fc2f7851125b531162f085e31889345633b867d1a2952f61828a34a9770d1c55d4c2d868e30b2a5cc347157d51de349853d0cd93236a3b8d50980330041a18c8ca96f0cd4198826b043d49de3379276a96b0fcc1f683e11fdd52ce334832ea963)) (q (ReplayFast.packedGroup 6 0x4e36aa8803302320b1a8eac53b078a164a8d5c46d098e501423d51a7854a56d4ac5517b8cd6199425c497d869a1f6c4be511786d60e1a865d0a3070d43263559354a11314e42c74603a81e180c2e850078f76203a7d1c34d2bdd3d3e5a98efb85f22daa500c0531a551aee3d6880b0a4a188435d49eb8d5e0cfc97f49cf97462e942f48ba69397093c9dd49b1832e022c07891169253037c8d3492580ae45ea437c08d0112090443749018afa412a47dc1c103fd23a6208938c91b710cc9af488d884e121c9af40ed81da017c0d491aa905f023413480d0905b10b41c783b683a3088410e81d10ba120360c991d4900f17349f347718a66174a178c7430ee1031606d806e804b223406282f1004a21c444788a705f221dc28884c100ca018c03082e92bea0d3435f8807101a16643f68593112a432c44248218a7249f2062c88d05e2130406480c50a42223c0318061099e2804b0385270f56372435f834d2c064efa267c88f0b52144445342f1819203142908025111e018402f801702e20bc441084cf105a58242d444cf899e26da410c6a513950bc6030805f02e20bc441084e7136d0bc6030805f02e2019403184cd136e20bcb0488db200e3e8c7a78efb11f64ee20dbc5e105e1005e01080170245009601281b690cf10d40dd9088804b21c447495fd004a0314010892906ca05f2012d5ff11d2249406480c50a42198c4cb80250a16103c438888f12020d3429387ad0f561d0c6e490c910ce273a480c88f0d3224a434b89b10bce180417c8917125a2404a6649b1932e223c33a806500c616442cc84689253018c03082e8924b57fc43888e90d32223c182960909e22492433c88f13624b5c08b8866924b018402f8021002e57ea487c0dd0a5524064928453121d23ee2b193fa91d357fc447892911f623a42d48511120126ae1698f849253223cb028a012bfe581c06480c50a42272c4d5806500c60184b068fa31e9e401c968867521661aec16c856312521a4c4f5560dac0a57fc2785605abfe223c2d496050d42403ab05c3d91ff5403e330900f0a955816347960500c2017c010801705ee57ecb04c82f0a222082b03ca010a22272a7a0c2d51e81581648b85111259580e03180611e470b4c1688f22a293138c8a490caabff1a34aff88a0ac03045c23f55ff90e21a54afec2f910ed57ee0918170abf30194030866913aa57de0b582c6abeb018c03086690cc20bbaaf9c46d0d9f1b3c34f55f1851a18f2a98c53100ca018ca9855ef84ea0e1aa56c4fb0ba1278693e8219296526ae24089971356130c4f0543784da073c9b054238b1254fa56bd42315ad50d6a1b9434a6cf109c9b352e984a64ba27afc18d1ebd45ce16a9172958f52b4563559f8d56567a7abc0fb1ead41e612f9078a21f016488745c38d5a170a8e6c23d23a141de12a91cc841b083483b55ed84a21ba43968f7eabd7158c993912b03ed42262b19089269957a61f5803d00d9579e38a86d900d600140f948438106210a3abc0450ead5796145828501a1578e0289097023957860f28248abbf01441d755dd8296576e15582c6abb303c487e55d7868609dc1c1541d8b365072aeac267263145868b0863aa87f50fc6b184e31b593676aea8ded0bc23672aeac5db0bba3682403c8071245574e1248247050a0892ae8ca21060a2d32ae7c0cb019a1852ae6c5d31f6e165aab9d5a5052d3ea67d48e772ae63a52ae5c13f0976560c25c55c9827e0bbaaabd5452aad571e09b82eea8bf0f1c303945e9a9f198c332810c9a93180c94b4cdb9a9e3522638ccdb18e157162a9854d0a6a0ebaae1c5870cd95186299890b28c157060d48374ab7f10e4230556b8d26164a6a8d56b1aa156f629b81df0a995106a208224aaff180430482249ab355fc6ac55bba622089405d80cf04da118432055978a6e565aa9cc4710749540615690cc9c4f1a54a804dcf9c4e373a778c24704920a1c1124b47968e3bc29f7c51121a52d1e5a393ef2a7156e69da819b2585353e69d84c51a9d56de0f595b58382433297ac2a525e956ce30295a50c7d56c65a484e316a156be5a68b4907522d2aa85d50b1911567e35786ad1a65554e30085d28fdf1a443f75461aaf6554a7d5c08b011a0cd27b8c5e528c13b662a880511db134ae0478d2a9ed706a41984ed9ab3e5152767cecf1f563b7c1178f709d9f3b3c11482331db13b3e767822d1ed50c861a98320ab5b55144ed55ab887a148226fc59109be41baad4c59f17cd569e130822093b711bc4ed54e789be539aaccc0cf2b31569613082670ba5568e4859296ab43098410e55078172541a0cfc19f0289456e299854d22b65676029854aa68316ac9a0559ba7561364acd515981964562908cf8d2421566605e8292ab27070c11141c58cd2071453a49b7936e05640a88e38846b082c11a5263805a498a695c39700652a1654295992b39348eac98b5a9a3f347c69184dd1a55347e26c8d1eab3f0e5c2a8559d977e566e26e8ba0ab3313642718b9caaa7554c94b4c09867a0cec60455538a66554cacbc01d00625152acac28d0491564e1828a2ca3c70cec8f1559184d60892ac7c5bb0421563617782eb034a0512abcc16505dd540eabc95572a054ffe33993feab1704f486692a32b1309bc1004b47a7de2d1aac3d2c1298e12d2ac2c2730c31560e22383caab03) (q (ReplayFast.packedGroup 6 0x433a477cdb31ab123b610790871ec5239e473822f04523af2473ceb9045a3c6a46bd17b2545234e259866c919f55149514115919e234c55b81151559234e088811317f9233e5198a09022e28ba463ca7314760c0c52a48c5a61a3c1220bc8c31e16105c75748c38832104475648bf84a2249245bc0dd268a22ba04bc0d5012d1e1e20888af0b761e1c3bb84029167014409148af88224eea44ecb9106062d4a43ad339266a091a435c25925f92186300908890b73c8c4594335866a068419748578cd2172c9ca4853821205f2427c355199920fe6818d31069e352a41cd5a50c0a18f241ac43d2a0e14823cbc3df07a639ea2cdc3e92001123e1818874857b52a446b833d115d08d615e892b2696231c15e8e45277a245446985992cce043c2cd8235070e0d34247866f0f9a1fec40587090f2e21aca5389948f2f19dc35e85e70c79123e33788bf118a1364a3f92fe846b0af49a4894b0b3648840ea9667021e231c722891511a609d441a8839046a22fc2478797118520e67228939091e1e5c49e4835a3ba269c2478797138508d6469866f04691e5e337846d098e4a322cdce45116e20fc19e8834891f0a9423792f3234d0af615e80270032048a15ec8d30cde023c04582bd091e231c41c879708de142c286884f0b36239c8ee88ef198a53ca2cdc08f011611bc285850d118e234c337859910a6166c26c88bf11f226d4b2d90b510161134a44889c90a7231c469866f1e52267c4c288c50d5a21822cdc5270b361eb435588f90e062654b3688ce909f213c42b88f30b3520e641c834929b920e641c834b115d1e5e46982bd091e1e6c42d80bf016a06cc463879723ba23d447686ad0b361444482479790a61e5c4cd88f90b3614444da48f98d5626d23cbc66f011a045c3cb898105f24b5c488879525ba24543fd485390a623cc2cd851110d523ce355886a8f2f023c08b879725ae11ec461865510c34a54b3647978f2e1e543a1870b0ff61eb40c38dfb082a14aa42dc8ef133e26ec4c28857118a11b408b92c92cd9166e33789e6891f02fc05a935303650af646991dd057a23e44c789f30bba1ab44d4866f13be136424789c908da21841a49462891f263c4f985dd0d5a023c045846f0a162184286834913cd0af68ee808f00560064045859926a20af4237850b0a1a123c29883af0a95123e469859b11e6268c4f489d713de216c35684d90cee1aec1a49624857b4d44469859b23ba19bc3cd848f11e6268c4f489bf13ae261c356846d08a614ac97f82bd0f5d123e9a8848e92831abc35689408f371e6c26384d913751e6e4cd84cd133d123e29891dd11a6030c06080bf011e022c2cc86150a42142c2a5846b0cc619ac1d3858d1f560ec4acf96710d3a19bc3e6879b2676266c4cf89b50cf614442475671ace20d2443a567190720cec41f566f88a614aab36c347012a045c0c3566ba3ba030c0608618909f213c26c8856acd311b4263847aaccf430c4a548b79c8a0d2c19f892b116d53761a38834a9530cec1a388b69ecf07aca3648c79ece231c59853bd91a6227c2d08886929739144a5537b8cca19a42c64e478bb647744fb4375818202fc046808b06ea0ddc1994375811a022c1ba94a89c3716641f2937a91a7234c4524375818202fc1ba48d38b32234c3514e19811202341224e159c32391c70a82291c35391e116822f1c8d4ac633293bc86eb0dd41568faa9caf5374b2b4e45811a022c958487f913621bc105887e9c33386472282331cad5996237850aacc71ab42ee87cc856b086415a817b0669598610c93872cbf091cb2ec0e50139596e1a587ccacb311248cb5657a6a61b7ab2ac16505d903de07b8130aca70be45e35651a5ce532c927564f8da601aab26cb17022a2b52b25c143005a081ab24c4dd173d591e08b8aa0ac8b182431e50e181be4382179c69305e5590e34186ab06b20cfc9aa56418a72174ab1fd40b278e18f2b1ec4510c6158ee13790d92c7307fc0e582c4ac6f126c837563585520b12b19c1e51c75555eaab8032abab112caea4f6b8896110c92941a383463daa2b3c59d0acd3e6602b805900ba38d20ebc0db049a06f401d822904f23e640eb563181b618a4b065613ac2645aa3c7c695027a12ea3b1c46d0d021afc28884c30f1d0eae1c684030ec60eaab17c95f214f11b4853431f86b20a8c18f562d827a05c22e0c5eb0b81554e29c9552ac570b44b14c25b03ed44ae0fb912b276532563318c94a7af10d49eb513184da08922dfc6ad0bb658a43e385bf0c9e191c8985629901e1b1432286bcac4f10ec1e756258ce21f32b11c01f20a9588626e8b4892e716ec4b9561f807601b2b0ec1cf0439586e0e48577040158661168278ac2f08b41268278ac2b073c8515613a2da09e2b08d1152495583e33e867b19c9317621c8c5c9deb0f7c77a4ec7810a020c76350e184a6438497450e3810a093411490e2ac1b09341404a45837607ca4d5c2d5135528fe5208a3f0a222912b04c5310b5a1532b03c1c904d207fab02c0eb04c60a620cfc103033d580e220839d07a157fe152804f058d57f638c87c10b454dae2af936b077157ee006801320cd57d62f185df0bf157be21b85feab6b03ec0a3540b84e208129fdcda7281649d266bd3fb19ae0c0c63553fb85fa0be464453bfa3aa551486653bb884a116a9dcc1fb03d5) (ReplayFast.packedGroup 6 0x5344578ea102de3ac421a80e9248a3aa41ea935f0ed644b483d878911860b341698ea704de2952461c05f026204cc97c81890322064c0458ea71d6609bc07680d11d5e110c4618928915f094c21a856305aa07dc38a871920f61dbc7aa81308feb1c3421a92471d524f7475883d526be1dac3b6912d20f643bc3c4938f029a1fd4750825d0ac60b540fc800f02611fd69238ea901d21fd41668a328feb03a47b181331d3a062405181910326022c8c58ea71d660e14221843d2c0a3ab4757861b115d1e8e2da92ef1d451d86416870d89021d8474d81990e191d860748487091a3ac4759816f209d1c36074816323e60512276c0dd00dd00fe1da80771d6246f4754838b02de16640748a73084e423c74f803f26d63a8403a801d189a54fa1dac0771d6246f4754838b09d901de02f80771d520e2c5568c891d4a01141da84ed9d6e18843fa43b59d3e3aa41c58599046a29cc21395d51d66120c1db87670ec223a47568ec50a9d01de11a80e914e6017c213805d008e3224006838f1d5a333403b84451a62157c1da8ea104e2465c0688e9b031206740cd8eb31d4e148c3868ea5198a1bd434e81570f4613b2698ca73084e34c2666c04714e6109c75b8559199a34c61de8487228a3a6a666c6210ab21db43df923c991329cc6448eb70ab24bb4310876d0f7e48ea644c0e914e6109c03b83b9076e157c240848709063a8474d8eb304e206640b1844b1d8101de11a80e914e6017c213876b0eda44b483d90ef0f1201dc6628ea5191232b2662c0e900be099caea931b01a2465c7598ea7032e3a6c97c82d3101901de3b587a101d229cc2258eb30906148c34e807709d932b606f862908b92ab63978eb70c5229cc06f8aad089611147598ead090622bc829882c955b1cbc75b8629046a03a4539805f01be109c556876d225a43bc3c4845d1913148c759819d01a2092c13682711d463a840df855f03e52ab61c580e914e6109c446935f07723a6c240855f0332058c76082711d4129ce1ef83db07a6383c75891bd1d511c8e114827c87270dfcb06422b87be10d43f29181077a08ac756851307263aca13fc5bb049a021497782290e46442c3aa87290dc621ac1ab827e94ab4da482a47f58ab23aa41eb87f525d928cea4e9054945f016c37590670ef6004c2024a09810a3e7a4f4c1f70e1e43fc000964e93bf27248918eae93af004c9a649c99376383c4e1c0e9223d26ee06f825d13530f7c9eb47df84521f7a308c42d084e3ab4757808f01d908862f3859904ea26a4110863d0c2126a622381a90c46156c12789a91d3a062c74d84af02c647d24d4c9a91d461b2c38c87550bf216ec4dac5071d5926a622381a900be03a497d49198146156c36587190eaa26a42dd89191d5926a611a91e7086a10ac21b8eab1d5e3acc03289a9037e3a8c13590ae9353188c2ad824f2bfa07ca4d3c30700e50886311855b049e268c042808300163a8c74e908b03e60cb413582270e3208843aa85b50bf1268e127805b20ce1ba481e81b9037e1ea41138ea30bf24b8485185b5065252da48cc189015e24642269305133f110403286230ab6093c97d8ea30d961c643aa85f90b6a516248cc99b12323a9a4cdc195031a3acc2838e9c92333abc311824f12323a740c7899589f63aca48cc55b015e141c75981931d36040c98f8ea30d961c643c5875508ba14542fe47cf8002002c48c47858aaa067422380650b1215d47508eb5049e08d43c290af01a23abc0748e0f07ee261c3e78eac930f021c21286e08f9f111c0ce80650aea3ad411a878501a203a470785891d4241bc25787bda2e63a6a3c2c5751d6a1624750855504e609b43048ea71d461b2c389872b20b63abc3148f7e8c23037c82d8eae883f3a6c98391868727109c20f87cf225a0ee41c4801307160e4c754441f8886023c031818904a6189421385f90b6a531c283802f1d3a06340c58ea71d3609bc17080d10c2206b40a143938e5e3ad41298625084e531c28385b51d3a15240c6818b1d3e3a9c74d83931d42158c2fc91fd03e50e4e31280df05c248e4b038ea284570e2c754800d0e5e3ad4129862501be109c02e86eb0dd21e143aa8721045617e42aa85631d42152474f92ef26723a8a115c38f07160e4c009800d01be109c02e8df51bee177420f877d0f021f0c36285c50456443419c93828e5f1cbc974855907ba189421387bd07721fd64c0876c8f7b189412980df0e5e09f41a1855907ba109c02e800d0f7a0ef43b6912d0f7e1ea43c4912f0b4e17f4afa845d06ae14543fa47bd801a189412980df0e5e09f41a1855907ba109c02e8df50f7a1e243e7912f08ba17f4afa85130d020d5c40447bd8c4a15641ee87bd0b451cbe2ac83dd04a6189406f84270e561c9c397912d0eea1e2c97683bd249a17f422e8389071e14442da8ead298e3aca4c2c76d0db6464497649818f7e168a49cc1a5127205240a1849f00363ac41ed83e31d5e411470749399272383c0b38eb107b60f54757893d86e63aa249cc1a507c60f7c7588eaf093e56aa48ac25f08560f241e58481095e128c2aa8eb31d621ae40ca89118bfa146c3d287d0920b10ac06e8625243201ca47cc8f91cee0f7c7fc48f987a60f6474648f5858a430c027811c918f231c47a83050602351247acc89060e32b2479c4a1092e19b2256c4a7095a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd43b793b326be108c58c48c380be0ba40cc8163228a006400d95d5288e0512446c57710e9037e07480df1d42588c6a640df81be3a9c0f680e927ba491403e90551d623aa40a68163003e3a6c174939305b2064475b8b6107ce3abc75c90428e1b1fd475b93dd1d621c3421984271d663abc319905a8e1b03a49228ea911863a84494870d26be22343b68e9b21de44321dac7f51d6e09cc1da870d03b23a8407493dd248a3ac4754935f0eda43bc87a8ea5049e223474d910da1e6058c1669141275e3a7a87ac273070a45720ecc0e920aa0074137820103b23ad42be85771d561fd475b41d984de00741008047008a166462640df81be0762847c6212479418e9608eac9d7b0fc44e9c3cb072a3aa24cec48702ae04ca48cc24d031206740cd819703323acc7538e9d1d360dfc18d82d325f20d743a79115101a2464755427b889203a402f808d13a609b475380d1232e096c0c4819d032e3a6c7598e9d05b24be448c86f30ea61cb487793af1d3e070c4ce8ea506fe07dc1ae85550622185c10e861b044e09ea4ced08f047a06ac85449199ec646e42408eb120c6007ca6141d980be03a44e98ea304aa447c74f81bb00fa41540b18019006a3a6c98d82d51d4a07c411481d90e21037e06f8ea10afa4baa06fc4411d5a10ec75784470846017c074819b21163adc06f8ea5248e3af206fc25d01d2447c74f81bb03da3ab40438eb31d5e037c4ce8ea9123207c43888777272d267674f81bb03da03a44ce816312323a6c0f890ef1eb1422e1399393089200ac0684995846a157c2ad8eab235e3ada48cc2cd01d23a8416a8e9b236e058c8f94915863605da3efceb70c4a10ac06f85550496033c24087df1d3601640c889151d4209a4751932f0f5217e42fe85bb0d72265475649158322016416c88f1225e44f4389800f03f123c6004800b11e11f7e1e289148443447c70741559d6e10d42188eab1d5a5904a2c40c79d36064c759818b1d3a02bc2aa8481037e3ac40aa8ea704ca3a941398eb70d22033c06380c109760f142838ead0b761f7c74f81c7006604244028eb5044224641fc8e0e82ab092c05d819105b207e438a907b026605540a680751c1d29162aa8eb10496011c0298e0f1d3e4c1c06e83f52c3e1b4c87f908b1d4609a45228ea0a1173a7c2aa8209208a3a841318ea5048208a459750899d36421e1708ea6a0a70b840a581052ab541160de825503e540b612682292c2644d48a948af890212344574fab8326063c74d8e9d24a222fe45f8e0e9e531d943768f29059a0b847cfce9b1eab054c0994f29a06e40b475585550aee0ef41f28eb49e473ac42cc86a702ba1a745154f1b895e3aca785c1a90a413c168728ea09d8316d41124ebda7ba3aa49868eb107ce2e6a75cc48104ba3ae489193c11d3d3ae638a907b05aa04ca6fdc011002604bc37881f29b671dac3b6907b21de04bc00781f29a9b15f497583ca963315542af86170c6a3ad23d0c05f01d60342275c1651d610e061c08eb288fb0f7c9824381827a33343b2814d260a03bc0d6816507be3a94758852309062c649b38d4d26be0edc3d08381072211f4275493d829a034c8b5893c9ab30f941dc91a100e5352e13881c90b9a140c9b04d45810a095c8974ccd82c6383c05380b1084604f40a682cd199a3abc213842508563aac7568eb723da580c75485550b1257a475086d321fe07da666c1631c1e029c0588423027a04ec0a68ccd1d5610cc698c5211d65333616691ed2c4e0f2475485550d2648cc01e82df21ea3a82662c24f04aa3a948cd8ea2991305948af4aada1f24bda52ac06322d601ac74f8035038200f401990f91d5128ce0a6815d22be3ac249ec5491d3d24a6125824d049e094c7518ea12c363ada3b0c1bb049e037c22584451d661d84756416782ce3ac23b0c087084e017453987610eda44b4877912f03e2064c0c782cd1d36494474e48bf94e6017475280df007601bc369876521fe22fc750824f037626ec0f88eb7059a112c2228eb31d5a4c8c4168193031e120474d92e71d3922fe5398ea501be00ec03786dd0f161b6c39686d30eca108c494855504fa3adc22584451d663ab4043882d090212342418e9b1d620594b25819f05c23a74753818d117d09f675280df04a6189499c827d04523a8a494c42301be460475684451d6e1894115c22b08b923a607493051c1e29cc01d84ec915f052c74d461181d246a21dac4330c223aca076c8af1d42055c47480630ed61dbc83d86dd1ec604c40998e9d0006028c0c88193011601ac7538eb31c1e09bc07488c301da41ac75a83b51d5d23a64578ea102ae23a470780db07c645ac36986ed026204cc00880af076d23a647488c300ee3ad2474c0631d5e23a421a842d08663adc7568eb304e2023c85748e9a6be24f2457c157049e0b5445781bb275e3adc9d087150e3243fc83d876f0da63d8c09881331d3a004400180a30322064c04583b700d63a9c7598a731c1e09cc0768eae911b230c75080e927ba49147588ea9049e055c16a88e91d3e448c757888d0ed61db483d90ef0262003c0f848e985aa055c0dd93af27421c643b7935e918709d43fa8eb701d2017c1d882710aee4ce41008205265a4f74751801d00520abc74f82411d6201d48a282291d36121c59a84b720d64a6a3fac70d20ca3a6c3fa8ea5271e) (ReplayFast.packedGroup 6 0x1ba494cea303721c7612c958e8423230c01f855500ee383c1ef871d1d42098c99a93391bf2080414b8e9f1d46112c22181b9044e00ec75b8ead04b216ec10891c90e3d1c7603b8e0f0aaa109c461805d007e158c75b844b04ce184c8f785b51d4e24a48cc80d11d46022c0df871d1d3924a612d80611d36064487249118ac64ce475048d78b9a3e3237bc085045240f2379c4810791083e37b8e9e8313128c74d403f8de63abc461820f1d42062401f81990336383c74d94211d4d230e06e88da8de7236c37989108feb3adc3fa8eac8de71bcc0cc8e9a8feb0e749c946f38fea083c75082d911861bcc877820f1d420b6446b8eb50312032c2ca939f233a036c74f8ea31d4a08f48b348d7841e3a840cc819703363a6c74e8ea705b21fd446191570de641ec00290ef0db2235c2aa96289233073c112491183363a9a232c0cd08c923b606d88db80ee383a308c2530c21235e035807101ba0fc41f28eaf1d52413475548c38332065c74d91011d391e9e1e78eaa8bfb1ae4516420f833201dc10743138afa0802118c1531c1d083e74d8e0f02a6066c753819d1d66065c74e80cb041e08040ff83130aaa0b3475b9101086e097c37985fd0ea61ea406d87a6841f066c753819725f23a746fa8df70372072c0e081c91d3e3a8c19b831b143206ac54a8b75068a061c38586b70462083cb08871e8627032c10085771d6a508c75580b911860c4c70783e514390c4e03a92bd0625230e06581ff02763a6c461848d033a3aca461c0cb03fe04ec74d8eb5059a08042aa818902661bd483d876f0db201dc70783e500e2001c1dd488d8f4a1daa3fac1990fa3054c74d47c1886a10dc2188eab1d6658dc75647a7a0f23a92386c48d07791bde2a48ea88c6f08f414b46118c460a022fec0f901060624169910e8b4b47b475445a380ca08d406892fb049609bc1328ea31d423a940df899503e61c643aa91e70b76267c756451584ba108c223843b088217f47598eaf1d5a0fdc06e89870a2a11722aed0551c1d155e22483d088b70934209c0ef1d490f860d2814a875b08d41f08ea708263a8c05880a504961664079918b0fce10fc21c8eab1d6e3ab42ac838f075a383cb0382e11d36054c6ac43ad83920eb21f0c25104be0f82209c24d04b20f867528eb701e610fc8c541f587ca157c0fa43ad81d6098c1009055008a011c6264313808a313213dc0ef232d076601d83f709da1b6c3df81d91d6e18842ac85a283b30334213803b07ee13b436e878b0da61bdc3b280dd04c611142258ead1d6646044168483091a12242aa855d0aae12047588e9b04f6116c20981d884f71554066803b07ee13b436986f704c6189c0ecc1651bea37dc0a2964b033e03d41708e9d27c20c4c75340ed84e2185a06fc2d31d3501de06f8eb5075a3aac9ee8eb107c200fc0ec8ea700ee43cc74d82d316c101de06f8eb527ba3ac434e83ad1d5601dc75783731d5200fc0ec8ea7046a017c166827b1d3e03b474d914505ce00743538c4d2a7e2f942ac8eb681db0644243899d01da1bd4752876f04c6236c8578eb284f70b341d68eab01be3ad49ee8eb100ee3abc1b98ea907160f8401f81d91d4e01140e091451d3606444ce86f30dea1efc3b7827b25da1554a9f8eb6875b419401f81d91d4e037c75a823501d23a6c1d68eb3033a4f742238eb123163a9430882d306fe1692308c03f27ba3ac40ec8ea70e721bb40ce819105a6055c09983b5890214821d6ce9b0c6e0ed42aa803f03b23a9c75b86b90a1a064407493dd1d6212141d686110f4e146c7579623208d184601f93391d4618dc75b843703b23a9c35c80df1d6a1ea4308843b08823abc756862110d518463d48753007e4ce475180850c6e3adc21b81d91d4e1ae412f819100b2037c75a823501d218448c582031d4a0b343118f7d0bf621ac1058ead2a2e0e748238eae8c6f00fc30894228b4b055c84143b59d6e10dc01f81d91d4e1ae412f850d1d36064406f8eb527ba3ac424283ad076a10ec757862112210ed621b803f03b23a9c35c825f01be3ad411a80e923163a9431185fd0fa21e9428d8eaf06e6447c2a943ada7ba00fc0ec80cb0c2207fc46b8bd484f70fb403ec69d0b4900fe75080e9007e3adc03e80df1d6a156c12e816f02c63ac474d869d05aa07dc38c87c104f60dcc8478eae84f7156c75483ed0b4900fe75080e9007e3a949ee8eb1075a3aac224827b1d4601f40df824f01be3ad411a80e900be05340b18e9b05aa24640f880d10e2a09cc39f8ea706fe420a1d6c0df1d6a4f74758824f00ee157c1f08eaf06e63aa41d681631d36121c16a912a875b037c75a93dd1d6201dc75783731d520e2c1f0855f049e03a403a9141006a3a7c0dd83ac807f03a401f816f00f900fe1338ea101be3ad411a80e9076a00fc1c282e92cb2230a01fc3b5059a3ac402f80df1d6a08d4aea8eb304ce03a414c90a90c6e089c757803f1d56112413d931b0f42465c7518ea7032e3a6c0df8e9d090a23b21daceb100be037c75a82352baa3acc13380e921e63a6c24283b5053242a431b82271d5e00fc755844904f64c6c3d08ea31d4e065c0df82d911da3a721daceb11d6a1aa41c28ea705a21a745b840df81d2037c75587f5076a3adc753870d1d4a491c133920f27ba3aa475883d5111a3a8416888c321e63a6c2438191133a)) (q (ReplayFast.packedGroup 6 0x15fc75589151d46116c6ac85b50b9a3acc7568433145d24560c680f51229356622d85cb0cda1a4429048d38bf21bf4070833702063a740c6834d01523a84083810501ea00bc01681cb1ab23ab4469845b122a3a8a6acc02f01c23b146ac8eab066e040c74e8083002a06340548ea100b6041408381cb0dd61dec1c786190b6a1012762c0e1066e040c74e8083002a06340548ea100b600bc082810703961bac3bd85f90dfa0d3407a802d1d663b1475693e106363a8c22d85cb0b6a19b4202838f1d5612cc2ab4ec59d3a103c469c05b0b6a1734a6d8ea283973b147598433085e3aac75685570396234a762c03f1ab23aac762842d1d593b16762866d096214826acc4af0aad17e6070833702063a740c680a91d42016c0418107020a005401780b30bf23acc6ac8427084a3aac75684af0afe580a6acc0e102063a740c68083002a02a4750805b066e02cc0138021007e108c446d30501a117e62198eab0afe488a19bc021004e00fc06988c301a210fc75740e181523a840108027007e3adc07080d311860344757843b087a10e47558eb31d5a0cdc24193d91d61146e2da845b1d450cde993888d0a39038675b81031d3a06340548ea100b6020c00a85f91ab21ba4059912f21de1e9489683370902146c7558563077e004c070451b8902040c74e818d005e12bc2518eb31d621ae428d922b1d5d0cde0818e9d010600540c680a91d42016c6ac86e90f5243bc0178f251d660cdc2b183cd1d550cde35c834d01523a840828103002a00b4af785b508b63a8c79a82cd066d3c960548ea102063a74041818d1ab200bc90f8ec19d56158c9c84d59820a040c21b843508623acc7558ead2122580a2fcceb701523a8402d8103005e15542fc86910d260cdc6ac842b086a3abc8218eaa9ab316d42aa8eb71d3a063404180150dd21ea42ff86b91d6633467b58cc5807e148219bc1031d3a0d340548ea1020a0054016845b1d460b4419b45f9820e04149ad445b8662089219bc18d069a016c041820906363cd419b8cd10e2a1c4c3a8912f0bee3d7a054c1031d3a020c0838105002a00fc2fc82cd05ce04dc170866d1d4e06346628eab00ba096405485391d6e116c9f884351d460c6c6ac86e90ea646fc1bd837f27163a926acd3f11d460084013803f01a6230c0688eaf08723ab42dd8b7e998b17e4082810705ce19b4016858304011bfe2c1858b0cd917e601681fe815710141888ec0802b092c0168015015607fa1dac03f101a04d41da8eb2815702ac75b8015056217e423b80a88bf300541258259805a0802055c0ab002a092c01685e704b2494c1004259802a092c01681ff0156096475185cf04be3a9c00a82b105c611dc336455d8bce4a5a055c015049600b40ff801501563adc12c8ea327e2097c753832d005e009c010801b29b20b8428ac4770219095e2ae81348157005412580f5005a02ac21f8449089611147578eab1d663ab412b8207059a29cc28a8e9b091a20342aed07d1059145601680150496095c1038103020e0b9c1708ea7286e356222dc2b102060b8419842578156112475584451d5a0e3c2258eb3087e3abc00a80b101ea00bc00d8021004e15542bb8eb507ba0ee43b386f904ae0c44a6c93e10152042c74e4257815615542228ead08963acc2248eab002a092c07a802d007e089475182571d4e0de48bc82cd039b495c74d40ab84960084013802d007e0344055822508b63a8a055c0270496008400a802f0036536423b861901531604ae140159d42096c753824f1d4a009c00a802126350056750824f1d4a096c753824b2452097475b84451d5a1124755838f08963acc01081cd1d5e0954751824f1d4a096c75380b1015602a407a802f0036009c18894d9065a3a749f086fb0dfe1dec20293970b6a3aa47d38e9f0376005401d92471c1d073612e8eb7007e10fc66241cb888a172420741c7838e12b475981cb039a23cc75881c9006200741e58eb71d4602f42208ead0bb216ec2ae81f98a460fd46b941c780620f3203cc55b04ba07cc38c878b0eaa1452011c555005a007401f88c300463a6c0a581431e4a1a440a681cf038e433c7518e9f1d4201e470790472089008e21588c30aaa00c402c903d00463a840e4857d1d463ad404282590c421ba43d485f90b6a16eca2b8eac804740f40148023007e07e404280871d463ab413084412311411e87f86d322d507e612e80590856230c0dc912f0e260b540fc503d8052008c0c981911d663a9c223931a9d7310ac21a84311d5e3aac756808f0fcd356612b8ea29a9b016c0df808511860b44878919d1d3a1c4c9908d451d66064474d8103191228cc8eb8eb0922315544884b75918611347568417084a116258cc26721f9267638c90ff0ede1b4c1dc800700e126560b2913880db0f7c21a806d032a064c7538e9b04ca0e144ca85551339265613283df086a26544cec0ef118600fc9c5829902ca186c75884830a4646341de49958ac63a8417093c680db0f7c461843500ba096404287b50da601b44ce85631d424cd44ca499d810a096421a88c3233d01b602e88c30dd61dbc3da86d307be00fc2aa87e50e1a0ef40038e9b090201b40a6814502920ac408392f28423098c14b844304223ab48c087670eee26744cfc3191d4526762218ead23021dbc36e83df118608f44cace9f0076) (ReplayFast.packedGroup 6 0x3a8408486fe88b723b4039436392023ad218ac31500dd0c760628315800a07c2098c05b1d3603d4240849b260e04c20e5c7cf0e1d04e602d8e9b01ea00bc09c826304ca09847508ea71d460f241e584810aaa3c4c0a4c6f11e6904e60108027007e4622083c027007e041c75281391d4205248d140df80b6037a0a4c1071d4a04e4750826300b63a6c0c8808500b200540168423088e110422480b30dd23acc7568eb70ea21ea42dd8f7d0d720b342ff8555040d04e602d8e9b0322021402c801505b204e42118447089202cc7598eb70ea23df209cc05b1d360b640df81071d4a06440428059002a03d40178021004e00fc09c871f0e9e44bc10983630bee3adc1339188820f016c74d8191010a016400a80f5005e052475681071d420b640e581390e9e44bc1ae8425085e0dec75790c71d65072e211844708924cbc75983151d6d041e0838e9d0216042402d8e9b0322016401686ff0396033c21184470892081c9978eb31d6e0b3418ac7531ef9072e0838e9d0212042c37f91b48293041c74e810b021200bc22081491d42059e37f83ca829311040838e9d00b63a6c0c8808500b2005407a802f05b204e43a7912f06c6141c8ce8eb30e2a145c83d8f1282734454389813523963cd2083c05b1d36064407a817700b63a6c0c88209010a016400a802f0df61bf488a80b30846040c7508107079609c40aa41078846016c74d802f0042009c016803f01a2041c2c48eb708564c12083c20707a20b342408f6282071bec38981bf01530b640f8405b8152016c75b82711d4209cc753826d1d464834054805b1d6e040c74e82731d4e09b4751831b02ce03d4055c0ab0e21016e054805b1d4a099413082631d4e3a8c75081070e2204e42aa82d11e6904e608387110152016c75282631d42099475382611d4604e475582d10ff904e605480cf2369041e0818e9d0152016c75282651d4e0984751831b02ce03d4055c6f902ed016e05480cf020e0414017802d00b63a840558eab0dfe0f4409f8202815703d40818e9d0152016c750826f1d4e09a4751831b02ce23b404180150156383c02b843501661bf40bb40ab815202ec00d905480b723b40b380a9019e040c74e8083002a00bc0558eb3086e016c70781391d5647dc4768a091d4609ac9c88ea6827323b42b1936513be3a7a02dc16700b6040c74e8083002a44bc89686e921de00fc09c8eab0ac64d343878013000a0b341df90df090205340a4413982ce040c74e8083002a02a40678107020a00bc01f8139039620148fa8eb509460b961fc8eb083971b844928555031b00f44e94139805e04e41e440ab805e02ac21584351d5e0c5475540ab80b623b40b380a902063a740418107020a005401786e921de02ac753816702063a7404180a9019e00bc8f08ec08157033c05d826b1d4606fc9a680ab1d55059e05480cf0176040c74e8107020a00bc0108027015e063c0c68eb31d4e41ac03b931b04de3adc7078ea51d4202ac75589bb01c3550c75740ab807e168c2578eb520ea0f42054c1031d3a00bc05581cb1d5602a40c791e11d6502a60138021007e02ac068930502ce3adc13d8ea50c4a10ac06980e11d4e02a475081031d3a020c17289a2862b12bc82142e583963aac055802f23ed072e0b38eb7004e008401f80ab01a202a4750801501a601dc9828a7327ae383a0b3c03f0156038475380a91d42040c0838105005e116c0b38ead063a0b940e5866d0b96215c75182cd027e4674388877706290b96055831d0c2e186c01f810301c23a9c013802101a2034c74e801501ea0b941bc837706220dec8528ea505021ca437c93e11d6612c4785431d807e040c082810701c23a9c22d81671d5a15542bf831d1d55059e2e485cd02ce19b222dc0ab01c23a9c0838105005e56142aa857f1d560c742078eac863b009c010803f0156034406980a91d4200542168077260a29cc9b18e0e862b16d429c84050aae0e3c755416785ca4e52055c103020e02ac75584470882142a055c51b1d5e02a4750845b01563a8c0df842300b6040c74e8083002a03d46fa8df702ce3adc22584451d663ab40c78a73071e02cc89786eb20ce1bf4896877b0ac215949f0882d080a0c5418e84890b721f8a0b3c1bf0846040c74e801500364d342b1871914121dbc0c781671d660e3c2218eac8a37116c0558ea3084602f40708ea701523a840818e9d002a009c21d91bb087a3aac75b8eb30ac6063c504445b8206041c4618eaf087a10e428540ab884602a475081031d3a0054055818f1d66112c223843d00ee3adc7558eaf1c1e158c53993628157108c0548ea100b6040c74e8083002a006c05986e9225e1bac37e90ef225a1dec0558eb708b6110421c8eab1d5e158c4eb8167884602f41dc87e507b6383c0b3807488b7040c74e8083002a108c0548ea100b602cc37e86eb0ef602ac75b912f225a02f40708ea701ea006c0168ead252e089418893e11d66111c21e8eab1d5e158c1c791810772383c49c813700e902ae21180f5005a112422584451d563acc75693e1071e02aa070c0a91d42016c0818e9d0106041400a80f5005a0d340c680e1066e17e437e845b0846112422584450dd63aac7598ead0ef64f841c7831b0a36101222dc5f90dfa038419b81031d3a06341a680a91d42020c0838105002a00b401f88d30aaa))) (q (q (ReplayFast.packedGroup 6 0x120c2758144814708d44768ea511863abc01f82310fce3aac1f280a7014a3a6c3e880a3091a3acc8d680631d42157c16a899d03ed028e3e88e9b046a23b475288c31d5e00fc11887e71d560f9405380a3014a0c6475991ad00c63a842af8dfb1b660ee218cc7d11d3608d44768ea511863abc01f82310fce3aac1f280a7063204e438680630abe3a8218cc3e50ed61dbc83d86dd2702000c0384259846a23b475288c31d5e00fc11887e71d56029c06983851d4e09647508063163246b475b85fd1d6509661f2855f133a58aa118c8c31d5e034c9044149801a00fc0a28481095e14747594139807e034c4618eaf046a23b47528b191d6e1f9c0688eab087203d41c78eac8217260436d410984ca042202cd1430bce00fc13780591d4616ec0858eab0afa480474f92ef1d4a080401481c70fce3aba02cc431011a4ce413780630eca00fc2aa857d0ae215ec755838f077e0ee424090531d361fdc7598a7300b1042e3af8318821303bc1c28292820f1d7c4cf838f08621d9448883b881eb0f9497640df807e018c4178ea30db61cb4369877500ae08d4068918b04e209bc7528eb71d4e23b4311843124ca18441ab886a804303cc58c401b801a00a400c802b011e08d47568eb5085a3aac2ba922e801b006c75580211d3a0034219842d136a3aca02dc15300e500360068eb3004213f474e4059a15e3aba00ac5491d69003601681071d420164137800d059a07fa006c1071d420164137805b1d36064c00d8eab091a008474e810b0212005407a802d101a1bd43b780df227a0214043800d1d463ab41df832d0aaa4fc410385cf05c619b206fc02d027101660838ea1005a3a9c06f805911da3a94131813984b204362aa820080b33a9c00d8eab01ea016c74d80df101a1bd43b79115020e3a840c9848d00423a740848059002a00b489e8d45001a3a8c1df82690aaa08c41038eb725461ae44e84107820e0434752801b1d5604e475b85630292016c74d8193091a005407a825911e244f20a4c01b1d56016c74d80f504c209947518ea705b205244064139821a3a9402d8e9b0326006c755848d002a03d401f8267066e08c43b4913d029a0b6409c8ea68463008474e802d010a021c75182311d59043608688da85cb158c055410d91da0432118c5cd02f60892086c05b1d3600540c990e48157499cafd83be804302ac0104103884e4c12055c0ab1d6e0434750805b1d36062c00a8027007e099c19b81030f424394707410381563adc02d8e9b0316020c00d8eab00b200542118445089610fc3758ead1d663abc3b7838f091a29cc1db402180b63a6c0868ea105aa040c00d8eab0042009c01f823106ba3a92097ceb308964f7a081c0ab1d6e0434750805b1d36062c00a80f504e609b47538ea30636040c0bb40ab821a3a8402d8e9b0316006c75580150ac610d425c80ab1d4a23b417282d9025e3a9a055c4b900363aac0868ea100b63a6c0c580f504c209947518ea706360b6405587fc8973006c755810d1d42158c02d8e9b09720b5412c44b980b63a6c0868ea105aa0b921dad1811d590b9600d8eab086a016c74d818b002a020c0868ea10ac61c3a12cc01b1d56016c74d80f50042009c01f80d311860344757843d08723acc92b8eac821b00b4086825911da3be4752425982e604341da805b1d360964134826f1d463a9c16982e484b3043412c43b580363aac02d802d086a3adc13883b5040d04360b9805b005a043413781ff076b0ac428a435d80b63a6c0c58083002a1bbc46d4139870a4e2a086c05b02e6353c016810d11da3a948a782b105d9043602d8e9b1d4e043475a85771d6e037c00d8eab086a062c00a808301ea44f4240848d1d660b947518139062233449f8413980b63a6c041818b01ea0054887814d00b21ba43a9813906b90b9602d8e9b0106062c07a8015221e053402c86e90ea646fc09cc37b03610436753817300363aac02d8021004e00fc2cc810d04e204e4118c423084e223209cc05b003605cc2cc810d04e20cdc74d818b01063aac02c801501ea02cc83d80df101a3acc22583b4821b353c9bd858d0cce0432098c43b1d5d041e02d82d51d35006e00d805b1d36041c03a412f84ca09ac7528ea311da2822083c12f0262006c166805b1d36016401685890afa453cb0381ff1d6e3ad47528ea304de188c4768ea70322041c997834f0e5a5832097c8db00b63a6c0a98139014e02bc21181310aaa016c74d801501ea00bc03983c9090204bc83d95e71d4216242be8eb71d6a1f041724139805e108c07a80af00b63a6c36986ed0de604ba098c02f02620f2a09ac61b0c4a47bc75b413180360b3402d8e9b005a033c103807585aa3a8200dc131088e3acc02d8e9b0846064c21d8eaf118603d400a84411d5a021c887814d017a006c03a82308263006c28b8eaf02624124707413182723a9401783c908e612041e5805b1d3603d4098849b1d66064c09a907b02a623b42aa805b1d360054af38ea10dfe16240848eb71d3a10dc421413182723a94476802f079615541e484732102016c00a8eb109724c1c098907b0db2579c750857d1d6a0fe4039451780ee383c28b81391d49145e01783c90a2e3acc24d8eb100b604c483d930707ea1b6422d4517918600bc1e58555079211cc240805b1d36005407a8193085244f404188f11d3a) (ReplayFast.packedGroup 6 0x186c31a863905120a3475b8eaf04ba158c75588c3007e3ae41bd80771c1e015c03692c1088e3ab47598087070a3a9c35c819501661bac3a8875506be17ec43583110b6a569c751407180463a842aa80211d6a01c490782971d6e033c13085631d463aac8258ea907964b048e883891d5a01e403ed3151d5d01e621880771c1e230c1f591850f0d01c601080231d420a140388eaf044e155403b8e0f00f23aac2b183df1d6e01f474f823d097a183c22291d080fb06ec01d86d509d901e62aa803f258201b4223807908923ada03cceb30bce4a5c1c28ea70d7246945f6406d80ca01b406840718aaa00fc19b8eb70ac63aac21d87e700db00ac1e540238aaa008475a8263266a4ce40118eaf0c72091c14b40238aaa008475a93391d4600fc0118eb704c637e403c8eab00ee383c81d83df00da3acc22185d71d5a16ec5d2402390ea483a010c0771c1e00fc11a80230aaa01c475080630a3a4cd474f80791d56156475b8021031901e613180771c1e0c4c0984071804608d401f855b0abe3adc75582672305008e01180771c1e019475583e512de008c032806300c2166495894950046019403180771c1e3aac1f28ea100c2243474d402383ea3adc11a859900ee383c01f807d00463a842c8825d00f246640688ea30462099404286cb1d4e1c5438990ff0f4a1b4c0388073029a052474d930703220b643e081ca80e301dc70783f107f23aa475891db0f824c84759402380fa07d475b82350b3201dc707800d007e462c21180231d564dec1f2810b1d5e10e421e83ad1d5a3acc1c780f50ede1b7405390d71d3e00ec0ec8071014605340a140a780ee383c1c780f50ede1b743b58751010e0f9411a803f059a1a4c25081cd0d8e01c4051814d05c2029c9c5410b80ee383c1f28235001a230c0ec8e9f21ae07043498aad1d520c5401e876f0dba13b2011c263046a003401f87e707863abc085803520e207ec011410b80ee383c1318235007e1f9c75783f70c42042c276407d846a01dc707803f02723a8428e8263266a3a7c03e81d91d561f9c1898eae80fb01dc707800d007e028c03e814d2c9605140ae86951d6212642bfd0cf0401076603b8e0f007649747568439031b0764757413983ea3adc11a80771c1e00fc12e80792332034475182310d9643fc36981391d5610d42ab413980ee383c75e80771c1e0634037407984ba08d403b8e0f007e033c21181390aae3aac3f3844708823abc7598ead0c420fdc4c38079031e06540df8e9d1d4e3a8c196931103763a7a2abc3e526c504e603b8e0f001a00fc051813900fa1db40a690ef23d6050a0fac23500ee383c01f802104ce3abc06888c308461124222844b1d563ab47599181010e1db489690ef0aae497401d8e9f266a07d47504557807e08d40108eaf00ee383c2228ead08923aac8c0876f0dba1db4877912d010e112c759842307ee230c13381f51d42161c03781cd80ee383c0068003007a00ec7548e9f21ae070455682cd05be07320fac0771c1e00fc99081f51d4e0b341c2837689173c6c74d44898946051218bc72d25d10c5621383d3238908867558ea104423a7c18b8eb71376236a110c24f00ba230c21180bd001a00fc4e48eb7088a112c7568eb3010e0e3c53984890dd21ed489790ef0da644b41db88af059a0c541104489801a00fc0c98e9b00ee0294707882d0eda1dbc87786dd00e60c540a68516862f09d4067803f0ec222fa0dcc2751d6e1114756844b1d6629cc1c78087037201744618423001a00fc6fa8df703da07040e48e9f1d46093411485570dee1ba489793830c521c8489692ef076e0ee42de88af0916122424692611d360c5c8434557819e00fc2508faa895b3a9431488ed0892110475b8ead040207040e48e9f26063a8a250c193032a4222189c45b1d6610a446193351d3e00ec256844908823adc75683131d6a0fdc310806f116e1b4c36e8ea90dda1e2c1ca845d0a463ac41e684810946125c2508e9b219e064c10382cd1ea90c4e0e38312895b03bc01f8df888b700fc223845b04c603bc6fc445ba5ca3ac41fa84471d4a155c1e88481095e12b474d930708b61b4c376820304020b34137813303223a9a2abd2e51d620fd4461803107120e541ce8ea91d5a109499c953f1d463adc31287868a3b00fc8d14487a65a3a7a033cea5090e1b6439f859900ce130405d815d0d3a0814166908306fe3a9c17082e302e21a9c535448781a6057403940ed87c602ec9968e9f0aae1b4c3b283e301764cb474f85570db61cb406980bd016a15fc243851d1d4e3a9412880ed06fe45fa2bfc3e301764cb474f85570da6450c19b8eaf084e20b41db8ead071203bc2bdcea51d3e02f420788d70f45155e01d80d300dd1476138806309063acc2259318890f003401f8481090e3a6c170814a8a37093c476800d007e1b5c3898073063a05349838517859a050a28ac39511da32b422e8eb50c4a4e4c75b41359d5200f41fa8135116e418a20fce9b0322107a275c5330aa112e6751931f1d390cde75a844d260a0cda1aec39527250cde31994c886371ef4707431984e215dc6fc4259859a18e4170942b014f3a9c1bd916880fb01844768ea511863abc069803f046a08c458c87e702723adc755876d0ab20f943df80a700fa3ac2053c8c31d5e00fc4ca816504b10296006803f0902)) (q (ReplayFast.packedGroup 6 0x3aa40298033072a0e6c75585d907ca2e9202cc02304d23a8c042826f1d4e09c475b824b004201dc70780591d5615f4894922b25820e8475684310b7601c49e282cd1c4e0b7c74d81910ddd01c675188ed1d3e0dfc38d4059804609a4138805900e23ab43b88c5c80e3008c1348ea304e23adc02c843504de3a9c067802111da01dc70780570a923a7c13f861b08cd016601182711d6e008447680771c1e3aa401e83d900b23ab408386d300dd016603b8e0f1d520f6401e802304e23adc21a82691d4602141378ea70496008447680771c1e266c492402380c600fc0118eaf22323ab403880591d5501c60118eaf00c600fc21d80d1005608d475a857d245501660118eaf00c600fc1ff80591d6610f441780d11d4608d419b8eb70b7608d419b85d5113501660118eaf004201dc707800d007e01641f283e3066e3ac475b80710942064c03cce9b02ca050a038c253071e10b404388ed00ee383c02b800d007e44bc374912d0ea601c43fb83bf1d3622bc17082cd1d4e0dfc8b4407184a623b403b8e0f00ae499439386d3007e15549968e9f22d60534129913906f60a0430d845e80b310b404380231d5e018c01088ed00ee383c0388eb5066e3adc12980590d8e24942aa803b090d016603b8e0f001a00fc250819503263a9c74d805902861b4c0a6807280e30e3c01088ed00ee383c01f823501a210fc75b85590c46261407a872d0f7e1dbc30885a70dba269a011c063004223b413a80771c1e015c01f80231d6a08d431483f701a2108c03884ad1d561cbc75b81b9089611141038eb31d5a0b34250808700f23a6c17095ed1d4d01e62468257105a000c3b786dd026101c603b8e0f1d6a0fdc0108629089a09d40388eab0b1219045d340718aaa01dc70783f7004218a4476803f0e5e3adc222860b1d5a46043b6876f0e5a1b74039814d036a0decb1882831d46089c85040238042008c75580710aaa15dc75b807900ee383c0a4813080f3189421380771c1e0f7c47686d30dba1d943c5822a80e3008c755802104ea01dc707803f265a3a7c01d81310db61cb413e8201037237e2036c24d0e45008e01088ed00ee383c02b800d007e15f4900845b1d3e3acc01d842900463adc0e382530c4a081c05982cd09423ac49608ead010e1bbc03e90de804715f401f844900d9008603b8e0f1d4a008475a8079014e3abc0118ea104c615f41894023814e3abc752807900ca008c03b8e0f007e01c474f81391d461b2c38890ff22161b4c0c681bb1d5a023c068826704ca3adc753842b1a9906ee0388e9f02723a8c75280230d961c4488590ff0da606340538eaf00f201940108eb500ee383c01f83ff084a3534753826501a222642b785750bb23adc2dd889a831b06fc0538eaf1d4a01e403b8e0f019e108c22084491a9a3ab475b8ea70e3a0e148b24139814e3abc752807900ca008475a80771c1e00fc8cc81cb0a92110430d8ea91d5a00f41f588b680e3029c7578ea500f20194011803f00e21b4c87f904526b23a8c75b8449233101c603b8e0f0076230c006803f09da45ac1fa814d02a601c475840a79d4a008475a8639262601e60108eb500f2029c31c8466814f01e4755802300423ad401f8eaf031a3ab40dd8ea3011a46648c58ea1014e04e40e640a780c23a6c03b8e0f03b21b2412d80a683b3064405341bb841206347568eab00ee383c75783df00f2008475a803f03763a8481d8319231617644b98eb68377008c03b8e0f23021db487786ca831b3abc0c681ba839b098414c41bb80f200fc047918b1d423aac01181bb1d6e07344038ea2839b109c03b8e0f07be230c12a93628397098431b418d80f200fc047918b1d423abc75580211d6a04e631a81bb1d6d0296130937680f33aac0108eb5019e029409c807922de0a6475b8eaf03763a842d588748273008c0108139031a3a820ddc25d037506361bd80cf0192030c01f83851d4e096c168962b0e2a1c643a8876f031a3adc0dd8eaf235a3acc35c819506c106ee03b8e0f118626a20c6c0771c1e0cdc22283b51d5d04e6052887500423ad42bb8eb7014a0a34113802302723abc0c680a68273108c06780c9018600fc8d684391d6604e4756418d84be008c21180771c1e230c1ef82111d661ae40ca88a90d8d029601080230846033c75a80771c1e483c14b8eb70c723abc46183df0d86208c9a68ea103123a7c01d925902621b4c3b291811d5a110c0528eb2831316ac99a4149807a00ec1074139871e01dc70780a5077e1d9c3b5910b20f61d440a482cd094204e47cf4149a29e581c494413989420964170825f1d4d029624680a51d3504c61ef84ec821711341f58417116e0e3427685e90da61d7c20140a7870a3a9a03ec14d00e3122474d402380463a840108eb500e201e475b85631d5601f40108eb500e201e475b80231d42158c755855525823ab4218808700ca097403b8e0f00ae00fc46180a704c246641498299088e08f430d8eb31d3e00ec0598eb10216437c0a6938a8217064c8c78e9a81670fd4291921909d9029e46180211d6a01c403c8eb700463a842b18eab0aaa4b047568431010e097403b8e0f1d4606fc2dd80a31d520e5482583cd2b06566475982270baa1c740fc87211d623d640c440a38b761134218803d07d6105c1d540798c6a481a038c0231d4215540108eb500e2) (q (ReplayFast.packedGroup 6 0x93c03b8e0f001a00fc0a582cd014e1b4c87f919d03e207dc75180050aaa0234b0191cf01a23ab4754826d02163ada053c07900e23abc02c8eab00ee383c03a85a480f301c475780591d56019403b8e0f0042008c75088ed007e01e475392fb1d46029c2aa86cb21fe1b4c06284a31d6205748eb40c580ee383c0118ea100e23abc01f80591d56019403c8ea725f63a8c05385550d9643fc36980751d52002c74d818b03263a74759808b094e126c0688a45018d029e03c8ea7001601c475780591d5601dc707802101463a6c0c98eb309363ac48258134814701c4757801b00b23aac0118ea1004223b403b8e0f094612bc7588eb307ea148c960851b1d5a1e2422c8515261901e600580591d5606440ca848a801701c4757801b00b23aac032802100463a8412780771c1e23b401f80791d46028c754803d07d601d449286d3010e002c87f8ead03e2110497d82d11d4d028e03c8ea3011a01c4757801b00b23aac032802100463a8412780771c1e23b402b803f072a028c89780871d5a110497d80d11d4e09b405387df20dd029e02c8eab010e3ab4220904a814701e4751808d00e23abc02c8eab00ca008401f80a307964bec06883c91d4e09b43ef40a38e2601dc7078057004223b400d80231d42093c02c8eab08823ab404386e30df2111c75993230e4e01c475784491d6e1894140837b019e01e4751803f01463a9c1bb928b059a0c4419681f11d3a003c0bb40a38042008c750824f11da01dc707805700b23aac2208ead088e3acc991872700e23abc2248eb70c4a3dfa03cc0711d5e006c02c8eab0042008c750824f00ee383c4768057007e02140df8a09265e44bc2aa87210f521b5c03a8ea9072a4b0491183cb1d5a3adc06785bb0c4a438410985fb06f60d4c1b78ea680eb00f41f584ec80e301648ef8eaa806b01dc0ae8e0e80370164755801b006a3adc2189062806b00fc02c8eab00ca006c211802100463a8412788ed00ee383c01a8071083e3a9c97d8154803701d4759802100463a8412788ed00ee383c01a8071083e3a9c02c8eab00ca006c83540758042008c750824f11da01dc707803500e2107c75380591d56019401f8429086e10bc7578eb71d5a09cc88c4071884601647558065007e1f0475b80711d6610a42178eaf1d5a4464960860908cd01c63e08eb7015e0164755802111da126c3c29316806b0164755806500ee383c01080231d42003401f80710286051416684ab094612bc7588eb3085210dc2178eaf1d6e3ab419b801b073a44641fc826d1d46467487f86d3018a495401a8ea92a8a4e74826407180b23aac03280771c1e00840118ea111da003401f814d199a052c25184af1d623acc2148437085e3abc75b8ead066e006c88c83f900e646ec13686d31d4e486c7514059801a00fc02c80af0146029c2408145199a052a02cc0231d42016475780ab0042093c03b8e0f11da003401f936307c63ac403882cd00f201c4011807480e3037c02c8eaf00ee383c01088ed00463a8412780ab0aae0cdc75b936307b23aa40fb87190eaa03d403895eb1d5a10e462e84630b6a4852038c14d001a00fc240812900e103d60118ea100b23abc05580771c1e008412781f721fe1b4c38c876f01be23b49b183e31d62003401f806b000e0efc24080e11d36064c41a8eb281c305940a240df80463a8402c8eaf0156008412780771c1e23b4006803f0146029c240814b028a0b340a689e88157158c06f40a7815610cc0538eb281570164757802100463a8412788ed01560b9406fc55f066e3ada053c05901c1028e01080231d4201dc18d4059876200840118ea1049e01dc70788ed007e26ec11083df084e3adc02c8ea3011a09b406880611d36029c40a80570f6a44bc49286e50da61c4c0028073025607c202cc0231d4201dc7078021049e109c47683df26c615544dd8eb70762088400680591d4e09cc05180a71d364874045808f1d3a3ab40c7838f1d663224ac2851b0b6a1de420240a78316064c74e84fd1d65028e0118ea1037e021421380771c1e0f7c010824f11da015c006803f0f6a44bc37286d30e26120403981f1029a04ac038405980463a840df8085084e01dc70783df0042093c4768057001a00fc02c87b5225e1b943698713090201cc0f8814d05b201c60a28e9a80b3109c03b8e0f07be00840118ea1049e23b4006803f03223a6c02c81f10e3243fc36980c500e6001c0a68145090248c202cc02305a23a82011c0771c1e00844768023049609c475b82691d4609bc75380591d5e028c75583df00e23a7c3978eb50a923aa401e807d80ee01f470740a380b23abc01182691d4609c475b80cf00ee383c05389010afa3aa496080a31d59029e01182711d6e008402c8eaf0c4a09d403b8e0f1d6a19041fb8ba680fb04c436d837f062d01c60428057007608a40de806f0da61b6c8a1872d25de454c036827906a217b43da4059804609a475182711d6e008447680771c1e016475a862300e23a7c91c806d0b6a16ec3958ead0dae317492a8ea880e3008401182711d6e016475a862300ee383c1378ea704d23a8c031800d038201c45008ea907e201f45d3955325822e8c2ac8eaa80fb01dc70788ed18ba3aa492a86db0e5a0e4a038c1c1004201dc707802304d23a8c1388eb70496033c0608063001a3ab42dd80df24aa) (ReplayFast.packedGroup 6 0x60038e9b00ee383c0a98003001e1b6c39686d30eca450c0038e9b03163a7400480011d42008c752800b260a001416d82e300263aac00d8e9f00423a8c0e4824925c1008600580d325de01b42da861b0c4a4bc475b401b80164c1405d80b7016a00340e080151d52043418a401380164c140038e9b03263acc0c58e9d00ee383c22d85050dfd00160058003001e1b4c8a180071d36062c74e800900023a840118ea501a602ec03b8e0f001a00fc98f8ea3000a436474f4005837a40b2001c0011d4200140038e9b0016034c03b8e0f00ae437c001803b221e3a7c1668058800b021c0418ead0a063a72000c0771c1e001c74d81530012000400986d28003002c06980771c1e01ac00780010009004e87f86ed000e3a6c006921723ca12e2007c00b000e3a6c98281931d66034c03b8e0f2bd201cc7548a7307ea3aac8ed8eb0800b008c75280071d36002c06980bd00ee383c02b87b5225e437c80186d30e260014240807303e60ecc2aa87a68013002c209800b01a601dc7078057000e3a6c7538191001244bc38991150f6a1b4c05e80211d52004c75082d90b2a1c3c18e80a9006a1554034800f02623c4c7558481239d004e00980771c1e006c01d8e9f00b3070400580bb03fd006e0038e9b1d4e064403b8e0f00ae002c069907f00133a9c0038e9b001602dc03b8e0f001a021404380091d463ab400d8e9f0386280475480210da61bb40a9924a8043002c03b8e0f00ea4c1200dcea700ee383c0038e9b02a601dc7078009000e3a6c0c8800b01a60b4c03340139d4e002c0098ea1004201647549305001a021475181c9010e3ab400580b714023a7c0418e9d0012000416680071d3602f400d86d30dda3c4c24091ed1d5620342838eb2803701dc707800b01a602f403788e90035019e09690f722d501660108009000e3a6c0c8800b260a0b340038e9b00ee383c02c86ed02a604b202cc0771c1e1b4c03a4035a60a002a010c0071d36064403b8e0f059a008c3778ea480373aac1fb8362802b07045564013800e07b41744007801603bc00d80071d56128c75880771c1e002c00983f52609004e00d80071d5612bc75984a31d6201dc7078ea500423a8400580d30a361e240098eaf0852148c22c845d0a2a32b498686250fea3ad2009c0f10015001e75280211d42093c00d8481002a1b4c3b290ff006a001c05581f300260eea003c0591d62006c24080150da61d9401a882d1d5a3a940108ea1049e01dc707800b01a64f5c75b90ff228602ec05b800d007e37d46fb8eaf084e4d7c4e583b71d5215542b285610712001c009839103e215ec1668a010286070c0d68ea3059e0b4432f8ea70f8e49c483b8eb310f602ca02cc035002a1b4c87f87651d4a0084750824f00361204006803f093e3acc21983b7002607c40b28516806b005436980211d42006c24080771c1e0f7c1f18eaf1d6202ac24f80591d65005603b8e0f0016034c006803f006a050c0a6916b00d601cc74f803d07ca005201ac0771c1e3a940108ea10036120400580d3059a019c759849f1d620f8c01a807280cf093c03b8e0f001610cc9828a7302620c7400392310e310086752801b0902002c06980b500ee383c02b800d007e00840a1869505c20b7c753825100e23aac03386d314aa28cc759843309424c1453986e5000204c2033c0711d5601dc7078ea5007e0034010814305c23a9c128801b0902002c06980570eca01e475a83e500fa019c758915f1d6610cc25093c280fb00fc006814300361a5424080771c1e155402c8f2322be3aca03cc03f001a050c16f801b0d2a120403c85550ae2016433684a91d6501e62cc874d00ee383c01f800d02860b84753837f04a20b3400580d30176015c9968e9f00f23ac48af8eb308661284871932306c23a8c75686b91a963ada03cc0771c1e00ec00580ed1d6e01f49824071807e0034010814305be006c34a800b017a12ac91981668043006c00580bb027a008475584ab09663e22010c01b027a053400580d3017601dc70780210da645ac47d8e9e80431d9400d813d09020084759800b017601642aa820480b310cc3b2800b00ee383c23e83bc8043006c240800b017612a425890cf260a29cc10384270aaa0ef200dc00b01a602d403b8e0f001a00fc0a58145029a006c75580211d420b9c16f8a550da60e0400580bd1989008600d8eab001a00fc0a58145029a002c06980bd00ee383c01080ab1d5e0f7c03986d30a420e02010c0231d4a093c03b8e0f00363aac006803f02960514666814d059a002c069891f03ee155c75490ff1d6a1b4c49e4015802a3aa200dc00d007e038400593050016104c0108eb700ee383c75883f5001a00fc0a58145199a053400580d3017a01cc36e878b003632b428a8eb51d5215d4b018b7480433ac401180211d49008e077800a804301dc70783f5001a00fc0a2814d001602f4482801b8a4634c2005c0771c1e003401f802100b23aac0388eaf0016006c22384491d663adc0c98e9b004601e40708eb107ea148c482407980160164755801b088e3acc0c98e9b078e028a011c00b00b23aac00d84471d66064c74d80771c1e003401f814d02ba05142518eb08037016475580231d42002c00d8e9b03223a9c01f806525f63a8c05386d321fe485a00dc07900e23abc00d80591d56019401080231d42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19f448b439187223a3cb0590048bb3144423445cf84e60e1a2e5c6690cca19ac2c98c4326f5172619e833f156917062e885d704da58722dfc26b076d0e4689983911d0916f61a4857a8b73044cb3445a78a6e07042a645a58c4218a47e945a38ba2574a2cdc313289916566f08d751b5d03a602380e920a9161e1eb859a8aff3ff480483d3203115eeb008117077515be5c38b4906062ea22b5c2df0a2d15a604585168acb17ac2df456185fa2ca22afc69509762754335853c875719ec1d54557810a02040438ed48a7b389caab431781060c5a29dcb67171a0bf45e9452384e207fa28ec6930a370a9417645178cda145623b8475006514165498aa905fa2a5a097c8b9025e3b0c20c8f4684ef2fbc59f8277172d13f69d688b30aa113b6009844524f9136e19f833b15a9134e35586af1a6912e610c8244896702349ea432b83420cac42944b1a42649ba257c0d527ad00261c381ad001112b67b48ecd045a3dba21ac4351e1112a626e84d91871129e1a58c1a89473eec776822d1f9d128680d86231f99127e33682c702022ab2099c1ef0265123610c8770891718d43b84489898a426417883fa842f1eac29241d3842e074a243c5e7072511f62d9927a88c711f42318c9b196111f651c8a4109ae28f2231c4e509b6325a22ec5dd0269116e4278d2888b311e41d384ea86430c8412444418bb61774655443d8bd6176c4c54437805e007c0914435ab062752219c60d24a510b60609545085910c6a4b8ac2885f425c459442d8d2a43b44674429885259340898111196910a653d8a11022e290a212d6250f5a113c26b852a883f19c43398c8a882b19c43398b4c88272e54514830116ad100e5c483e186062d2a1dfd2d127b50ef633284ba87773d6c16043b78cca19ac48c43b599020cec1a48af8820b04141f043b195e60ec45664097882a025a1d8caf3067e31ea1d6c3590fa90eae33e86771a110e86a9286891a2d08ae078822a83e319fc0f8439b898a1e7a1c9c68129350e461ee8796871b035cb0b43818bb617021b7c4ef2c5901de348807686c70a34121426584ca48a21b0c69123a90d7e222880686a3018c41742e38d320b8a19bc0811d8d0c86073925e863b19e4a0e431b80be1d5a18cc1c32b750c5e2199580862b176c32743138cde4f92173c34925050b9619c832085c719dc6e742cf8ba2175c22493d28533038c92f429384da173493742838cc64eda02cc05911f20f8c1ed83d51ce9016602c828307de0f9c73f42839fde0fd4738405980b23fc213fc6610cd20382102c26f040909f6a7680ae84d3117c702425f8a224dfa12cc51106b2202212bc7730f6101b60ce806c81531784054423b8a624dcc2c682710475094e0fd81d2849b19c4946423b88961852119c37f0fb908c608986ce845f0d2c2f187fe845710fc004422986961ffa110c3a72961016602c9000842716b49bc42118bb64c2a107c455204d07e6661947116a907be0f78de70bea37b20f7c5eb0bde3792099cdeb1be617a46f8401181aa00dc03586d30dda1d940408057032610cc9c0848d21be004409981ef077d05d6925916302e907d634884ba83e7046c86141f18a5e17d42b441d98696025481c823a839b14e429e822483931794b2d41c78bae17441368616837f297c53e8d6114ee134c6d1412d825a239c75d41bba4c64eb20dcc531290506d625d80fb034d0656150833b058100fe1568365007e51f20c8c2ed05de09bc2bf418faa560b120c6c2a52a05062e1b282ad2535011609e90d1008a5514adb41778d56548a0b3d1a72441056e236867b0d9d05562bb940a82a31a14999856a829305245598339156105261a1833d15d904e6032955e826b19c4a3241319cea1054739412f91723ce2096c09111ce3c641198f26825748cc1e4402d803a00b408e412981c6027a086c34f06b234f2085c057049e437a010c20b0041041e080944482071b9cac2832e81eb0a9497a947681db038c024809c81c348cc1e640df88ee11d481f40c78b2e164c2f38599206903166388c8c81670d3c81786d1070502c669d8ceb05ea3282057c4d924ed02ae10c82468153114c31540a7851a190a051c60523fd01f6aff922080f31944326928c80ef14ec1e2858c808b013c022817080eb0a948664073854a14c4a81946c80e319bc4974007800e3b8476882291db501be0378ef702b238da037c15102a638a2036d0850a4101a6331866b05d9019e1d9856c80b7032c100405991f20fac740403f8d1e4de4860949905da0e1c81d9549033d00ee0cb81ae802b018c00a403586961794a3d40238696179495040218bb6538a00dc5e70ee1004e10c85d6801f19a433082ea801b26dc0ab815d02b5002e21481950f6900261399106800f001c7d6822f1ee5001e119822d1ed9001686181ea8007183c30b84450bad0006000800b01de3a941288ea7049a3a8c1298eb7049e3a8405880ad000e3a6c03b8e0f00063aac00286d31e521204246812e800b002c98280771c1e03bc75280031d560f7c0038e9b01a6016a001c00104a23a9c1268ea304a63adc1278ea1016202b40038e9b0016034c05e80b500ee383c0068589206e0b6c171951302a6120452a8f290da500060038e9b0016034c03b8e0f000202bc9828f0500063aac03b8e0f085210ac7598eb70b12116a001c1030015) (ReplayFast.packedGroup 6 0x1ef440c882f10764a742a592130aa619a433085350a6e20541b2836d1086201c3cf4843a49e19843fa9263028b0514ac385990a16147c84691609077208c00682db023e152c152909711e920be3de869909f11ef60fa883b0f7a20bc0af90c2905f16643fa884321a2071441791f90a9520be2cc86610a6e20ba421c54d2b2e19a4330882f902a1f960d683852a8d0b6e33482da8f7b16643fa882f046a4a74421807d2442430c08c81e10e421f9448582e906ca0db40be850b0f7a550c36d48439086154cae2842f008e05c2421c1bb0fed20ee2cc81f50fea20bc41ac69909e120be0b387df101319a4404482d90320c1c6c54823a2824af42a94819943a167c512481585d652bc10042db8cc20b6a406c6d70a6a0632404c1c50a99201e34a82a511ea04fc16d48058fa6558a401c37320ae190a3fed28f17991fde4e181708feb08d42cc87e7abe2029c11593f285b70bbc16d82ec8fcb56243f1d335070d10d629a84348a7b1bd429e47dfab16169c86647dd88965612387c59f17ad0f1ead48baa85b7169cac441f583ea1a64a58946d002e0b6c02982350b324a7484b80f5168d005e02985310d2608d42cc8d99075e13c41ca93731386200c00b8170863302f406681b283eb1a64a58946d00a616642c0813d0d3216643498531078e0b6ca58946d00a608d46cc890b075e4a74ab7836100ee0f14a2e831903fa07d4a7295c1254a07ac0ce86e50e1e09123eac5310d2608d42cc953b11e600549b942dba96251b40298693046a16641d7929d212e0e549b992f301ea0b6c9f981c48b030ebc94e84f906c2160403b47d18752179499d45898692045c12641498292162419f834b182d067e0cf82e88f9f33041828a8683a307442ea47c18f7e0d1c19d8b2a8b1b591c5df43c78c0e0f1c2c647bf968a0cf459347bd8172543a3d4d2af10151e9e1d3895e8f4b04ec17447a3a5fe2f7a3d0c2ef0f3f0a940a280fb058d16261a281488b0316242c081f505be276a3cbc6ab28b51e2e47a802d027e157a3c4c5e503b11e1e15895c68c3b1444337861c8d77178498e461d8d7618743e646278a22545230ec6270c3a53321ddc46d022e0eec23d4785970e0bf45b046c78d8e53823bac46d069609323b7c10729051db6238874e8ed703f408e423189c208c23b4c19b21b606ba306c40d0ba1137eb0384de88b7178c189434f8c161834068410d869e33541a7810d1a310d3e22d834f109e33b23afc1cf044515063af854118f118de5c3863716911d9ea528bf88ecb2d8417f8a1c8da302ec82c40b18da202c220cc2f716c110460978153004b00947a18411083238823b0ce9502a63d423afc33b068e3062368c6d119aa0be46434757aa96470a3aac1a5097d1d4e01682c88ad70d241a58bf881cb039404f4017802e15aa259c0170965157e00b855e8ad3005c2b44517802e145a28ac0170a2914f600b853c8013005c004449f802e127a216c01708590b3e00b82ce808b005c022422b802e08aa039c01700e5037e00b80de820f005c0834751802e4e6a3a7c0172a411d3600b93be81eb005c07a40a3802e028a397c01721151cb600b91188e53005c5004727802e233a391c0172a651c8600b92428e3f005ca0c471d802e579238dc0172bb11c6600b89b08e2b005c9fd4711802e4e32387c0172ba91c3600b8d2a8dfb005cad6418d802e063237dc0171b4d1be600b95508def005ca9e46f5802e5512379c01729b11bc600b91988ddf005c98c46e9802e4bea373c01723291b9600b917c8dc7005c83546e1802e46b236ec01721491b6e00b906c8daf005c81f46d5802e4102068c01701a100ce00b80328da30c0c9d346cf85f62d82364c46d098e53fa363c341184d197e9d8809f01ca18fa327d4590a151906152812a8c6f0c0450e45a98a7257322a0c33d06762fe2267d0c11fee430a1dec67d015d04c610c94b3002503260508833009613aa05bc6ab175501961828a6c80c7005c2a0401b8412006a030d4f50151017e07d8144804b04c470e4017802e009402f82c50b521434327818f059605ac2794025802e16a428686410049017e9be8017217a009400b90bd1236133c48b8637137a017c030900f0d4501862d8801680bf259444780c9016e01844e2846708aa167402f82d5077a15247a5405f80ca018c02f8fa11f2a197c72746a787b23e4231bd531002d133e26780168acf14bc2b344af84ba12ba1c5c38b10cd188e1c282e88c43193432a86ce8bdb11b4126446983ca4ca200bc859002d0ef6032806100be4c9471986371e7d005e032805f114211a40878017132e223c278888500b21f4c1d385490b32222ca068743004a48843f585ec802f2214234801700ca018402f862100b21f4c2a482c50cd60ef2310d06108d32214353805f00c205c427884c1111e2284031846905d21884453834d0a1a19dca8a446980be01840b884c110ee0be443882c72bf2193c28684692292166431144698a1a11a433b867d12591a9e030805f09f21a9a361c54900b11a9e00688188cbf0f642a48f908bdb17b434f464f80ca01848064641a17a18849b8463787d638d2314c35525a9188e9b688948c430194031806105064a9a308c16b217118164d58f2c8bff0b4c41d45fd93563cb41688f1e8bd3176c2f4862a8bf7131c4af45f9957a0d2460245ed8cf6)) (q (ReplayFast.packedGroup 6 0x7a40f081d5028a14c434c8235174213644028b9b0142117c2c0809508a60a9c85c8eeb0ede13c23b3c0050ece0602401c1450d3a2e9a3b3c599189a08d416282cb00a204e42e5469d8b3205140c082b90b421a748198e3a8d3b16840a2869d154e0d2c59e469d8b4205143a68bdb084a2eda32ec6ad0849060634e81808b7b16f46c085df187916f62ed85e3187506060a2800503021d9c0c08145000a168440194de8303210c0a28531030200140ea85990a960e9ca6f80b705f216f467485db016e19bc35b873705f22b7408b949f0b1106060a281808b7b16f417c865d1a26304c57385df0b111d9e3b3834729bd15ae2b58ab5068e2b2243bc00510770be45b04803868e53022fcc5f910760d2c56945bd85f216f4573469b812a045c0004181800a16845b782f929bd05160028599028a0604b198f36830305140c080052a39060634e81808453195423c4181828a1a640028505030207161a583451659060600281450d3251b40e2850529620e9c11482a7217242540878173030108a600281450d3251b434d94b1074e567c1b89593045213c429d846d0bf64cec3c68dc90d9245c43048faf0d7e16dc5ec46c99f922d02304d1710d7908a6acf800528da0714a588053074e21ac445887b16da07ce2ef8b28838b05140028f36828b05143fa8b9d028a51b4a5882350a6200142cc8229038a07cc0f088770b22181c304926f24ea21c43b242298b320014a3686c903c221dc0a294b1111a0eac42b8665045219bc5978ba517562e7c5bb8ba10bbe0cf412c422999d230342ef82288b2318ec9cc85908d9351b4298859903e505163fa86c9028a51b4a5880050cde166454e8bc9038a2f0c599834b0d562ef42ef87cd09a2522c5df46c9800a05143378bc916ca2f0c59988df16f105163fa814487770d241dd4145911a0014364946d0b3214c434c82352962014c0f981e110ee200c1d784f1028a0e543e99275045616420f9d0d103e51b26446946d2962014c34c80050b32200c36481e110ee13c41d783950b221f4c303908c90ef435cb2281fe8d930014a3681d510ee1b22446c7f528da52c4002888d038b1a440298531046a07140f0886b21f21c7a0e2c2350b32498c0e2846f0e9d223e1a5834715892236a3681d5000a1b24445c2350d2251b4a5880530a62001443b81e110d6145a442c33f067a2a3a43dd4fd026921de17c8b55164e2d6c4718b448d93567c3378b6d16522d74549820b00462d8a114c0b70cde338c6068ce515ba1b2411447518ea2163a438c1ad0df521ae11a85990b960f1437c4867870e06ac36e4263a672098a42cc0ff023911062208b5490af14c49b983952989213e2ed903288e719a40c841f588e607d241dc2b9068e17e23eac2ad25bd1d3635586ad1bdd1c8e00187708b0316042d08b2f174a082c5bb4581a24a2cf200ad2cb17d21af2002c005002a04822bdc0cb01720a5a18dc0bb24bd098e1008263048507f633c8c5a8243048434c8e98824316842cf8be2802f55a45a0401583fa166429880150a9658cc41d8693000a1a64278801710460c6c090839521f24e949b987d305be179c0068a6114da29745318a6908a6533218dc599002a14c42a681e72b7a1a4c11a86f50a2d005e34c81fd0b3214c42a680170a9507f600a85990a6215340f3854b0d32160434e813d002a1664298854d03ce56f4349823503fa157c1e2831a83fb166429880150a9a1a4c11a81e70e9a07f42a583a703aa0014b1994df2b7a54ec3ea80330e5219ac14e82ad072a01dc954844b240606741a881ad27d20c0ca3c857b152d005600a82a50a621a4c11a922103c207a428b42e1943a10445cd4015802a14c4349859910864344a6281fb14e9005600a8531046a03d60c69220802b03d44219141000a537c41d86930d32166427c8015274a4dcc3e981fb03fa07ac029921304764bc425b829706060b841c38b86802b210c86892630a621a4c11a8599109e014c0e28723002a12ac141484f8a6216642a548438a6216642a6451d9eae147207ac5991c7614c42a58699002e014c11a91f9005e11c407a90d086370c6c019459589c6165241dc0050b3250ec21d843f274920be97894c8860f512c18343218642154a416c1171545203640688198a6654ea183ca3d060e322a40ac6510cf24cec6dc4807a67254fc2e947df827e0642373c6e704891ef665385e517fd1e9691382e88f3f0db43d243c78d2618240fe858e863704dc4e180ff02e107d634a95ca83e7152c8fc854c82bf5124122400583ea00144168599253a00140fa8699046a1ef41e38137027a04ec0af86610a6a1c8413f81f30b324a7411a87df0aa60c6c3cf47df808e1e7a0afc3c70d3207d40028599253a1ef43ef90c302be0f1a402cb2f1532008c5cd47df827a16642a595290a9a04ec4e1879f836603c440243c78d3207d40028599253a1ef4acd83c70cee0b6c2a5854d1b32425c02987f7275a0ebc8d383950f3e0ba4401834d033606cc07887d3173e189c5d047bd846a1664278813d0fbe0b6c15782ad0a961534029853d072a53943cf94ab2ab206a40d9479f8da208020a2c21f04c202ecaa340058f7a1fd43cf8d99212e0514029811d000905163cf90971b3216640fa87bd103220bc41d929d0a9a49ec33486610a6a20541b2836d249e05123cfc59903ea) (ReplayFast.packedGroup 6 0x397474b85bb1d151d9ea1d83cf00b11bb61c390b9058e0cac082845f0c1e1bb218bce2d1c7e393418b8e528ddb0e1c0d5837904960cdc0a6837b05720c3c39c873d0e821bb439589eb0ece03640d58379136226d412583cf084e3a1c8898e5e938b46144e247679cc2396c06b961887231d9c1c84a2f9cb239f42dd8e729423054c0ac8e32884738cc1698e6481bb0c3c39f86d900d6482c06e8ee907b23b920acc3eb07b23cfa037c4230db21cfc187806f02b2054c77a4a0980a2014c16544239dba27547e581531dea01ba200c05920de0f3c211840107de0fd49058ee4880300944ef840107ce39ca500c18f02da0b2a4ebc9d71dba482c035803d807a3b9a213c3d3084e38cc7ac8e7893d7384470b91e51c2527a67da8fc5071a388a4efce911d1216ec72d49d79d1a398c9748e9693ab3b749058fcb0001274e079923693a304cc30785b31392408a312d11b22820b2a250c4a120463f4431290188f434884152868f06d60db499687a09397430c47a869301fd27262ce8be48417082c32249c59afa36224ded65d26ea07944de8d9920e644c412349bda6ea079414583af072e497c6cc90730b4526eeae7844b0a4126de2278da0936b033c89b49b183523c2c06783789353041416349a7858a0b1c027905c8b07160c17749a384ce184a4cfc46d217e265c699499d88da265a4cdcdbd29e209324cbc6af067e09324cad0bd130326046b68d63098635ca4c0c981280213146e34981a7ea36b24b9cd6d1ac636149668d72925f37746e88dbb259a37ba48bc16b21852446842943a920b4dd40f288f9920a0b2a447c45513d516566bd8d8489cf35d42ca8d6480f301e493b445d8cf6133493b417b92e6139c2708d46816305ec0588b6c83e70dfc31640c58bb6245a058c17b0d323544447817b0d5a051433780b103e61fec93b87950ca2031467d8cef08ba11e2062c17b111e1ab405881f3018a2d8c22ec17b16ca0ea45b040b1828a05ec44780b10d5a07949ba82cb074e043c47c8cfb08ba33ba47cd375074e1ab40bd80c50bba2d8a062c17b028a09f45b240b18d5a1a640628cd727f2177413e83a90161223e0bd8f37111e4a24478c91111e1223e44788f882f70bf40bd491b875202da0bdc17b17250496924812482f70bf469b817a8e370a64124417b85fa24bc356867d05fe05144c0891b132e49dc48d867d028a0524476869f0fd61fa43a187c51b9226540a482a71c8a07a484a846f02f61d3c38d49979302246c33e8145158e1ab493b49819e6e19f40a2866f0d3e26043f5492f85fa24ba4cace452556043c08d811908fe1c848814987930e13742688cae930f32642638c96930b01049238248925f19f40a28f37205619bc34f87eb125e26063a181e526ea41cc16583a7021e11fc96c96631a7d16fe35685be92e7295c26c8a5892df1be416249659342154a49ec1e1058924e61239411049124b646982a720e642e449694b6925f1ab43378a970b7e2cb2496c1e90ed524a62ee8b30828706640a14925a1b2581c93a428f81760a3c1dbc3b70485246e2ef85dd185122be22a85e8913717746a1471b829222bc44d871a922f177467a4915868a0d0c55b4911868a0ce456c488f868a0d0c55745bf8bbe596a21ac53108690e8633d83a086530cf444742dd865216fa082c2dd02091916356928484fb136413e405780ae437a085c0db021501e6322807891eb0a9447a47159c8a1c520bac66f1b3503e607c817481670ce4059490d854a562a254c4a92a99159e3428566895330dc25484e3189524160289204894f241419f84a6920b2bc419e8ab6828f56d4aed8146920324041a5833d15ed240660f833f157523e656d834b181523c6665833f15b51e9e3a187a691db30ac1a58b028e371c6c585834b186523a67f08e6d07b23f6a442c6910cd2221437c48e7aa5a36a493b45958d321652442c3c50b2d08c60a286af0c9a19543568af71a5a08c452845a5910a2a541a58b2a8943169425048db8bce30b246bc8d715f20cf455e48d7867e0d2c61048d383c21972467c1172cd1230e647834906822c1245fd3e918ed22e65528b3b012a2ed245bc8b715720cfc60e48b786960cf457a48b38d5a36fc26c8dde838b071454b8343151d22be4578ab906862c12457c345069630ba450c8a106920d1c54748a79536177455248a195220d2c593489b854e4b7a44ac34b18490cae19581a1024b0494163488d9812321243bc66b0556069a402c1a9034a12da38dc3450e351d4eaba8b988e370d0c560470f854e41cc937832e8cbb0aa43a941d98bbe2ed20a2c1d9028a04820ecc65d10ee1c3c40180050cde2a645cd8ba50f0a2cbc05b82350b324ca40ea880503b2082c13a8b770c8618f41c383672a0e1c6a445cce90bbe303232ec8770cba1c3e2cc84688cbb167c0a293ab0e1e2ce45d98be11116179432e488b96720d2c551415f82be090a43bc1451af2051443b80050b3e3bea43dc0e30489210e61e834b161d200e4018c350bba30ea401c5df0bca356a3b7c0b71626596c62047679c363a0c73883e91cfd1a7607e92c285ff1a74a9a82ff16bd1a7668d8a1a8303060417c82ff142906069fb8b42828b05140c085992c66537c43b80050b4251420c0c181173a06040a285a1178916061aa8baa83031a7440181810ece2a6433780b7165e))) (q (q (ReplayFast.packedGroup 6 0x35b46b1846d0ce235cc0f28c3b0b7a0d2c117824d0f22043c26790b919d2349434482591b0901be27881e903ca42dc06c8917070e4f1484981ad02d6026c03786ec82d30b0c08c86a6815b435c86c8386813b02b4312809c82033ff474a8fa907d6589c80c409d815a234c04e869909aa051427b81690202488447c8f7b0a9e31347fe82030c1e09fc7d2902320123ea41c54101815a234c04e816903ca04042a385b907561a6426a84f7028a1ab434f87eb0fda1d0c39e8fbf0b9216f42db9505094d1cf6082821e8b9317243e9906f202a16ec1ca94c32045172662e882f202a16ec81145b982d2027434c80ad09ee13540a285c91396088c30795291f7e408c4e285bb0fa6317480a4101813a07a40808699015a13540a284f702d21d947fe8e9507d6117c80c410182d2027434c80ad09ee13540a290c3054a0474017810125e616e22e4d0c300fa1daca3e45b98c1e0f348118fa913890ede2a895d3009a497cb2e922d01760eda253c66f0ffe17242538aef1a4216e452745b7828a1dba1c6cf9307b23e5a0b4c169071a0e1a082c0bb02090e36056809d120a24b434c85b30a62272c3b44169815a241412540ed938605a2056c0ad01da05a60b482ca81db270c056c0ed070e027434c80ad1b960b2c08d82c50cd241cc91081450d5a26f41c640ed815a0e1404e86991b960b2c8399221028a1ab407695e1071b31141d5873c862f0c248e087391c5e44fc72041478612470439f8ecb0db2482a056c14d013a051434c837b057207940f081e90e820c5c0d581ad0136372c74a80ad071a3fa42db8775028e1b647d2873f05a20c222dbc2b9266e072c7d28fbf05a247021c6ceef06f60e148498fd11f7e0e348b68774815b02740a281e903ca06b404d86991b963bbc0a686ad21863d5c22f80ad0a3a0ba430793352672408c25092dd1f7e16dc215c8d711cd02b61c290931fa23efc11680ac862f1d0418b842b08be0e1c04e86991b9607a40f285b30a8a15240f087a320de15e43da8e45054e145a3dac1e506561b7c4d880df81be142a3d1c34d028a0164b07876f8b7a19bc356869f24ee1fac42194030edd10ae18b8741013a1a646e581ad035616cc2a481e903c207940a2866f0d5a09d41e9829701821c441d5802f0d3e052c3f5817105861a9c02c85bd24ee1dbc1088842862f1d0404e86991b9607a42d9854903c2430c15286930a3a4bcc087811908560d341b287a300b20c5c06f47a383ca0ae422681450cde1ab442785a506261e8a3a0c83501391cf62d2927684f30c4c5e44147a1b2581c49281ff024a033c1388f65287612845c040ad81b60dec15c82cd21860c247ab873d0e823d443959121015a09e206ec147054a269a04ec0dd1b96367404e84690d5a1e865f78bc715522ea459f8bdd0ce20d2ca19451d8a3a430a3bace9524163bba3afc23d19510e2684289110792016204ec09d0712109e02182ca8713270c04ec42705960e2406e8427058a199433590730d5a36743ba8dcb0f42259404e875f10663b3c61f8abf18a231646248c23067e109204ec2cb023641ccaf08243013a02ec48c47a1884e4884165811b01ba16cc16282a90cca41cc298914f12ca06b492f95d30dbe483c09c85968eeb109c2ffc16b0595109e06e81e518c217fc49685b30a62272c0a3891103d207942a484268bff03740f28c610b661ab46e584f108be07a40f081e50a9217fc3ba8777858e05c415581ab02951dd608782c302321a9c02c8d6f1622359c3ba8c3e8d4f15e4320d23320e204aa2ffc53121860a9434992f3021e0464235856928fa10ac02c8b111ace265c693442b854a19049199070884f13dc2d98531084e003453d8a8d14a628dc4718a4a884f13dc26a810f023a03fc2bc80591ade2c446b3899d1a4d108e2bc923287a707944e940dd87a60374a7c83d301ba1a8c33282c702d61aa2200c1e10e510f4e31289c31401037606e82cb066e0e269028051256d0cde165816b031d0c3e1878e4e81bb16b406e431792c625b44b392cd12f10c3e72583d31c9903e6187934313a903760f280dd01f2092e0778297020b032c0d740f9925a0e1c3d0876881bb07a40f081e50a8a1524082933501b20e140d580ef145e072c907829724ea030406789c50e220f3c017814b01f205ac352866301b903e693a82c70cd603761d283ff16c217fc1c440d9a66a08fc0a681e50a920dec15c80ef070a06ac0e5920f052e49d4067824b024a50ec1e785210ece05940b580d901f20372185c30b07d60f7c7c7430b8d4e3e5207cc039006e000206ccf171f320cdc18b840101f2108c06c830b0e721d043da842708563a1a211c42305a20b541e98f2c81f33ed471b8e431cd238a40bf80f88803387471183d31c3d0c5e70b8e4f01b20c5a082c1e903c207942a28549070e0d34ac481050802043c39dcbab2ada2e7a200ca2f070e0d3485c82c7056e19ac37c89b5079e0e941ff8389974e2eac2d28564820b0dec0f083872b1228bc0f281e9035a026c849814d0a920ae44ef806f02d604643b3860f20e20e2422f830f0e761cf439f87770e561b6420089d680df28bc1c3837b057242e4163810508be26d41e7806e945f4304152868f2af1277e1c381e503d206b404d909303c256240d585490dda0b0c0b5860f0ece033c9ca8503145e117c4ef83e713d7) (ReplayFast.packedGroup 6 0x5a2140cbb90fae2eea001c0dd2172043c2a2854903d216b4001811d10b200bc07e86a1079a4ed41a68369224e016439d4003806e03742a285ad0006086c85c854903d20784722871102d606b40d586a501a2198c20482cf0749000e93a877106ce000a06ec0dd006e11a40f085330462432c12cc53312164742118c0ef2ae506262e985d5011e018a06ec23109e207a40f281e1006e14cc2d9818904b2037426a82812196174a140c5990ae621642d2800d142628ac516845b14510966118816989e215240f481e10b6616640d5806b021e05a422f81da8463062401b8387033608c486086a50cc21a2c4da837923a609ac2e9423183120e1c01b91dd03c207942a290a309e6174c2eb84450011062601b80ef2622056e0f2920f0ee101be7fe8ff907ee39da01bc037076e00dc8a08281006e03740ad818904b21aa426a806f0c8618ec1c281e9266e0ba412e830f0fa633ac523814504610c3ea619317072a52c2140c0372a0e449a12cc03709e506260ad814700dd056e037803702b616c40c483870336449c31f827304b2430c85c837884b31664087804f023a152491a81db80b20e220adc03702b601ba0c4c599006e01bc146838503120374174815b0b62135412e81db001a013c2d585450d2e21620edca4b1492282c5188a4d0696177c189415b8b6213da01bc0ed006e4ca401b815b03970b1c33286a30755056e01b806f009e04640d581ad1eae051c0ad838705124cdc38782e9024a395c36e81cb0dae4a7436d84070a15072e03782e91cae0e1c144870f024a00dc39686e1253a142a0adc06f006e1f920a3d3530fcd037e5eb8bc10ffa2f9a01bc0ed006d01e61c68e50806f1664037830f006e0b14165810f023601e41c38dcb09e206b416e836301363b3c59f8b3502b62cca03cc03720e601bc91096570596046c16282a905560c3c2cc814d06f60ae414682910c6a18e48a795a7013643ec03c8385247e0e2c6e580df02724ada06fc25d049a072c18b81db028d01e62ff8037861e13c40d5803700d7430c12c4037861e037c2788dcb00de0e1c1a681ad035605341bd810f07a6079486e90930a9201ac195871506ce1cec211861b0c661c6421d8281006e27ac45c8e2480d701bc18780df09e2372c1c383d303ca152484990dd1eae0b0c0878599212a567c2d2806b174a2cbc5ce8ba90bbe01e2035c1ad03560e1c0a6837b00d6108e02c872f0c7d01ae30d82b900d6589c211904280d70a0401b8e39007b0b5418b40379f8e093c035803700790f4e0e085ab2b11037e18780df0757430c278877687173d5c05b838502d6372c174825d19d6303456e8ce719ca222c1a5845c81bf037c187810f0b320e265cf8b9d175646ac5d440df80de0a3408c828924de037c1c29275247d037e0378189051a0e24837838b05864254b2b81ab0dba111c06f438d9f260fac7ce438b9eae188a184d1c106121cfc36c920b1da60fac76b438980de152431c816b00b10c3e2d8806e86170c2c72783db1c990c2e1f183f51f290a061c68e5084bb097416a82d11e6109767908f86849b39447cb83df1f3901ae06d828122da01aa0e5c25504ba096c7d841018a0219b206cc9c3084d01be0378427138601ba04ec30b061d01be03781012442027406c88f920e60b2c482845f240a007c5d280590792033c05e89b51175040604e80d9099201bc08086a903ca093470586a9125a24041188a8b14fe2a040e5845c849b05145f5423181ba1d820e5ca890bc628d2080c09d0202079406c806f0b6615144e58ba50b3203744968901039600345458a8914fe29e45408a49146a08c434485e3015d072e2a481e9023a00bc1c4410181b201bc35286630cca0b1c027811d01fa00bc842806d081e142a06cc09d071603644c0810124420b14165810f07560274839890124420b2c0878599188a567c0e58dd31b7a11b44cd41cb9a2a49da080c06f013a072c08081ab04b20b0c027811903c2117c5d287d3049a09fe13f95290a95093629887d30c82162c2c2854b072a41c4a734101839602744c080d900de0934307845f07a6051408090232a521f4c2ca43d39bda27446c1424da1860464087809d054a01f40e5806f13020e2c34981e10a62117c979864108d615a43e99095161a358c2de89971a49072e03780d9071616cc12681ab03960966aee8170839703642d981e100de02744c081e902d2043c12c838b035a15241c383d30396016493a8b0d1ada358c2de899f1ae5096603780d90b6615240f481e1013a0d3422f8259135205c212cc10f02d201644b9424d8a8a07a40f08599013a2604152869325e611ac2b490951202567c28e90c3021e0d34497824d1b7a313c12c424d88f609343ca85e318c21fcc9e58c5281b301bc04e8699031e1a9435490690cca0b1c08784a7070e03646b68d631b0a42fc6b944a780de02744ca86a9031e41a43528665058e043c0f4838b218206b404d854903560d3484989730ece033c9ca850308be2f0c6b58d951b3e4b346c8438b83ca0e2a080c60f204604042ca43b791f24ada037c06f09e50eae33286a317d62f0c5b68bcf028a19f4af9406f80de17fa1c5c2c5055219a43329073076d01be278838b0a9213c4037838b8d461994afb406f906a01ba12cc3652b3e24041898dd524ed01be260809d00de360c05b8b0d1b02)) (q (ReplayFast.packedGroup 6 0x2b62dd88b880df00f422f837b057201bc16590b9058e19ac332866905560aa405685b3056e07940f486d7290e16940b3814d034e0edc16481a109820e549098223188a567c3d0814501f1069e05b8b9d17522e8426c8410834307942d990b908be0ae41db87d30722130420085c10446567c07c81218242096207cce8f094603e459c8b31063a2cf20b3c5b308be13e454282c9016e1042056c06f059602b4001806f058e19a4165803d21720aac154866b0cca01e40f481e5061e1be41e280730a9254e44359487029a15541bd88850526117c2d28167016e2e9c5b08b9d17522e6c5d085e10779059e1db809d1f6a1b2c38990ff0e561b4c4ea89e880f3000c27c81a7078a24140f4830f006501be01e807900de059c5d38b9d17522e8c5d58b9b1742178426c84531b19059e01e85b30236117c0b582c880233e847478eed1e964014008901c80df16cc22f84f9150a578c03780b7120a484c496841080f3000c03c81190236059c16181a11c8a079436f41a18daa1d3a0b3c11b20e60b1415481670e22023404482410dbd059e162866b00061a441e28125a0c25432083c161096901e60018691007a13e4af1853110b2013c4d081b480e70f142e5403d807a5244001403d800600f4861807d054a1a54916807900e613e44d3843510b101ce039816681cb0a9427c878a80f300a401388f52962243201ec07905220a34001830f007a03340d780e5088e0f0408382cb058e0aac36b4107a1f6418408d811922f624f483840e5807a033403c8291035e000c28f80e5058e19ac332914a81cb43ec83084b6807b01e4146830f05220a2400180d1033200f416380e510ce13e4377917a81cb42e4132403d80f20a341448291061e0344001803d01ca219c01681970dde4ed4ad086d50396142a072c03d00f20a24148828d061e034400186fb03520684b32846f073a072c8409614807b01e41448291051a0c3c0688107000603940d481a1007a5992072c289052203440cc886709f21bbc25b403d80060a34144830f0522034423781250cca0b1434893c70cea19840cc80e506f60ae437d81a903422014988957d09f2053408c840104e6152c2cc959f0b4a00f44018316807b02740ac82d5061200f2139d3110ba618d4a3041cba8b2554c960412583321bbc25f410780f20a44001950723be1184aa18439035e11bcb328125217205ac9e440798006041c03c807d054a1a5491694b102cd01e608383870336072c1bc89b504e6423431f4037806e01e20e5c3870006391443890b920e604640b590fb03960f0436b41cb8a3e12da083c4f9070e066c0d780b5020a000c0e59221218601f4152905f0d2a0bbc0e0855f020e480491986ff2ae1072e1c3819b020a0de41c3819b035e02d4842908d020a1b941a68003054e42e483991c30daa190caf0963b0b32152431f85e707f2072c1c682e08397072c14043f98336200414984b70a0e4e520e5c2e1039604bc16a807887e7183c4e78e9920450fb606780bd052d06d62a78c4d03690b263e991d900df0b2403783f907da0fcc73a441197522e8c5cd8ba70b4a0c72204c8f30b250fae3f7876d00650fa69609223252d0f4e20b88c51e05075e70a83d307d60f7c7e18fb303ae3dda1e9ce151f8a3ed40eb84ac859301bc16483ef07ce3a3a164ce7b07ea3fea0dac6670cd2198429a843505921d5c0da43b7876e113c22a8bb6876f2f6c2288bb0871b0e3451584e314450eae21a8550871b13a42728bdc80df01bc1c683e907d63a521c6ce8d07e240621c5cd871aba114c6bb422b8c7a08ac1c341ff820a07fa1c4c6012ade137caa9436994d229742298a62802b00545f485ef17c10d8e882838680d701ac541845114dd0cde8379317252d0caeb0381550ee10c5e93b8ba882b71d945d441599c6605640ad41cb8396285a184ca1106110c3e72286de84b327245f7421ba1aa1f8a0e5c41116c5056e92d8e3481db02d4060829681bb16cc234406b889e11545384037806e393c1f78f90806f0fd41f38e4a8007000c31280ed0007037403582590006051ca30803681bb01ac01b800301ba056c91082c520e60e1c33481ca82b701ac06e865d006e000c146863520e656843b840dd80d6000c01b80dd218642e4163866902b60e1c0e5c19b224e56cc1bc415b81ba42e400180370c6a4c443b840dd80d6000c01b810f009e047406e8387069a066c893863f246a13cc361873a81bb0a44027811d0b6216ac2a2815b01fa03fc988947d0d2d01ae001806b0396046408d8037035a06ac06e91dd014503760c4808d00c6568a035c037000601ac91082c5059641cc33482a90236595c38881ad0356028c306406b8b6206b40d584f100d6013c08c80dd070e47742a280a30ba6180c37440dd8c6a062404681c30de21c4420492968007000c06e803711f213aa06ec003006e49ec06e80030596046c16282a9055600dc2d991dd09d61c3494b84330c1606b40d580d081bb0cdc001c0dd0006086c12cc0372172578c909421b800603741538e45006e06b40d590b9009e04647ab816b00c61aa40f09213093e100412c929704360344305932d0d2e0d9417441db816e2a645ce8b2f173619c43c44169a0de15d494b40038a8a15240f4859901ba42e408780030b6605a427b811d10b203f42bc93b506d2449c0ed41698006) (q (ReplayFast.packedGroup 6 0x2ebc0e48a9e83b3229c0ec89291675076635881c903b10f065b484e316c10da65b782f916ad0c6e18d8349068e0e1c560834d28050cc63578b8486570cac1a48347156d0cae5fe834b15950c6e5aa834929762d52133c66f0f9a0c4c3568d9e84a7014479b4229a0560c0c4c340abacc2013405541d38d221c7a0a4cb4b0bca2c9a09ccb330bca2eb2086c36902e1037611487cc80df0ffc2ae4051858a0a94028800300dd014616282a50cd21544028800301620e9ca3682a7043a0b2c0878ed9252e179c3a98699021a1f5a028c14926ea000c02840c7aba60c6c1124051a44202c4299805100df099ca8e4051859601440a4854d01ba094c34c83a712560874058832b03a619ac33281390ea6031c286806f0661074e08c80510a9a24ac0e982e10e1a43e42b9929684a724140a440dd82921a6406e413b83f6094ca4a8c9502764a2a1ded2472a9e491204fc09f1f1a197a1c8ca2714262894514802114310e3640184dd18050526910907302910e2e1c5889515f905260018148843b166493d814482930e34058927b0b32052433b86ab2a3a0874132927704cf13743c2421d816245c4a8e927b0b321e1426e87d70bce1dc4299821d0176033c133438d80061d4a1c5c33d067e2b021b4c19902950cd6ad0848a866314ec3a9951d0f0a134418ed4050bf50c3e044830e862f372c7678b3d166e0184598430f9d9e21ba04acaa91772025459f430985fe54da170c119023600ca161d12302b10a1e59a9669166509ae05d828704d6057a15bcb2b16fe16fc54a42a9941e59bc506429384620e1a140c2030656169a132c265167a17945db42738ac22cb2133c4612b6508769879597043909061208c490bc2318a030c0612cdd09962f185e11661092e1258b09067e347209ac4d702690966272888e82af055c019424b868a0ce457d42418bca178c6d0406b80d60da20cfc19f066108fe05185d282af14540ab418982ca0ba2031c189011a018c3068032840f5704951415d8896071a083c1071862041c0ae414f865e0cd41bb402587a600940a7812e83ff4b048e385d083bb033c10341dba62e589c31d41a183b623a2056d2c1015a00c40d041db83b639941f28fd483b70fc41eb8e6683af14e4219930f0bad074623894a283973fb47f183e51cdd06d62ad85591f09069e05d80bd0c2d068629f955c82cf1aac874415d868a2afa0acc15d296a05647fd83db1fe505762bf85871ff20f747f8415987ce0f548024157881a0e92086c8ef02ae04340ac8d111d261a7a0add65f0485056647784dd02af20fc66c835306aa333a0a1c49b0c9d04b66cb838a824b245447641218a1651a4a50840e820f0d2c1a18b0881f33f947d785bb1fd503960728f3102a639aa072c15702ba38c206ccfe71cd60f7c7ef40b79c2a054c09640ad8796488c96080cf03a101e635588b280eb1e6c4d789e309862732024c21d0e4500f6332866b03521d52008c4530c61000e06c800300224884861807d054a1a5401e90bd26f221644d382ef0ae2086a01ec00300221a54152807d2186488401e92330092469cac184f910b2269c784404980060044861807d007a0a9434a804900ea11bc37f4049854a21644d38582807b004403e90c32442000c01e91a7009100f600180110d2a0a9403e90c3244200f422f8cbb00924a9403a8119245a0d940e08033046a01e41c880b712ee24cc423897512f225b44b1833f26a219dc057407980220a94001807d2186012403a857113b5012608e802701c900460018011217a1a3495986a30092125c24d80ad00f24b040f4854510b219b485c82ab247e142a03cc079000502b6001868d0d4642f41659205003e42142d683ca80930044001868d0d4642f401e8049015a0e1c082819b06f242e4027854510b102b600190bd120a000c34686a3217a03b40f486d50a8a152433682ab0df254e427d8143097d01e634691508093004400190bd007a117c1bd82b920e60b2c32e920511f2007c02481ff26ea13ac8428223081e01e487d82e1013a05640eb82d5165101e600190bd11f24dd4125406f820e12fa008c06f04ea00f403c8011059642e416381d5047e4c4415580f9258207948e883ed1346076c96080ac81f34c4411f81d504ea07941f680f9080247444d181db015b16cc22f83b702423bb47dd9013015a408207cc5b304ea117c1c881da802301bc03c803d0b6609d422f800301f2075402782c30022049408c815b01da1c8447982c903b5056e00181dd245e00ac1e081ab0e39049608e8905005e0fb41e54011847e0b0c02781d5278e09d4092811903ca03b439086d50cda076c0a685b308be1f4c252849d0b66117c1db81210021049622f84f92bc601640ad40f98b66117c83982c5056e19a4234854f034e2824af1813902d61f4a03cc06f007a000c34880f905960b1c86b866b0cd20aac1548079024a163c2e5844904ce03bc0d580d10d0e1852092c2cb058e19ac001869105560aa403c90d703d207940768885035a483a07cc06f007a000c29880f9009e0b0c0f081e501da0faa07cc003058a03e462680732bbd03e6001869100de0b14839803d01f2046c09283c52bbe1be49ba86de824b000c34882c50cd6049207cc2a920e6117c27c8a852bc64814482887709d6007c02483ed2b424e4c207815b076e406c7758fb92022) (ReplayFast.packedGroup 6 0x4a6171869f0fd62b1c34c947528f2513406386ab015d03fe34c8ac728ea51e4a2686ab04f903be34c800100a22d1c07784eb074e14cc000814900a208740ff8d990a66477440380c90d2a04f4866866b055a4a9cb0a95590dc61dc2064c699019103be27583a70a660004028821d0d32565c40380c929560522064cdcb01471a64a3c9509063a5132010c02117d9027e333847280f331143e087cc80e31544131800e801b14bc1054001813e00040a480510d320034146828b01462592006c00100a210440288001065600341c6809f04ea13040a4821d0d3250fc6e580791ad204f421a807109ce0a4407740718bd601c204fc09f000205240288699150a092402084c11b96032409e83aa813f1a640a4800d0002027c028866f287e4f8c2548d1f0542519c8f840ef8aa2028e92280c8813f0ab41b28a852536372a000c0a3013e14c42a880010516497c123828502921a4c0068d9902020892076c0ff09f9028e0a4800d013e14c4094959f00a21f04a368c45000209d410e831324ee19ec051833501da0fb407740a38cde028c21540ef870a03bc0d5918b2955028e6c9963d1ae1027e000800d02921a64051828d050a027c2d9824710ea1534a2086612995028e00680a3188a01440d781630f820642051c1490002028cacb82890aa208041c2800e835f058c00680a300a2052410e95970aa219a4ac582e30d3e1facacf87c1018e49da051c163001a014410e959f037a06bc62280a2835f05240008d99037a0a441448201070a06bc0cc82e8837b0e9c02881630f82003410e959f041a31140de420d82c60034acf8d9900a200043e08149043a0a24100838529560b8c34f87eb018e0c6a0b1c001001a052496e959729a90006000853102c609240fec2990aa1064610e833482c705240008051001a14c409487c128da311410e86992b3e050c1d38964828719bc18987fb24ee1e543288479179104a634982ad06ca4b74a3e90a113b6594417940d7855e0802063c66f03b100ee1828b48800300340a486990002090c124803b013f16cc4b2804d2b8900eeacb93f3000f0d94ac840018d320524a3580070d320524a35803b09e2000434c8149001a51acacb8223007613c404f80d7018e06b4aa340d78aa2199c33486610a6a064409b81631eae0c3c02a8032818f003434c814928d6565c111803b09e220cc767854300a210bc1d3821d05c60d7434f81710fd61d0c1c391e908d611e4599403b801a052402886990076035c12180c70486050c09440c78b662594ade80c68253565c0828224814719bc09480a3065245320dec313102a49da094c129037a0ec41c588b70a8211546c64129876a0c4c6324047827a05c43c780472ac1035e34c8149001a00ec06b80078b6600346228051043a0e1c87381292b3e0c5c00381bd862607f493b411585b6153206bc69900a20524006803b028613e4000c051023e0034acb82230c360dec0a482cd043a027c6918ecf124604543f880011dfa3bfc78087bb01ae06f488e8b2b167208340f84143ab2e06acac5866b0cd20ac4429855109fa04f41ae8171035a050ca7295430a3e18fcac2838686bb0dcc1de403b855a0d94a3e948d04924a6c071803a86370b8c93b43178bf20c6c3df40a3924627ec3e7400d801a13ac0a480510d32028c92380c989822a146e5842f2c59028e275871b0d3201440a4800d01461304275927b07f22a142178316814714cc8ee8603150a06ac051400d829249ec02880c907e213ac4c2853323ba0d74145925f048e0a2c21786990b660f5c00684f109f211bca55857d0aee52b4954400dab4a117c34c85b308c242148279197001a0ba403585771fce406c80b86b91a450f5e1b683d70dd11186ad28171035609ec1ebc34f081617421aec71b09d50cd61898d22862f49ec29982310d2613ac8ee81ab035a49141a781710ba255dc2d4813d08160f22118c693055a0d94a3e93cd0cda15dc28485d0819349ec19a85ab019214cc0a4821d0d3208c4299927b0b560f5c2758d99070e428c2eb877109f613fc2f3835d29ca51cc18b40a3a11a06b40514335a4f61a642d984eb1b3214cc0a484610c6a0cd42e8850328f9118693d86990b66052429984eb1b324774028821d070e180c1a6836b06ca0db485180d10ee206b42f384518fae348a080c2ad020251f2208d5d109c2137450e43f98d3216ca051c0a30c7d0fc624584ea87af0d9414940c5818a1184689425384121dc20a4c14916ca11440a48051043a094c5498b6d16c62d0c1a485dd0821094e0a4825300a20874275842f091620cc1eb8a9316c61a6c59443d798d62b0c6348bf509ba0d2c2f283f88293114402882f9169a2a445a58253043a51b45a9814916aa0f5c1a58b2727e60d345ad849728250f5e17c80512c4201445aa85dd043a0f5a0a4c05105f22d345488253043a13ac2458b4902922c9c26e83f089372e742688bbc892f0144ad8448b85325652230c5db0bc233ca228c05106d2014410e845108c22d8c54985e106922d94208cb6109ba1042230c21d00a2116e5a184518cfa0be45a68b4b082e136434f87f30f6659ba21dc5e30bc2303a219c34906762b62213c349068e2aba195c56b09ba0caa211c3490f99105ea0d8b50878356c417c83c088230c4c5b943f9862631d21f8c34b07af0c4c5ad41c9966a))))) (q (q (q (ReplayFast.packedGroup 6 0xb6a050c03f000a22840ba8bc901ba2eea01fc00b16b22cfc2f1834707622f1c2128bb8802b167418b400b80162e8400a9281174d005601f82130016005434780a10d8e2cbc5d18bab016e178c18d859929f62e7a05bcb2f170e2e8c5d58b490bc602da005c00b027e4a045ed413f801600fc9408213217a2f445e28bf117c6042626b81058a224dbc183400b807e053400a8699059a04145ef821318022cdc2f1800b17ad041601f90bd08aa0054109813f0212178c082413f89ae132c5de4109821204fc1a181950b3a10541228be6832b115481894390fc104fe22a8105820a2cd2084c41f158e1154a698b98820b2d0459c80d78a220122005c5ef0cfe167435580d70ce20c740b393550d8a1f3422b86cd03e618b44aa8957061a0944005873881af32c46a380b78ce608ca050c6710ce6325a02ac6850e9a37bc29782ba80931494967942c807f0054347915100be105431b83012502104c13d8ac7007e167412c403f88aa178c18e8258804b070440340218c6e118c26b8328802b084c9408021004a430434783a126f242f42a2821b031255e41a6836b055e012400a4025a6f2008486084f30902498c980821b0a9215148689141007e13041bd868f0d320b3421587c1020a421498791d3287602841e581950ee20a0cacf840f188a12fc2868415004a279c5d84021a502015485e868f21820e840d5802107da035c1a6836b002a14cc05b40d7831206b48c54021a1821a3c02a83a1217a0e1c1a6836b02ca027c05b8015ab3e1f0462284150d8a1fe43e38dc900420bac00a9354816f13ac6cc804880ab035c842842b23a60db41b5803f26f2430434793dd0dca13cc08f8055013e02dc62281c70ee2012427f81ce816f421437291d30f8211bcb0a87712b3e105436287c7072202dc59b8109165d015609f81950a860154390442b81ae0e1a0c4c189218100865a0802117e1104611a85eb0c5a09d470c4403972e0d1455443f997ba2fcc5e390bf17a503ee34980fa87e336dc08b8b2087c34ea4a5c43d7822e2f1a1e9cc51022e2afa1ded193070d044634995531f6e2182048c36517060cec515834d1552044404843b18d562fca180ca13164e0c04596427d9712287c1808b4a82c31a940b0827c8757130c5e4427d854a09f428d433189860cc21bec4c309ae2e7a198c79706fa4b52119c6ab068208ca12cc25917210ca65c5830114410bae33f8681179909ee9f68b9884b328941808b52848b2f5c5e683291781042659e8a8f04b22caa02fca2316a20c045c7405b8d560cc2016c02d00b65624a0b958c80b70bb4175805b00bd035e3478105210a464c084827b0af60bb417490ad01ad028605086e5003a08040cec36d02820ba20cac49923d104be19c833b19250246097819503aa092412180910412061c93f91e2825f1cc439a913b0e12478c0c382090122091207bc2b12b9101a60a0819d00d24a9a012c12f07a6009407b9109061907ce3ed880b03e50e8615683652ca90e3626d8c8306922bea19ec38d180e0cf4641438d868e0cec611438b88da16221aec45502c50cd635593ee86571ea41c94317862e22ba194c4c30f2d0aee23682bb0bd908ce33f85ef0d8a08cc9aa431d8d5617bc4c541f38bde07ca18dc6ab25b50c5e3dc8566861f113c947430789ae11b428890c483e707cc9fe412d825a37844db8d8685e728fc52093d114750a1e1438b33022e2a3a16dcb3d166e2cd433d909c81f7525407d958c8523126c2639648851f0c0c5ab9031164d0a26a0f8b54839b07349f8956a83db12540f6951e850b03a40b840d181a21c7488b427da1aa0bba133ca29060a2d5a103c13f040e5052065c0cb019a18620aec15d0ba100865f380211709097e5838b54847f248c3f48dc90cee4b2c7d18210844b3f842b18f8a84471154295421d87fe08242eb420d8bce5902105c539071107fe5a582f916c507d601781f4837b12041d041af8c6651820d1c6810c3906462f0884a82f7100c5dc41638d02097a0a4cbcf23562f0a094c1a30a4103fe000805108061a64a269563043a51e426e89230fe61ecc6d8947481bb13741d480dc801f0004028800f28da08741328ac70d3203fc2cd40ef891e220a064c67b0cf226fa063d351131d003e0288001019251e4007950908da1a640fc822902920874337944d12461fac3f487430f8a372409480ef2cc60f82007c0c7019201440008149043a1a6433781bd117e567c00781af0f9a1fac07f831313f6058c6dc400fab2e3bc40c8800f051e05ea0dec0510292000434c82ad032106be2208303035e226c6a941af8bc2176c6a04163862603740b186791afd037633780dd0fd61a7c32694ec8323565cac58b4681bb1d0c06e40c98d3211f427583a7018e02ac29991dd00020524028821d0d32565c5a381ff019200f6403958b2956556401e928b047d02ae05584ea801f098c34a809f001e0694ac89155048505ee92f855081df1ad45688ad7117e1f5446140c7818e03bc0008051158e087434c8307118e296c355819102f6136427083031481064633b927717f617742f294bc825311e423d950b022e2bfc1d48b00818f0874028800101de03fc063812881ff1a6469c40c7829204f434a80ef018e027c2a840c78002014410e8699074e513407f8923018e1faa0b1c69f0fd649dc133891b1b7d) (ReplayFast.packedGroup 6 0x110c0a093890e3a165c1af80ac80ab13e454286950002425c02a81e70a9248b4019929d078a0d8416f84ba80c7000401e800b0d2a00040888063217a04f4a5585b30202027c141890b00f6152c1ca92a902ba04ba031c00b00020444024819d013a01c40358063025e0ef2031c03300c6069c0ab840d059d01c60f384eb00e204be0038096813b04440248695299606740be845f257a027400f84710a6a0e541cb812f0b662a1427c9473059205741f9412fa6f2152409783bc813b04440ce83af03ce01348c9824880d7199c29a80d080170004005803d9b3202da005c03d0d26084c27885311b960004005803b086e01ac23a80af0786101c1d2406b8d260e5414280550a924dcc16f90f880ab117c02a403b81da117c000803b03ce015607f812d1e1a46c47bc403b80660ebc09b87f712c9002e2788dcb023e015400580052ba2099c69189230fe61ecc035830500760e6c5a7406b88be01ac17982a9022e3c3204bc385015901c605b8070807b00f40008227013a007c29a81431b9613c42d9854b0a9a242c4e1845f0b66053416482991d323bbc74a9019012e40520a1c09d0a6a00bc018803d00021a3c9bc90c1074204443cf818902fa04bc2a4868f21820e84017879f02fa050cb0192e3073e142a0a1c01f006214541d28407015d04be29a801f0062056c2a88007072e0e640ae850a8223086c131409d807a000404e85b302020ebca37807a820316ccade81e712ca49ec2a68263009a1984a65893881ef1fdc08a409d879a00f40a680010d321a3c86084c1074201ec00e81e704c6062407b834d04c6117c1bd82cd09d61544ae98007013e01040938101061a1ce487f809d173e2e8c5d08ba701ae2eaa04ecfb5233a0272080c3b7173a2e7c5d08763175503de00e81e704c606240268385049101ee37a83af016e00cc09b87872b120bb201ec4f301ee430400f85b300f609fc01e800b80aa2f4c5f98511001503de08f84f3037e0f3486085b3104600f42148f111e0e38ac1f28e98807b43042d98055000a00f448887d281a31a5437a87df006502de29b81df0aa102be0d581ad01a1015602a8bdc815b21ec0af40a18d561174a5f84cd0c3e426a032c1ab035a0d3c068840b24a5016e9ff92fe80931a5407b4045825e513c641400f8a221154024400b89ea135408f842900da3c3a000c00f001615bc032805b000a00ec50e818b0a822eac00081cf06262cbc2f28b9a8003003c5d5826500b6003c005856f00ca00ec50e818b0a82001418984c1008a0002032c00f00b62e7c5d0867b000a13342ec8baa80b7003c0058ba8807f17d42ef8166807b0b8c26a869f0fd2372401e8065194500f601e8305193e3264a7b8c9c807b298453494f714c9003e0e3800f007a2cdc5ec85df016d00f601f81c7001e2f6c005947500aa00f40e3800f014200fc02d8bda814313445e5405b83ea0284002869f0fd61d0c02d8cb1196e50f45d8405b977e2f2c4678aa080ab2d441828a22802f2e541818b56801f071c27180050016005c02a800f289a348c0c5888d00b6567c3649277028619e41d394b117cd016e00781c7002e0154691800b289a00f60c5805b03e5003e02a8017038e138c002800b0d5619dc49187eb0e86003c563803d03f251e405785df2aa900f600581c7168e1a54299803d055a540494d866d04de51e4128846b0b564cb422c403d8a6604f402d80ad007a0074018842d244e1c9a007c1c7000a138c49187eb0d56005c34a866f001e523c3e081d90f99003e00b86950a66040400b80550016071c02d80ad001e07cca3085492af613e48a080590872423202dc5ab022101560e384e3000a00fc5f889230fe21b3402a828f1729015601f8bf1007e071c00b826703161f0427180050cde1aac49187eb04ca1f32012c5330e45005e0e384e3000a002c02a81f505c61a7c3f887e90f7637243cc8017289a542444e86bf076614441a681ed02a1005e0e3800509c601540fa82e30d3e1fcc3f5800f002e016ca3e92dd06ca0e1c281875f06ca0ab42998025033e3524433405b8f82016a00bc0170f66075c3de85110736534465241d78d621d0c3378287039217941cd8bac80b7016c93b41498e860a1c0eb85df0291075e3a1866f050e0adc2ef82a117862f3c1dd8aa482930afc0a44055838e138c002803f001654b434f87f10d9a099c1478b9500aa14c42788245001e094422f85310d2608c40b4854903ae16a402c844520ae0022122c74d09c654b434f87f30bf249dc1228c4680ab00fc0e38005001616cc02a853304a3242c8ad405589c654b434f87f3055e17e41288055198d0abe6e68db5073637a202ac4e30cde09446ec8dc1188e0152128c4e32a5a1a7c3f98313048b0914627839b18a909162ef8dbb188e0e6c6e841c7838e002c5ee42338a5e19120fac693296216aca36885700a64ee20f9c69508de04f404f818b015a170427d9472839f13045428045027a51b421a81f50aa213f414241c780162d640058b3f17e60d1c3558195978e2ee42f28424827f132c2f2844f0669037633f9514807f00fc0058bdd166e178c05bcb51166e0d1c0028bdf062613745df40a18cf619e46e2403f80160284563803f2aaa178c0ba944c8143186c132803f014222840ba8d230316016c271866f2865028601f861b0142178c5a08b350a22)) (q (ReplayFast.packedGroup 6 0x2874000841880f301d40018b4880171a8c34686610d5213048558ba70a960e9c0058ba080eb01d45a48b8700020bd45b0407580022d845d08bab170e01d45d18ba706aa17bc80f880f10261b343ae80770b3211a4aeb8b2e80ef02a45cd407580021e145c38ba905f628745d3868b0d4a13bc5ce8b9f0ce216b4b198bab165e178c198407183ca0142035cba9000220ea034cb712a5e2d62031c50300c5019e0f2806580023cea031c90b22ee199c29994c702410186381948a80bf51a462e83a280b7016c2a88373248e18fa02dd12320ae18fa02ac0e32891014e00083088093014c0268938808f0004058402d8a7216ac1c440298ce60d2436240278986008628892d10725007e2ba9316803345c4aa0400d9cce0f6c7344005ac0e053c1379274800300049a58003000a003400f8001217a006200fc00d0002007c9408018803f003400080c3018200ac8ee801907920194000800d06ea000400691dd018202349ae8020803303bc452400d800a0034109801f000200a40008019016a41549ff813d011651f48ee8941046a009c0918171098200b41c689fd13c60124a198976803f0004006801f0053006401493531ecd007e0068213000201d49ff808b28fa47744a08235003e00b645589230fd600b403c83131c320ed463f803b84ea084200fc8ff139a2194024838b135d00360028001011651f406180c1017e02d40158019005237e401d8695027a52ac00f800d26a607aca2a400da3ba42f400683851c3100ee01d800126a64a048ee808b28fa01d415e8235114a0324455869f06261fac0a4934e8077000401d8019011202d40618235017e03046fc802b07a247743098075008d012672389fc808f16cc82a846709e23bbc7d28e952012408c3e984ae8077000400291dd0182030c05f80b51bf2022ca3e80211c320e140c4400d8032009c0158029245e0af49ff800d1192250411a846f097601e426087eb062627ec4f7400d919227b44a389f7140a23340f7800c805b4d4406385dd13e5008605a80c308ce03043098019011a00a40f58297267e226444f88ab1126221c43f85f508aa3ef2002d3490003008400280010a6203d2010c001000a488403e81e100d60632002c00500020a94016802125e600ec29882a503c241cc09d403b80020014349803b005a0a9408d85310a2d00b600286930a620004152803b01f607ec910804f0a2d0016000803d0076043c001802d0cde00141718291008e188434f87eb0e8659a40e44047824a04e413c402d807600b408783f8808353ac5d48bb9178e2f4c59f846d0fa100f60f29220805b000401d868f054a00b40b092208077430c00040218006000200fc661013d005e2ce84c50bde11b41d9868512be58bc24487930f1a146422b87730f7637243cc83fd00ce4ff4a10849280172eac5d18b9d173e17bc19540018002002c00b801f004251b4a5885ab0a620f1c0f3945f253a242c1d7956f078a517414c922700d2073437340218016005c9408b47003e04f434a809f0002008405b85512b160ac49d680550fed008600580172502007c5a3813d0d2a027c010801d00621bf2010c13d2b160ab402f8048803f002c00b9281003e51d4031803b00421a4ca5885ab0a6251341d385110d020cac46d962e8043005c940800b00c615bc00f8047007651d4082944c803f54245e94017800200f402086930042002c00f813d002e533ca3a845f02f615bc0308049885e0a1200bc00b003e0084277817b28ea005c2b7845527fe130409e80410a621a4c000944d0d56016c4b2854b03ce0124238807080931c7c01986f5085a0124900820680b717849ff805b1c764a740f383af00e30f14a2e92a9117e14340c8405b8a9203fca1a805a80c3427c01dd479178d007e020869300e2533c00580630ade51d4298802102f6117c01d801f00c2166471d89c30591018600b85e1289a115403b80610752324203bd44d01462f4c9478bc680e3010410984f080cb1854a1440638ade51d411484cb17a5018600b845502ea2f4c19a867316b1011e44e8be480830084005800100c21a5409e958b013e19ac15882ad09fa22fc02094750ade16cc9ff8017022a152c07b845503ce1304068817b08be0e542f092a90a1a434c3268e071bfa42742ce83f1197d0106ac582ad056219ac09e836f09de010402387f700c5018600580611b9613c400b856f0b6609fc0328071274601dc161896480ef49141b981a70941005e00b8bee80e315bc22f87d280cb02ec067846702b249143e940618d1e0184352406389d624e2030c00b00421a3c02a405f8da2059410087a480ab1b440b2820105de0ba41569226804300840058213168d0086005825900be104c31b802104fa09ec2ce85ef00c1002e000800b00aa077c24580b680ab000400593f3069a0a343fa9281012e001c2998603211a02bc93985e7150a11440488b588017000401e80630016000402a821300ca259409e8531042601c423883c5074a51cc3c78443035606b438e815f06a21bda038c1e700661c9c40c812e80cb062c03881e7009a0194ae94071a12e062c1098695075e1c3423883c528e601c42a480770476112c8e6800880e3425c386853102b606ac0d682990966168a02ac11f00c614c4109800b0d2a000427c805512ca079c29e802f08e20f1420d84bb074a) (q (ReplayFast.packedGroup 6 0x3660939515069a0b6479080a1a78e0e1a013d2b3218203f495c80d902fa028408b8ae115ce009c57140a1a182028456f417d81b241a48608cfd022e2b9206cc10f014203620b3c00f16a103f63528665021e0b1c8608c7515d6045c68140278bde009a06cc6a50cca0b1c8608ac281431a94332810f058e41a495990c1014231b46378c7518e62d4428884c30a4e1ebc3ce830718d1028686086a920d24acc08b8cf91a0633f4049cbbf0b6233fc0078ce280db03f406c924080bb0cfc28886ab0142178422990b5090205f4050861b2656192419f85e108a605ec2f985f10bde1a0428881670a521eb43d787ab27be01b4381877f0f3a37242218447029a49b485983ad1c0638041ad805d071e10143bc877b225a445437583b90126132c880849082fb028422985110c3609a20bdc5111d920e4a0b3c61b0b6a17ac0b3817b265626ec704417b9c1a20bc702412589960cd2050c0a1285e05ea050c33f0142186c6ae812d0996058c1ac800119ed028628886ab024a02820bdc61b0016115400784cb02c60d640008cf0801f132c00740938126060a0bac35929d105c6299833703a20fa2029ca2300a62884338817501c616642d6806b144a11545038171143e178418e8a2c82e30d241a2817082eb014c08f80a482e3286c0b2c0031429058600181b082bb02940ae85b1098201ac5e486a30cc2152c1d3895f0e861eb46d88bba82bb000428881590b621304a45874302ba257c1d3943082bb13045b283bf171505662d880030d46051c330854b0a9a044486883ae81ab132c03540d182aa2fba052c0d101aa02920aac0d10135046e068813b16ad035606a8bd1178a2f6c0688b57154e045c96b87430f5a2e9c26b940917e1035685e809f9452000404f8b6e81a300045b78003172a05545ed80d517de05645c08bc52172046408d82a700062e540008b6f113e1c8406881d117a218a45f8415997b62e9c0ac810f178a2edc26b8db1075220a2068c0d112dd05663578bdb00062e545538345174e0b2c5e2867109ae2e9c5db8bdb1ee2079459e40d581aa000c5ca415585f628a20a9c0010861004e8ee801281930554064415187520c3a0a4c0012a35050e2728db082830004282413d8002509209dc001284d04e60789542826f00043a9412f80020bfa092c4cd034503560009028814b026c5f7409f85f60bdc5ca800316ad00ae29895bd0222074c1f582ad005500462f080108113186c005406b80d601f45a4406b80d6000c5c38001001616c404f8ba1173e2eac04492d5173901ae06a800300d62d2204fc07d1692000c04f80a529262ea203ec07d00160be417b8a1d17522e8485e85b10d521a8c5ce8b9f17561304330948b0f4e152a091c54924be565201ac001082d008e011821d006904860008b691abe2d42055c673068e178c3fd4013802602aa080c34b0201047e2d894f8823b0ea45cf411585720192088d59d0a99011e0018046820b520431d41018bca1ffa07dc0030002006206fc0df174503e6351806481ef00045b840f5829a014e029800300d103ce9fe90070acd03ae0008b6881cb0d3c41040e38362000ca7c806881bb0004a6b40db89861aac338945a80d300040c0806881a71e346e487930f7616742f786bd05a215b2052c001170e1b3c50e40138a66004c0ef81e7056a1034019409b80020da2021c0a50136006402190fb01ca026c052801901a6010c73540d38136012c05280191f0e036c0698fc081b7029400c810f0136012c13a90fb248209747988f5d16be23c45499101070641ec3ac86d90e06482c0c340d381b6093c87d92411e6246cc7ae40a5813649d483990b9276a39140e1804f01fa00cc06980a50ebe08f407980eb052a55dc31a86a90592035604f8ba881a742e404d93b50096034c7e08f8105a2096c5af8b7306ae010c87d81971cc63cac0a9871701aa444476f40d38136012c07a80d32172026c0258b5f21f60972069c0d321720dfc7c3804321f6038c1278e6b04ba3cc40728ee321ca2dcc90581930da62da487f80dd03ed03d604d93eb276902ee07a8be881371b4404d404b809609bc04dc19b06ed012e025809b031e026c02581012c0e02ec7ba824301ed02ee00c80bb2c0e0aca07bcb2716520bd459640bb809641a4101409b81f6012eb038f3b00a603dc93a814d0032041447d81c1278a435c4e180c104e215547e08e6b1fd6036c02581e32c821c440588beb005e2fcc07c85f70e520e747ec891f1fbd012eb038f3b01ee49d400c810521ae3f0447d80bb1f5e04441168ee30096026a082cf3b2c0e03dc93a8019020a3dd4121811184e62cfa082d635229d040683493c681f741a49e240f786e2436483940f58bde17ac5f040ef865a564206cc11f023a013c83940d18dae048a064c5a70a45031e000951c817f0bd45a640b58b1e164c22493e6815f086401240a980022d6c17b8b728147176c53340898b022d82006c0d90112003204fc0010f09027657481171a01025e28890bb072502460008b6681172f4c17c8b4e81130fd41f18fdc80f70c2c126407987a6301a039c3e127522b52015c02b00e60faa005c00b00d601e203ad27f05cd002e03a80031692002c5cf90bd00f5002ea17800a80ef53dc40887b32811002e5d3800b0b322e845d58ba329ee17bc40786cd00ed01f60008b6080f7) (ReplayFast.packedGroup 6 0x49ac383870b0f8e01ea030c8a30bba21244bd897f131a49ac26185b100c10056451807f010e021400a85dd1092263493585b10e0e00ac3e385c7112d00564518087010a02242e380148113021c04087cb0f921c2c3c1926b10922114227841c80fb1aac451800f0106021c0408085108225644a785dd12a2255c7b088d9054e01f44a9868d08de19b44a6852d089e4a4a03ec00f02a2253203dc5c50c8e1ada031c9c12926209a01fc90906a6241a018c3d900d50056a178896801f020c0408031000600540078b51104a42f44dc896b177e21544c182e7216250f2007c015001e000c01f884d102e21a442490bd10a20544422403f8016130401f86730692018c40f89b312f642f44cc89610f2e04fc2ee88bd00262692031c00b0982020c040811705ce1c143c8847f25ae018c034d0bd00a5018e08e897e807f240c47288e1142a42f4475815111b90056001800c801f000c007801512921aac01f893711aa020c0408f61107900fe2f08934802b003c041808100c601a45a8803f106e42f419f8a1511ba044c00a92c7030901a6041808120a21d1c3a487810e120b9c42a926d1091018e5df800f11ca41443a3878124da25ea02fc95d253100fe48188eb00ba20da007c00f007e27fc4ee894300be0004493405f810602141518359064e1d2c40986bf138e000c85e88f705ee20aa01fc5b12576051c031957a801f01a40018087010a003c5a889e516f6276482887470f8e171c03d400f801e20f446a8949127e0d2433992810b62241c17b8683103a42f4856893b028e225c288803f1169003e0078083010201f4481886920a21d24384805e80fb4a040418087010a49e45aa88d106b243ac03dd0ad112d017e17389b2801f003c4fc85dd1325003e2d8807b051a57c405395bd00be0c84898800f0aad01ee2d892810016130403d85df16aa248482882f70e8a209ca4590bd138101ee2d892810016130445688b120a20bdc3a2881b291642f44604069810602144a189f1000623dc93c85dd131900c60188862806f021c0408085250e4a4494c40318062000c47e403194061aac0418081006200dc7b089ac806f232c2f289908063280c35589ad010602041738f610e0244ec82889451322177400989f4805f4d4c0124005854e0012006c0f5006e01ac00682f7005e03d40a6809f08aa00543d886cd285e2d4c2ce80310bc22d2a018c00d05ee00c201bc14d023d00c631585ef16b500be00682f716a10036017814d01ba00c40a680e3005e00342608069069219cc0008b69015200dc2d8809e806f1aac01b406980022a4a01bc6bb16c500c60a68068805f00045a14027a4d620da012c08d011e0304061935680430a34056401faa4a06f46ed40178d0a1a245b5401589ca088a007c0e72891002e35485b100064acc005800d169d002e007800b014a009c0068166801f2d6c006c6a90b620294007800d0061003e00a801f004e430400b807d001e2da200bd2b3074e009c01086a92182005c5cf400d803e00541d3802700421aa495990c1001a01f400bc0171a0a33e422a84d72709005e00b8092801b005407486a900d6005495990692a52152430d90c1035a009422f80a124be01ec12482d1070a0032012c6a900d64acc013801f0bde19cc15c85990d4a19d445080370bc62cdc0078b34803f007c959808917be132c5ea401f802a0e9c01386a90b324acc0358bdf17aa115410782570a55005600a90c116e6186c00580150ce6430400f8025084e009c2f786a90b321a9433a90c1087600da012d0c10d4a005401385ef0c3619cc35485990cea19848348551005e00dc0628025042a56942e74025815e00949888362806f1aac86487cd12f900be013800f0c361a943329069218210cc017834d06ce03cc0578d0a805f0e1c11e832e803f005495990c116cd005686090690d4a009c30d803700421994959806b08aa007c5ea84cb076600545f68171050240047838f9708ca47ec7a0401f8d4a1984013861b00d617bc00f89c30aa1007e83492b32182007c01740378c36009c01086a50cea4acc0058bdf177e2f2c1d980d3098a5212018c2f700a5007e00590690d524acc00f81a729920162017c02f0062402c7ff83d91d2d00c60188ff507c639f2018c3d507de3a1a017c3cd2c4e0f3c018802f019a00dc0a582d51e7a3d4c1f38f4c80630f341e7803103b9009e8348bd70d5241a42d8806b17c64acc8348bcd08aa43043549069004e04242d88be70d561a942cc86750cc2144409384cb012e028c292834d0bce1ecc055817d06b202ec59c848d16f905f66088d0f0aa2514c3b8412789960d72084c6a920d20e9c95985b117ae029406f80d988aa01aa013c00320d22d4a010c0270d4a199408782c720d2042464e80270d4a199408782c720d2042465980d9098a2b3c95c8cbd198219845a8802100ba0d742f3828918fa0d3424682928213009c834882d178103660139069256636943528665021e0b1c9599069004e32e408b8b1a804f4acc0138bbd004e1aa45e4806b177e003c2d880a481430814050402781b2045c0138aaa81b3009c3528665021e0b1c5ad4027a566009c06c86a50cca043c1638b4e81b3045c01392b3153d009e0358027022e042455040278d4a199408782c716a21444261846d004e1a9433a90692182036407ed36f0921)))) (q (q (ReplayFast.packedGroup 6 0xac01a825f05f20524355866f00262ca401d8a92806b01440118699029219dc34f87ed0d5619bc01a809b00422c9c548803b820207fa01ac02308b500ae01193470d32019402881490b6a00ac11f80a480670144011869900ca052401982350dbe595c70c889f00764cfa019c0510046052433b806b008e051434f87f10d9a097c01580a50bb653bc22a80348057008c12f80510d32052433b81450d3e1fa46e487f10f761fac337802b006a00cc02f85f503e21f5c1688b290b7e2a4a019c0190a6251b42d594b121a2498c088880900660704031803f090e1642031d0d124c600cc0e0853103721a442048063037612ac142404780a2008c03580470b42167c016c09b005a017a028c0230781011e01181490cee1a7c3f987b300d600d46d881fe804701ac0018071008e014404581370cee031c26e869f0fd2372401186090bce1dc4368930e80470144023808d0046152403580030d32031c26e812f03c207a4299894b054e42e4021811909e223cc0ab408d8116000c09b867700d6031c26e869f0fd61aac03881c504ca5892045c04700d616642d0802302a902262ce806a810f16642a9407b8bce17bc03d40858bde590a02dc00300b62e5a041c3df00d502061fb806a80ff0f94035406785a65442011c0710002000c105802280430084234802a80b70dec02d802100d62cfc2018bf30d5606545ee405b88d20dec011c067026e01fc033866f00b614cc90983a724f607543558a97165a008c5c4407f80ce016c90983a724f60754000807f0d5619bc29982fd16522a4c0118b6280ff04dc033c05b0a6620e404185e70012019c5f98009020e00045b88bdd06aa510c40988110eba1ecc1c182750c861134ab3852a80cf00245cb405b801200040588b9700b619c400480010162041c5f28bf317d62dc49988b3e80b700040588bc7001305640044019801a014a004c0010012022cacc85b1023e524c856806722c2113490881db00fe58fc8ac952700d600640d081cb074e022200cc61b0b62047ca4992b900b6021c004808b215a019c908808304c24564a93801906aa49d40428bde80cf16c4004808b0a6620e4854405b80ce2e3a004c11f0b62190c226863d087e179c9bc9493019242b4b35808d00b642e435182a7021e198433a800902061aa42a588390982589ca8383a706ee037c043806b010211fc3c68dc90f32023c1d9846d1356124a047cb8d28862f52046c05b011616c431e90ad0c86000c0d780cb1f1a06ca02dc5b10c7a42b4b358643045616c402d408b80424894010854d03ca001c02dc61b0002048407c86a902ba1a3402d8b8d05ea021a042c61b010e016c17a806782ba2e3202dc61b010a2d42010c5b1000e019c010402b800e0192010c0ff004216c4003806501ee2e5caf0891d20e609d410480b31705008614c85b1000e4dd403240078042001c0a385ab000200ac02d95950cce07f2015d3f3228e001c146935303ce077c28a805b0a6216ac9a0957f0c0e242c16e802b0252142a02dd3f3228e09ac146805b0a16503c2e6958480b71f740d4801306f1001e93995072be216c42d593f3000603c409c9127024656fc05b929701de001cb32850b0d2e13c4333847700b603b4086407fa0ae01fa044c0df036a0892043c61b16ce05745b4408582ba2d3a041c1050c7902065df861b02ba2ef203fd2470aa5003e007810a80af003c02b407d91f658e203dd64117c901d685e816480df152416240638d224dca030c3d716b1017e0008f4e807f022c048403d88a61784275927b074e16640db806f131500de33886b6802b08dc95f85c30d9a18ba007c00110f2003c17e8014804f176c984401591020004001800f10f20be4439400f802a003c4404015804e0054436402790620d140418081030620c41a28081010a1c1c392802703aa08e42f28888804f021400088790e0244ec817887d05ea41cc43940159152009c007803712b622444208015129e49b42f0877d0f0244ec01e8013126100f60418085067e0c9432593ce806f003c0138841002a228c041808112a200dc49892bb03ca236403a9050806f004c00a4027802a020c042883124d61c0489d92ad002621f200ac00f0106021400a803d006e009c49f8959255a1d24384926a804f005401e80371146003c0418085004e017c0308931067e0c8c18f9281007d01863558083010a4ab403d85dd1269017e041808512864ab44ad4027807a021c04287470e921f1c38485c7112e018402f802680c301844514027801e009c46c405f9146003c856813a806f228c0078087010a217442f80370e8e1f1c2e388970b621a2cb1980f8807b00540438085007a217402f8036807b020c0438085007a49ac38387010f8e44ec94c92ad127d00f60078083010e02144988959067e176c2b2927906b200fc01e88d8806f003c0418085107a4ab4420401580fa005401b89d9010e021494c87cb0e1649ac42a40378d56018c2ed803700f62122031c85d131249ac934926c802b01f4451801510ba27c44c489d9134a49ac38587030f6e16c403f8063028625c203fc4c3291500563558015130617744518083010e02040428855177e0d143388f61253e2d4444b806183ca582200ac6ab1146021c042801500c201ec428885f0a222fdc4268897098616bca4582210cb101ee0438085068a) (ReplayFast.packedGroup 6 0x36c0458001003e04141ac808502ea0c7c965808880530ae404c401d800e019402e810a802319cc031833b0d5e1adc39b82b900c20754050833b0d5e19cc003801d0486091c0ad8275009a021c008401d88de082419d86af062219cc003861b00c600f409b801d0d2209b448c401d84120cec1888673000e186c03193f1026e1a444898531003a47642cb40278572037c03c92d7013d006e00380bb02ca03a2003c01b002a0294003802700be0112013c09b0036024c00a80a5000e025c1a380e327fe018c0738dcb0f2d008603880ef11be02a200dc003002b0084068811500da05040478063004e005402d834501c6026c35580ae802b19c4031834502521adc3a5801501ee038c0539643003640ba013c3450ce20054031802702521adc3a580f701c6029cb21817700f640ba013c10f2172024a00ac0a100da016433880e30bd601040238015025e009c405944300510056071867100b2044402f8107004e202c00a92cb0002007a00ac04700b2018c01080e30bd619c40888107004e202ca2186ad257e1f1c3ed834d006e49d40938295041242843168119070200542cc852d015a1a4c05a4037812604443568063020e00dc38580972cda04ca023c04100b219c435681030156044402f80d3171a08bc2368791008d010602c806301c617ac33886ad062204bc0138037257e202c3a587c702ea010402c8311025e009c40585eb06a64b2c18a86c10ca61a041ff850d05ca05cc285846f0135022602c807b8412083409f406b80b201263578673006e43243a585e704a6478a020c00101d9008603180f7011e01b4071868306aa19c43558021012e0d0c01b874b2192179c02480a700be0102024c343204a012418f406380c601ac01080d080d7025c2f280a080cf019c35f405b8222016a030c00100c20572028c95f05e20142031c5e1014101460a4808900d5012610481428053000405b4013a0e60444009866900a204740718059000e19a4096854d0b32024c33980a5087a05141a487e101ea03e403287b3028e59ba009c111000e41cc049867301c61aac0098059018a03cc064834900c600a402487c710164b7c09f80e5021204b403d40c58126038c00980590bd6176c06286ab0ce638ec2cc80e502260d244c580d901cd044e07a808b01b205ea072c46f0371031602c8111000e04fc297867f0226022409f80590bb617ac33985e90c5a09d41218209026e0d2406c80f48133031405d80a325ad009610c8333004a02640bc821913c204c422280e5097a057a04cc219065e04c404c840d0de5044e3ed87d90f8a37240894111822a4a24049405f82220004046965302ce017a08dc6730ffe1ccc16081d502690406080811701f1028e05180ba8183196c14e86530181017e15c80730ce6017a060c29f02260302088c0930006016e02d811b0126016c0b48107024e0a5408c811100da19c40b38139024e041c09f87f90d8a3724366815701c6023c31694430b320234406927a823304fc1538059023a0464091860f1bfe1fe46e487c325be038a0b4c093054e06e408886d480b7044404982a700b65464a3685310fde1b5a02dc05b0125059e35580e282bb0b0414f808c826f04fc0ae8058808f2e2c09b804708f1059618f81750412008a099c1330155057609182328223391408841598006024a0abc0a50bde038a057c03b0bd9028e0578117014504ee75f817f1e29018603080fe812b022405240458012011409480930ce601b402fc0970142025409d85e500bd01ae1fd806a82ab0f74035415387b601aa0a8c3d500d505261d9806a828f135c03540498ce6108a00ec01d009105162ed94ee80430024010404b8002012a072c68701c9047e08f841080a308649c384ed00a1050e3b8805882270e0414d92ca80c7018c089413589d60e9c09a806a82670bd40a940b1817603a41ac80b0824b2e345ea835516cd01160228007026501ee092806a8047008c03d405b8046016a030c02300c1007e011801e81ef008c07b4079804601e204ec023013904fe0118be48277008cab241398046090204ac023012901060118040808b008c02241378046336a099c023067901ce0118072825f008c12541078046041a096c023025904a601184d2824f008c13b4123804604ca08fc0231c8d047601194f08233008c63041138046317a088c02311fd04360118a048217008c6d541098046375a082c0231a0d040e0118d1c8203008c6c740ff80462aa207cc023162903d60118b1e81e7008c59140ef80462afa076c02319c103a60118d0081cf008c5ee40e380462fca06fc02318a103760118c5881a7008c61840cb8046319a064c0231bc1031e0118d0c818b008c6ed40c38046378a060c0231a2d02ee0118dc2816f008c66940b1804634ba057c023199102b60118c148157008c58440a980462bea053c0231705028e0118b248143008c5dc409f8046315a04dc02317a5025e0118b3e8127008c5ac408f80462e5a046c02316e1022e0118b1c80e3008c574406d80462f1a032c023162d018e01180071b39017e023842080b3008c5f5405185161c7437d81790665008e0008022808f0ea4035403b898a01aa01ac44f00d500ce00182a7217201b4adc402d80b201aa015c169066d008e011806b005616842cf802d028900ae011803300a2052433b869f0fda)) (q (ReplayFast.packedGroup 5 0xb2c1558aa1247e015409d40058026008400f8021003a014c001801304ba0b540b78e4902d60c6400282cb058e4f7c33582ab247e142c200906f1f0600c430240218042000c18c93df10b612145de8147179500865b38b6909862d9200fcb6916ce4b4c5b9401d800605340d8401b800600141b8401381f60016003801d000a524c0b04005800e004c00e800121720584012800502da1aa2002d0b9021e007c00e8003000200140108023004e006c7a280831e95009e7d080831f35008e85c810f003a000c00080051caa006c71e4021a172043c0018001000a008401181551c9e006c71b4023a172043c00f800300020014726801b1c69008685c810f003e000c000800500fe02047ca8f3f00370b5400d401f800e00744b48007054e0b1485c804f003a000c00080051c8a007c34583cf2a52033c0a792c50961007e91980e10256530c066869d0ea1007615382c503c2079400e90b90002000c00f8043004e00840a8810f000a1b44011801b029e087c88f802b1aaa17f200ec007217a0072013c001004b43ec85c4021800e008485c80010006007c02182a7058a013c08780050046412488f80b9017a3554352800700060004346868b003614841e7885b0bfa120c0a981251fad008e00390b91c8a007415382c50002000c00f86d1029e070c17080212b720c649f580f108ea00b491990750d1a0f3a010c2a700dd007e308801d800200ca00dc00116e62d9c5b490bf16c9005600480068027001c004845e80231a0406a8626800f00540ac8011014e001c1a480fe800f039c339806300361f343ed801d00020ae4003861b0026086400f80a3013a008c34190c9069a04040128453267a12e200fc015003a004c017867300c6006c35b873701ee0a7c00f40138ce6018c00d86b70e6e1b143e387cd10161f6c00e8001000e016406080ff0042047c00981d50582045c0364021803a0ae4051810d003f0b040ea8012803b006c00e86730572018c03980dd00be4ad4013401b803a1aac065801b0d5a016432b86550d561acc15c8015005e030c051801303aa0b0439a8795028e11ea00ec06d0022029c113801d0572017c01f401d88da018c07384c302ce162407f401b8d5602ea008c33b0ce6018c357801100021f34405800701862efc063868306b24b2c035401181c60044357867300c60cec3fc913b0f9a202c1508311003a037c00080b123e2006c02c401d8002004400e833b062219cc031802100e201643418359009100763398063000e000400e80590bd6590c046401d85421abc03181170676046a008c67300c60cec35780070ff61e543fc913b0f9a202c0088029003a) (q (ReplayFast.packedGroup 4 0x2605f8b64800b000c00c8007001e001433990bd00122f2c5e68a9f17aa0d2400a80a5012a036418e85e1175d0026003800f00161304009800917822f2403b801c8013001c009800f000a002c260801b25ae501c004801115562a8c06b80a48037001c009800b0982006c00ec0090149006e3a187ad01b214aa00bc7991b9214440334013800e005c344800f001613045eb8013177e2f7c0a4846d08f61e346e487990926002416993fd0149005e07580070036003c002800b098200045b28b7316d62a4c00b85110292429ca03401b800e42f404840138b1a0012008c005014a03642c64005800e000c5a88b4b006a00445a68005169e002c2608009285e02940288b528023000cad7400d80060062002c0070006003403a40038002001c001801d00d1000e00d800303320012007d42f000d0016001814b23f6576a001c00500061b4403e4005803e004c0018005001e0c645d7908d006a3cba007c013000600740028f1d003e008485c8ef30022014c5cc8b73170a2f545e482d7098611b4798816f1c6200e407e83390a26143c007838301661d6c12a87b3121e015a010c01f000a004c00e8053000605ac18c804327be3ccc01083ab17a90086288837d1779007e002801d00a6000c5e58bbf003e05ac01d8042803f004c85c82c71de6) (ReplayFast.packedGroup 3 0x2a000c002845f0001001605280d9000a0482000c00300160024003800d217a0014005800100060bd45ad8355169e00ec0b181208003000c0008b43001e002c1a080050ce2000c09e8121028e1aac00092ff0bc22d8a007c01d000d0026000800880170014003800f001a00445c584ef171a11b426080150006004c00580170279002e002800119be002c6ab4017800a000400580d719b9004e0028003024100460039069000a004400a800100062e445af813d014a012c2f78f9d20360b541688f491fce06948ba4011800a000c5c581470241002e00b8511042d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33048 : (runProg 6 (evenMask 217) (s33048,get4 s33048 0) p33048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 36] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h80 h84 h94 h100 h109 h114 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2380 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2384 109) 110) 126)
  have good : Claims4 f s33048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,Z7823,(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R Z4730 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1893 u45 45),(R Z5201 u112 112),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2852,Z6633,Z2852,Z2852⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4139 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1207 u20 20),(R Z4885 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2189,Z5337,Z2189,Z2189⟩,⟨(R u57 Z3030 57),Z6865,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4310 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1406 28),(R (R Z4980 u78 78) u102 102),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u110 (R u109 Z2328 109) 110),(R Z5471 u106 106),(R u110 (R u109 Z2328 109) 110),(R u110 (R u109 Z2328 109) 110)⟩,⟨Z3451,Z7124,Z3451,Z3451⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4520 u102 102),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u28 Z1617 28),(R (R Z5112 u20 20) u84 84),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2652,(R Z5702 u100 100),Z2652,Z2652⟩,⟨Z3675,Z7584,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4014,Z7848,(R u65 Z25 65)⟩,⟨Z1073,(R (R (R Z4758 u20 20) u84 84) u106 106),Z1073,Z1073⟩,⟨(R Z1950 u46 46),Z5232,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2884,Z6725,Z2884,Z2884⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4182 u20 20) u84 84),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,(R Z5361 u100 100),Z2223,Z2223⟩,⟨Z3105,Z6888,Z3105,Z3105⟩⟩,⟨⟨(R Z490 u106 106),Z4355,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1470,(R Z5049 u78 78),Z1470,Z1470⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z5523 u100 100),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3524,Z7223,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z745 71),(R Z4570 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2683,(R Z5750 u102 102),Z2683,Z2683⟩,⟨Z3729,Z7625,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4071 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),(R Z4792 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),(R (R Z5257 u100 100) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2929 u128 128),Z6767,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4219,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1313,(R (R Z4936 u78 78) u127 127),Z1313,Z1313⟩,⟨Z2242,(R Z5411 u127 127),Z2242,Z2242⟩,⟨(R Z3235 u64 64),Z6909,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z538,Z4408,Z538,Z538⟩,⟨(R u62 Z1513 62),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u121 Z2551 121),(R Z5604 u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3586,Z7274,Z3586,Z3586⟩⟩,⟨⟨(R u65 Z840 65),Z4607,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1802,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1802,Z1802⟩,⟨Z2741,(R (R Z5787 u106 106) u127 127),Z2741,Z2741⟩,⟨Z3800,Z7701,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4112 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R Z4840 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5309 u127 127),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u121 Z2955 121),Z6834,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4271 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,(R Z4957 u78 78),Z1384,Z1384⟩,⟨Z2258,Z5441,Z2258,Z2258⟩,⟨Z3382,Z6990,Z3382,Z3382⟩⟩,⟨⟨Z576,(R (R Z4475 u100 100) u106 106),Z576,Z576⟩,⟨Z1578,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1578,Z1578⟩,⟨Z2629,(R (R (R Z5665 u100 100) u106 106) u112 112),Z2629,Z2629⟩,⟨Z3633,Z7384,Z3633,Z3633⟩⟩,⟨⟨(R u114 Z899 114),(R Z4666 u112 112),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1826,(R (R Z5183 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u62 Z2786 62),(R Z5850 u112 112),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3831,Z7780,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,Z7828,(R u1 Z12 1)⟩,⟨Z1023,(R Z4734 u78 78),Z1023,Z1023⟩,⟨Z1909,(R Z5207 u127 127),Z1909,Z1909⟩,⟨Z2858,Z6685,Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4147 u20 20) u84 84) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1217,Z4898,Z1217,Z1217⟩,⟨Z2200,(R Z5341 u102 102),Z2200,Z2200⟩,⟨(R u57 Z3034 57),Z6869,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4319,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z4989 u78 78),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R u109 Z2339 109),(R Z5480 u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3456,Z7155,Z3456,Z3456⟩⟩,⟨⟨Z705,(R Z4539 u102 102),Z705,Z705⟩,⟨Z1659,(R (R (R Z5116 u20 20) u84 84) u102 102),Z1659,Z1659⟩,⟨Z2658,(R (R Z5706 u100 100) u127 127),Z2658,Z2658⟩,⟨Z3691,Z7602,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4038,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R (R Z4765 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z5236 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2897,Z6743,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2228,(R Z5369 u102 102),Z2228,Z2228⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6893,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z500,Z4362,Z500,Z500⟩,⟨Z1484,(R (R Z5058 u20 20) u84 84),Z1484,Z1484⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z5531 u100 100) u127 127),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3546,Z7234,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z751 71),(R Z4580 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1723,Z1723⟩,⟨(R (R Z2692 u20 20) u50 50),(R Z5758 u106 106),(R (R Z2692 u20 20) u50 50),(R (R Z2692 u20 20) u50 50)⟩,⟨Z3756,Z7631,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4079 u78 78) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4809,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),(R Z5266 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2936 57),Z6809,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4244,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z4940 u78 78) u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2246,(R Z5417 u127 127),Z2246,Z2246⟩,⟨Z3326,Z6928,Z3326,Z3326⟩⟩,⟨⟨Z544,(R Z4419 u127 127),Z544,Z544⟩,⟨(R u62 Z1519 62),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u114 Z2602 114),(R Z5615 u106 106),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3595,Z7283,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z849 65),Z4612,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u100 100),(R (R (R (R Z5156 u20 20) u84 84) u106 106) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2757,(R Z5799 u112 112),Z2757,Z2757⟩,⟨Z3808,Z7713,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4119 u78 78) u127 127),Z156,Z156⟩,⟨(R u71 Z1167 71),(R Z4846 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5315 u100 100),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u121 Z2962 121),Z6851,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4278,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1388 u92 92),(R Z4964 u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2262,(R Z5450 u100 100),Z2262,Z2262⟩,⟨Z3388,Z7017,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z4486 u100 100) u112 112),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1582,(R (R (R Z5095 u20 20) u84 84) u112 112),Z1582,Z1582⟩,⟨Z2635,(R (R (R Z5671 u100 100) u106 106) u127 127),Z2635,Z2635⟩,⟨Z3645,Z7507,Z3645,Z3645⟩⟩,⟨⟨(R u114 Z910 114),Z4696,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1830,(R (R Z5187 u20 20) u84 84),Z1830,Z1830⟩,⟨Z2826,(R Z5867 u127 127),Z2826,Z2826⟩,⟨Z3858,Z7792,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,Z7833,(R u1 Z16 1)⟩,⟨Z1046,(R Z4749 u78 78),Z1046,Z1046⟩,⟨Z1925,Z5217,Z1925,Z1925⟩,⟨(R Z2873 u127 127),Z6714,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z247,(R (R (R Z4163 u20 20) u84 84) u112 112),Z247,Z247⟩,⟨Z1228,(R (R (R Z4905 u20 20) u78 78) u84 84),Z1228,Z1228⟩,⟨Z2212,Z5348,Z2212,Z2212⟩,⟨(R u121 Z3058 121),Z6877,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z452,(R Z4328 u102 102),Z452,Z452⟩,⟨Z1447,(R (R Z5000 u78 78) u100 100),Z1447,Z1447⟩,⟨Z2407,(R Z5502 u127 127),Z2407,Z2407⟩,⟨Z3500,Z7168,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z4547 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),(R (R Z5122 u20 20) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2662,(R Z5721 u102 102),Z2662,Z2662⟩,⟨Z3710,Z7607,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4051 u20 20) u78 78) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1083,Z4769,Z1083,Z1083⟩,⟨(R u7 Z1993 7),Z5245,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2904 u64 64),Z6755,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4195,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R Z4923 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2234,(R (R Z5375 u106 106) u112 112),Z2234,Z2234⟩,⟨(R u62 Z3181 62),Z6897,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z517,Z4371,Z517,Z517⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5062 u20 20) u84 84) u102 102),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R (R Z5550 u106 106) u127 127),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3563,Z7261,Z3563,Z3563⟩⟩,⟨⟨(R (R u80 (R Z807 u78 78) 80) u112 112),(R (R Z4586 u106 106) u127 127),(R (R u80 (R Z807 u78 78) 80) u112 112),(R (R u80 (R Z807 u78 78) 80) u112 112)⟩,⟨Z1765,(R (R (R (R Z5141 u20 20) u84 84) u102 102) u112 112),Z1765,Z1765⟩,⟨(R u114 Z2703 114),(R (R Z5772 u106 106) u112 112),(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3761,Z7659,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4087 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z4822,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,(R Z5275 u106 106),Z2042,Z2042⟩,⟨(R u57 Z2940 57),Z6814,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4255,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1346 28),(R Z4948 u78 78),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2250,Z5427,Z2250,Z2250⟩,⟨Z3341,Z6957,Z3341,Z3341⟩⟩,⟨⟨(R u28 Z549 28),(R Z4431 u106 106),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1556,(R (R (R Z5081 u20 20) u84 84) u112 112),Z1556,Z1556⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z5636 u112 112),(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3610,Z7288,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z856 65),(R Z4619 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,(R (R Z5162 u20 20) u84 84),Z1817,Z1817⟩,⟨(R (R Z2766 u118 118) u125 125),Z5811,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3822,Z7728,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4126 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1174 71),(R Z4856 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),(R Z5320 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6856,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4294,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1392 u92 92),(R (R Z4969 u78 78) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z5459 u102 102),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3427,Z7041,Z3427,Z3427⟩⟩,⟨⟨(R Z596 u92 92),(R Z4499 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1601 u127 127),(R (R Z5100 u20 20) u84 84),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2643,(R (R Z5679 u100 100) u127 127),Z2643,Z2643⟩,⟨Z3653,Z7518,Z3653,Z3653⟩⟩,⟨⟨(R Z938 u20 20),Z4711,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1834,(R (R (R Z5191 u20 20) u84 84) u127 127),Z1834,Z1834⟩,⟨Z2833,(R Z5871 u127 127),Z2833,Z2833⟩,⟨Z3862,Z7799,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3978 u20 20) u84 84),Z7844,(R u65 Z20 65)⟩,⟨Z1058,(R (R Z4754 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1937,(R Z5223 u100 100),Z1937,Z1937⟩,⟨(R Z2877 u127 127),Z6719,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z285,(R (R Z4172 u20 20) u84 84),Z285,Z285⟩,⟨(R Z1233 u84 84),(R (R (R (R Z4909 u20 20) u78 78) u84 84) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2219,(R Z5354 u100 100),Z2219,Z2219⟩,⟨Z3071,Z6881,Z3071,Z3071⟩⟩,⟨⟨Z469,Z4336,Z469,Z469⟩,⟨Z1459,(R (R Z5022 u78 78) u112 112),Z1459,Z1459⟩,⟨Z2420,(R Z5509 u100 100),Z2420,Z2420⟩,⟨Z3506,Z7203,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4555 u106 106),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1694 65),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,(R (R Z5746 u102 102) u127 127),Z2666,Z2666⟩,⟨Z3716,Z7615,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4060 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,(R Z4787 u100 100),Z1101,Z1101⟩,⟨(R u71 Z2007 71),(R (R Z5251 u100 100) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2923,Z6760,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z320 71),(R Z4208 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1288,(R Z4932 u78 78),Z1288,Z1288⟩,⟨Z2238,Z5385,Z2238,Z2238⟩,⟨Z3231,Z6903,Z3231,Z3231⟩⟩,⟨⟨Z523,(R Z4384 u106 106),Z523,Z523⟩,⟨(R u62 Z1504 62),(R (R Z5068 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2544 121),(R (R Z5591 u100 100) u112 112),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3581,Z7266,Z3581,Z3581⟩⟩,⟨⟨Z811,(R Z4595 u112 112),Z811,Z811⟩,⟨Z1788,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1788,Z1788⟩,⟨Z2729,(R (R Z5782 u106 106) u127 127),Z2729,Z2729⟩,⟨Z3784,Z7678,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4102 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4831 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,(R Z5296 u112 112),Z2052,Z2052⟩,⟨(R u57 Z2945 57),Z6821,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4263,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z4952 u78 78),Z1358,Z1358⟩,⟨Z2254,(R Z5433 u106 106),Z2254,Z2254⟩,⟨Z3355,Z6978,Z3355,Z3355⟩⟩,⟨⟨(R u28 Z560 28),Z4455,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1566,(R (R Z5086 u20 20) u84 84),Z1566,Z1566⟩,⟨Z2619,(R Z5652 u127 127),Z2619,Z2619⟩,⟨Z3615,Z7330,Z3615,Z3615⟩⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z4659 u112 112),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1822,(R (R (R Z5174 u20 20) u84 84) u112 112),Z1822,Z1822⟩,⟨(R Z2771 u125 125),(R Z5815 u127 127),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3826,Z7772,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4131 u20 20) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1203 u20 20),(R Z4864 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2157 u46 46),(R Z5328 u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3020 57),Z6860,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4304,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1398 28),(R Z4976 u78 78),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R Z5464 u106 106),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨Z3443,Z7049,Z3443,Z3443⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4512 u100 100) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1605 u127 127),(R (R (R Z5105 u20 20) u84 84) u106 106),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2647,(R (R (R Z5692 u100 100) u112 112) u127 127),Z2647,Z2647⟩,⟨Z3665,Z7557,Z3665,Z3665⟩⟩,⟨⟨Z943,(R Z4719 u127 127),Z943,Z943⟩,⟨Z1838,(R Z5196 u100 100),Z1838,Z1838⟩,⟨Z2848,Z6053,Z2848,Z2848⟩,⟨Z3873,Z7808,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,Z7824,(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z4731 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,Z5204,Z1894,Z1894⟩,⟨Z2854,Z6653,Z2854,Z2854⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4140 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1208 u20 20),(R Z4886 u112 112),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2194,Z5338,Z2194,Z2194⟩,⟨(R u57 Z3031 57),Z6866,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4311 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1407 28),(R (R Z4981 u78 78) u106 106),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u110 (R u109 Z2330 109) 110),(R (R Z5472 u106 106) u127 127),(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,⟨Z3452,Z7146,Z3452,Z3452⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4527 u102 102) u112 112),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5113 u20 20) u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2655,(R Z5703 u100 100),Z2655,Z2655⟩,⟨Z3677,Z7597,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4022 u112 112),Z7851,(R u65 Z26 65)⟩,⟨Z1074,(R (R (R Z4761 u20 20) u84 84) u112 112),Z1074,Z1074⟩,⟨Z1977,Z5233,Z1977,Z1977⟩,⟨Z2885,Z6726,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4183 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z4916 u20 20) u78 78) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,(R (R Z5362 u100 100) u127 127),Z2224,Z2224⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6889,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4356,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1471,(R Z5054 u78 78),Z1471,Z1471⟩,⟨Z2459,(R (R Z5525 u100 100) u112 112),Z2459,Z2459⟩,⟨Z3525,Z7224,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z746 71),(R Z4572 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2689 u20 20) u50 50),(R (R Z5754 u106 106) u112 112),(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩,⟨Z3732,Z7627,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4074 u78 78) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4797,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),(R (R Z5258 u102 102) u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6774,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4220,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1322,(R Z4937 u78 78),Z1322,Z1322⟩,⟨Z2243,Z5413,Z2243,Z2243⟩,⟨Z3318,Z6911,Z3318,Z3318⟩⟩,⟨⟨Z540,Z4411,Z540,Z540⟩,⟨(R u62 Z1515 62),(R (R Z5073 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u114 Z2589 114),(R Z5605 u102 102),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3589,Z7275,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),Z4608,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,(R (R (R Z5153 u20 20) u84 84) u106 106),Z1803,Z1803⟩,⟨Z2743,(R (R Z5788 u106 106) u127 127),Z2743,Z2743⟩,⟨Z3801,Z7705,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4115 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z4842 u100 100) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5310,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z2956 121),Z6835,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4272 u102 102),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1385,(R (R Z4959 u78 78) u112 112),Z1385,Z1385⟩,⟨Z2259,(R (R Z5444 u100 100) u106 106),Z2259,Z2259⟩,⟨Z3384,Z7005,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z4476 u100 100) u106 106),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1579,(R (R (R Z5091 u20 20) u84 84) u102 102),Z1579,Z1579⟩,⟨Z2632,(R (R Z5668 u100 100) u106 106),Z2632,Z2632⟩,⟨Z3635,Z7388,Z3635,Z3635⟩⟩,⟨⟨Z907,(R Z4668 u112 112),Z907,Z907⟩,⟨Z1827,(R (R Z5184 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u62 Z2787 62),(R (R Z5852 u112 112) u127 127),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3833,Z7781,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,Z7829,(R u1 Z13 1)⟩,⟨Z1032,(R Z4736 u78 78),Z1032,Z1032⟩,⟨(R u109 Z1911 109),Z5209,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2863,Z6695,Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z4899,Z1222,Z1222⟩,⟨Z2206,(R Z5342 u106 106),Z2206,Z2206⟩,⟨(R u121 Z3046 121),Z6870,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4320,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1417 28),(R (R Z4990 u78 78) u127 127),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5490 u112 112),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3458,Z7158,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z716 7),(R Z4540 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R (R Z5707 u100 100) u127 127),Z2659,Z2659⟩,⟨Z3696,Z7603,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4039,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1078,(R (R Z4766 u20 20) u84 84),Z1078,Z1078⟩,⟨(R u7 Z1987 7),(R Z5237 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2899 u64 64),Z6744,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4188 u20 20) u84 84) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z5370 u102 102),Z2230,Z2230⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6894,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z503,Z4364,Z503,Z503⟩,⟨Z1485,(R (R Z5059 u20 20) u84 84),Z1485,Z1485⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5544 u106 106) u112 112),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3547,Z7244,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z790 80),(R Z4582 u106 106),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R Z1735 u50 50),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2693 114),(R Z5759 u106 106),(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3758,Z7639,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4080 u78 78) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,Z4811,Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R (R Z5270 u106 106) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2937 57),Z6810,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4247,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z4942 u78 78) u106 106),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2247,Z5418,Z2247,Z2247⟩,⟨Z3328,Z6947,Z3328,Z3328⟩⟩,⟨⟨Z545,(R Z4420 u127 127),Z545,Z545⟩,⟨(R u62 Z1520 62),(R (R (R Z5077 u20 20) u84 84) u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R Z5616 u106 106) u127 127),(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3596,Z7285,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z851 65),Z4614,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),(R (R (R Z5158 u20 20) u84 84) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2758,(R Z5800 u112 112),Z2758,Z2758⟩,⟨Z3809,Z7714,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4120 u78 78) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1169 71),(R Z4847 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z5316 u102 102),Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6852,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4279,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1389 u92 92),(R (R Z4965 u78 78) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2264,(R Z5452 u100 100),Z2264,Z2264⟩,⟨Z3390,Z7027,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z585 80),(R (R Z4487 u100 100) u112 112),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1584,(R (R Z5097 u20 20) u84 84),Z1584,Z1584⟩,⟨Z2637,(R (R Z5673 u100 100) u112 112),Z2637,Z2637⟩,⟨Z3647,Z7508,Z3647,Z3647⟩⟩,⟨⟨(R Z911 u84 84),Z4702,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1831,(R (R Z5188 u20 20) u84 84),Z1831,Z1831⟩,⟨Z2827,(R Z5868 u127 127),Z2827,Z2827⟩,⟨Z3859,Z7793,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,Z7835,(R u1 Z17 1)⟩,⟨Z1049,(R (R Z4751 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1927,Z5219,Z1927,Z1927⟩,⟨Z2874,Z6715,Z2874,Z2874⟩⟩,⟨⟨Z262,(R (R (R Z4164 u20 20) u84 84) u112 112),Z262,Z262⟩,⟨(R Z1229 u84 84),(R (R (R Z4906 u20 20) u78 78) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2213,Z5350,Z2213,Z2213⟩,⟨(R u121 Z3059 121),Z6878,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z453,(R Z4330 u106 106),Z453,Z453⟩,⟨Z1450,(R (R (R Z5001 u78 78) u100 100) u127 127),Z1450,Z1450⟩,⟨Z2408,Z5503,Z2408,Z2408⟩,⟨Z3501,Z7175,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4551 u102 102) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),(R (R Z5123 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2663,(R (R Z5724 u102 102) u127 127),Z2663,Z2663⟩,⟨Z3712,Z7608,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4052 u20 20) u78 78) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z4774 u106 106),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z5246 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2910,Z6756,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z317 7),Z4196,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R Z4924 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R Z5377 u106 106),Z2235,Z2235⟩,⟨(R u62 Z3183 62),Z6898,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z518,(R Z4376 u100 100),Z518,Z518⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z5583 u127 127),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3566,Z7262,Z3566,Z3566⟩⟩,⟨⟨(R (R u80 (R Z808 u78 78) 80) u112 112),(R (R Z4587 u106 106) u127 127),(R (R u80 (R Z808 u78 78) 80) u112 112),(R (R u80 (R Z808 u78 78) 80) u112 112)⟩,⟨Z1773,(R (R (R Z5143 u20 20) u84 84) u102 102),Z1773,Z1773⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R (R Z5773 u106 106) u112 112) u127 127),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3762,Z7660,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4088 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z4824,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,Z5281,Z2044,Z2044⟩,⟨(R u57 Z2941 57),Z6815,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4256,Z334,Z334⟩,⟨(R u28 Z1347 28),(R Z4949 u78 78),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2251,Z5429,Z2251,Z2251⟩,⟨Z3351,Z6974,Z3351,Z3351⟩⟩,⟨⟨(R u28 Z554 28),Z4435,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1557,(R (R Z5083 u20 20) u84 84),Z1557,Z1557⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z5647,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3611,Z7289,Z3611,Z3611⟩⟩,⟨⟨Z859,(R Z4620 u127 127),Z859,Z859⟩,⟨Z1819,(R (R Z5163 u20 20) u84 84),Z1819,Z1819⟩,⟨(R (R Z2767 u118 118) u125 125),Z5812,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3823,Z7729,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4127 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1175 71),(R Z4857 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z5322,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6857,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4296,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,(R (R Z4972 u78 78) u112 112),Z1393,Z1393⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R Z5460 u102 102),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨Z3428,Z7044,Z3428,Z3428⟩⟩,⟨⟨Z599,(R Z4500 u100 100),Z599,Z599⟩,⟨(R Z1602 u127 127),(R (R (R Z5101 u20 20) u84 84) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2644,(R (R Z5689 u100 100) u112 112),Z2644,Z2644⟩,⟨Z3656,Z7520,Z3656,Z3656⟩⟩,⟨⟨(R Z940 u20 20),Z4712,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1835,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1835,Z1835⟩,⟨Z2834,(R Z5872 u127 127),Z2834,Z2834⟩,⟨Z3863,Z7801,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3983,Z7845,(R u65 Z21 65)⟩,⟨Z1064,(R (R Z4755 u20 20) u84 84),Z1064,Z1064⟩,⟨(R Z1945 u46 46),(R Z5225 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2878,Z6720,Z2878,Z2878⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4176 u20 20) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1234 u84 84),(R (R (R (R Z4910 u20 20) u78 78) u84 84) u102 102),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2220,(R (R Z5356 u100 100) u112 112),Z2220,Z2220⟩,⟨(R u28 Z3080 28),Z6884,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z480,(R Z4342 u112 112),Z480,Z480⟩,⟨Z1461,(R Z5024 u78 78),Z1461,Z1461⟩,⟨Z2426,(R Z5511 u106 106),Z2426,Z2426⟩,⟨Z3517,Z7204,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4556 u106 106),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5127 u20 20) u84 84) u100 100) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2671,(R Z5747 u102 102),Z2671,Z2671⟩,⟨Z3718,Z7616,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4064 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,(R Z4788 u102 102),Z1102,Z1102⟩,⟨(R u71 Z2010 71),(R Z5254 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6761,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4212 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1291 28),(R Z4933 u78 78),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2239,(R Z5401 u112 112),Z2239,Z2239⟩,⟨(R Z3232 u64 64),Z6905,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z525,Z4387,Z525,Z525⟩,⟨(R u62 Z1507 62),(R (R Z5069 u20 20) u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 Z2547 121),(R Z5596 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3582,Z7267,Z3582,Z3582⟩⟩,⟨⟨(R u1 Z814 1),(R Z4596 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R (R (R (R Z5147 u20 20) u84 84) u102 102) u127 127),Z1789,Z1789⟩,⟨Z2735,(R Z5783 u106 106),Z2735,Z2735⟩,⟨Z3789,Z7680,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4104 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z4837 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,(R Z5306 u127 127),Z2053,Z2053⟩,⟨(R u57 Z2946 57),Z6824,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4266 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,(R Z4953 u78 78),Z1378,Z1378⟩,⟨Z2255,(R Z5436 u112 112),Z2255,Z2255⟩,⟨Z3357,Z6980,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z562 28),Z4459,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1569,(R (R (R Z5087 u20 20) u84 84) u127 127),Z1569,Z1569⟩,⟨Z2620,(R (R Z5659 u100 100) u102 102),Z2620,Z2620⟩,⟨Z3618,Z7339,Z3618,Z3618⟩⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R Z4660 u112 112),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1823,(R (R (R Z5175 u20 20) u84 84) u112 112),Z1823,Z1823⟩,⟨(R u62 Z2774 62),(R Z5816 u127 127),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3827,Z7774,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4132 u20 20) u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1204 u20 20),(R Z4866 u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2159 u46 46),(R Z5333 u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3021 57),Z6861,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4306,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1400 28),(R Z4977 u78 78),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u110 (R u109 Z2323 109) 110),(R (R Z5466 u106 106) u112 112),(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,⟨Z3445,Z7050,Z3445,Z3445⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4515 u102 102) u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1606,(R (R (R Z5108 u20 20) u84 84) u112 112),Z1606,Z1606⟩,⟨Z2648,(R Z5698 u100 100),Z2648,Z2648⟩,⟨Z3670,Z7562,Z3670,Z3670⟩⟩,⟨⟨Z958,(R Z4720 u127 127),Z958,Z958⟩,⟨Z1839,(R Z5197 u102 102),Z1839,Z1839⟩,⟨Z2849,Z6147,Z2849,Z2849⟩,⟨Z3874,Z7810,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,Z7825,(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R Z4732 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1897 u45 45),Z5205,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2855,Z6677,Z2855,Z2855⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,(R Z4887 u112 112),Z1210,Z1210⟩,⟨Z2196,(R Z5339 u127 127),Z2196,Z2196⟩,⟨(R u57 Z3032 57),Z6867,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4312 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1410 28),(R Z4986 u78 78),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u109 Z2334 109),(R Z5474 u112 112),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3454,Z7147,Z3454,Z3454⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4528 u102 102) u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u80 Z1640 80),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2656,(R (R Z5704 u100 100) u127 127),Z2656,Z2656⟩,⟨Z3689,Z7598,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4023 u112 112),Z7852,(R u65 Z27 65)⟩,⟨Z1075,(R (R Z4763 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u7 Z1981 7),(R Z5234 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,Z6727,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4184 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z4917 u20 20) u78 78) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2225,(R (R Z5363 u102 102) u106 106),Z2225,Z2225⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6890,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4358,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1472,(R (R Z5056 u78 78) u127 127),Z1472,Z1472⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5528 u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3531,Z7226,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),(R Z4575 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R (R (R Z5134 u20 20) u84 84) u100 100),Z1706,Z1706⟩,⟨(R (R Z2690 u20 20) u50 50),(R Z5756 u106 106),(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩,⟨Z3754,Z7628,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4075 u78 78) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4798 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),(R Z5264 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2933 57),Z6794,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4228 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z4938 u78 78),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2244,(R Z5414 u127 127),Z2244,Z2244⟩,⟨Z3321,Z6912,Z3321,Z3321⟩⟩,⟨⟨Z541,Z4415,Z541,Z541⟩,⟨(R u62 Z1516 62),(R (R Z5074 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u114 Z2590 114),(R Z5606 u102 102),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3591,Z7276,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z845 65),Z4610,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R (R (R Z5154 u20 20) u84 84) u106 106),Z1805,Z1805⟩,⟨Z2744,(R Z5797 u112 112),Z2744,Z2744⟩,⟨Z3803,Z7707,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4116 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4844 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5311 u127 127),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u121 Z2957 121),Z6848,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4275 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,(R Z4961 u78 78),Z1386,Z1386⟩,⟨Z2260,(R Z5445 u100 100),Z2260,Z2260⟩,⟨Z3385,Z7011,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z579 80),(R Z4478 u100 100),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1580,(R (R (R Z5092 u20 20) u84 84) u106 106),Z1580,Z1580⟩,⟨Z2633,(R (R Z5669 u100 100) u106 106),Z2633,Z2633⟩,⟨Z3642,Z7393,Z3642,Z3642⟩⟩,⟨⟨(R u114 Z908 114),(R (R Z4671 u112 112) u127 127),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1828,(R (R Z5185 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u62 Z2792 62),Z5864,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3839,Z7783,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,Z7830,(R u1 Z14 1)⟩,⟨Z1038,(R (R Z4740 u78 78) u102 102),Z1038,Z1038⟩,⟨(R u109 Z1914 109),(R Z5210 u100 100),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2864,Z6705,Z2864,Z2864⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4154 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,(R Z4903 u127 127),Z1223,Z1223⟩,⟨Z2207,(R Z5345 u112 112),Z2207,Z2207⟩,⟨(R u121 Z3047 121),Z6874,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z436,(R Z4322 u100 100),Z436,Z436⟩,⟨(R u28 (R Z1419 u20 20) 28),(R (R Z4998 u78 78) u100 100),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2401,(R Z5492 u112 112),Z2401,Z2401⟩,⟨Z3489,Z7163,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z719 7),(R Z4543 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R (R Z5118 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2660,(R (R Z5713 u102 102) u106 106),Z2660,Z2660⟩,⟨Z3707,Z7604,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R (R (R Z4767 u20 20) u84 84) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z5240 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2900 u64 64),Z6751,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4191,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),(R Z4921 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2232,(R Z5371 u102 102),Z2232,Z2232⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6895,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z514,(R Z4366 u127 127),Z514,Z514⟩,⟨Z1487,(R (R Z5060 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2507,(R Z5547 u106 106),Z2507,Z2507⟩,⟨Z3550,Z7258,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z801 80),(R Z4583 u106 106),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1736 u50 50),(R (R (R (R Z5138 u20 20) u84 84) u102 102) u106 106),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2694 114),(R (R Z5770 u106 106) u112 112),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3759,Z7641,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4083 u78 78) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z4812 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z5273 u106 106),Z2030,Z2030⟩,⟨(R u57 Z2938 57),Z6811,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4248,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R (R Z4945 u78 78) u112 112),Z1341,Z1341⟩,⟨Z2248,(R Z5419 u100 100),Z2248,Z2248⟩,⟨Z3335,Z6954,Z3335,Z3335⟩⟩,⟨⟨Z546,(R Z4423 u100 100),Z546,Z546⟩,⟨Z1553,(R (R (R Z5078 u20 20) u84 84) u106 106),Z1553,Z1553⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),(R Z5618 u112 112),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3606,Z7286,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z853 65),Z4616,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u100 100),(R (R Z5160 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2761,Z5808,Z2761,Z2761⟩,⟨Z3818,Z7723,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4123 u20 20) u84 84),Z163,Z163⟩,⟨(R u71 Z1171 71),(R (R Z4848 u100 100) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R Z5317 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6854,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4280,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1390 u92 92),(R Z4966 u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2267,(R (R Z5453 u100 100) u127 127),Z2267,Z2267⟩,⟨Z3422,Z7029,Z3422,Z3422⟩⟩,⟨⟨Z587,(R (R Z4488 u100 100) u112 112),Z587,Z587⟩,⟨Z1585,(R (R Z5098 u20 20) u84 84),Z1585,Z1585⟩,⟨Z2638,(R Z5676 u100 100),Z2638,Z2638⟩,⟨Z3649,Z7510,Z3649,Z3649⟩⟩,⟨⟨Z917,Z4704,Z917,Z917⟩,⟨Z1832,(R (R (R Z5189 u20 20) u84 84) u127 127),Z1832,Z1832⟩,⟨Z2828,Z5869,Z2828,Z2828⟩,⟨Z3860,Z7796,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3927 u100 100),Z7838,(R u1 Z18 1)⟩,⟨Z1053,(R (R Z4752 u20 20) u84 84),Z1053,Z1053⟩,⟨Z1928,Z5220,Z1928,Z1928⟩,⟨(R Z2875 u127 127),Z6717,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z267,(R (R Z4170 u20 20) u84 84),Z267,Z267⟩,⟨(R Z1230 u84 84),(R (R (R Z4907 u20 20) u78 78) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2214,(R Z5351 u127 127),Z2214,Z2214⟩,⟨(R u121 Z3060 121),Z6879,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z456,(R Z4332 u106 106),Z456,Z456⟩,⟨Z1455,(R (R Z5010 u78 78) u102 102),Z1455,Z1455⟩,⟨Z2411,(R Z5505 u127 127),Z2411,Z2411⟩,⟨Z3503,Z7179,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4552 u102 102) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R (R Z5124 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2664,(R (R Z5734 u102 102) u112 112),Z2664,Z2664⟩,⟨Z3713,Z7613,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,(R Z4056 u78 78),Z35,Z35⟩,⟨Z1098,Z4780,Z1098,Z1098⟩,⟨(R u7 Z1996 7),(R (R Z5247 u100 100) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2911,Z6757,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z318 71),Z4199,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R (R Z4925 u78 78) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,(R Z5380 u106 106),Z2236,Z2236⟩,⟨(R u62 Z3192 62),Z6899,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z519,(R Z4379 u102 102),Z519,Z519⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5064 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z5586 u127 127),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3569,Z7264,Z3569,Z3569⟩⟩,⟨⟨(R (R u80 Z809 80) u112 112),(R (R Z4588 u106 106) u127 127),(R (R u80 Z809 80) u112 112),(R (R u80 Z809 80) u112 112)⟩,⟨Z1779,(R (R (R Z5144 u20 20) u84 84) u102 102),Z1779,Z1779⟩,⟨Z2719,(R Z5780 u106 106),Z2719,Z2719⟩,⟨Z3763,Z7662,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4095 u78 78) u112 112),Z87,Z87⟩,⟨(R u7 Z1141 7),(R Z4827 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,Z5282,Z2047,Z2047⟩,⟨(R u57 Z2943 57),Z6816,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4259,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1349 28),(R Z4950 u78 78),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2252,(R Z5431 u100 100),Z2252,Z2252⟩,⟨Z3352,Z6976,Z3352,Z3352⟩⟩,⟨⟨Z555,(R Z4441 u112 112),Z555,Z555⟩,⟨Z1560,(R (R Z5084 u20 20) u84 84),Z1560,Z1560⟩,⟨Z2613,Z5648,Z2613,Z2613⟩,⟨Z3613,Z7290,Z3613,Z3613⟩⟩,⟨⟨Z864,(R Z4654 u112 112),Z864,Z864⟩,⟨Z1820,(R (R (R Z5164 u20 20) u84 84) u127 127),Z1820,Z1820⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5813 u127 127),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3824,Z7769,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4128 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1182,(R Z4859 u106 106),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5326 u127 127),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3018,Z6858,Z3018,Z3018⟩⟩,⟨⟨Z387,Z4300,Z387,Z387⟩,⟨(R u28 Z1395 28),(R Z4974 u78 78),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5461 u102 102),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3430,Z7046,Z3430,Z3430⟩⟩,⟨⟨Z620,(R Z4504 u100 100),Z620,Z620⟩,⟨(R Z1603 u127 127),(R (R Z5102 u20 20) u84 84),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2645,(R (R Z5690 u100 100) u112 112),Z2645,Z2645⟩,⟨Z3661,Z7535,Z3661,Z3661⟩⟩,⟨⟨(R Z941 u20 20),Z4715,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1836,Z5193,Z1836,Z1836⟩,⟨Z2836,Z6029,Z2836,Z2836⟩,⟨Z3866,Z7802,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3995,Z7846,(R u65 Z22 65)⟩,⟨Z1070,(R (R (R Z4756 u20 20) u84 84) u100 100),Z1070,Z1070⟩,⟨(R Z1948 u46 46),Z5230,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2879,Z6723,Z2879,Z2879⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4178 u20 20) u84 84),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1235,(R (R (R (R Z4911 u20 20) u78 78) u84 84) u106 106),Z1235,Z1235⟩,⟨Z2221,(R Z5358 u100 100),Z2221,Z2221⟩,⟨(R u28 Z3091 28),Z6885,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4344 u112 112),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1464,(R Z5027 u78 78),Z1464,Z1464⟩,⟨(R Z2427 u45 45),Z5519,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3519,Z7218,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4562 u106 106) u112 112),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,(R Z5748 u102 102),Z2672,Z2672⟩,⟨Z3719,Z7623,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4067 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R Z4789 u106 106),Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R Z5255 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6762,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4215 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1300 28),(R Z4934 u78 78),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2240,Z5409,Z2240,Z2240⟩,⟨(R Z3233 u64 64),Z6906,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z529,Z4388,Z529,Z529⟩,⟨(R u62 Z1509 62),(R (R Z5070 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2548 121),(R (R Z5597 u100 100) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3583,Z7271,Z3583,Z3583⟩⟩,⟨⟨(R u1 Z817 1),Z4602,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R (R (R Z5148 u20 20) u84 84) u106 106),Z1790,Z1790⟩,⟨Z2738,(R Z5784 u106 106),Z2738,Z2738⟩,⟨Z3795,Z7681,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4107 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z4838 u100 100) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,Z5307,Z2055,Z2055⟩,⟨(R u57 Z2947 57),Z6825,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4267 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R (R Z4954 u78 78) u100 100),Z1379,Z1379⟩,⟨Z2256,Z5438,Z2256,Z2256⟩,⟨Z3359,Z6987,Z3359,Z3359⟩⟩,⟨⟨(R u28 Z566 28),(R Z4468 u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1574,(R (R Z5088 u20 20) u84 84),Z1574,Z1574⟩,⟨Z2621,(R (R Z5661 u100 100) u102 102),Z2621,Z2621⟩,⟨Z3619,Z7366,Z3619,Z3619⟩⟩,⟨⟨Z895,(R Z4663 u112 112),Z895,Z895⟩,⟨Z1824,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1824,Z1824⟩,⟨(R u62 Z2780 62),(R Z5847 u112 112),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3829,Z7777,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4135 u20 20) u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1205 u20 20),(R Z4869 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2161 u46 46),Z5335,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3022 57),Z6862,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4307,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1401 28),(R (R Z4978 u78 78) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u110 (R u109 Z2325 109) 110),(R Z5468 u106 106),(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,⟨Z3446,Z7091,Z3446,Z3446⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4516 u102 102) u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u28 Z1607 28),(R (R Z5110 u20 20) u84 84),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2649,(R Z5699 u100 100),Z2649,Z2649⟩,⟨Z3671,Z7576,Z3671,Z3671⟩⟩,⟨⟨Z961,Z4724,Z961,Z961⟩,⟨Z1842,(R Z5198 u106 106),Z1842,Z1842⟩,⟨Z2850,Z6151,Z2850,Z2850⟩,⟨Z3875,Z7813,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,Z7827,(R u1 Z7 1)⟩,⟨Z969,(R (R (R Z4733 u20 20) u78 78) u84 84),Z969,Z969⟩,⟨(R u109 Z1908 109),Z5206,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2857,Z6683,Z2857,Z2857⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4144 u20 20) u84 84) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1212,(R Z4897 u127 127),Z1212,Z1212⟩,⟨Z2198,(R Z5340 u100 100),Z2198,Z2198⟩,⟨(R u57 Z3033 57),Z6868,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4315,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1413 28),(R Z4987 u78 78),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u109 Z2336 109),Z5479,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3455,Z7154,Z3455,Z3455⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4536 u102 102),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5115 u20 20) u84 84) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2657,(R Z5705 u100 100),Z2657,Z2657⟩,⟨Z3690,Z7601,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4035,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R (R Z4764 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z5235 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2890,Z6731,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4186 u20 20) u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1268 121),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,(R Z5364 u102 102),Z2226,Z2226⟩,⟨(R (R Z3121 u92 92) u122 122),Z6892,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z493,Z4359,Z493,Z493⟩,⟨Z1473,(R (R Z5057 u20 20) u84 84),Z1473,Z1473⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5530 u100 100),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3545,Z7227,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z749 71),(R Z4576 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R (R (R Z5135 u20 20) u84 84) u100 100),Z1712,Z1712⟩,⟨(R Z2691 u20 20),(R Z5757 u106 106),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3755,Z7630,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4076 u78 78) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4801 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2021 71),(R Z5265 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2935 57),Z6795,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4240,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z4939 u78 78),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2245,(R Z5416 u127 127),Z2245,Z2245⟩,⟨Z3322,Z6920,Z3322,Z3322⟩⟩,⟨⟨Z543,Z4416,Z543,Z543⟩,⟨(R u62 Z1518 62),(R (R Z5075 u20 20) u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u114 Z2596 114),(R (R Z5610 u106 106) u112 112),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3594,Z7278,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z847 65),Z4611,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1808,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1808,Z1808⟩,⟨Z2745,(R Z5798 u112 112),Z2745,Z2745⟩,⟨Z3806,Z7708,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4118 u78 78) u127 127),Z141,Z141⟩,⟨(R u71 Z1165 71),(R Z4845 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5312 u127 127),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u121 Z2961 121),Z6849,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4276 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1387,(R Z4963 u78 78),Z1387,Z1387⟩,⟨Z2261,(R (R Z5447 u100 100) u112 112),Z2261,Z2261⟩,⟨Z3386,Z7012,Z3386,Z3386⟩⟩,⟨⟨Z581,(R Z4480 u100 100),Z581,Z581⟩,⟨Z1581,(R (R Z5093 u20 20) u84 84),Z1581,Z1581⟩,⟨Z2634,(R (R Z5670 u100 100) u106 106),Z2634,Z2634⟩,⟨Z3644,Z7394,Z3644,Z3644⟩⟩,⟨⟨(R u114 Z909 114),(R (R Z4672 u112 112) u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1829,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1829,Z1829⟩,⟨Z2825,Z5866,Z2825,Z2825⟩,⟨Z3854,Z7787,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,Z7831,(R u1 Z15 1)⟩,⟨Z1044,(R Z4748 u78 78),Z1044,Z1044⟩,⟨(R Z1920 u102 102),(R Z5211 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2872 u127 127),Z6713,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4162 u20 20) u84 84) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1224,(R (R (R Z4904 u20 20) u78 78) u84 84),Z1224,Z1224⟩,⟨Z2210,Z5347,Z2210,Z2210⟩,⟨(R u121 Z3048 121),Z6876,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,(R Z4326 u102 102),Z440,Z440⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R Z4999 u78 78) u100 100),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2406,Z5499,Z2406,Z2406⟩,⟨Z3498,Z7167,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R Z4544 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5120 u20 20) u84 84) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2661,(R (R Z5715 u102 102) u106 106),Z2661,Z2661⟩,⟨Z3708,Z7605,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4046 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,Z4768,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5242,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2902 u64 64),Z6752,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4192,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z4922 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,(R Z5373 u106 106),Z2233,Z2233⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6896,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z515,(R Z4368 u127 127),Z515,Z515⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5061 u20 20) u84 84) u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R Z5549 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3551,Z7260,Z3551,Z3551⟩⟩,⟨⟨(R (R u80 (R Z806 u78 78) 80) u112 112),(R Z4584 u106 106),(R (R u80 (R Z806 u78 78) 80) u112 112),(R (R u80 (R Z806 u78 78) 80) u112 112)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z5139 u20 20) u84 84) u102 102),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2697,(R (R Z5771 u106 106) u112 112),Z2697,Z2697⟩,⟨Z3760,Z7656,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4084 u78 78) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R Z4814 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R Z5274 u106 106),Z2041,Z2041⟩,⟨(R u57 Z2939 57),Z6813,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4252 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1343 28),(R Z4947 u78 78),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2249,(R Z5421 u106 106),Z2249,Z2249⟩,⟨Z3337,Z6955,Z3337,Z3337⟩⟩,⟨⟨Z548,(R Z4427 u102 102),Z548,Z548⟩,⟨Z1554,(R (R Z5079 u20 20) u84 84),Z1554,Z1554⟩,⟨(R (R u114 Z2610 114) u122 122),Z5623,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3609,Z7287,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z854 65),(R Z4618 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u100 100),(R (R Z5161 u20 20) u84 84),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2764,(R Z5810 u127 127),Z2764,Z2764⟩,⟨Z3821,Z7725,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4124 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1172 71),(R (R Z4852 u102 102) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5318,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6855,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4288 u112 112),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1391 u92 92),(R (R Z4967 u78 78) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2278,(R (R Z5457 u102 102) u112 112),Z2278,Z2278⟩,⟨Z3425,Z7032,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z590 80),(R Z4494 u100 100),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1600,(R (R Z5099 u20 20) u84 84),Z1600,Z1600⟩,⟨Z2642,(R Z5678 u100 100),Z2642,Z2642⟩,⟨Z3651,Z7517,Z3651,Z3651⟩⟩,⟨⟨Z935,(R Z4708 u127 127),Z935,Z935⟩,⟨Z1833,(R (R Z5190 u20 20) u84 84),Z1833,Z1833⟩,⟨Z2830,(R Z5870 u127 127),Z2830,Z2830⟩,⟨Z3861,Z7798,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3975 u78 78),Z7843,(R u65 Z19 65)⟩,⟨Z1056,(R (R Z4753 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1931,Z5222,Z1931,Z1931⟩,⟨(R Z2876 u127 127),Z6718,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z270,(R (R Z4171 u20 20) u84 84),Z270,Z270⟩,⟨(R Z1231 u84 84),(R (R (R Z4908 u20 20) u78 78) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2217,(R (R Z5353 u100 100) u106 106),Z2217,Z2217⟩,⟨(R Z3069 u127 127),Z6880,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z459,Z4334,Z459,Z459⟩,⟨Z1458,(R (R Z5019 u78 78) u106 106),Z1458,Z1458⟩,⟨Z2418,(R Z5508 u127 127),Z2418,Z2418⟩,⟨Z3505,Z7185,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4554 u106 106),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1692 65),(R (R Z5125 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,(R (R Z5736 u102 102) u112 112),Z2665,Z2665⟩,⟨Z3715,Z7614,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4059 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1100,Z4782,Z1100,Z1100⟩,⟨(R u7 Z1997 7),(R (R Z5248 u100 100) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2914,Z6759,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z319 71),Z4200,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1282,(R (R Z4927 u78 78) u106 106),Z1282,Z1282⟩,⟨Z2237,(R Z5383 u112 112),Z2237,Z2237⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6900,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨Z522,(R Z4383 u106 106),Z522,Z522⟩,⟨(R Z1499 u125 125),(R (R (R Z5066 u20 20) u84 84) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R (R Z5588 u100 100) u106 106),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3570,Z7265,Z3570,Z3570⟩⟩,⟨⟨(R (R u80 (R Z810 u78 78) 80) u112 112),(R Z4594 u112 112),(R (R u80 (R Z810 u78 78) 80) u112 112),(R (R u80 (R Z810 u78 78) 80) u112 112)⟩,⟨Z1787,(R (R (R Z5145 u20 20) u84 84) u102 102),Z1787,Z1787⟩,⟨Z2723,(R Z5781 u106 106),Z2723,Z2723⟩,⟨Z3764,Z7668,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4096 u78 78) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4828 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2049,Z5283,Z2049,Z2049⟩,⟨(R u57 Z2944 57),Z6818,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4260,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1350 28),(R (R Z4951 u78 78) u127 127),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2253,(R Z5432 u102 102),Z2253,Z2253⟩,⟨Z3353,Z6977,Z3353,Z3353⟩⟩,⟨⟨(R u28 Z556 28),(R Z4443 u112 112),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1563,(R (R Z5085 u20 20) u84 84),Z1563,Z1563⟩,⟨Z2616,(R Z5651 u127 127),Z2616,Z2616⟩,⟨Z3614,Z7325,Z3614,Z3614⟩⟩,⟨⟨(R Z885 u20 20),(R Z4656 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1821,(R (R (R Z5173 u20 20) u84 84) u112 112),Z1821,Z1821⟩,⟨(R (R Z2770 u118 118) u125 125),Z5814,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3825,Z7771,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4130 u20 20) u84 84),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1197,(R (R Z4861 u106 106) u112 112),Z1197,Z1197⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5327,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3019 57),Z6859,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4303,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1397 28),(R Z4975 u78 78),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5462 u102 102),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3441,Z7048,Z3441,Z3441⟩⟩,⟨⟨(R Z625 u45 45),(R Z4508 u100 100),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1604 u127 127),(R (R (R Z5103 u20 20) u84 84) u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2646,(R (R Z5691 u100 100) u112 112),Z2646,Z2646⟩,⟨Z3663,Z7539,Z3663,Z3663⟩⟩,⟨⟨(R Z942 u20 20),Z4716,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1837,Z5195,Z1837,Z1837⟩,⟨Z2839,Z6031,Z2839,Z2839⟩,⟨Z3868,Z7804,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4011 u106 106),Z7847,(R u65 Z23 65)⟩,⟨Z1072,(R (R (R Z4757 u20 20) u84 84) u102 102),Z1072,Z1072⟩,⟨(R Z1949 u46 46),Z5231,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2881,Z6724,Z2881,Z2881⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4180 u20 20) u84 84),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u57 Z1239 57),(R (R (R Z4912 u20 20) u78 78) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2222,(R Z5360 u100 100),Z2222,Z2222⟩,⟨(R Z3092 u64 64),Z6887,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z4350,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1469,(R (R Z5040 u78 78) u112 112),Z1469,Z1469⟩,⟨(R u109 Z2438 109),(R (R Z5522 u100 100) u106 106),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3521,Z7220,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4564 u106 106) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,(R (R Z5749 u102 102) u127 127),Z2674,Z2674⟩,⟨Z3722,Z7624,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4068 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z4790,Z1114,Z1114⟩,⟨(R u71 Z2013 71),(R Z5256 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6766,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4216 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1302 28),(R Z4935 u78 78),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2241,Z5410,Z2241,Z2241⟩,⟨(R Z3234 u64 64),Z6908,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z535,Z4407,Z535,Z535⟩,⟨(R u62 Z1510 62),(R (R Z5071 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2550 121),(R (R Z5598 u102 102) u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3585,Z7273,Z3585,Z3585⟩⟩,⟨⟨(R u1 Z823 1),Z4604,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R (R (R (R Z5150 u20 20) u84 84) u106 106) u112 112),Z1791,Z1791⟩,⟨Z2740,(R (R Z5785 u106 106) u127 127),Z2740,Z2740⟩,⟨Z3799,Z7683,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4111 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z4839 u100 100) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5308,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u57 Z2948 57),Z6832,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4268 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1381,(R (R Z4956 u78 78) u106 106),Z1381,Z1381⟩,⟨Z2257,Z5440,Z2257,Z2257⟩,⟨Z3375,Z6988,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4474 u100 100) u106 106),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1577,(R (R Z5089 u20 20) u84 84),Z1577,Z1577⟩,⟨Z2623,(R (R Z5663 u100 100) u106 106),Z2623,Z2623⟩,⟨Z3620,Z7367,Z3620,Z3620⟩⟩,⟨⟨(R u114 Z897 114),(R Z4664 u112 112),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1825,(R (R (R (R Z5177 u20 20) u84 84) u112 112) u127 127),Z1825,Z1825⟩,⟨(R u62 Z2781 62),(R (R Z5849 u112 112) u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3830,Z7778,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4136 u20 20) u84 84),Z194,Z194⟩,⟨Z1206,Z4872,Z1206,Z1206⟩,⟨(R Z2162 u46 46),Z5336,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3029 57),Z6864,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4308,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1404 28),(R (R Z4979 u78 78) u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u110 (R u109 Z2326 109) 110),(R Z5470 u106 106),(R u110 (R u109 Z2326 109) 110),(R u110 (R u109 Z2326 109) 110)⟩,⟨Z3449,Z7114,Z3449,Z3449⟩⟩,⟨⟨Z657,(R Z4519 u102 102),Z657,Z657⟩,⟨(R u28 Z1611 28),(R (R Z5111 u20 20) u84 84),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2651,(R (R Z5701 u100 100) u127 127),Z2651,Z2651⟩,⟨Z3672,Z7577,Z3672,Z3672⟩⟩,⟨⟨(R Z964 u84 84),(R Z4727 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z5199,Z1871,Z1871⟩,⟨Z2851,Z6529,Z2851,Z2851⟩,⟨Z3876,Z7814,Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33048 ok33048)
