import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s21868 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080987063388209163) (lf 155653) (lf 155653)) (node (lf 1351104630041640972) (lf 9150539923744552026166) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 52232775720983) (lf 1103500665089097736) (lf 52232775720983) (lf 52232775720983)) (lf 3309887)) (node (node (lf 112710479126669) (lf 1026906483658915868) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307581975) (lf 9150503900445091135552) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609909481630) (lf 7453160220494521352200) (lf 122609909481630) (lf 122609909481630)) (lf 819740897712504843)) (node (node (lf 14295670933) (lf 7896161321232462676012) (lf 14295670933) (lf 14295670933)) (node (lf 8338874188302428700867) (lf 8456454216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941709) (lf 7305604289999667413014) (lf 1941709) (lf 1941709)) (lf 98964502642699)) (node (node (lf 1335331) (lf 954862085505450036) (lf 1335331) (lf 1335331)) (node (lf 1062962225558880396) (lf 1035944470984310868) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1117028512710705334) (lf 7969885242734605287460) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 136348502523976))) (node (node (node (lf 7158066364012550996100) (lf 125352782102539) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243495) (lf 8486511180285328752694) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061472918) (lf 134703462531104) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359067)) (node (node (lf 1302667) (lf 8486457122796149047324) (lf 1302667) (lf 1302667)) (node (lf 1414164371814629418) (lf 963875881829974080) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6778806339) (lf 7305649318299359805448) (lf 6778806339) (lf 6778806339)) (lf 1026906486007955484)) (node (node (lf 7896026205551422750854) (lf 7084369478396991160372) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1026932878448541828) (lf 954875277229064268) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856716849) (lf 7305703369191469744150) (lf 62129856716849) (lf 62129856716849)) (lf 1035927978913873974)) (node (node (lf 11611185315) (lf 8855446060660679245876) (lf 11611185315) (lf 11611185315)) (node (lf 16040845519) (lf 9150621006130030886998) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 8191327237512327004198) (lf 3482023) (lf 3482023)) (lf 112159246762060))) (node (node (node (lf 11074183301) (lf 7822230220953321111580) (lf 11074183301) (lf 11074183301)) (node (lf 16174817457) (lf 954865381221662778) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930391) (lf 1103489672254357546) (lf 136904298930391) (lf 136904298930391)) (lf 3408241)) (node (node (lf 14026940557) (lf 8486511165991677591580) (lf 14026940557) (lf 14026940557)) (node (lf 69823216672799) (lf 8855473088855513284672) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906676933) (lf 8191237149027105013768) (lf 15906676933) (lf 15906676933)) (lf 94564040146955)) (node (node (lf 837756402512576650) (lf 7822284277342989189172) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 48933166964805) (lf 8412724216084984234060) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 8781587010278994346006) (lf 2023669) (lf 2023669)) (lf 105562444988480)) (node (node (lf 10847144907794593103878) (lf 7527136373262611120182) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1080987069898670284) (lf 136347898544218) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3293463) (lf 7674737355146901635140) (lf 3293463) (lf 3293463)) (lf 1117009264881107028))) (node (node (node (lf 1187977) (lf 7822257242551085383708) (lf 1187977) (lf 1187977)) (node (lf 12550824083) (lf 1116994970625966138) (lf 12550824083) (lf 12550824083)) (node (lf 696397) (lf 5534653800828964536328) (lf 696397) (lf 696397)) (lf 3473785)) (node (node (lf 1220629) (lf 9150404810258172526636) (lf 1220629) (lf 1220629)) (node (lf 1441187619047604256) (lf 1026937269984591944) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16712081639) (lf 7010456379322219577356) (lf 16712081639) (lf 16712081639)) (lf 918833289358835764)) (node (node (lf 6375612447) (lf 1080962874132201524) (lf 6375612447) (lf 6375612447)) (node (lf 1679437) (lf 9150548947436481200212) (lf 1679437) (lf 1679437)) (node (lf 8523817079) (lf 891817184522125344) (lf 8523817079) (lf 8523817079)) (lf 1035933476740448320)) (node (node (lf 1351817) (lf 1035927976699035702) (lf 1351817) (lf 1351817)) (node (lf 5704933397) (lf 1117019159881777254) (lf 5704933397) (lf 5704933397)) (lf 3440941) (lf 123151745499147)))) (node (node (node (node (lf 1106053) (lf 123154363039840) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 8412679167994082541622) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 1103490769752735756) (lf 52232641372183) (lf 52232641372183)) (lf 3162439)) (node (node (lf 112711552835717) (lf 85770363273244) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974220161190) (lf 8265096213702441074752) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690018337) (lf 693629111553441800) (lf 53332690018337) (lf 53332690018337)) (lf 864776894657298443)) (node (node (lf 117110136283269) (lf 954857687458938924) (lf 117110136283269) (lf 117110136283269)) (node (lf 55531042054213) (lf 1117015860944044104) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177901) (lf 936831191234117654) (lf 16175177901) (lf 16175177901)) (lf 100064618414134)) (node (node (lf 11208532131) (lf 8486466143189543338036) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 1035945568885227606) (lf 6376005711) (lf 6376005711)) (node (lf 136905708437720) (lf 7305766428382346068006) (lf 136905708437720) (lf 136905708437720)) (lf 954875276826345483))) (node (node (node (lf 4630585349) (lf 126452897923174) (lf 4630585349) (lf 4630585349)) (node (lf 62125695688749) (lf 8855464076158700388406) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106603593) (lf 1103473179177041956) (lf 48934106603593) (lf 48934106603593)) (lf 3375461)) (node (node (lf 1695903) (lf 963856088204754972) (lf 1695903) (lf 1695903)) (node (lf 105015911211163) (lf 1080969471202115648) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 7305658325498614562824) (lf 15369789635) (lf 15369789635)) (lf 1116978477548142603)) (node (node (lf 10067542152) (lf 7896026217641687826484) (lf 10067542152) (lf 10067542152)) (node (lf 56630687899719) (lf 8855392030659290234956) (lf 56630687899719) (lf 56630687899719)) (node (lf 202317723467824) (lf 7674701301061115166742) (lf 202317723467824) (lf 202317723467824)) (lf 1116992771199516683)) (node (node (lf 12148121765) (lf 8855464075059188760628) (lf 12148121765) (lf 12148121765)) (node (lf 62127843418185) (lf 1026943867054456922) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260681) (lf 7969849220534656024624) (lf 3260681) (lf 3260681)) (lf 116557292978260))) (node (node (node (lf 73735) (lf 8486313007608072929308) (lf 73735) (lf 73735)) (node (lf 1466419) (lf 7822338323837052616762) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 1103490772168654896) (lf 15101272277) (lf 15101272277)) (lf 3506545)) (node (node (lf 1812111379) (lf 9150611967044938924060) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372703) (lf 1080969472141819968) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 7969885227341442498568) (lf 61029808136231) (lf 61029808136231)) (lf 1116987274916986924)) (node (node (lf 15944730714125) (lf 8412580087702768582708) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 1008918475173527628) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023651) (lf 8191102050933888303130) (lf 2023651) (lf 2023651)) (lf 963875879145439239)) (node (node (lf 15503515811) (lf 8265006136212335362102) (lf 15503515811) (lf 15503515811)) (node (lf 1728595) (lf 1026943868799320160) (lf 1728595) (lf 1728595)) (node (lf 3244321) (lf 7674755370644922777670) (lf 3244321) (lf 3244321)) (lf 117656804606038))) (node (node (node (lf 352267) (lf 7527136358968959959068) (lf 352267) (lf 352267)) (node (lf 3557072917) (lf 105559156654144) (lf 3557072917) (lf 3557072917)) (node (lf 53332690034775) (lf 7453115184498247565320) (lf 53332690034775) (lf 53332690034775)) (lf 3416479)) (node (node (lf 10182836931262867980292) (lf 7822284272944942678060) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953567408) (lf 116556688949320) (lf 12953567408) (lf 12953567408)) (node (lf 1974501) (lf 855760899175350284) (lf 1974501) (lf 1974501)) (lf 963869285632622644)) (node (node (lf 10671579287) (lf 918833286070501428) (lf 10671579287) (lf 10671579287)) (node (lf 44535388872717) (lf 1035944469373599828) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 891820483057057824) (lf 8523800679) (lf 8523800679)) (lf 1116998269764829248)) (node (node (lf 10994466657705893576714) (lf 7822338321638029361206) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5704818709) (lf 1103464381204840456) (lf 5704818709) (lf 5704818709)) (lf 3309873) (lf 125353654517850)))) (node (node (node (node (lf 1597573) (lf 1035953267949748324) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907596) (lf 963870384271835190) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215052822) (lf 1103490770289606676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3195211)) (node (node (lf 7527046280383705464964) (lf 8412634117704157593628) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362526773) (lf 9150539929242110165056) (lf 4362526773) (lf 4362526773)) (node (lf 12986944728738332016672) (lf 747672307484590088) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 954848892238331932)) (node (node (lf 10256777031044682629126) (lf 1035922479141044268) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907840311491) (lf 1117018059967332424) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 7010510428015306260502) (lf 1957999) (lf 1957999)) (lf 954863185621057590)) (node (node (lf 12013887651) (lf 1008905279020679220) (lf 12013887651) (lf 12013887651)) (node (lf 14027448519) (lf 8486511197877514797142) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884563640414) (lf 7305793449980110340134) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 112156226453515))) (node (node (node (lf 2483200005) (lf 7527046286976412385308) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446929) (lf 9150620988537844842550) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426882121) (lf 1103490771363348516) (lf 66526426882121) (lf 66526426882121)) (lf 3506533)) (node (node (lf 2214731785) (lf 963856090620674076) (lf 2214731785) (lf 2214731785)) (node (lf 102816283967642) (lf 8486511185782886891584) (lf 102816283967642) (lf 102816283967642)) (node (lf 15504007331) (lf 7231979435594699227144) (lf 15504007331) (lf 15504007331)) (lf 810742494416699403)) (node (node (lf 14496727176) (lf 8486322028001467220020) (lf 14496727176) (lf 14496727176)) (node (lf 127008023044291) (lf 9150548943038434689100) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507191877809) (lf 7305793441184017317910) (lf 132507191877809) (lf 132507191877809)) (lf 100064887291958)) (node (node (lf 15369412773) (lf 9150620987438333214772) (lf 15369412773) (lf 15369412773)) (node (lf 62128917192721) (lf 123153758814298) (lf 62128917192721) (lf 62128917192721)) (node (lf 3162383) (lf 7674728344649111994430) (lf 3162383) (lf 3162383)) (lf 1008922874092453972))) (node (node (node (lf 1122439) (lf 819740898920677404) (lf 1122439) (lf 1122439)) (node (lf 12282405043) (lf 9150539925943575281722) (lf 12282405043) (lf 12282405043)) (node (lf 12765570287405265141786) (lf 1103500668712976446) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424627)) (node (node (lf 10403094675) (lf 810742495758942252) (lf 10403094675) (lf 10403094675)) (node (lf 105565935583390) (lf 112156226453576) (lf 105565935583390) (lf 105565935583390)) (node (lf 13208400242012120989734) (lf 7969930263337716285448) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 819754091852234763)) (node (node (lf 86321998758028) (lf 864790092957876276) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933703852041) (lf 1035940072937799756) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859763) (lf 8191327230915257237530) (lf 1859763) (lf 1859763)) (lf 105559156588555)) (node (node (lf 11879637157) (lf 9150449851752004452406) (lf 11879637157) (lf 11879637157)) (node (lf 5839151123) (lf 1080987064327864416) (lf 5839151123) (lf 5839151123)) (node (lf 3162407) (lf 8781623065464292442182) (lf 3162407) (lf 3162407)) (lf 1026938371845161046))) (node (node (node (lf 1400971) (lf 8265006121918684200988) (lf 1400971) (lf 1400971)) (node (lf 134152566751380) (lf 1080969471201968192) (lf 134152566751380) (lf 134152566751380)) (node (lf 69825364451415) (lf 675614713043927048) (lf 69825364451415) (lf 69825364451415)) (lf 3441023)) (node (node (lf 99516339626131) (lf 954857684640268332) (lf 99516339626131) (lf 99516339626131)) (node (lf 5033746499) (lf 1035945568885194824) (lf 5033746499) (lf 5033746499)) (node (lf 16040681643) (lf 7969732107153134878732) (lf 16040681643) (lf 16040681643)) (lf 1026919680415924276)) (node (node (lf 14966579351) (lf 9150503893848021368884) (lf 14966579351) (lf 14966579351)) (node (lf 112713566560397) (lf 8412724220483030745172) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 1071965570347876384) (lf 7986798647) (lf 7986798647)) (lf 116557292929096)) (node (node (lf 837764100167843978) (lf 9150503894947532996662) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1098997070630109332) (lf 1103473177297993736) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3522869) (lf 136347495645195)))) (node (node (node (node (lf 1597579) (lf 1117018060974129252) (lf 1597579) (lf 1597579)) (node (lf 3288719399) (lf 1080963973643976758) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061571270) (lf 1103490770692259866) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359063)) (node (node (lf 1187979) (lf 918820094346887196) (lf 1187979) (lf 1187979)) (node (lf 171528109342772) (lf 8412679173491640680512) (lf 171528109342772) (lf 171528109342772)) (node (lf 123709958062288) (lf 936823494652723208) (lf 123709958062288) (lf 123709958062288)) (lf 1008892084880637959)) (node (node (lf 14429708439) (lf 1008900882987483180) (lf 14429708439) (lf 14429708439)) (node (lf 125907840311429) (lf 126452293746760) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175194319) (lf 8191102048734865047574) (lf 16175194319) (lf 16175194319)) (lf 100064886997046)) (node (node (lf 55528894275619) (lf 1116991671688183860) (lf 55528894275619) (lf 55528894275619)) (node (lf 14966972619) (lf 8486529212276024311894) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 7969885243834116915238) (lf 3195139) (lf 3195139)) (lf 1026932871938015243))) (node (node (node (lf 13221568645) (lf 6715425576528734748700) (lf 13221568645) (lf 13221568645)) (node (lf 11879686289) (lf 1116992771602710582) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769417) (lf 1103512761596231716) (lf 66526963769417) (lf 66526963769417)) (lf 3424615)) (node (node (lf 5436088337) (lf 1080949679992815644) (lf 5436088337) (lf 5436088337)) (node (lf 69823350956091) (lf 8486529200181396406336) (lf 69823350956091) (lf 69823350956091)) (node (lf 195719848542276) (lf 7305793433487435923464) (lf 195719848542276) (lf 195719848542276)) (lf 864785695783780396)) (node (node (lf 102814874558611) (lf 837768491569725492) (lf 102814874558611) (lf 102814874558611)) (node (lf 1035945575395639430) (lf 1035940071327088716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 974947) (lf 7969885235038023893014) (lf 974947) (lf 974947)) (lf 1116994971229945914)) (node (node (lf 8412526040113556504708) (lf 837769591081353270) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 132506252353741) (lf 125352782102618) (lf 132506252353741) (lf 132506252353741)) (node (lf 3277077) (lf 8191246185913173721150) (lf 3277077) (lf 3277077)) (lf 1035944471588290644))) (node (node (node (lf 1122313) (lf 819740900128636956) (lf 1122313) (lf 1122313)) (node (lf 12550856883) (lf 1116994970223067194) (lf 12550856883) (lf 12550856883)) (node (lf 745501) (lf 1103496271203270726) (lf 745501) (lf 745501)) (lf 3375481)) (node (node (lf 14161207443) (lf 810742499382820908) (lf 14161207443) (lf 14161207443)) (node (lf 4362592305) (lf 112158642372680) (lf 4362592305) (lf 4362592305)) (node (lf 15503777959) (lf 7010429357724455305228) (lf 15503777959) (lf 15503777959)) (lf 98965106786356)) (node (node (lf 1302559) (lf 98962086887476) (lf 1302559) (lf 1302559)) (node (lf 13893214411) (lf 8265105231896812109908) (lf 13893214411) (lf 13893214411)) (node (lf 2007269) (lf 936839987327189024) (lf 2007269) (lf 2007269)) (lf 1026926277217255488)) (node (node (lf 1450151) (lf 963870381587365942) (lf 1450151) (lf 1450151)) (node (lf 14430134467) (lf 9150666049822886068324) (lf 14430134467) (lf 14430134467)) (node (lf 3309863) (lf 8781650092559614853200) (lf 3309863) (lf 3309863)) (lf 1117010364392734806))) (node (node (node (lf 80999653353768227677749252) (lf 954848888547246108) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691405351) (lf 918839883140268096) (lf 3691405351) (lf 3691405351)) (node (lf 123710025162911) (lf 6493929528659879837704) (lf 123710025162911) (lf 123710025162911)) (lf 123154362793995)) (node (node (lf 12147990677) (lf 1116987273641525292) (lf 12147990677) (lf 12147990677)) (node (lf 15235326147) (lf 123151745499208) (lf 15235326147) (lf 15235326147)) (node (lf 129757540335786) (lf 7674737324360576057356) (lf 129757540335786) (lf 129757540335786)) (lf 1116991672695062580)) (node (node (lf 10625756950164884652048) (lf 8412670159695316156468) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 130305886822541) (lf 1008922873220038740) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130743) (lf 7305658340891777351716) (lf 16712130743) (lf 16712130743)) (lf 125353386082376)) (node (node (lf 24741897609229) (lf 8265096208204882935862) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 1103489669972656136) (lf 1761367) (lf 1761367)) (lf 3309881) (lf 1026943869403299936))))) (node (node (node (node (node (lf 286725) (lf 1117015861950873696) (lf 286725) (lf 286725)) (node (lf 1351106279510409228) (lf 954863185017077814) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48934106488855) (lf 1103503963624030216) (lf 48934106488855) (lf 48934106488855)) (lf 3522881)) (node (node (lf 112711552868493) (lf 1035913683047874588) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642841239) (lf 918839885556187200) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 7674521149379438624776) (lf 1843297) (lf 1843297)) (lf 819740903416971292)) (node (node (lf 99516339626117) (lf 954857685043019820) (lf 99516339626117) (lf 99516339626117)) (node (lf 1613893) (lf 1026943867054456904) (lf 1613893) (lf 1613893)) (node (lf 1941677) (lf 8191048005539336503318) (lf 1941677) (lf 1941677)) (lf 864791193073483830)) (node (node (lf 2617548835) (lf 963869282344288308) (lf 2617548835) (lf 2617548835)) (node (lf 1062963875027648652) (lf 9150666041026793046100) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2039929) (lf 7969930278730879074340) (lf 2039929) (lf 2039929)) (lf 136348770959432))) (node (node (node (lf 872488965) (lf 125353654730852) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 8855446061760190873654) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 134704133701664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3318163)) (node (node (lf 1695883) (lf 8855392004271011168284) (lf 1695883) (lf 1695883)) (node (lf 1414164371814629402) (lf 1008911876090445888) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6778806307) (lf 7674584199774221926408) (lf 6778806307) (lf 6778806307)) (lf 1026906486276390940)) (node (node (lf 14563860629) (lf 819754093060210740) (lf 14563860629) (lf 14563860629)) (node (lf 1026937276495052932) (lf 8265096220299510841420) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 202317723713616) (lf 7969786155846221561878) (lf 202317723713616) (lf 202317723713616)) (lf 1080963975187660854)) (node (node (lf 12148056227) (lf 9150593965840568942644) (lf 12148056227) (lf 12148056227)) (node (lf 1712209) (lf 1035945570495938646) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 7969786166841337839658) (lf 3178761) (lf 3178761)) (lf 112158642372619))) (node (node (node (lf 13221666949) (lf 810733700873879580) (lf 13221666949) (lf 13221666949)) (node (lf 16174686353) (lf 102260621770810) (lf 16174686353) (lf 16174686353)) (node (lf 15101272279) (lf 1103490771766001706) (lf 15101272279) (lf 15101272279)) (lf 3441009)) (node (node (lf 14026940553) (lf 8855446047466539712540) (lf 14026940553) (lf 14026940553)) (node (lf 96111964126363120197550110) (lf 9150620994035402981440) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369543845) (lf 8781532959386884407304) (lf 15369543845) (lf 15369543845)) (lf 1035922481355735084)) (node (node (lf 1286173) (lf 7896071253637961613364) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 8486511192379956658252) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 8191327228716233981974) (lf 2007267) (lf 2007267)) (lf 918839886428602432)) (node (node (lf 10847144912192639614982) (lf 7822284278442500816950) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1080978823360118928) (lf 8486529217773582450784) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3522847) (lf 7969885260326791331908) (lf 3522847) (lf 3522847)) (lf 1117009263874179083))) (node (node (node (lf 1138699) (lf 837755298638151708) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 918839882200711232) (lf 1482805) (lf 1482805)) (node (lf 696349) (lf 6124949611188743929864) (lf 696349) (lf 696349)) (lf 3506553)) (node (node (lf 46732801122323) (lf 819749698637578284) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953567408) (lf 1035944469373550664) (lf 12953567408) (lf 12953567408)) (node (lf 1974503) (lf 8191048000041778364428) (lf 1974503) (lf 1974503)) (lf 954862086109429812)) (node (node (lf 2080595991) (lf 1116991671688036404) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921925) (lf 963886876946251860) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 936853181466918944) (lf 8121147495) (lf 8121147495)) (lf 1080969471201902599)) (node (node (lf 1450121) (lf 1080963973643829302) (lf 1450121) (lf 1450121)) (node (lf 46734814781461) (lf 1117024657439916144) (lf 46734814781461) (lf 46734814781461)) (lf 3522861) (lf 123154631229530)))) (node (node (node (node (lf 1138821) (lf 123153758814219) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 8486466144289054965814) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151174) (lf 1103496267310956556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293511)) (node (node (lf 112711552966797) (lf 7822338307344378200092) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220161174) (lf 8412670166292385923136) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332689952801) (lf 6272586614173472079880) (lf 53332689952801) (lf 53332689952801)) (lf 864776899690758172)) (node (node (lf 7822230220957683957892) (lf 8855401020266358947884) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 55531042086981) (lf 123153758814280) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 999881586956828694) (lf 15906676941) (lf 15906676941)) (lf 100060390408203)) (node (node (lf 11476967587) (lf 8855401024664405458996) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 1117010363385856086) (lf 7449747535) (lf 7449747535)) (node (lf 2007277) (lf 7969849215037097885734) (lf 2007277) (lf 2007277)) (lf 954875280517398604))) (node (node (node (lf 1409392645) (lf 1117024658043895920) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446959) (lf 9150611981338590085174) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426882133) (lf 1103478676735262756) (lf 66526426882133) (lf 66526426882133)) (lf 3391845)) (node (node (lf 927828394321723526) (lf 8265105201110486532124) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 104466155454634) (lf 1116998268757950528) (lf 104466155454634) (lf 104466155454634)) (node (lf 15369789603) (lf 7674593206973476683784) (lf 15369789603) (lf 15369789603)) (lf 1116978478823964700)) (node (node (lf 14496743572) (lf 819754094268170292) (lf 14496743572) (lf 14496743572)) (node (lf 56630687883331) (lf 9150539935839179931724) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175194349) (lf 7969849206241004863510) (lf 16175194349) (lf 16175194349)) (lf 1116992772475125814)) (node (node (lf 11611185285) (lf 9150611980239078457396) (lf 11611185285) (lf 11611185285)) (node (lf 62128917192781) (lf 1035951066443415642) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293449) (lf 7969885249331675054128) (lf 3293449) (lf 3293449)) (lf 116554273030155))) (node (node (node (lf 188423) (lf 9150395794262824747036) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 9150503897146556252218) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 1103496269726875696) (lf 16711885013) (lf 16711885013)) (lf 3539313)) (node (node (lf 1812127763) (lf 9150620974244193681436) (lf 1812127763) (lf 1812127763)) (node (lf 105015911309471) (lf 1116998269160849472) (lf 105015911309471) (lf 105015911309471)) (node (lf 13208400242012121219142) (lf 8191246156226359771144) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 94567060717612)) (node (node (lf 1946378261) (lf 8486367063997741006900) (lf 1946378261) (lf 1946378261)) (node (lf 48933703852101) (lf 9150611993433217990732) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023635) (lf 7969849208440028119066) (lf 2023635) (lf 2023635)) (lf 963875882433953856)) (node (node (lf 15503646887) (lf 8412580088802280210486) (lf 15503646887) (lf 15503646887)) (node (lf 5839167571) (lf 8855473106447699329120) (lf 5839167571) (lf 5839167571)) (node (lf 3277089) (lf 7969930297422576746566) (lf 3277089) (lf 3277089)) (lf 117657073041494))) (node (node (node (lf 614411) (lf 7822284264148849655836) (lf 614411) (lf 614411)) (node (lf 1387137825643986964) (lf 1008911876090298432) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701915) (lf 7674476113383164837896) (lf 69825498701915) (lf 69825498701915)) (lf 3359103)) (node (node (lf 10537312403) (lf 864785692495446060) (lf 10537312403) (lf 10537312403)) (node (lf 1581232) (lf 117653784674376) (lf 1581232) (lf 1581232)) (node (lf 2040037) (lf 891789696731185164) (lf 2040037) (lf 2040037)) (lf 98965106933812)) (node (node (lf 12819095707) (lf 8265060178308352278580) (lf 12819095707) (lf 12819095707)) (node (lf 5167947789) (lf 1080980466318393428) (lf 5167947789) (lf 5167947789)) (node (lf 8523800663) (lf 936856480001851424) (lf 8523800663) (lf 8523800663)) (lf 1116998268757737483)) (node (node (lf 102815948431523) (lf 7896125297933001785398) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544182333624451366932) (lf 1103466580228128776) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3391797) (lf 126450683035655)))) (node (node (node (node (lf 1597575) (lf 1080989263955099748) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 1008906378532306998) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881943) (lf 1103472078725873686) (lf 122610110881943) (lf 122610110881943)) (lf 3391829)) (node (node (lf 253969) (lf 8486421093999130017820) (lf 253969) (lf 253969)) (node (lf 8120623157) (lf 954868682575216704) (lf 8120623157) (lf 8120623157)) (node (lf 123709958062288) (lf 882780298318970888) (lf 123709958062288) (lf 123709958062288)) (lf 963856091493089308)) (node (node (lf 10256777044239291965446) (lf 1116987273641672748) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125908377182403) (lf 125352782102600) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826572574823) (lf 7305658333195195957270) (lf 69826572574823) (lf 69826572574823)) (lf 963870384875814966)) (node (node (lf 15235113123) (lf 1026919677798596660) (lf 15235113123) (lf 15235113123)) (node (lf 14966989007) (lf 8855446079352376918102) (lf 14966989007) (lf 14966989007)) (node (lf 1720444884563640382) (lf 7674728331454972461094) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 112159514902604))) (node (node (node (lf 4630814725) (lf 7822194192156302082076) (lf 4630814725) (lf 4630814725)) (node (lf 11215908654132681342992) (lf 1035927978309894198) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 1103496268921569316) (lf 53332287332425) (lf 53332287332425)) (lf 3539301)) (node (node (lf 3288473609) (lf 1008892084881145884) (lf 3288473609) (lf 3288473609)) (node (lf 855786745484361882) (lf 8855446067257749012544) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859779) (lf 7305766411889671651336) (lf 1859779) (lf 1859779)) (lf 810742500255236140)) (node (node (lf 1269787) (lf 8855256909476329340980) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 963882478899740748) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177937) (lf 7674728322658879438870) (lf 16175177937) (lf 16175177937)) (lf 864793392096739386)) (node (node (lf 15369281669) (lf 9150666023434607001652) (lf 15369281669) (lf 15369281669)) (node (lf 123709085573325) (lf 1035953265466703962) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211535) (lf 7969876249829001691198) (lf 3211535) (lf 3211535)) (lf 1026937272333533268))) (node (node (node (lf 1237127) (lf 7527091322972686172188) (lf 1237127) (lf 1237127)) (node (lf 12550840499) (lf 954865384040333370) (lf 12550840499) (lf 12550840499)) (node (lf 794715) (lf 1103490773510832196) (lf 794715) (lf 794715)) (lf 3473779)) (node (node (lf 14161191059) (lf 7822230229749414133804) (lf 14161191059) (lf 14161191059)) (node (lf 105565935550622) (lf 1008918473160097864) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040911047) (lf 8191291192222633558024) (lf 16040911047) (lf 16040911047)) (lf 864790093561856052)) (node (node (lf 10537353364) (lf 918833285130944564) (lf 10537353364) (lf 10537353364)) (node (lf 12101460473106039095364) (lf 9150666036628746534988) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1728691) (lf 891802890870751264) (lf 1728691) (lf 1728691)) (lf 105562445135936)) (node (node (lf 11208532105) (lf 864791192469504054) (lf 11208532105) (lf 11208532105)) (node (lf 14430150867) (lf 1117015861346893920) (lf 14430150867) (lf 14430150867)) (node (lf 3211559) (lf 8781650087062056714310) (lf 3211559) (lf 3211559)) (lf 1026938369496236043))) (node (node (node (lf 1663115) (lf 8412580074508629049372) (lf 1663115) (lf 1663115)) (node (lf 1098977826827436180) (lf 1116998268757803072) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825364418639) (lf 6051207670890045292552) (lf 69825364418639) (lf 69825364418639)) (lf 3473791)) (node (node (lf 117108525670547) (lf 963864884029227052) (lf 117108525670547) (lf 117108525670547)) (node (lf 13356277955) (lf 1080981565829988424) (lf 13356277955) (lf 13356277955)) (node (lf 130857723248842) (lf 8191102043237306908684) (lf 130857723248842) (lf 130857723248842)) (lf 1035926879402246196)) (node (node (lf 14966841503) (lf 7896161325630509187124) (lf 14966841503) (lf 14966841503)) (node (lf 130306155323589) (lf 8486511196778003169364) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986667575) (lf 1071971067906097184) (lf 7986667575) (lf 7986667575)) (lf 116553870278667)) (node (node (lf 1417261) (lf 918834387998048310) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 1103475376321282056) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178809) (lf 136348770959450)))) (node (node (node (node (lf 1335443) (lf 1117018059967332363) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 1116992771199811638) (lf 4228259887) (lf 4228259887)) (node (lf 8191327264458147414166) (lf 134701180551200) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408215)) (node (node (lf 1187975) (lf 954848888949997596) (lf 1187975) (lf 1187975)) (node (lf 171531867521078) (lf 8486466149786613104704) (lf 171531867521078) (lf 171531867521078)) (node (lf 15101264080) (lf 1071931485487104008) (lf 15101264080) (lf 15101264080)) (lf 1008892087498440732)) (node (node (lf 14429905047) (lf 9150620983040286703660) (lf 14429905047) (lf 14429905047)) (node (lf 125908377182341) (lf 1117024657037197384) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911055) (lf 8781397859094644441110) (lf 16040911055) (lf 16040911055)) (lf 1008906381149601846)) (node (node (lf 55528894341157) (lf 98964502954036) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714443) (lf 8855464093750886432854) (lf 16040714443) (lf 16040714443)) (node (lf 3260675) (lf 8191246172719034187814) (lf 3260675) (lf 3260675)) (lf 1026932874555457612))) (node (node (node (lf 10000375941) (lf 7084360458003596869660) (lf 10000375941) (lf 10000375941)) (node (lf 16174686381) (lf 864793387868880954) (lf 16174686381) (lf 16174686381)) (node (lf 123709622509781) (lf 1103490771497566246) (lf 123709622509781) (lf 123709622509781)) (lf 3457383)) (node (node (lf 5436219409) (lf 1116978477548650524) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956087) (lf 8855464081656258527296) (lf 69823350956087) (lf 69823350956087)) (node (lf 195719848542244) (lf 7453367386077380771848) (lf 195719848542244) (lf 195719848542244)) (lf 94567060275244)) (node (node (lf 6862900449933387776138) (lf 9150422829054728552500) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1035945575865442438) (lf 1080976068271882316) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 811091) (lf 8191246163922941165590) (lf 811091) (lf 811091)) (lf 1116994970222805003)) (node (node (lf 1368103) (lf 8486340043499488362550) (lf 1368103) (lf 1368103)) (node (lf 123709085556881) (lf 1117019159478976602) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162391) (lf 7969930293024530235454) (lf 3162391) (lf 3162391)) (lf 1035944469373550603))) (node (node (node (lf 1188959098322862084) (lf 8264961085922410414108) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282388643) (lf 9150620990736868098106) (lf 12282388643) (lf 12282388643)) (node (lf 794709) (lf 1103500669920936016) (lf 794709) (lf 794709)) (lf 3408249)) (node (node (lf 12013756563) (lf 7822239236948668891180) (lf 12013756563) (lf 12013756563)) (node (lf 4362592289) (lf 963886874261880904) (lf 4362592289) (lf 4362592289)) (node (lf 9076870067985174806694) (lf 675616912067182604) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 98960878764043)) (node (node (lf 2214846491) (lf 1008905279020531764) (lf 2214846491) (lf 2214846491)) (node (lf 13758980291) (lf 8412679184486756958292) (lf 13758980291) (lf 13758980291)) (node (lf 2007253) (lf 891809487940616224) (lf 2007253) (lf 2007253)) (lf 1026926274868150283)) (node (node (lf 1368201) (lf 100061598515254) (lf 1368201) (lf 1368201)) (node (lf 14430134419) (lf 1080989263351119972) (lf 14430134419) (lf 14430134419)) (node (lf 3195179) (lf 8781650096957661364312) (lf 3195179) (lf 3195179)) (lf 117656804900950))) (node (node (node (lf 81000833945388945089052676) (lf 963856087936204828) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228309031) (lf 8265060184905422045248) (lf 4228309031) (lf 4228309031)) (node (lf 1008928926440472734) (lf 7010438362724686807048) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 810733698323546123)) (node (node (lf 14295474325) (lf 94566456295468) (lf 14295474325) (lf 14295474325)) (node (lf 13624729795) (lf 126450683035720) (lf 13624729795) (lf 13624729795)) (node (lf 130857051963562) (lf 7010456383720266088468) (lf 130857051963562) (lf 130857051963562)) (lf 1116991671687872523)) (node (node (lf 10625756967207516225564) (lf 8486457135990288580660) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1062963875027697860) (lf 8855464092651374805076) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577781975) (lf 7674593222366639472676) (lf 16577781975) (lf 16577781975)) (lf 125353654517832)) (node (node (lf 26941055082509) (lf 8412670160794827784246) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721043) (lf 1103490769484300296) (lf 52232775721043) (lf 52232775721043)) (lf 3359035) (lf 1026943869671735392))))) (node (node (node (node (node (lf 286739) (lf 1117015860944044043) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 963870381855916086) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641470535) (lf 1103512759717183496) (lf 52232641470535) (lf 52232641470535)) (lf 3547567)) (node (node (lf 95118293049477) (lf 1080949679992668188) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617327796375) (lf 7896161332227578953792) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338137) (lf 8191029983444245594120) (lf 6510338137) (lf 6510338137)) (lf 837755301926486044)) (node (node (lf 117108525670533) (lf 8265096202707324796972) (lf 117108525670533) (lf 117108525670533)) (node (lf 46734412161093) (lf 1035951066443415624) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177957) (lf 792716001010778134) (lf 16175177957) (lf 16175177957)) (lf 864791188308672523)) (node (node (lf 2885984291) (lf 8265105214304626065460) (lf 2885984291) (lf 2885984291)) (node (lf 1695823) (lf 1117009264277127252) (lf 1695823) (lf 1695823)) (node (lf 206716307161176) (lf 7010555472807673069606) (lf 206716307161176) (lf 206716307161176)) (lf 9060728904))) (node (node (node (lf 1409359877) (lf 1080990363466727526) (lf 1409359877) (lf 1409359877)) (node (lf 7449600047) (lf 9150593966940080570422) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 134704670638112) (lf 1777753) (lf 1777753)) (lf 3490145)) (node (node (lf 1302663) (lf 9150539909450900865052) (lf 1302663) (lf 1302663)) (node (lf 1414162721943142426) (lf 1026926274868363328) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 7010510420318724866056) (lf 15504023779) (lf 15504023779)) (lf 1035913685262712860)) (node (node (lf 14563860617) (lf 7527091336166825705524) (lf 14563860617) (lf 14563860617)) (node (lf 1026937276964839556) (lf 8412670172889455689804) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 202317723713584) (lf 7231979443291280621590) (lf 202317723713584) (lf 202317723713584)) (lf 1080963973643681803)) (node (node (lf 15369281699) (lf 1008905281033994292) (lf 15369281699) (lf 15369281699)) (node (lf 62127843434569) (lf 1080981566769725526) (lf 62127843434569) (lf 62127843434569)) (node (lf 3211529) (lf 7969930282029413957674) (lf 3211529) (lf 3211529)) (lf 963886877550231636))) (node (node (node (lf 13221798021) (lf 8264952078723155656732) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607889) (lf 1116994970222919738) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711885015) (lf 1103500667370799146) (lf 16711885015) (lf 16711885015)) (lf 3457393)) (node (node (lf 14027202705) (lf 9150593952646429409308) (lf 14027202705) (lf 14027202705)) (node (lf 106115691405495) (lf 1035933475868033088) (lf 106115691405495) (lf 106115691405495)) (node (lf 9003074083391570215076) (lf 7453376393276635529224) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1116987274648551468)) (node (node (lf 18143888236565) (lf 864790090541957172) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852103) (lf 8855446073854818779212) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007251) (lf 8781650060673777647638) (lf 2007251) (lf 2007251)) (lf 954868683179196480)) (node (node (lf 10847144912193109417990) (lf 7896071254737473241142) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1080987069898670224) (lf 8855464099248444571744) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3178785) (lf 7969930296323065118788) (lf 3178785) (lf 3178785)) (lf 1117009265149542484))) (node (node (node (lf 106507) (lf 8264979100320919928860) (lf 106507) (lf 106507)) (node (lf 3557187621) (lf 954868679756546112) (lf 3557187621) (lf 3557187621)) (node (lf 630813) (lf 7231754255613330292744) (lf 630813) (lf 630813)) (lf 3187075)) (node (node (lf 46732801187861) (lf 9150422824656682041388) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953567408) (lf 1080980466318344264) (lf 12953567408) (lf 12953567408)) (node (lf 2040039) (lf 738667307118886924) (lf 2040039) (lf 2040039)) (lf 954862086377865268)) (node (node (lf 6375858207) (lf 98964502806580) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 1008922871206723668) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147479) (lf 972881979022753824) (lf 8121147479) (lf 8121147479)) (lf 1080969472745799744)) (node (node (lf 96768164659336) (lf 1116992771199664182) (lf 96768164659336) (lf 96768164659336)) (node (lf 5973385237) (lf 1103458883646619656) (lf 5973385237) (lf 5973385237)) (lf 3178801) (lf 125353386082394)))) (node (node (node (node (lf 1204357) (lf 123154631475296) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 8855401025763917086774) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 1103500665357533196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408201)) (node (node (lf 6346382602072256233604) (lf 918820091930968092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107986125593821334) (lf 8486457142587358347328) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288977) (lf 7674539163777948139528) (lf 6510288977) (lf 6510288977)) (lf 918820095219302428)) (node (node (lf 1237015) (lf 9150548925446248644652) (lf 1237015) (lf 1237015)) (node (lf 97926090784102505085681668) (lf 1035953265466703944) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676909) (lf 7305649325995941199894) (lf 15906676909) (lf 15906676909)) (lf 100064886849590)) (node (node (lf 11476983971) (lf 9150548929844295155764) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 117656200626262) (lf 7449731147) (lf 7449731147)) (node (lf 1999084) (lf 8191210143922015158310) (lf 1999084) (lf 1999084)) (lf 963882479503720524))) (node (node (node (lf 2483134469) (lf 131950456062064) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446957) (lf 1026920779055136822) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348809) (lf 1103486373316771876) (lf 53332287348809) (lf 53332287348809)) (lf 3424613)) (node (node (lf 1140957193) (lf 8412679153700431380508) (lf 1140957193) (lf 1140957193)) (node (lf 104466155454618) (lf 105561572720704) (lf 104466155454618) (lf 104466155454618)) (node (lf 1892579) (lf 8191102041038283653128) (lf 1892579) (lf 1892579)) (lf 85770967695388)) (node (node (lf 118757323341960) (lf 8264961099116549947444) (lf 118757323341960) (lf 118757323341960)) (node (lf 98530627489893313900199942) (lf 954875279644983372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194321) (lf 8191210135125922136086) (lf 16175194321) (lf 16175194321)) (lf 100064618856502)) (node (node (lf 15369347237) (lf 1026919679543509044) (lf 15369347237) (lf 15369347237)) (node (lf 62128917192777) (lf 1080987063388209242) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195149) (lf 7969930285327948841008) (lf 3195149) (lf 3195149)) (lf 116557561413716))) (node (node (node (lf 319495) (lf 810733703289798684) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 918836587021303866) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 1103500667773452336) (lf 16711950553) (lf 16711950553)) (lf 3359091)) (node (node (lf 5570256915) (lf 9150666010240467468316) (lf 5570256915) (lf 5570256915)) (node (lf 864796144299327646) (lf 954875276826345544) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 13208400242012121219110) (lf 8781541966586139164680) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 94567329153068)) (node (node (lf 18143888187405) (lf 8855301945472603127860) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120437257) (lf 8855473095452583051340) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 8191246166121964421146) (lf 2023603) (lf 2023603)) (lf 963875882702389312)) (node (node (lf 127005875298467) (lf 8486367065097252634678) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (node (lf 3178789) (lf 8191291226307494019142) (lf 3178789) (lf 3178789)) (lf 1008923973335646294))) (node (node (node (lf 1155211) (lf 7896071240443822080028) (lf 1155211) (lf 1155211)) (node (lf 99517816152213) (lf 1026926274868215872) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701911) (lf 8781280757807751200776) (lf 69825498701911) (lf 69825498701911)) (lf 3383707)) (node (node (lf 12147925139) (lf 8855301941074556616748) (lf 12147925139) (lf 12147925139)) (node (lf 1597507) (lf 1008923970718318664) (lf 1597507) (lf 1597507)) (node (lf 2040049) (lf 936825693675978764) (lf 2040049) (lf 2040049)) (lf 1008905281637974068)) (node (node (lf 14966579355) (lf 8412634130898297126964) (lf 14966579355) (lf 14966579355)) (node (lf 114912724082885) (lf 1117009263874228308) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800631) (lf 936857579513495584) (lf 8523800631) (lf 8523800631)) (lf 105562176995392)) (node (node (lf 12550774955) (lf 918834385582129206) (lf 12550774955) (lf 12550774955)) (node (lf 119311307415701) (lf 134699301470216) (lf 119311307415701) (lf 119311307415701)) (lf 3424565) (lf 126450683035659)))) (node (node (node (node (lf 1204363) (lf 1080989262411497483) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 1026920777310224438) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311441649815) (lf 1103490770423824406) (lf 119311441649815) (lf 119311441649815)) (lf 3424597)) (node (node (lf 385041) (lf 8855355975473992138780) (lf 385041) (lf 385041)) (node (lf 8120705079) (lf 963875879414054976) (lf 8120705079) (lf 8120705079)) (node (lf 15101313240) (lf 891787497707929608) (lf 15101313240) (lf 15101313240)) (lf 85770967400476)) (node (node (lf 12282159251) (lf 94566456442924) (lf 12282159251) (lf 12282159251)) (node (lf 125908377247941) (lf 1080990361923141704) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574799) (lf 7674593214670058078230) (lf 69826572574799) (lf 69826572574799)) (lf 963870385144250422)) (node (node (lf 8338730055520019054755) (lf 1035926877187555380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040730831) (lf 9150593984532266614870) (lf 16040730831) (lf 16040730831)) (node (lf 1720444884563509310) (lf 8191237165519779430438) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1008918473160097803))) (node (node (node (lf 9463472261) (lf 774704903854850076) (lf 9463472261) (lf 9463472261)) (node (lf 11216124835161333678096) (lf 9150666024534118629430) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769429) (lf 1103500666968145956) (lf 66526963769429) (lf 66526963769429)) (lf 3359079)) (node (node (lf 5435957257) (lf 1026906483659063324) (lf 5435957257) (lf 5435957257)) (node (lf 1564735) (lf 9150593972437638709312) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 7674701293364533772296) (lf 1859747) (lf 1859747)) (lf 819749693805658123)) (node (node (lf 50031738724379) (lf 9150404814656219037748) (lf 50031738724379) (lf 50031738724379)) (node (lf 963883583311200390) (lf 1008918473160212556) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16174948529) (lf 8191237156723686408214) (lf 16174948529) (lf 16174948529)) (lf 102263910252602)) (node (node (lf 125906229502117) (lf 1080962875072053300) (lf 125906229502117) (lf 125906229502117)) (node (lf 132505178595533) (lf 1080989262411497562) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260687) (lf 7674737351848366751806) (lf 3260687) (lf 3260687)) (lf 1026937269984591883))) (node (node (node (lf 1368199) (lf 7822239228152575868956) (lf 1368199) (lf 1368199)) (node (lf 12148170915) (lf 9150548933142830039098) (lf 12148170915) (lf 12148170915)) (node (lf 745557) (lf 1103496271069052996) (lf 745557) (lf 745557)) (lf 3506547)) (node (node (lf 10403111059) (lf 810742496966901804) (lf 10403111059) (lf 10403111059)) (node (lf 105015844192414) (lf 1026932871938015304) (lf 105015844192414) (lf 105015844192414)) (node (lf 16040911015) (lf 8781587002582412951560) (lf 16040911015) (lf 16040911015)) (lf 864790088797028363)) (node (node (lf 10537353356) (lf 954862082686779444) (lf 10537353356) (lf 10537353356)) (node (lf 12101460469257547055112) (lf 1080976069211586636) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1108019663920054450) (lf 936838887815544864) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1008911878707740736)) (node (node (lf 1368229) (lf 918834384642572342) (lf 1368229) (lf 1368229)) (node (lf 14295916739) (lf 8855473108646722584676) (lf 14295916739) (lf 14295916739)) (node (lf 3227943) (lf 8191327260602071187536) (lf 3227943) (lf 3227943)) (lf 1026938372113596502))) (node (node (node (lf 1155085) (lf 9150449837458353291292) (lf 1155085) (lf 1155085)) (node (lf 134152566636692) (lf 105561572573248) (lf 134152566636692) (lf 134152566636692)) (node (lf 69825364418591) (lf 6124994647185017716744) (lf 69825364418591) (lf 69825364418591)) (lf 3506559)) (node (node (lf 117110136283283) (lf 1008900880974020652) (lf 117110136283283) (lf 117110136283283)) (node (lf 13624713411) (lf 1117010363385823304) (lf 13624713411) (lf 13624713411)) (node (lf 130857723248810) (lf 7969759128750899150860) (lf 130857723248810) (lf 130857723248810)) (lf 1035926879670681652)) (node (node (lf 53330676293661) (lf 954862083089530932) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912724033677) (lf 8855446078252865290324) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 999917870841004064) (lf 16712130791) (lf 16712130791)) (lf 117656804573256)) (node (node (lf 26941055131685) (lf 7896161326730020814902) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098995421161226388) (lf 1103478674856214536) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227961) (lf 9060728922)))) (node (node (node (node (lf 1597587) (lf 1117018061242564708) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 100064014581814) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061571222) (lf 134701985955872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3473751)) (node (node (lf 1302673) (lf 8265096193911231774748) (lf 1302673) (lf 1302673)) (node (lf 171531867521076) (lf 8855401031261475225664) (lf 171531867521076) (lf 171531867521076)) (node (lf 1859683) (lf 6125057697579801018376) (lf 1859683) (lf 1859683)) (lf 1008892084880637963)) (node (node (lf 118209782145171) (lf 9150666019036560490540) (lf 118209782145171) (lf 118209782145171)) (node (lf 1026937276964839618) (lf 131949851967560) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131957436235982) (lf 7305676347593705472022) (lf 131957436235982) (lf 131957436235982)) (lf 1008906381418037302)) (node (node (lf 55528894275589) (lf 8412724202890844700724) (lf 55528894275589) (lf 55528894275589)) (node (lf 14966972615) (lf 9150611998930776129622) (lf 14966972615) (lf 14966972615)) (node (lf 3293443) (lf 7969930279830390702118) (lf 3293443) (lf 3293443)) (lf 1035940071326973963))) (node (node (node (lf 11074117765) (lf 810733699665920028) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607917) (lf 8486367067296275890234) (lf 132504104607917) (lf 132504104607917)) (node (lf 136903762043093) (lf 1103496269055787046) (lf 136903762043093) (lf 136903762043093)) (lf 3285391)) (node (node (lf 9731940489) (lf 85770363420700) (lf 9731940489) (lf 9731940489)) (node (lf 69823216705591) (lf 9150611986836148224064) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603336999258325028) (lf 7674728314962298044424) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 918828887084204043)) (node (node (lf 711654513434574986) (lf 864790089333997620) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8486466157489704943750) (lf 1117004865827717196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811059) (lf 7969930271034297679894) (lf 811059) (lf 811059)) (lf 102263642112058)) (node (node (lf 56628540203047) (lf 9150422830154240180278) (lf 56628540203047) (lf 56628540203047)) (node (lf 132505178579089) (lf 126452293746778) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227927) (lf 8191291221909447508030) (lf 3227927) (lf 3227927)) (lf 1080980467862077524))) (node (node (node (lf 1188989884648439812) (lf 8412535038512355262492) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282388627) (lf 1035930177333149754) (lf 12282388627) (lf 12282388627)) (node (lf 794701) (lf 1103512764549021776) (lf 794701) (lf 794701)) (lf 3424633)) (node (node (lf 14161240211) (lf 819749696221659180) (lf 14161240211) (lf 14161240211)) (node (lf 35738356162593) (lf 116554273030216) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711999717) (lf 7305586270103599759372) (lf 16711999717) (lf 16711999717)) (lf 98965375221812)) (node (node (lf 2214846487) (lf 1026919677798449204) (lf 2214846487) (lf 2214846487)) (node (lf 13893198019) (lf 8486466160781729382484) (lf 13893198019) (lf 13893198019)) (node (lf 2007221) (lf 972874282441244704) (lf 2007221) (lf 2007221)) (lf 1026926277485690944)) (node (node (lf 11879620745) (lf 1008906378532159542) (lf 11879620745) (lf 11879620745)) (node (lf 1744981) (lf 1117018060370149476) (lf 1744981) (lf 1744981)) (lf 3375405) (lf 117657073336406))) (node (node (node (lf 81000834017446539126980612) (lf 85767947354140) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228309015) (lf 8412634137495366893632) (lf 4228309015) (lf 4228309015)) (node (lf 123160269275294) (lf 7231799291609604079624) (lf 123160269275294) (lf 123160269275294)) (lf 810733704162213916)) (node (node (lf 12147925125) (lf 7822338316140471222316) (lf 12147925125) (lf 12147925125)) (node (lf 14161600707) (lf 131948912263240) (lf 14161600707) (lf 14161600707)) (node (lf 1974509) (lf 855765297221861396) (lf 1974509) (lf 1974509)) (lf 1116991672963498036)) (node (node (lf 10625756967207516225552) (lf 8855392017465150701620) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 936861435992506508) (lf 9150611997831264501844) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577781943) (lf 7969759141945038684196) (lf 16577781943) (lf 16577781943)) (lf 126452897726536)) (node (node (lf 1351106279510458404) (lf 8486457137089800208438) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48934106587207) (lf 1103492968507588616) (lf 48934106587207) (lf 48934106587207)) (lf 3391803) (lf 1035951068658057312))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117015862219309152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 8265105215404137693238) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470487) (lf 1103489670241091596) (lf 52232641470487) (lf 52232641470487)) (lf 3293509)) (node (node (lf 112710479093893) (lf 1116978477548503068) (lf 112710479093893) (lf 112710479093893)) (node (lf 855784546461073558) (lf 954868680159297600) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690018385) (lf 8781325793804024987656) (lf 53332690018385) (lf 53332690018385)) (lf 864776899422322716)) (node (node (lf 117110136348821) (lf 9150539918246993887276) (lf 117110136348821) (lf 117110136348821)) (node (lf 55530505183301) (lf 1080987063388209224) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177933) (lf 891795194289324054) (lf 16175177933) (lf 16175177933)) (lf 100060390408199)) (node (node (lf 2886000675) (lf 8412679166894570913844) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 1008923970718351446) (lf 5436465223) (lf 5436465223)) (node (lf 16712130777) (lf 7231979452087373643814) (lf 16712130777) (lf 16712130777)) (lf 954875280248963148))) (node (node (node (lf 2483101701) (lf 1117019160485757030) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 1008906380545622070) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 134705073340448) (lf 53332287348821) (lf 53332287348821)) (lf 3514795)) (node (node (lf 1695879) (lf 954848891365916700) (lf 1695879) (lf 1695879)) (node (lf 105015911276699) (lf 1035933474257322048) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876195) (lf 7231871349203642138632) (lf 1876195) (lf 1876195)) (lf 1116978478555529244)) (node (node (lf 14563844233) (lf 7822239241346715402292) (lf 14563844233) (lf 14563844233)) (node (lf 1630279) (lf 8486457149184428113996) (lf 1630279) (lf 1630279)) (node (lf 1657386792661942320) (lf 7305766419586253045782) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1116992772206690358)) (node (node (lf 125906229436579) (lf 8486529193584326639668) (lf 125906229436579) (lf 125906229436579)) (node (lf 53331750395977) (lf 1117010363788755030) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227913) (lf 7305766433879904206896) (lf 3227913) (lf 3227913)) (lf 116554273030151))) (node (node (node (lf 1105927) (lf 8412526031313100505116) (lf 1105927) (lf 1105927)) (node (lf 1080969475564863632) (lf 102263037689914) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136904298930389) (lf 1103489672657010736) (lf 136904298930389) (lf 136904298930389)) (lf 3482023)) (node (node (lf 936845489248239752) (lf 1008892086894460956) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106115691405471) (lf 9150666030031676768320) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 7674737322161552801800) (lf 1892455) (lf 1892455)) (lf 1116987273641295883)) (node (node (lf 18143888236557) (lf 8265006135112823734324) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453641) (lf 9150593979034708475980) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007219) (lf 855768595756744730) (lf 2007219) (lf 2007219)) (lf 954868683447631936)) (node (node (lf 12282290339) (lf 864791190053584950) (lf 12282290339) (lf 12282290339)) (node (lf 1080987069898653840) (lf 9150612004428334268512) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3211553) (lf 8191291225207982391364) (lf 3211553) (lf 3211553)) (lf 116557293273172))) (node (node (node (lf 221195) (lf 864776895194464284) (lf 221195) (lf 221195)) (node (lf 3557187605) (lf 963875879145504832) (lf 3557187605) (lf 3557187605)) (node (lf 1826911) (lf 7305541231908302716936) (lf 1826911) (lf 1826911)) (lf 3219847)) (node (node (lf 46732801122309) (lf 864785691287486508) (lf 46732801122309) (lf 46732801122309)) (node (lf 1581246) (lf 1117009263874179144) (lf 1581246) (lf 1581246)) (node (lf 16712081637) (lf 747674506507845644) (lf 16712081637) (lf 16712081637)) (lf 963869285364187188)) (node (node (lf 86441664369572614550798358) (lf 7822338320538517733428) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 42336231399437) (lf 1026937269984641108) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 999903577189629984) (lf 8121147447) (lf 8121147447)) (lf 1116998268757737479)) (node (node (lf 1400875) (lf 100064014434358) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 1103463281693196296) (lf 48933972254741) (lf 48933972254741)) (lf 3244337) (lf 125351037190155)))) (node (node (node (node (lf 1335429) (lf 1035953267681312868) (lf 1335429) (lf 1335429)) (node (lf 1062946280693907620) (lf 9150548930943806783542) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511405016791359471638) (lf 1103472078591655956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3457353)) (node (node (lf 7526974222789667537028) (lf 8265060165114212745244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107989974220062870) (lf 8855392024062220468288) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287299617) (lf 738665108095631368) (lf 53332287299617) (lf 53332287299617)) (lf 954848891969896476)) (node (node (lf 10256632915856606773254) (lf 1008900880974168108) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747289283) (lf 1080989262411497544) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906480301) (lf 7674584207470803320854) (lf 15906480301) (lf 15906480301)) (lf 918834388870463542)) (node (node (lf 12013854883) (lf 963869284760207412) (lf 12013854883) (lf 12013854883)) (node (lf 14027448523) (lf 8412724221582542372950) (lf 14027448523) (lf 14027448523)) (node (lf 69826438225983) (lf 8781505954281794551846) (lf 69826438225983) (lf 69826438225983)) (lf 963882476215304203))) (node (node (node (lf 4630618117) (lf 136348502573176) (lf 4630618117) (lf 4630618117)) (node (lf 62125695672337) (lf 8855473083357955145782) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769431) (lf 1103489671851704356) (lf 66526963769431) (lf 66526963769431)) (lf 3457381)) (node (node (lf 2214731789) (lf 9150548916650155622428) (lf 2214731789) (lf 2214731789)) (node (lf 104466155389082) (lf 8412724209487914467392) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504007363) (lf 7453250292487068925960) (lf 15504007363) (lf 15504007363)) (lf 85771236130844)) (node (node (lf 14496743560) (lf 8412535051706494795828) (lf 14496743560) (lf 14496743560)) (node (lf 98531217821732469624815622) (lf 8855401037858544992332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194289) (lf 8781505945485701529622) (lf 16175194289) (lf 16175194289)) (lf 100064014286859)) (node (node (lf 12148056197) (lf 8855473082258443518004) (lf 12148056197) (lf 12148056197)) (node (lf 62127843385361) (lf 1117015860944044122) (lf 62127843385361) (lf 62127843385361)) (node (lf 3244301) (lf 7305793463174249873470) (lf 3244301) (lf 3244301)) (lf 1008922873824018516))) (node (node (node (lf 581639) (lf 7084369465202851627036) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 954865381624414266) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454570708) (lf 1103490773108179006) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391859)) (node (node (lf 10134659219) (lf 1116978477951549468) (lf 10134659219) (lf 10134659219)) (node (lf 105565935583414) (lf 963882476215304264) (lf 105565935583414) (lf 105565935583414)) (node (lf 13208400238163494748198) (lf 7674755336560062316552) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 819754097288069172)) (node (node (lf 86322065875085) (lf 9150449850652492824628) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166948361) (lf 9150621000632472748108) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859795) (lf 7969930273233320935450) (lf 1859795) (lf 1859795)) (lf 105562176700480)) (node (node (lf 1035927981061849222) (lf 8855301946572114755638) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107619411) (lf 9150666047623862812768) (lf 6107619411) (lf 6107619411)) (node (lf 3195173) (lf 8191327255104513048646) (lf 3195173) (lf 3195173)) (lf 1008923973604081750))) (node (node (node (lf 1269899) (lf 864776896402423836) (lf 1269899) (lf 1269899)) (node (lf 134152566751396) (lf 1035933474257174592) (lf 134152566751396) (lf 134152566751396)) (node (lf 69825498701903) (lf 5682272789415183171592) (lf 69825498701903) (lf 69825498701903)) (lf 3408255)) (node (node (lf 14295408787) (lf 864785694911365164) (lf 14295408787) (lf 14295408787)) (node (lf 4765294659) (lf 1026938369496236104) (lf 4765294659) (lf 4765294659)) (node (lf 136355549855972) (lf 7231862344203410636812) (lf 136355549855972) (lf 136355549855972)) (lf 1008905281906409524)) (node (node (lf 12819095703) (lf 8486421107193269551156) (lf 12819095703) (lf 12819095703)) (node (lf 114912724082829) (lf 116556688998484) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798679) (lf 972886377069330464) (lf 7986798679) (lf 7986798679)) (lf 112155286896651)) (node (node (lf 12550758563) (lf 8265060179407863906358) (lf 12550758563) (lf 12550758563)) (node (lf 1098997070630109380) (lf 1103472077786349576) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3473717) (lf 136348502523994)))) (node (node (node (node (lf 1335435) (lf 1080989264223535204) (lf 1335435) (lf 1335435)) (node (lf 3288719403) (lf 1035927976699183158) (lf 3288719403) (lf 3288719403)) (node (lf 122609976533143) (lf 1103496267982045206) (lf 122609976533143) (lf 122609976533143)) (lf 3490133)) (node (node (lf 81605370723245044590002182) (lf 9150503880653881835548) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8120705077) (lf 8265105220901695832128) (lf 8120705077) (lf 8120705077)) (node (lf 15101313232) (lf 909801896485847048) (lf 15101313232) (lf 15101313232)) (lf 85767946993675)) (node (node (lf 12282224791) (lf 9150593961442522431532) (lf 12282224791) (lf 12282224791)) (node (lf 117111747289221) (lf 1117019159478976584) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175194343) (lf 7969741119849947774998) (lf 16175194343) (lf 16175194343)) (lf 100061598367755)) (node (node (lf 1351717) (lf 1080962874132348980) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 1008923972731666518) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 7674737338654227218470) (lf 3162371) (lf 3162371)) (lf 1008918476045942860))) (node (node (node (lf 10000343173) (lf 8264916049926136627228) (lf 10000343173) (lf 10000343173)) (node (lf 12953460909) (lf 1080963974583681078) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 1103503965503078436) (lf 66526426865737) (lf 66526426865737)) (lf 3408231)) (node (node (lf 3288604689) (lf 1035913683048022044) (lf 3288604689) (lf 3288604689)) (node (lf 35738356244535) (lf 1008911878103760960) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 7969849198544423469064) (lf 1876069) (lf 1876069)) (lf 819749699509993516)) (node (node (lf 102815008792731) (lf 819754096684089396) (lf 102815008792731) (lf 102815008792731)) (node (lf 1035941177349128326) (lf 1026932871938129996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1085498367919390896) (lf 7674737329858134196246) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1008908580172857402)) (node (node (lf 125906229436549) (lf 1116991672091082804) (lf 125906229436549) (lf 125906229436549)) (node (lf 132506252353743) (lf 1117018059967332442) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293455) (lf 7969885257028256448574) (lf 3293455) (lf 3293455)) (lf 1026937272601968724))) (node (node (node (lf 1630343) (lf 7896026204447548293148) (lf 1630343) (lf 1630343)) (node (lf 12148170899) (lf 1008908577555562554) (lf 12148170899) (lf 12148170899)) (node (lf 745549) (lf 1103500669115629636) (lf 745549) (lf 745549)) (lf 3252619)) (node (node (lf 12013723795) (lf 9150395803058917769260) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 1117004865827602504) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 8191327221019652587528) (lf 16577781959) (lf 16577781959)) (lf 98960878764039)) (node (node (lf 10537304204) (lf 963869282075738164) (lf 10537304204) (lf 10537304204)) (node (lf 12175202411205714526218) (lf 963886874530332756) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2040053) (lf 891803990382395424) (lf 2040053) (lf 2040053)) (lf 1008911878976176192)) (node (node (lf 11879637129) (lf 954863182198407222) (lf 11879637129) (lf 11879637129)) (node (lf 14295916691) (lf 9150621013826612281444) (lf 14295916691) (lf 14295916691)) (node (lf 3260711) (lf 8781623070961850581072) (lf 3260711) (lf 3260711)) (lf 1080981567373705302))) (node (node (node (lf 42334217805837) (lf 918820090991411228) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 7822338327135587500096) (lf 1499191) (lf 1499191)) (node (lf 123710025162959) (lf 6272568599774962565128) (lf 123710025162959) (lf 123710025162959)) (lf 3539327)) (node (node (lf 10537312389) (lf 1080958476085690412) (lf 10537312389) (lf 10537312389)) (node (lf 14161584323) (lf 117656200593480) (lf 14161584323) (lf 14161584323)) (node (lf 130857723052202) (lf 7969786150348663422988) (lf 130857723052202) (lf 130857723052202)) (lf 1080962874132037643)) (node (node (lf 10625612834976808796176) (lf 8265096207105371308084) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 130306155323533) (lf 9150593983432754987092) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130775) (lf 1071975465952673824) (lf 16712130775) (lf 16712130775)) (lf 123154362794056)) (node (node (lf 26941055131661) (lf 954863182601158710) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098997070629994644) (lf 1103486371437723656) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3277113) (lf 9329164378)))) (node (node (node (node (lf 1597603) (lf 125353386295396) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 8412724203990356328502) (lf 3154468903) (lf 3154468903)) (node (lf 9076770979996205891734) (lf 134703328296992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3490135)) (node (node (lf 1695889) (lf 8412670146501176623132) (lf 1695889) (lf 1695889)) (node (lf 1531963) (lf 9150548936441364922432) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 7231862342004387381256) (lf 6913040483) (lf 6913040483)) (lf 1008892087766876188)) (node (node (lf 118209782210711) (lf 1116987274044571692) (lf 118209782210711) (lf 118209782210711)) (node (lf 954875284410613892) (lf 136347898544200) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1974385) (lf 7010555464011580047382) (lf 1974385) (lf 1974385)) (lf 1026920779659116598)) (node (node (lf 10773132750418740527108) (lf 8486511179185817124916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16040714439) (lf 1026938371241181270) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 8191291208715307974694) (lf 3318163) (lf 3318163)) (lf 1080976068271767563))) (node (node (node (lf 13221601413) (lf 7527082315773431414812) (lf 13221601413) (lf 13221601413)) (node (lf 12953460881) (lf 9150449853951027707962) (lf 12953460881) (lf 12953460881)) (node (lf 14564384981) (lf 1103500667102363686) (lf 14564384981) (lf 14564384981)) (lf 3375473)) (node (node (lf 11879456909) (lf 8412724189696705167388) (lf 11879456909) (lf 11879456909)) (node (lf 69823216672815) (lf 1026926276613275712) (lf 69823216672815) (lf 69823216672815)) (node (lf 195719848296484) (lf 7969876220142187741192) (lf 195719848296484) (lf 195719848296484)) (lf 954857688062918700)) (node (node (lf 837756402579759242) (lf 7527136372163099492404) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 44535120453701) (lf 112158642487372) (lf 44535120453701) (lf 44535120453701)) (node (lf 1666396739890462770) (lf 8191291199919214952470) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 105562176553024)) (node (node (lf 10846928735012479320070) (lf 864791188845625398) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 132506252353681) (lf 1117024657037197402) (lf 132506252353681) (lf 132506252353681)) (node (lf 3277079) (lf 8191327250706466537534) (lf 3277079) (lf 3277079)) (lf 1117009263874179079))) (node (node (node (lf 1122437) (lf 9150404801462079504412) (lf 1122437) (lf 1122437)) (node (lf 12550824099) (lf 9150666026733141884986) (lf 12550824099) (lf 12550824099)) (node (lf 794653) (lf 1103503968992739416) (lf 794653) (lf 794653)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 8412535047308448284716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477601) (lf 1008922871206674504) (lf 4362477601) (lf 4362477601)) (node (lf 1892581) (lf 8191029985643268849676) (lf 1892581) (lf 1892581)) (lf 918833285130780683)) (node (node (lf 4228128799) (lf 1035926877187407924) (lf 4228128799) (lf 4228128799)) (node (lf 927853687049044106) (lf 8855401042256591503444) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023543) (lf 999895880608120864) (lf 2023543) (lf 2023543)) (lf 1035933476472012864)) (node (node (lf 1450149) (lf 1026920777310076982) (lf 1450149) (lf 1450149)) (node (lf 5704933445) (lf 9150666050922397696102) (lf 5704933445) (lf 5704933445)) (lf 3391789) (lf 123154362794074))) (node (node (node (lf 95118293082253) (lf 1008892084880998428) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691307031) (lf 8486421113790339317824) (lf 3691307031) (lf 3691307031)) (node (lf 1008928926440472734) (lf 7305586267904576503816) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 819740903148535836)) (node (node (lf 14295408773) (lf 8265060173910305767468) (lf 14295408773) (lf 14295408773)) (node (lf 15235342531) (lf 136347495645256) (lf 15235342531) (lf 15235342531)) (node (lf 1941733) (lf 7969849205141493235732) (lf 1941733) (lf 1941733)) (lf 98965107228724)) (node (node (lf 10625756967207516209168) (lf 9150539922645040398388) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1062963875027697804) (lf 9150621005030519259220) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577650871) (lf 7969786163542802956324) (lf 16577650871) (lf 16577650871)) (lf 131950455947336)) (node (node (lf 1351106279510458380) (lf 8855392018564662329398) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232775721031) (lf 1103496267042521096) (lf 52232775721031) (lf 52232775721031)) (lf 3277119) (lf 1080987064931844192))))))
set_option maxRecDepth 524288 in
private def p21868 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3aa62ac8e7e9d4f12ac25480209d4b041c1394ea381f60fc2750c22d03fd3a7e22b87ec847b08f41754e9d8ab216323ddce2b0f753a6e12982aa854b09341524e6387260efc0554e4b8a061632333c2a91cc50e36035838d0b6105de72584cc80f305dc3338078827f04fc6814601895a13ca2dbc5b70c020b0a74cc035011d3a5e28783809d2b14bc1234e7d8242104c098465f89fe197a25ac4b51cf93a4e17f82fd0aa93a461c883369d1f0f4c1f74e8d830617642e881be9d170e7c19b4e8984a209ba32ac0530ca93a1e28084f89d0b0b1c0554e7982e639e2741c1731bf53a0628e8e53895a13e2728c5190155380e283858c8cdb033c090466982de014c71b417982f201ec333c5ad0b8d19961d0851c8cbf129c27c45bf84fe39442df81c48caf13f427c465582de02aa329ce5b02f119461ce83348c7b18f40c3464f84fe39422cdc3230a160dfa088c1111c06166a299c5330b19193600f83208c8f155c2c6463d8bae17dc14c461f84fe061c2df8e508987130c191453f8c3e14fa31dc5bb1ca10dd6060837501210be6179832285ef0be417b8554851f0de42c64287850e1534147404d809a193a11ac21b046918e602b8e5280fb019403e405b8092016a02ec04900b906fe02681be865f013c197407980ca01e21abc06b06ad0cb6027832c838701340e141c1809a07020e2c04d0389044602581108227012c089407b80ca01ea316c65f0ca1189e32f86388c0b197c31645df8cd2177a2fac6570be916c633285b08b2f19942cb41678c0a059a301c6050c0517c630285f08bc718142f146258c4e189230fc6270c3d185e31386168c6b191c31d460f8c8e183a317c6470c5d1676336859c8c4719b431a45f98c4617e22fbc63d0bed172e31e85ca8b33199c2cc45cf8cce173a29fc6550a7d170e329853e8b3b193429f41678b86059a003c59d000d166e2cd80068b33166400345978b2e001a739c0b1009239ca0c3c04d030d3946065804b1ca116262bb8588836f015c0db409180da0242139c55d04e5073e02a81ce83e301c40f84df780e237da1f8c55b07e10cde02b83368243014c090408f80da023a046c06d011913162ac84c487ef156c1fb43f38ab60fca1f7c55b07dd0fd62ad83f484e3157413842758aba09d209ec06f027904ee037813a8673015c19c433b80ae0cea19ac057066938062ae8e009bfb0bec6fe4de580aa379273fc50b0b1939ce739805a9cfb12cc0104e7b8a02163219ec05706791806311860092270074006832291d72354489829711d516d61ce84da812f16d404b4e53818a394a73cc0c51cef0e4c05545b98c7a16e273ac0ab017e055a738c4cb1c97179c31b4e499ce205f20c3c21f030d184633386109c7f110c24d45c187261202140c2810b8101f6011807c8b6316c404b464f9c7e07022f3c6690c9e14fa2ecc049004e016a16ec5a70bcd08d616e82348b8301242e086230bb206fc00280031c95170602485ab0b8239222ffc63d0bfd39ce72d81768b5f169c2d745fd8cd217f2087c049016205740bb810f1ce316f42e44e6f856a0b9a32ec65f0cb916de2db80969cdb12041c9849a8ceb187c31386748c2719a43094e6b849a0a8a734c1cb0511399e0b7828c9ccb15ac23685949cc705ac16a4e6183b20a22710c24f057a0a8a335c66d0cd6388272fc91308e2243271bc3950155176e1d0847c8b6702740508e3683d307a404b85b30bb539760b980aa8bab195c2ea4e5b8b92169e32b85a68bf719b42fd4e5981520b522d6c6670b59395e6f586289cab12ec723c53f1c8e18a2729c3910155392602d8001021d17a6039838f015516f632b85bc8b3f167c2f445bb8cca16ea71dc05b012e38ec2d145d19c921742728c163021d393e33285d08c13199430445b38cce16ca726c177012e38ec2e2413f80de04fa2dfc5bf0c7a175a725c10f00b616ec724c6650b45391e336864c9c8b012c087403184d200c40cf4e438b3e1762720c0b902ed38fe2ec80970b3e16da0a0c06f0281061e0c381be828303540a04e3d8466025c2f28e3b8cca16c271cc1df05d538de01d808c8c8b027416a43c7878e164a2d0c5a10c8938d623384969c6715842c98ded9bda1612718c1b104dd38be03781408b13156c21e85889c5b112c7064e2b8ab61632714c3ad0a51389e030812e9c4b046c1464e238ac61612710c5610b2917ae33485ea9c3f03e470dc55d1c3538762b783290815386e12882709c3305cc1684e178af2383270ac5770aae11142c44e1381f6054a708c55b07a610fc07d83f09c1f156c129810104e138362ab85888ca3194429f46158cbe1852310c66d0c41186633686188bdb197c2f64e0b85d2382612280aa8a5714ac2c64e078a861632702c591078f148c335866d0c7d0f061e0809f078d09be2ae826e9c0718f42df4e0184a609ba6ffc0a3014e00826fec057072e0cd26fdc3a1015537e62a4854f083910861c983c4883710842a5841a86bf01cc17a835e86db015c179833686bf0db41c7835e836f0e4419a41a7836e069c0104df7831a07c26fac65b0c5719a43154df38a1e16326f8c5530a96072c1464def81a603740a94ded8cb237ae336866a9bd30f541eb80209bcf08b42944de5831a073a6f1cde313b210e45034de3885e10c44ee4de1845a07f26efc3a9075a2d1a6eec32906a5) (q (ReplayFast.packedGroup 6 0x534057807a82f305340bc4c998a9e0fd2649cc9319320cfc64a4d5180a6014463e8d4d867e320a329c65300b535160c181be9a87144c2654d358a260aec7834c5398b20d346294d038afe3c3a679c5090b19335e667836718d5203e6b483471ad51dd632985d88e47153c2a4841e82eb1a9c0ba87688e43127c25c428184420a02261c0130012130a384c3d31d891b162b085908b57143c04583828b0f1b1437c819b103114fe0cd84be80bb1c8c2d5842500ba139427684eb0a7e161c22584450e120eb43d787cd0ff21ff41e583090c37127c70e84b90c56186a384c01300120c8c02b805500a61ef440988250fae0c241948d3104fe36422c3c7090e3514fe2d58445089613ac27287230b0e109402a8053051a092439087af0f9a1fe43fe83cb0a7d1c862d5844b00ba1c8c27687208a7f127c29f47239a0616aa390c3ad0f7a116c3ff471f80a601440944709875a1c8a2d5c5ab00ba015c02a805300a21c7c66b8d431b42373c13f83471c2e1c222d5c05d0e3e383402980570836029c2ba857909da14743ba85ab0e420d443bf877d0a261e123bac7130eea0d146a645778aee015c02983d3083d16ae02b805300a2335c64284031995017602e85ab1c191c8602b80531bb6374c2018d448b57017438f80a7013615d42bc84ed078a16ac67987208e3f029c05287ed08fd0176222805d014e029423f84ed0b57131c053809b00ae01541e2851d1b3e37342648dd880bb161c2c180a7014a026c02b805500a6014400980090896111423f880f09da0f146698dcd0e3e0a1c14684eb04b20c8c1688dc705ae00a41a1829b0b560172407c0a7013601540298013001233cc1e284e109ce1df43dc880f06460c246ca827f1a6933ce02a805319e5340e2258d029a9b015c02a80531a7609fc6cd4d4980aa014c128828c9a7f116c3884d1b86123642681c77108b61dda3d2c45b0f4914fe2b7853f1c391c7e38487130e3e0ca427287208e3f1c44384805700260024275871f06460c246e04cf39b3e09fc69f4ce38306337e11181c0901b37fc19b47f782be0b6c72647dd8aba37ca3e5c15502ae0344717473587a615fc2aa473187aa0c82395c30709711c760aa81530076024238cc07300e2394a38ac2270a491abe30286428d0b01b4038850d036a084a106c06d00e208dc0d4820c80ef01dc67d87350d091a2e30c840c8bf334bc13d8d1a80ef01dc34585f88d2709fc6c7459b80e601b400c800b0b360df2345c70f014601cc03885490aea3c822fcc68b08f71fcc67d84590d5501de34580770293201c22987f2827f116c3e241358dfa0394355407799f604fc09a85f900ee33f423d858902921a4a23dc47b1e461a7a23dc13f026a17e403b8cfd1c2a052605180a100de1f2c23d8718827f04d40a48e15027d052670a87ca827f1f3c23587dc826b33ec1fc807719fa028c050801700de11ec09f8575039e0b5438e87150e560af40a481350d5d1cae696827f1b191c7638e87e308da1fda38ec46908e2203209fce0d089617e41fc80a3014211ec03b8cfd00de04fc34887b10f5a11a438cc1350e2b340c13f8d488d6f337c13f8cf28bf3005c27281ce827f116c231869e80ef01dc09f8718800f17e4003413f88a61c7203bc68b0e5633f405180a1003201bc67d86830e3204d4220871500ee111c7068575067a1cc42408471027e35442018d4c80ef110467d868300ee1ada387c44d1c19110622087ec80ef1cc409a80a3014201b40378715090211c467180771e3a1c3a792cdeb0b253c7603980710cbe01b400c800b0a023c72791c45b0d213c8627c84fb09fa147278fc5110b253c662838f189e3b0c8c1c045ef8c5e17ba78dc43b1d7d3c66039806d07720dfa6a3c02300b533f63458cfb002a02840908e1519d31aac22c87f282931fdc15e8718828f06a4109414580da01bc0a3814519fa05246744147828e351a2d5c5f90b553c5e13a8f1583ba0baa345c0a105aa1a2a789c4590d3d1d4e1e2837e8d170b9c3a98cfb0d161164341468b88b21a2a3a9c719052a1d4a345c2950d1533ee0368ce180de055266cc06d00de054239ac4590e69051e67d814d19c105160a2814719b13c4601f80909e1f046c1e983ef083a107c1ce836c9e1b06440c985549e1703f413a4f09807602fc10380909e0f15a42c94f05873e0cea781c53507220f0a102c2051e03062c0f8466b8cd6196277fc5251dfb16843304efb8a0213d277cc0db1c5d3bde0b480d502413bd61ce833a9dbb0e5c76e4ef3855207c2778c2c504b20aaa777c08b02ad3bb61758e790935345e13e8d169dd7127c25d4ee9899a3b9e31186289cab127c72a4ee5889a1252771c0f904e13b8608082709dbf13f42c64edd85f60cda76dc49b092a0bac73c82e69db3155c7254ed78aae3b5627f858c8f770fbc2a58e0c864b1eec1924e9f832e09ba3cec5571cf50c9674f879c863b0c7400883249da70dbc1e04ed186e20c92767c0c101211eee28087ba9d9b0c2425c47ed8aee38323ddc7ed08aa1eea765c2530561114623884509d9313fc74e4ec784a609c2762c31507e93b0e08d84238afe108a760c57f05153afe1e983f09d7b15842c24ebb862a131275cc57f02360a2a75bc55d0b193ad625384f29d67151c2c64eb186060fba757c57f023610fc20e4ead84820baa755c1a91d11) (ReplayFast.packedGroup 6 0x10dc576504d80a60144096504b961210a45ca504985261c6a823cb61085a2b9a813c5610ace158c5194dbd81f6112c81383f09acf10bc4ab49839306266c234898e930711b4235898292d725ac22e845312d1123e15682af00e20982244c06f00e20aba243c4871b7a123c6b344878912121c6b150459aca36ec2458dbe84c3097c1308020a0870eb46f34f4980ea3d22820c5131c0940fe07d81569cd315f4734503d845a149281dc4710d8940e61e9843d07dd40de2898522a06b3e6c1498297139140ce1498a1c966f112c59b46158c2a190a818c5110a490bde010825f05ed40be1948d42a05b0eb42b4851308da3812815c49f1dd618a43178deb0c4619847b08d4307fe388a814c2c505cd409e2a58e2c87e710941f94b3781f60fda55bc45d08a62cda513ca2705222ada812d02508ae114c5a35025975e117459e453d8a7a09aa811cbb708a62f1a7cdcf9b1569408601d80bf0119407e238846b1729286e50d8aaaa03b406c5d784591189406e229845f117525ae4b5845713213e3612c8f8d01a20ac280cc14f07e9405e4c984531339405614a8922a0234044422845913214046229845f10852cfe808845308ba2cfa809c0fb07e940465a484571761403e8078a7b08ae2a8a807c45308ba29e26facdf50b094036437845310e11cd612c8734a017156c701500986060fd276dc4491db5401e22f86a6a00b03fc0105003860603841fa4fff9ffe225c22e88c49fff119422f8b4691233ffc22e845f112140068008a7b08ca21c2800c45d08be21a27ffcb4108ca22fa7fecffd12d611944224ffd88ba117c41f4ffb96d2115c5934ff996de3fde22b8b2c9feb155c12c85790aa93fce4fb845313f13fc67f8845308b222727f8cb6508be226a7f7ca8708a62a227f6c45714ed3fae22b8b2a9fd32db42298b769fcf25d422b89669fcb0f2c5c545058a0a3a727f0c4631fc128b61498a2c9fc703841354fe188aa116c4594fdf88aa118459f4fd988aa3f627a9c2f51ea53f7622a8bb69fb70b14787c1cb1e1d3f6623089689faf116c22a8bae9fab118459e4fd388aa118422d8b349fa3115422d8bb09f9f11545e04fcd88aa266a7c6c25905623e3409e4fcb88ca23f27e4c30712a93f1e23088969063118c4184fc588da16427e1c6610c6a132a7e0c24b0ae216727dfc24105c93ef622f89769f7710e44aa4fb984b23ede2be828c9f6b116c4624fb388b621127d8c57f023610727d7c2410a6d3eb61dc84969c1338241754fab856a0aaa121c24301553ea62328b249f4f11944b34fa588c222427d1c46110d121ce14b88729f43096416282ac9e1f15f47874f9f9f3e3e84445845d11393e8622f846516453e7e230845b08c6223a7cec8a508ca2caa7c7ca7708ca21aa7c0c29712cd3dce7b9897f1f1e2a427b9cf811ee53e6e1488a249f3303040474f978aca2a827cac3a3092527c614889f09e773cec41d4a7f852e29fa7c9c5931f230ad41724a7d852e29f27c7c2911401286e1488a1a9f1b096416582aa9f1710c42c24f898aea136a7c3c5851d7a15942b38a109e8f272c7a34f8581520b4a514c29314513d3e22583ee8df31be47a78f838ed20a4c3814f81852e0a4c4e149cb852e272a7bfc293138d3df614b8aa49ef70f640104f79852e2afa7bbc29512953dd62b682bb0b253dce4a08295124d3d0e7a189489ed33da44a34f71852a24aa7afcf5f12e93dbe2898e329edb05a406a813c9ed70a5c5464f69852a24b27b3c45313313d9614b8aba9ec70d042654f618ad2144c2c84f5f88a625da7aec2cb05153d6e235846d16ad3d66217843915b53d5e1ed8554972311c45c84f5587b604742114f53808a0c8a7a8c29114293a6674c812e9e9f0a5c14887269e9b10c47194f4b9d7a16142b2898e9e930e8c1c14f47957a0a445154f45852e2a625eecbdd157d3d0e14a892e9e830a5c5ec4bdd852e2f72783c5131e0d3cfe14b8aae9e7b10cc21a8b1093970a4c4e54f3b852a20e279cc433086a109c57a4f378cba161279ac94d12660a544d94c5f8f820a4c3884c2798be121c2478c269e6715842b389368df31b4c37c82950d9d317e612848b18bd3cc6219843512c53c0e491829512c5194e05886529cfb05c473e4179815e05e26a1c5691a85340e21f8d0283db140c0f647358ab61cd2228c0c51e0508d61e78450829b02dc11a402b80560532797c17305a501f6056807c9d6b13fc75a40dd82da03722bbc43d0aed3cb6229845d0f211e7e283851f0f3d3cae01e81b89e53138c19b42a580ce01a41524f27844e0ba2791c19b04011e7e27e879e9e1f096414441ff89fa1bdc0ff8f0f0daa08b428186b09e1f07fc36fc22705d507fe0ff84fd0ded07fe28186b100ca01a40ff85010dbe178c325852907521b6a774c27f1a893b162a9828c9d3319b40984e8b8742394e0b9847c808301040854e4d88aa118c230888c97c315bc2b2856b17c1105e2bf8417051937b625f8ddb8d5e14920dfc183044206fa6ecc0bd1d310bde2aa82f71b9b12c40104dc78ac237b42c84d9f85e606da6cdc4d31d15037606e8e2e9b2b02c402d4d8f8a0212cc1ad84f283db07b41074d8d893e3bac2898ee899bf132466f4d5180a635441a183471a65334e19f8cd282f300ac0bc4079815e01e26b5c05300ae106c05380a508f935a6143871a829b))) (q (ReplayFast.packedGroup 6 0x61c10c8d0d1a3a081469045c380a6015c02a8d1300a231d4053809b0eee0d1c1948d150ffa138c1e245778aee170c89747af8fbe1eba2e1c5c300ba015c02a84090802366422584eb1a371ebc3bb805700aa004c00487f90646346a2e1c05d08ce015c02a80530aee34c438d857909da0a343ff84e509d6154c12487fd0ff21ddc211849f0f9a15bc19484070b8618d46a188089a6309fc2bbc0a70136015c02980510026002427684eb0aee1ddc1e28d3718fe0d341a88d311a72112c191457789da029c04d83c50eee13943fe84eb002600246a88329064615dc3e64d498afa3522898cee30d371ebc231869aa25f38543e64ff18afa136a6c6c5691b193a5e0458e969fc33f847f84ebb8a163aea896c5790e1d1dd60588774837f09ec0df40038bae16a402d8003038144ae31584bea25306a41375127818a0baa892c44907e1448e22484948cd719ac75e4151807e010c0a8512189ea37dc26d511f80da01cc1c0411d823a107c530841c9eaf43ac7ab511d822a0a3288dc11b1f62154c7604d6583a60a3205ec0bd012135766ae8da905be35926bfcd7f14f21184543511988aa11843c95035a06a3da288bc295052e24da888c11705a1430e2b090c29ccf04640974a019cce2802874c3d71c5d407e168816b02a92ebe07d8cd89597407c8748bae947328e456550e7804204e4247506984b242527f6c4a70989368e2bf906897472f845d14d339a6610ac21b8a669aff11547f64d7d86260f541fa4cf780de01c41584b49a1ce2d2267ac073222133c607c815683f705cc15641f783ee368c67b81f91afd07de0fb81f503f633d20fbccf103ee35f288ac39308fd444e0b58e2ea2230bd4010510f859241c2886c10722170fd4884c55304e1441e07d904b88920fda733d04b0872399a7f5c09d1fd5430e5f090c2a20b0ee47674a61873a0cda51cca61056e28e2881ce2f02a5429e07c81529fcb429c7f28b6c9ccf275c4ee843513c927462be8e66937b26f44e85101857226e287fd0f31dc543f6548845b156939f673e8128a1f72a4415c8a509fa3418c7e850f9851a03642aa4f578afe3d5a87bc1f109f143d60788020a1e7095412b8020a1d7096c87550f180aa433a1bac03f06e910ce47c89170866241a877c171025d43b62bf811b20e2107c0548336a1d7097401049d1947e0af44e850e988da2e2a5b2cf5b16c9439e22d845d16591fd640487f508d21f6a872c3cf08e238727ddcf31052e3eea871c11b1f62106c1ec8336a1c3022c1bf50df82360a1a86ec0f904e9436e2a98288a0a33cc47dd8297052228068288a009f773eec5398a9108662ad27ddcfbb086e10d453550d9a04e16126aec2d905b6357286bc2b905412d965ac847116c943565ba8b9308522c1a4dec2bb057226f2869c11f0845434622a8a589ccf0a2473382d0a19f014c05282d1050d2e8e2b18ba295032a0454950cd8ab2392a468c29711a142de85b8a8ea1970c2458d50c98772126a84bd09714e9431e21b845515f941ce83989729a6729942188a8498fb34cc63e83471a613e5e75e8585052e3e5a5d2c5610aca2e92862cef702a5430e2b48ba0a183027416950bf8a9a383285ec2f306713c9e15a8f26a17711547b850b988aa265a85bc29712f942d65b58457165142ce84d826e879b0f341e58a94a1530c2c85450b1933211544bf50af952626041488a02923b24740cd89b29bdb0c246f64ff788aa2aaa7e4cfc912cd3f7e7ef84551fed3f7e7ef8b6ea0ff41fc1014fcf9f9e2e12856c6df0a49187631a861c9fd7027c2404fd59faa11547f54fd59faa2db2855c44d093542a61848ad6a14f0f341e78b6087770eec1d980aa9e87285414989929397272c7a150a5a11e27e2851c57b0aaa37362578dcca1430c3c1fa440d8cea103284fc10d050d427610d80bb1c791a2e3458658a137068c0d78020a13326d41498a36a12f0a5c4b24a81852e26024f8c9f1150142562bf8e24a127141c1c14f3f9e7e2672848c29712f13e6e22d8b7c9eff3e6c4d14f719efe0a5c7b84f7f9efe25124f8c9f112e1286e50d8998a11f1154509508d88aa2ea2792cf250c7d3f467e88b78a117243c22a8904a113021c0ab47df88aa1f7a843c45308b6240a842c0fb08960fc2841c4531229420622d8ae08403066c29f820120ff178c319504f88b6413a83cc45b20f141f622d845315b928661488a18a0f71abc294507788b641da83cc45316cd2da62298b68a0ef114c4ba507583363baa839c29113e941c620e841f073a11f2837c1b11c0141b677e8528a0d7094c771506987b21552833c97708aa2642832c46d1ec1418e229845b16dd41861488a1ca0bf0b4c156505d8ad22bc282dc6230c7d2d265bc846116912d162308b44968f2d1c22d845d16552d1e5bb8461168d416681b8efd1c45415e31a84cc9fa70a4454f4b239fa62c8a82ac29114e53d7e7ec8f5e863f003c00f831e96472c8c22e845316412c8e591845716c9414e0298055051912ae25581a509894146512843313c93eee8288a889e633cc44b189a3086625fa798d0531e623eea829c95b086e25da828c43914c9412e4fc843713b9411e22d845515451d4e03680730132028c3a94f5980a2014c0974f39a0963ce47ac9046a09f114c5b5426184c20aaa825d051209e412a828cb5916ee10c456f504f8856) (q (ReplayFast.packedGroup 6 0x12b427a860109b6062c17d8dfd212a07c40d590ea845315847c981ad8cde19c4339862b0cba168425f85850696148a0b2c1e110ca09340cb81650cde19c42f5865d04d6388c0708425025a21fc08d8431115505960ef882e812f025c32388c4812f21c414f81970526216c1628ef104b2079c7df88c31e1e23042898eb9115640ac45f82810a261a7434c81ad106e08a41178097206e0ed47b78dc702ca0e242db409790b61a7434c86430c7e19746f58e231e0e3d84212846702ca446c16188ab0bfe11cc04b4281832e1494320862b0bbe3bac45f81ad03fa20da0c8c8710ff223142b08281117e0cdc75688c306a6089c11b823f106e0ff442d8e89108a066c0c88ef103ce07f42f085e30cba181432585850a7e14a41a5887e832320dc461836b0c82149428885131182072c2be84f50c0244840f88191212a37f21b5c19b0c56177c29f8203060601d41b5888f07060f141ac838087fb1fe44628293108a0ef613a81011fc10d4e1758870866f21c43fc88c50aa2152413788450526216c19b8289058a219412683531d5a230a1a9c551212a22ac2a48289056a12741a984ad11810ed6218887e86a715847838f6f0cde19c42f3862707fa350a19bc8710ff20a04462855104de2114149885b093a22fc2b0869d0d3206ec0e588c1066e230c6c685130336133431a86270ce6190c7b08f07206e14941c4816521390cde45f81cb118206ec2a8849d0a9e158434f8047048221fc1da84b306a60cdc75e865b0cc218ac31a872b099e133444783290a2222ac29b811b1d863b041de8e5c876b12cc43f88bf093a153c1a98ebd0a32196c29b862b076a1cac44748b385920b8a401c2b503760a2218dc6350ce50a0614084e90ff22314253831a86a721fc212843121da22aa18dc4df118221fc46184c506a6223c1d4831b20b10d4e75d889d08aa22ca18dc5590d3e011c2188437115622741e9831b0626155487590f310b60a4c422428189d2230c40187f9118a15842a685491c62131442284df06060a4c43f88c110b615fc455843106523dbc2c28dc70cc219640b2860f0c6a18641a983551a8613441d782810a76103a3fcc7f9146313ac45f47f98ff21394460849f0ad2144c5188227046e149441b86410c8618fc31586271bd63bac2668f07033609ec4228e8910b528c627288c1101219cc417cf911e0d2026289849f0c5e18d42d084b91a86148c19f887e9007144c26f88c08fff06c474447fd89ca230417282b50fea1fe627688c28feb3c1c72b8eea891f02ec1c48e3c81ab014c24780d500411f7e5188ac3052226c23e6c2ad0a8e39ea3e4c9db08a627723d2c0c300a205cc73b419383e2064c27947559abe356c2048d048e9f129c27a46e788a61d3a356c05300a21f2234dc45b008d170e02a80530d59169e38f86e70d363d6405380a508fe011c2d386ff08da170c37f84250d9f11b433545c380aa014c2e146ad8f9a433a2d3c0470b4e1d5407d845f0d59169e14986cf1a7e03ec2d346cf88da109436746e78d363d6437387db084a015402982930e260a1c15a86ed0cd51a6e34d87d9008e3d6422587a48e6f11b402e469b808e1c7c34d805d08b61f0407d90068d373d64023846d0d36112c39b47cd84b20a32367c6cf0f5d1f2607d81288f5f015402982868eef116c22f868e8eab011c39bc45b0f8d1b3e15a866a8b870ad42e182870d9d1c6e13e8d888ddb1bb4023471580ae01540298d2f1a22132469346ed8fea11b423587c88d3720bc23687d88b870154029827d04f634622d3c45f0cfd15de023845b0dc5011e2bb8803008e1f342d386ed0b8615fc82445c38aee200c2e185a70dda154c02a8053051a41222e1c0470f9a015c029869a8b4f011c3e6805700a6170c2d385530d37107c21f87ae8b8715342d3cee12261101e233866a830f168438a4047808e061c02a8053056a09f46b44187880e1bb40c387fd09be1fe42bb88030eee10c42b285850cb618ac2e1804700ae01542d384db0a9a15f4404871b0cd609fc2048ee11a35170e24e85511d3e12ea2d3c577100614447198808880f061c3fe85771006015c02a8053080e1c6c2be8287080a0ad426d851110123d343bb44078aee0a4c401440580aa014c2a885490519061e2bb880300aa014c0c3871b050e101c3768297080a1d541628736880f061c38d857710063a240cb81b10ff2127c25d862f0cc21ddc2188e22880b061c38d805500a60a1c15a80470aee200c2b283f9014e0294126880908fe10143ff84e90eee1fe4218849f1c4619ac32d84070bcd101626380a700ae147c2898f6f0a3a10042018dd2830f10142bb880305261bb486e818704e910160cb80470aee200c2b2827f05261bb40d887f9093e12ec314862f0c46198426784031c45011e2bb880300aa014c02385a70dda0a4c14b871b0eaa0a1c16282b510121cdc1268f59084a170c2bb88030aca015c02a85850cd638cc32c84050a2213242ce87fd093a3fc233cc65b060644aa2d3cf590aee0fe40298051040b04a4080844e808f15dc401805300a2011c14986ed040a04a2023c05300a204a402a80530e360a1c2bb880300ae341c02382970dda081607c818782021a6a023c05700a6014463f80b10e36170c1fc8679014e02940238755058a202423f8d3b02c211cc0be85c90b8a169c2ea85b10bb2) (ReplayFast.packedGroup 6 0xa542ae892901c2078c09885410a8e155c2ad844f092e3074730441583c6105249bc83f08c2210220acd1b092e05b407085570ab604c4094844f082a046c69082b51a22125c2ae8d23125a24dc335846b1255348e2b3855d0b0a19842d08d231d5a34c62ac85430a82155c2778d2f83b2136a691c2270a2214bc7198525136934862ad855d05ce42ec4a04d1b81c2346c0f18131082604a268ece83073213ca68dc16d0aba250c68d82e6983b0ad4233816d0aba307268dc2b50aba34662338c1d8cd6263a5fac2db05b230725f6cbed05be2fd22d7c55b21f901f62d7807c9a27117c5bb4d118aba156c682c945128133f62ae8c5b189a148416c8e33222d2b0e22183ad125928f677584cd032e06ec0f248ad915a38924a2c455128921364cd8459109924fe0a58e6a924f0d6427948ad8ab2155c0e584ee8c170a444f243e7807e0dfa1f2cc330a6a30aa1c7c18303850dbe2ad855d12e6046c493432f86de03041c783c285db391c25c4097812e231a0b6c16d038a10940708130838b078c175416d82da2b0c02f83e710da156c2ac832307ca0bb42ab84ef03c2076c0f184c7115a09a46158c2918620864197860b1c8607141499054915b151c2ab855d1a090f96561805f07ce21b449f83e5084a15042ab855b0a8a22b420f8b60927f10942a08545127e10dc456841e87cf33f456185570ab615740f081db03c60f9c51e8269128210dc4a743e78a82151c2ab855b0aba30bc1f388ad051a3dca51ecd1104d228f2688c5470aae156c2ae90951a220f9c7b94d11988e0b7c60f4cfd9586151c2ab855d19fa07840ed8c2f04d2341651e8963127a425480a4cfd8aae156c2ae83e715ce31e64aa829714c92b0e21280e1025a0f944564a3d8aae157449f898c915b155c2ad855d1ee6046c49f8b60901316b403d47fd839e079234ec5570aba22b21dfc5590aba1ff44c3416d9d5a20241df842502da20bc34e83b7015628c623c8494876f11dc1db84928d3b109434e489d817a04c20b6c809084a03842ab855d127e04d44c687d9113a054c24a816d093524fe2ad8d330aba24fc14b843712e51ba614b86e8927f156c2ae8d33052e255a462c1730929230e2ac855b0aba3f244bc48ad931a22762ab855b16c203944574809884a0384095855b0aae3ce408d855d1d5a414234ec5410a8a00640518f29083e046c40443bf884a1a741df849a8d3b3ab4030842501c2155c2ad855d1e721a7482844338aba155c2ad8f310ab210cc0cd8b7d1e7a2f1a436c5590ab60be2422c45515fd04d607085570ab6157466c81350f8920262a38808905f15042a2805300ae107a404ccf719f905b60b68e628ffb0394456464d8ab61574542894301ca21b2007c00f0c991fe618a83ee8e9f3d5c01041fba0f612fa027c16d03f5012e024804b009e31fa0b1c16302b631c216ec2dd0bb11cae1e9871b8afe046c20f440d8ad610342ca4427879615ac732846d084e103205ec03501791bf601e8ece8dbf0f4c75746c99e3610ec02183ee8d3b046c09646998a2615a470245178a2e180232ec54b21b518be5628a3d057a2732302c391067517fe0b884808b6f2074364819b0df916666918c790692348228ccf0d03e10b7616e82328a2b396c02d42a3813a02a41e140d981b20482127c24f054512f60ae8e491c89121e016807a88e709fc38d446f807e0a3c0484397890e411219ec39705f60cf21fec4ff0e9d0fce28a846f0b210f461e889c1052e24921e8c295052624fa1b5c11b025d0d4e1e88598866f01140dc430ba1e60084076827084530ea418381918a461abc25c409790e2025c1148191118a13b4461830b0a02223a185c8c10616089c28984ff117e127c29286410c560cdc25c430b85ca0ad47838673101228c20c8c09709fe08a44608871012e0d4c45f849f09fa230c289819106d6140c280862b106e223c25c819b0616211444e83e3820209d2114c4e309be21c404b887f09ca14044478503106e231446188bf0ac20c1c1d48229076b1b7c29442298c82190c315865d0a7e1614114884486d71584320866f0a4a3c9c2c943539c7221c219bc30710fd064627e88c302cb1fd47938280812f21c40c88097108a15740b281df066e230c2998536866f065c0d888bf03be1ff44628337118236343fa902b03760ad413d88ab10b615fc1288288866f06c445f819703be05940d481a310fe1ff446285610586227425684f51c1e07c2161c309086e0a7e6fa84be8503144c6ed8eea835b363413d87f4830f072c14341658a2206c445f819710fe059446084e5118a158427188c3035a164c15a84e5118a1444114858505c6061c3304229884a10dc218889d1156040475f416582ca230c1208fbf0ffa0ad411488c482cb15a424f8eeb0c52188c265862b0c8218bc33085230a4a0d141138e230ffa231204bc19110e2025c432816511860a0427688c48503065c149885b1f7e09342b084e9117e0ad4271887f1182127c140859508ce0a7c32d8585084a10dc218889d11560f4c7d8429f849a18ac2f585e7097a09ac1e483e3060603841fa889c850319bc338862b0bd6179c32e84bd04d60f241f18585060603841f9889c8453127c2b085931c6619bc338862b0c4e3d8c25e41658c8e2314149885b032e1a7c02381df03aa059446084df0afa22fc43f82290a22)))) (q (q (ReplayFast.packedGroup 6 0x3a0a6c4c15d1ce5327e65e8365197500be011802d005e327a6b4ce930669194e0ae865288ef0adc15e8a748837055401d815281a7034c7bd41c183820a1a1c8c47709320e4420d4d19823615fc68c4d6588620ca47e18e2284e704041f8855307aa0f5c84d82729abf034409e4d5180763e6269fd0351efd34ee5658bd29a7329cc4f2829112c5348e00f81f09a4341fc25d4d1d822e09647ae4d1b84a203f41394d19839637c420f9095066243ac02f812e9a27143c10a4d1188c621f267ec46116712e265c4846d17550a2e2a58553051532fe5ae834d1991064624f819099330f4c3fc4c57887e3afa626c23705d5312e862812888ff05cc23f4c49a00e011a25ec4bd08c6344a623c0211bd2428261bcfd71fd130b6060808c9857143c8704c258aa2152414445318a62091a1cdc51d073613e260ec5010c01306e1b88f1086db14ac3324285831e0a140e7421f89a60db46cd84ef05fe087a609c0c51c6d2fd616281f097db14c41e240a9815202741e24bdd82de048210fc4ff098907060eb82e2830b061410f81c0976305cc240461189162bb210dc15f043616c21abc61106ad2dde28083c280ff01fc0ab4b5d96ba32fc1a38dc496bb0cfc1a18cd094732f744d6462f8c5e297415b8a32937718bc15d82b9137526f64de8a389587127c2674a57a1d63b02529c1190259107608f857f0839293e08d844e944b00fc2ac855b1da1280e021810a8fd31fa410949f58a82151c146486d807e21b24a4c2b102d60aaa09dc4ad1f11036e06d813a928b0aec88049339406294c15b8a92924315ac82e48b186460bd41bf47b188c61194593474385a2437a372c6e1052e1d0a34fc69f0dc91e5e0838cd88d7303e466c46b38d660a5c35c478b852e1b723abc2970ead195e03980710cad1d1e3a387b108ba1e2a3a3c45b08c21e5a34fc2970e8d1a4628588b0828f01b403881468d1b1a34231846508be1e2c78c87b08d1b1a44230845b0d1a3c6434f48b1862a447a3c9c8b10f2e114c3c948b188ae11743f147e98016005c45847ada2321eb422b878a8d471fa422c86a2916308ec0dc48ad8a061c62106c64d041a01da432c50b0ea5218e11b807690c31fec22987e88d3b096467b465f814601cc0388f2087db0fb4191464d80e201bc76545af8352437229bc31519323aea28aca8908be21aa25ecfb51149123622f845b113d1216242845908aa2182242c86308c6293a1dfc3bf14ae117c43143bf88b2114c432436f917a117c5d8416d890a12347024161a01a117c22c8aa2826b03ec77740bb80e201cc32f408f842602fc047403d82da03842ab855b0aba0dbc134813505260a5c01e80bb02c224841df89ff1d5a3dca1dfce3f0ab624844eb853713f105862ac85430a82156c2c58a8516b627d41738ead056a2d7c5b187f51c662d7428881cb01cb136c6fe84f2817700f41b78135052e0a4c05d80e508aa2a52072c36f026a0a4c01e80bb01ca115450240e5807a0dbc13481350526039405d816111620efc2b082c310f5058617382c9058a00f41b78269026a039407380e102a612f460d8161186512f62a0854703a20504146416181720a5c0f18bef08b6049205dc0e11c7e156c490845b214900f607082eb06de04d414b816d04d20a4c0b0864d02ae156c54280e501c6039c2ac8a990aae299c18480bb007a307c62380b718ae07842278bf90906049628a817e807b055c01e85590ab6157418e83231dde007c79540bb8aae156c6158c1b186a30cc61780bb089e00fc4368483186212f41a38c13024a2fba0b0c2eb1c7e2b0c2ab855b0aba3dcc22d89c8826b155c09a816105d62a7c71f85ae82c304d41b782690aae156c0b08b611522156c2ab8e3f16ee3ab45738b830a6f0eb40ef8c3282c3077c1b7826902da30d407280e7026a038445681530d3a14dc0b048ad9866306c05c88ad04ee0a6c2fa85c908b605fa456c55702c2283c77b893282c3306c71f88ad126604942098bef186e058473949338252304c0eb827f185122b62ab88ac882b11545c5413581c20dbc49984150a6e054c4a2826918360b6c616816b02da055c05f81350aae24843ec8e750aae1f6461a85430ab6162c2278d1d092d25160ef84148a6f0384490869c882b24cc1b78269082a25140b6853701c215642ab855b12922d845ce869d15ea055c184803d144a2fb41a38bf505be307c17c8c2097eb15642ad8c4705f23122512c5410a8e04946b249498a82151c712811b03a604a24a2cc2b05be306a499c36f05220b5c2ab855b0aba283c7b98e3f115b116c512436f8aae15741b7898d0aba155c71f88ac924315042a38e250236075c09448ad9346156c2ab855d08b625fa29bcc4d05be30921b7c16d06de14dc2ae82eb12862fd42ad855712420b7c4568c249243156c2ae82eb12862fd42ab8c4d115b113c68c84968a6f0dbc17580e10ab2157429b8949052a2b0c497453786de05b407082eb0aae156c2ae8ac31ee614dc4a288ad082914de175855d0b1614dc2718511126624844a5849f12a2159c75e8e330cc209ec82b49338a222fd47198932958715042a38e250236076c09449338aba445a456c2950aba22b44998923052a15745618cfc915b15042a388ac882b308c16f8c4a86df03842ae841505ae0a540f1813102520dbc60e84430236116c7b44c1d882a) (q (ReplayFast.packedGroup 6 0x1016296813b052e101422484458f8211543f74405827614b414b80570b4e1cac61b413b880a04ea0fec3cb0ade127c18482ec827713b427586d30a5a01440fe856d088a1dfc3bc813b1eea19cc2d08525044e139440c877c8277015c02a85110a2604ec3be444589ca1112239c05700aa014c2fc4445814a0b4c369852d03fa0aec2e180a700ae015428e8599104a1c5413f847306920ca46c584450fad166629682bb0522015402980510b321bcc30f81e503521b0c1168d1f04fe361230fc1df21ba1a941f184630f71166602a869283fb13ac36980a505a614b40538055002600243c2882d103e0a4437f84e50a3a20a40fe81df1c021cf41f182b706461f1c38a8309049f09fc6c341fd85221bfc02b805500a601440f2819703523bac36586290c6618ac11685fb0bc619040fe852903ce0eb474d80470e7a113415b824f0b32187c6c246938a261a4c38a46d38e5a3d64222844d0e261cdc0234687893e0ca425c8ee71a8517e62398d268b8701540298051194a09fc63d452d8bf21da439f85c30da63e0c343874b0862014c02a8287056a14b43b2876d21e23dbc7dc875e8d0f015483490f08bf3170c27284050d0e1c0c3af873f0a5a1d9405380a500ae015402984410eda0b4c28e874b0a260ca423985f8880b029402a8053050e0d442028ff505a11a1e70a85a68b87170c0d88759032e1a1c82687330dce011a399c73f08861134224874b0ed21d142b282c28d0f040407c86868b8743741f186868a5b31242c180a500ae014c028873f09c61d7c2e187031f061b4c7708733059a1db415e8f1118f6349c38a852d068e34a2788cc490e7e138c3af85830b863e0c36987031dc21ccc3b682bd014a0b3402b805500a2004c004847304fe0ca4652874b09d20d241a18d8b1b0e10fc1914ee184a6383c77186878e8a118c34345c39dc2170a102c05300a208140974ee18a823b7a624c4ed0ed127ae2008d2a90af2144149883c8d5b10fc2d346799dc209d47958f2f1c36154c12b8197084a1124225843f0cf2426c356804718923c442c289eb10ad3c462b285670e2527ae32d862b201212fa42bc45f0d4119e66fd8ee10aa6428478f8f2b089611247ff8dfb1dc2154c8508f1f1e5610fc70d86790aca159c4f5846510ad19e613a81af1bf63b842a990a11e3e004c7958449084a065c7978f111122161433c8da29e5f040470d820c9e570404794cee11e43154c1f845198a3213e278fc1011c36384451ec15302ae3bdc51e4f1184aa3b82786c44309313b164b089918526278a4c1c9831d8a2642776c58f1b752da622d8b689b932eac22a8b729b832f3c2298bbe95f72c142298afa99f32bfc2298b0886cf33e46e483671b811c8e050864d05a1107e2bf841f0e46154c3a745219b9614846d54e638aca398a766cecd1145368e6f483f48e9f368c3a744019dda10242008db69ddb36e42018dbe9da30b6c16f8d1e9d9b39342328b289407010450184c49d9715e47164c6f88ba119404b40c780c2031a0b1c163191205746374dfb835209d2153c0711bf5036e0b582a701b53b164d28471130937e6235846915ed351e6a38df89d87119423088789d83066c3fa4ebf9f3a118c7e34eb987fe10046934eaf8ff2153c75d4ea388b22be274fc3d318ae10fc3958cbd05e60fba523c945148d107623c841c828b05143554e8b803a00440854d4794c21c8a0d0c1a103560082438c0ad1a8d093e15b824e8a2b1454231845b10e129f653e896c93e30f444f84e77852e2aca73acabb1e8226a25ecca6d12ba0a5c5884a29935228a45ec40d781ae2f72205c3cf08e2102a731c5670ac228426e1c5650ac22e326cfcacb178132f6077900497db15ac7e24ac38ac62b0a5aec0c517d914c606285309463110c518472b887e1caa364c58316b9145e27e851682d30f4c364414182d2050265cc25d21f12e8e27e90f696bb15845d14ac795d62c042368af8943737f46cf837e86e33dc450d403f807e0bd41b8832086a3152c762434f869e2d741a48345068232f21a7cac706a20d3c1a58cc686a337041a88cb8958f2b1c6e14e61888e124a72ec3a30a51396e11f82ea9c93144c1e34e4787461a62721c44707e1127624e84b881b3036433683f09c7b3bb41734e3781f604c2345c68b0b0938c62248ea29c4b15d47064df58892126a65fc49f1d992b1e65f8dca87cf0c741f383229233420c48c45ef897617bc68c4a359e6a2b1c4e7829714692b1e1488293158d2fb61ca8bec9bb7127c7b0831b8636350a6e9c51d09e50646289819083d301a40f443ed80860fb26cdc5131e0e0c6c2664d19849a09aa670d0bf04dd28f605e812892170ad4233911a905f0b1412c8eb8905713fc7f64819893e19bc338862b0c4e28f23d0c90d09da242a29ec19b0c5617ac29e84ba8bb7127429c8f1f09e90db61b68ce11a3205cc7f585db224e38fa1b6c17306da176a2c3c54721290db60b983a106da20bc240436d9a32055c1b6809b07421444233858d0a56140428184ff05d6089c1e1849b084a03e407d85871b8e1f1c23087a08b0f20ac40c87c10b0e37b43c0436d8aae13941b64d1982e60e8479782d104b212042bf90531a3120be221882e9a3305cc0aa8e8b074212040378d191b36199268cc17302aa01bc79783a109023a2c2218d189b37398c71f4ce199c2) (ReplayFast.packedGroup 6 0x125a099cac708d611c4576409d81f204aa001c1750f52000c0ba8a4513ca2c7c15e8783013a03ec70886e315ea054c5848e65026619bc2fe8e20813b0274361417582ea130c00185a70b720a4c3de45b98f1a1c3437141758006130c2d381750b721cf415e82930dba3844371895712b61d94367473d88e616e673785b88b87275422e89dc8b731c344f38e110dc627644ee8de30d9d169e36184c3800619e42614577852a1eba261c4c3013a0a543bf44c38f0e02760018797020e0f8c13881a903460272001c0031025081622a8ae68007000c10284778986275a102c0030eb21154102447385262592001c0c91026000c23b87590aee3af432d85fd08e6169c52044739d7a196c2fe84730b4f388409990a68aef2ba422a8b0088ef109407c90dd1e2a04c20a0ccfb01d31cf424a4003800603262bb85c28007000c2128057004b054c0a0812a8007050c2d38477059e098c27784c70fca015c67f827504e207540f081df1b16294c65b8da904323be401280b30006352c2dc80c901d11f962d38443186e1f24352c2950d4a29923acc9d708aa276a2d3c7e5103e169c3ac8878903f11dc40f85a788c6169a40fc889110e21f443d84710cd5206628d80aa8fcb437407c81530282078409444778fca11dc4df4813908a2b9a3f7c0270ca511de3f2847714751f9652382b7128a279a3edc46515ad1f6607d815702a602f40a081288faf117c44047d188be221a3dec7bd10791f1e149895a8f8308fc0554679820219e23dec45912b11ea63d488868f5f1ebc43347b988be2c1a3d9c1011c351ebe22f8a6a8f53116457f478d90a2117c4ee478790a211644ed47858f0a119422f8ad28f0b21fc22e88768f0308e4055477f90ce116453446c38d8634e21b1c40109f5015602a8cd706c60da4634477d81f611240ab849b06ea0fda3bcc10702fe0fdc1f880450e611b0e36189bf052624f23bbc45315fd1dc6531845d14d51d966b3895a813b095c08390dd035e1c7c3b2809d0edb02440ab476983c2312a3b2ce2f1c251a560b58695092e0ddc0aa475f82d6054a06ece3101f6112424a80dd02a51d66443842b10f51d3e7618acc801300246d142a780120a9a20fc009083d1d2e004874e8e8b002474f41a18012068239fc00919791cf60048e3c848700241214273801209ca069c00901a51ce60048dcc8e6f002485147338012382a396c0091ca117a600485e88e4f0024609471f8012311a38ac00914ad1c4e0048ea684c300241304711801243fa185c00906151c0e00490e68dff002467a46f980123a12379c00921e50eee00483ba8ddb002487546eb80123822373c00921350bde00482f68dc7002476d46d980123a0a369c0091cf1069e00481a681570024055402180120082365c0091bd11b0e14b8f028d7f11542308ad08d77117c56f46af88c6118443b46ad8aba3b7a353c46308b621fa352c45b14d51a861f4853c8d37002424b8c1305d51a5615184968d27116c584468f88b62c1a33fc46115ad187e22d8b028c23115422d8af88bf30ad4735417582ea26e22e1c8790b4f116456e4405880a29b22ccc5571be515de22a8d108a5b0a5c4af44c38526255225acae714ca0a544eb447388aa290a222c45715b9030606083c2886b156c76f440795ce42a45884405852e2572200c00909690fb607682cc861b102430842cd801242ca102c29312b105d6149893881370c3c1f7405d8012040c87a405780ae29cc4df829301f224f202bc05701f23c0a02bc263052e34e202acc9f18c9014e260858c80a30d0c6c940098012385410286ed00b9011e3578eea80270bbc18640098012004c20081df00a2011c13a85a6808f011c202877680a30024009809b0b4d00260ba80090136014422a84630d29014634784590f51002602880131eb2109402b86610b42196c2008009046e090438f80e102ea089c02986e30ee21ef435f84730a5214f402a83a90f661634285878680af3af42c285650fb5014e23080090482196c330862b0c26168402b83eb0a760f2c25c878d0fa2014c73f40578cb61154004823700ae0c2436c853d0d75015e18181df10561f92029c22700ae156469890311025004e1f682cd008e014434d80530dc610d462f87af00260ad420387c680a70b34023809b0eed014622280511eb21124356405181361a9c0298051025204042bb447398be1b8a21ac439086a1dc2211c5011d6d101608085a688030bac00443ed88863d62166c43f1ad505fe0838f211d4905ee16a82e680ab015402989f4812705fc049817a849f0d0c6b64205889a3d620bac4491eb104ee3148eea814f100469640a58116344a009c05700aa014c1a88422801314b42fc8009052a101400987110136118c33f409b80a6014407c8128802704ec7ac8405089210fc10240098a5a04ec2fc8f59080a029c052809b0026002439387810b320b3439c82b708e6170c1a18347049e0fb419487d9087e110c19184c3008e13a486e8175078a358a1f6c05300a2004c41384df07da04a2127c05500a6093c692459984a6383c77185988bf304ec2028f5921e217e470f8e0f0b3117e67008d49084a387c70785f90f72118c35245f99c46196c315819703623bac3d984630d411666353857788c61f02202cf5902761be402b84050b32169c39585768b33112437184550dd5))) (q (ReplayFast.packedGroup 6 0x1c4e460845917551a162b18565153514de16c85248633216c22c8a1281ff1a4429b8ebb01de03fc389421380e201b410941b58d0a06d210bc463042d06d60da831893cb10fc74747e988864322108c50900e201b43f4821093b711841838a649383119422b886e917f22fc53b845d151123fe53b845514f122fe22d846114f50c66285826f0aa2095c12a84c506220c6401042cd859a41e484648ab9752116445f4881910210dc21889729103255c2158954907f2d7c2188ae48ee3118447f4731907e115c421447391021dc210bc45510dd07d604c82468167085c0fa80b2856311cc158408582ae02147778e3108921cc41fb4105915611645c340f3820a03cc38948dd8b561bfc61548db909e11944e0488d91b6115446e482591a2214c22b88588673209444642fd86720bf41f744a9889205021f6c25307d9129625284a8857b387c15e40358b0600d23cbc4491c6d102e2b5840a820f1e5c0834679836219e2498c3b921251f7e23c8f0c8507009c6ca40d78506035a16ec3d5214101260248e3a843f0e7c10f41258162049210dc0b7043502ce05982dc891324c43ef40d589120352130c48904c125a622c896893ab0c241838a48918f231c57b842b15d1231e218843716c50dbe1b7845308b2231a45ac45308be22d242ac85508c6115442c485593ee116442a49bb82024424892485d90ba116450a40f581ea1b9c13a430b9fe6116c84742cda0f22dc20e4c6f3059906560e48194859b0c2c00d82cc87db0fb4763495985ce228674c816f025d07ae0d78f0a832b07ac0ca488f88b22c82412c453111d1ec645087b1104924de49b84631f4d224e4498ecc819f04c4067812e8c5f26ec317489f92b2227a3c6cb8908d62e42367c6cf0f1a2d024dcc9a7052a0fc244fcfa9113d22863d888a0926324c41498f769263273414b8930926705cc17342b7926611844f98a83056e2932081c9b913de11844fc405d820606bc0d1805c9373117422d89e89107220c7b9410384de09d408186f280bb1bcc02e8270935b0a5c4e24899935a229c2308898935b118c2328b2c934f3e3c2318fa292b3118c7d2448d88ca3cea23bc3f108ee12341498840891b1194149896688ef118c2308293107d0fc61f889e908ca21521f8c46308c2214a0d3c48d08ee2dc20bfc45708ba2eaa083c1071afa05fc1f883d7034d222622f8888928b06c486e49399c2203ec51e48e7887e0f4c04d873f18ad2346232845913d922e622490c89137118c22a88b886eb0dd424d489588ce3e52449c46308c22252441c45b1a7d2206218843716b50af62ae8ee301f20af486e46c38b061b0a43fc0bd02ad1d66843908a87b71d647de8840823b0f6c08e487d838204a243bc3d710ed1f963f28b4308c22dca43dc87b16ea1174594487b88b62d1243cc45b15c921de0d981a5004121ce22a84611675219e17384950da6126a42bc6cb10a31cfc89242cb822e0b2c14346c585921b12423c2c905cd04762bf811c907b0a5c7fe482d91a2239a414c43f193112a62548d46904f156c07d844907ee126c679837586ea055a296c52d14dd20962308892903f118c44147e588b6117459347d1847607b23e3c29713111ef622f88828f5f2d9c22c889e8f530034048478d88c22dc20c9c19309ed1b1608b828682132d9436240f5821203d23c3c77f07e20fbc187873e8eff0f54365873f062e0fda257c4b10a9e12bc39f83f08ee32bbc2158ae08ecb119422b889a864305a41908e8e8eb3118c7d9474f81ee1bb239ece77134103d607a80208e6f08fc171470d88c6115445a425d84ba447237ecf6513511b7622d8b7a8d9f117422d8b248d773d144c346af90e6211a2d3cf791359130e0d78d1a88ef123423188be847b2ae414b89a681930ee40528c2b1ea616aa02bcec704a609bc0d181af0aba034c0768736806b015c76280570b4e08f4022800308ee00d442b80c908be1f1c3c640c98ab61b8c224858d0132028c5bb849a806b032407d8e1119f6055c0a98ef7026604e4094812b006a02f4212871f0cd6097c0f78faa88ef015c261885708c611da353cf3105262802261c057047a011406484c30526255422d895a819315840a082eb05ce109411382b50b0a19ac33084670b42397424b4057808a015c06446a587b21cda2e1c95508aa25622dcc6af0e9d169e626804488e725246af423d93ce11cc0228057111219e42dc4057a0d6000a022c6c3008a000c02b88671c1e170a02bc295000601142d38e0f0d85011600186c300ae3b1a001c0450f52011467c8273047a000a139c04504e62c243e886c3008a09cc584878300ae437477181af0aa61bcc22e845b15ae428457342738d8601143c1827310250af612b82bc8aef15dc23186ba8b73118c57445778d4e21e2022c0450aee16e414987bd019319e406445b9808a1e1a2bbc0450b7215dc2dc80450f1916e636180450b720a543a0827310ce170e2318a648b731b0c38685b904e7112413945b9808a169e428846313ad106e21d8e8e808b000c7568044847b0b9c11e82d502e605ac24b8fad02aa106c767404580061b0c02b90dd0aba3b8c12b8255057a169c5d7910d008a1c7c2e182950ee1169e02b86c321ba15747718257057a1a9402b86c321ba15747718257057a130e4eb845b13b90af60ab8cf31c061bf405e81759cfa) (q (ReplayFast.packedGroup 6 0x132c77384ba803f007c0228d8e811f2514277401f803e0114259808f09e613ec28181f0811f0bd40478028808b00a40228147013a1ae402e82f302790276014809d02fb1ae402e409d805201140a3801f05fe02742d78ba2813b011404e839f09ca385419d409d805203e400885af008a054c179910d013a03d43b6409d8662113c77b809c828f01cc17d805c827b140488f8e9700ba035e2598d230bd1011606b8029008a3adc09e837919e104f60148ee301f2154c2a88cd90602017206bc02900e601741ad8045808a13ac06b802903d63b8c07c85530aa2421418e830119b21c4207ac09f0a390116022855d0a55011601490dd03c203e44a284ef008a0c747088e131dee04a2022c023221a011206bc02900e6017417a808fa21a2c8a022c3c104e60b3c26a81e101ae014413d81028053108c07a80450051015e2148b7c808b023c129855d0c9a0fb4749801d20de008c26b8057027a11043028044827b13bc2c085330fbe04f202bc443089a1602022c045027900a63568028808b013c24c4029811e41bc707831d01ea38040f08029088211342dc834f05463a62014c08f1c0207540f0906f1c1e0c740f5864d07da007400f8ec704a6008c2ae84ef00ae051c022817d0051011602287da828f0074091814682fb0a8c09e4147827a0a8c726831d07e212d40be8050828b08b414040f5811e383c7cf402983c200a41a7408f804603d40d483e3011e13ac0da8144811f03d40d4808f077a1134670408f81ea1f7407a912904aa06a4047823b0a1208542718dd90ff9023e01180f503520f8c6fd912903d6140c0a381c909de140c13982b7063a0b3c04782151bb235442fb80d6811f140c2a8854d0aa6023c30082fb1a5d023e18e808f043e0c020d8c299060a2df207ac6ad01ea06c407ec9bb03d6025478e80fd0392068c25986fe84af23045b684591149085e10b87ae836307ac2ae882b036209d413780ed0aa615342a8825504ad20ae07a89bb0046224c41589a7056e0fc435b8295032e338475f489381ea26ec0118425089a20ac75f8893056e22647b787b09057008c41584e51e560512415c0f500461134224814593723afa07ac0f51fc103f613a826f01fa154c2a6855102891bfe0f88e86860b0c141848b4a85330c1c1848b2a84e3377c14c4257905613fc37f8518828b157404a85010a3103d601182cf02020f8c13881a30a9a095c4538e2d137a051407a82dd1ffd229e08083e30362065c7948425087e398c2ae910b1cf60c0c14f8890912f13f427b42b7934e0adc15d83f090cf116422f8b34827b04f482f47c9914e2df227ac1f109e91bce44b845916791ade44f88930f621fd444c46958ad239222f4c35b1d0d13ee25984fa84db2b2c69d8d9f08d22e9a105c39909f5008e0e280228233140427a4077875a1242011c0771dc6082c136825304ae01dc01181290232440a105d0dd00ef01dc2f4802308860daa03bc2eb0d2a082c17580770bd2008c2218866864310ec20d82f306411a562f4802305ce110c0978119061919e62808753080117de26c81e48bd319e47f045a98af61ce426d435d87260f0a106c8c908b22eda06bc0d7041a0d0c1a68db481af36c465883471b5d008e0118f1701ad008e07c8022861b3a2470082d4853b05cc34a429996362b5c1d58b0881af008c07c80d6841b32cc19f8cb4804719e4011417d84fe31f44f7817c805f2b5c56c802f0cd501de326807683bb397c48f417d9a9a31fa011c1c50045036e4fa8d9c812b01cc1ad81c8805f2b645688471159d008e75682eb1c723a244ac8e391c02008c744844f005e0b9a011ce3900463382017c42305aa0a8c0b98496804738e413a812303b208dc0f5823f011a3804137825503e23a2410686f304ae15442a982630b52139427581dd05ce036c4f98023005e0c041ae851c805f0c7437f8e868047160c16b8d8f09f60c741ae847f00461f2409986b7005e0254186827f1909008e0288023053a17dc64989c1053205f4245827f19050d8e1e183950bd2028c1b149f59b5a34f46a782190b7d023e28184f106b6023a3edc7db110d13d61cd84f4938333046698cca89ef13d427b8073080117ce021832281af035c173430d992232a463a8cab061a32b20bec1630be617d42dd85c902fa27024f9ce59067527b6299834e8c7b18f413f827b1a5518f668b8d8a8c773c14180405180a227b214cc2990c7a17cc63b863b191520fe863883e93d319fc573402989ae3a4c6ff8d68804727a40118027005127b64f68caa826704cc5638df91615082e1058eb693db329c19f8ca881af09c406b812880a301441a683471b2101460288d968bef3194635833f18cd16a60ee89ec812b0a742f985f71c9e16a46ca805b10e202546728cdb1dd2339a4f7c34d068634da4f4c29d0bee16a46ca887113d105f6057817c93db02a417581df1d1238040bd4029805233ba4f4cced068e33aa4e0cc711922193c644496987261252460c46308aa22ea453c46311910776175912d089a33840ee895891470e9c5a946798cf20f8a447cb6b08b2228a439c873216905fe0bf8b3908a62d0a3b2c765111e222a435c8a708b22dba434cfcb10651cc6398846512d1216e4e08a7908b221a2420c85b10861154420485b88c611644ba47af90d61164543408581f60212386c70d0f5d) (ReplayFast.packedGroup 6 0x1d432b8ebd0b0a159c799820111c5195e32d866107ea19162d0852507d913de28882b509ed181e16182ad01b612dc06b832281b73ab41618501223e0ab406d860702ae054c0408139026e100412282e505aa1472303c0db05860ab4280911f01d6100417285110c0e0984171835b16ba0dea303c2b50b3f123427bce331fa10b562808359072a0dea06dc2c301b60b9c3af82d481b70b9c16182ad0a02447c075911302aa123416180eb080239643229113056a038428084b71fa23af4719865b0a220fd427b84f307da37dc7808ed31ede19542cf81e5024e00d406d83ad20cd167e11384b7006a3f4475e865b0cc20fd42d083ed1c52419a1fac2930a7a2232180c30102a508ce1bc90188027004c119859f0c0d0c0687483f485cb363c77d81ef0041091640c8244855b03dc84442458a020c04279409f8a02381c32b8245058e0ab404f86ea855b0b1c32b85010df21cb449342459dbe151c17282ad048a04dc2808e070cae1cb449387328b73010c1ad832289873eb41dc850719f609047d782e90db202041b6421f843e0fba130c2610e0511de38e84c31c5d0b0e161825308ed12362c186a688ef007c215c8550526210219bc8d308aa2352130c1ef04c10c6618c845f066d0f461e8845308b220da1e8c90f08be20d219bc45310b10b0e00f82c3066e0a4c429829311a10b0e19b83d11ffa0cdc49285670dc202740cb86e312ce0b0c4a94337866e0a5c19b829508ca20e219bc4650855003e0078336885710ac149847718de1a0c371884e885719f441d89370dc631ba1cfc1c72129027604e80370aa10276744809c86430c84395435d94de24f483a882c813b00dc04e80370b06007c24689f086730ce414989ac8673250c14a892883af03c424a409d85260a5c46d4037806e0b5c6378338806f3b24756839f006e0d7444f839f1d5a00dc1ae81d7189a40a417382b508561094175823f013912c628880e4885712c444c85b90336158475e82c3053e196c18389d50bfa14f449f888a86bb37d489184490726065409781170901075e1cf8e89126d042e24f902e806f3a242bf844308560dac175803703ae0d7412e810a8d17144c34545e9832a03c2258c86908c220c21cfc023073d065606183c2823b12c40ca401d803a047212fc4b30bd1026e1ea809a832b097c0ca4107820e1de234dccfb0d351a2e2b28d6481a305540ab80d122251a162ad8e4a80530e4c014464da01e0a5c4b546019fb20a5c6bf45f79ed625ea2efc8bf052e3d7a086c10d0619037e12c813901d604546f780de8b5f25a424d4563907a40022a8c85b052e1cc219cc867067115362b285630f8e1a12295c5831f7513ee4d38297126d04b608d8443025903ce2a780f307e9135e0eb812e86270c4c1f7409d813a126a26ac0fb113a40fa211c423085e10e457b442388462c2a261c7a90f950d768918df5018a0d7225ac131149e04a2252d1230b8237d2242c3d3087e15fc08d9070888f049c43f44458236110c252442b8886046c095442388622e5a06ac2c503de03541434407884a0dac79c43f1892a2ec417143eda17225f21f1c4671c390ef675e9098873f2094149873080fb01f443843319a660a5c440430d8aca1a2a072c4ad01c90c061ac80aa857b117422d88fc828b22d445541238f8a11543f94095888e385a00fc01f057a05140918301012a095c04a89bb20390c165a5845d178d0c0670f801e85ff0e64121428d9696119446442519c323d520d8c1b1080d048e2bc8251051a048c70b42bd9c36007a144c6f308ca115c45d41af9fba2df204ac0951d56007a04ac0950ffe007a0d1ce4d0ec903b600580ec828b075474440ed80320c8c88f40958d5a007c3d980ed003e025401181cb0afa15742568cb904a20a2415a8fb702de10942c190950e4605143738e931e72231c41f84db0ac2144440c8feb1f2a0f1a0a2c251061a0a2207ec7f51006363204ac55d003e094407680fd0c9a38040d181af032e008c70f83ed09661d2c0a28501012a363c6e980f5072a02341bf4145857a085c386826f04e605143d842bd9ff210ac5998457171903f615e801f1c3e008c7f080fd032e121410b81eb05721ada17dc5831e7103b600f87b301d90af6744801e81db007c70f80ec856f3fec22a8cfc8533127c26640ed803e09442ae84c30532193476383ed01da0adc2be81cb1e1e1ce474982b509b6144471981ea856f008c00f84c305323b1c70081a3032e19341f682510aba3e340f384b30e961b242c2865b0bbe085c1378de104e50aae1d08dd28533007c12880230532072c4e8429980463f84242821704e607ac15c8f6f01fa1ec2140c513207909d6616837a83d721ac23181ea84e7226c447426f84de118c22c890284df20cc22a883484ab14446c742538a0238aa127cc93101e0d34127421f86061c820f5c45511790726155894905a506d6598846116c106a61d0848082fb0314123414788b22322078d0ef1d3102761ae849480bb358416f8da680530a8c240401f8052007c15e805c811f1afc222405d80ba094c771802880bb017400f802901f21134012405d80ba023c014405d80ba00a407c876921b90176014855d013a19341298e011d8e01740d780f10d49027600f809d005104f65c18455177d027607c84430049007e014906b0052007c0be4045893e))))) (q (q (q (ReplayFast.packedGroup 6 0x14f4801853e801f007c007821102a3046c22180a51c4e0542108c00f096e04bc107c20f0413411c7f741cd84b60e7a097c12f0317340c473825b039a4252097ce11064204bc04e400f803e003a0c4c2970bee2a044698281216d003e0c5802f0662003c2a685850cb618ac309824506ba0624108894a831308241848188848b0cc414b85c3052e15342c286590c32196c3158245061211543908994848b17dc4b98a8121ca25d2007c18b001e072c1228d05005e0cc4063865b0c2618ac0c4825106121a8441642518662031c32c8deb0afa2a04542850101ca144481d8a868313062425f42458396138c19880c70cc2168414b802f0afa14040728511066e40f41f642398a22085628080e4842332fc4a0420f852e13da104c5f720ea23a20f7ce6508da0ad484f830c8313062425c41e7837613ba0f2c84908b226520ddc4490f0e071c12d8fb7022e0eec24d402581f6112471887970f0e0fdc2a78061004a055c60d81ef1d0d062e129800f803e003c0c541898a7606220c5cd7f0c020a5c7f34189852e066c13483eb11d1003e00f81bb005e12dc0e9809d03a6112400783ef07ee154c1ea873f0312062c32e8351056244420e9c0fb10fe1e5a0ddc7b30c9906ae0dd909e8343046c2bf801d20e20f6401041518722438c23c80aa82731ba43a6412f8dbe1cac1ce843f1ca6437c0e9836a808329fc4b7402f805e01040978509026b110c759836b03b64252097cc4d096e160c2778041005e02960e584430236437c8348df1083a0b42020cc4d0081022639586df066611f2020c1a1008204bc11d81d502a2007c0528138808308242c1802f025e068427184b7003e084411d81510a56143c83490df212a0ad41248041042a083c04481e703ca2a0418481350c1a183c2fe86610542388c52e4041a12a096c2a3857f04ba06ac020853311b90826017812f0342138c25b801f042208ec0a8852b212e14b4104906903aa1f42104c209035607540f24209893e3af433086350ac2046c2878215011207940dd81c71586133419385111b1e0084128871483cb437c84a82b50dda095471940418afe007c0ea81e104ba010425a41a1805e046c097850f0b0612dc27781cb1d663eda0a8c12f0a1e00bc4f2872b0dbe340c187831709b2105c27187530dd904be0978258826b046c86f835103ca0b4402c8e1921a60c9c1aa412f825e3844017412f803e158a017cc4d005e04bc00f8583096e04d4198812702a208ec0644151896e160c017812f0a1e04d40a8801f0662049c04584ef0afa072c0478082824f04d4093808b06c207cc2278df3181a01f4600412783c60784052408f8596045c80f8286805f3134097801f096e09142be84e303960aac0428331018e196c017808f04720682047c1cb0afa18ac00f808f032e079403081a0811f12fc0478309060e3e0415b408f811e0a5c4ed8a62811f254c2308954805f007c2c184b7010a0cc406386610b420b2c08b82a3050e0ad414e875f02e6407c24c812704120794113802f10e614a41d488ff0c023e02017c08f005d082619880c70cb237ac32d862b032e082425d85db1fbd0ade184830714ed0aae12c8245039615f4097807f054f068407d81170ebe0a1a03fc0fb00fd091600f8583096e13bc12285090b1a0cc42a685850cb618ac30082b71afe1c8414b88c284b3007c2ef4245896e160c21a84ee8343140c456881901c904be626812e8107143c072851b0105031e7cb8f4a81070eec05587810106031a097c12f003e06a2097c01f054e15f427181cb048a143c0b084490136047403880730142028c34e8e8105a20cd461284da823b112404d81cb0afa09742ad84af03420aac0978259023a1dfc2aa412f85a2045c0e58fb7025e017c37642ab839639a432e825b10a105860b0829720210a9e2c184b709de091445c82a70553007c80842a7852e0582130c30f1b1e0d6c31d4245803e1542105c2d1051506a64208297042d04e628a829707b5020624b88271e3214042c68139055a06a42a3854305ca0204105415180de00640a8911e8417013c39641a98a020dfc1c185b902ad064e280837f09e63a1c04082a682a30544191409f855613ca01fc023189a3ab4161809f007e040e0a0844708860b9c1758cfb1cb6312c38e80eb01ee05ac3e0866706c6100424b86d90415027e161803f127200fc7af8293020500fe04f900b013e0b0c07d903f055a0b7466c81530102140401f813904c204dc20082e5055209141cd403f813e0b0c7088e6301f6054c77b812b084a161432d862b207e04a466c8583007e1d7c0f182e2807f140404081530ab612dc18090e9060600fc24e84f30a3220642c0409f8586027c261809f058605041738cfb055a110c0c98139058e100417281a90d35064e04f82c30282110c21282eb044e0b9c0bd875f02e6038424b83a303260ef432d83f507d9064e8368f8681b714041ac82d50325027e16184b701b6123404f82e702f6035c2f9875e89ef41dc833448d8586181c2468139827203ac0a9448d8c0e123417182b5058633ec156840105ca14442cf448d858633ec30382ad01b60c0c113823f09ee054c09c8137091a19e417288190a22409c86c829f0cc2195c134864489ef123430382c3055a03ac20082e50a220384113850101b60c0c27b826106b6097c0f38b5d06fe) (q (ReplayFast.packedGroup 6 0x115425084a3000e23aa071c2b909620452003c56b0796066c29f86290c6218cc6f585fb0c2e180c2f182a507d6039c0718007057208b42ca82e1040611d40bc400785361d9c00341f1a25a04f20d1c4b715222e145c18b6115ce241c87d81878ad6066c11681150a22039428081b116560ea40fd41159e4a40f2022c1151d5a011208ac115001e009470a8c36822b01146268045004a045411984b70f3a13ba08ac4b7001e0454272801f0fca21ec5a481a302c904561e0831d089e0452022c025008a13b40f840fd9d2e0d6c3a78eee808b07dc70a8044808f23ec0cd8964808b09c412a8187004a011402380fd0612184207ec0fd15be2a245b98b5916f2091608582258c6a189c339864303d503f61818b6901fa2b6c574857708da391c2d540fd96d2114c5ab8329053e418a023c25504ea00941124045804a095413881f7051615e400f80450612116c5828aed12b623d458583cb0ade066c07e82491ca90116012825504e20a2c00f804715be25dc5b9890516b20ca40cd856f048a0112023c28b003e2da41508adb150a25cc02389008543082427b82a103363bac314862b1bd619048328de7075a2ba2150c8f1205a242214fc46d1bb50a2e112827586121a3a023c3ad0336011c6f3427189ca0954012800f1fd20c243494267a1962e0a12ac1f71c2a07dc12a84e5003e09c422d82750e4218a43158deb0c82099c58581eb14d5099e390862b0c8218a46f58267152e07ac5cb42678e4218c430b86290c46127c1e584290ade042c2ce83eb04ce269213ac455175509c601281f704aa139400f845b17262f2c4d090d5079615bc24f872104e20bb2139c3cb07c509c631882670c2e0faa137cdfd14360e0212ac0250466089412a8a8916e61c84314862b1bd619045bc81eb8a2607aa12ac255075a41f212ac2551fa109668328e570e4109560c88b6884a3046c1288fb10e363b7404f42518966351a122c51316f108ce27281f6844b413c5ba41f7804a07c60078c3683d714dc783411583623ce408a8dc483473d7c0cd82bd0ee224120c3c025164503d607a8246804b00bc2248097005e112401290c9001e00bc012912d104e0a22012c02f004a061c25b912d023a13ba0c3c00f005e009489684b7010a0a22012c02f004a12dc0dd814ba25a13ba012c00f005e44b4144802503a504561388bcf11462c6a086c275070100be007802f1d96407206fcbcd08a62eea06dca5913322e2c5dd824d033615bc72a402f84a600ba055cbd308a62f02037c4b709dd00be0078dbd2049003e03784b7005e003c0058017003e06e467d809d1e3a12dc0058017003e06e467d809d01b6109424d80ab0836340c1b9871881b712dc0058017003e06e467d809d1e3a12dc0058017003e06e403680712246112423380ab0236340c1b58187056a078c33581f70d9902ae05084a480df01bc007802f003e12dc00580170372028c04c807300da006467d809d06460df434683c480df003c01780ab014201b481f848500de036c06f87ce81b710bc78987e280df01bc7d0806d207e0b5c00f901101b60dba055c4b7005e003c0058017003e06e4055810d096e002c00b81b919f63c7404e410d821a0294681410d80da112400f86b300e233ec04e8f1903ea07dc09c843102131e2c3a040ab801e007c04380ab020b116c34f40ab801e2ebc0b040878eae1bba030c99520b2265a007c00f0046003c0438061084a025e24a849b0726025c08d836b0f4a0702030c00f010e12dc0178061020a043475e865b0cc209bc420862b0b4214fc18181a3021209cc08a82270a0202aa08ac2e911660ad41dd8e350cd502ae2948f490155043625b800f00c2021c08281ea82131fa412083b91f5a141c7f582e90db23eba082cdf5224604bc2248393012f0fc424086c5022e135a043c08700c23f82043c4b7025e003c030808705ae037c082809708623a8a06fc45f08a610bc4544087896e00bc0978061001e021c8088ebd0cb60b5c06d82c51f423db4145821107a1036e75e865b0bfa18ac1e883bf0336084429e8eeb0792154c06d80970e26052c2fc8e6881b73af432c8deb08be114c4548115116d021e1b78061801e00bc043806105d605041738e5b2052089c21282b505921f2c23b80750776125c233866b016e02ac48a8455121102ae0cd80aa816f3f344c040ab840634842f085391e6d0186043800f00c2109417d857f023607341b5812b00be0704069910e80c3037c0078087005e3af432d80b7105e046c27b8b230eb218ac2c1853d0a7e038418184b510fa018416480db015502de06f800f1d5a021c0a1802f0eb2160c22780b720ce3af432d862b033614f429f84bb01c20fa429d812b16ca04345ac40b79d7a198c31286591bd619842d0856108b6413c229907d1eb604241f987a70f560eb43358077044a14a405b87f6822b072c0f740df9fa2021e017800f00361094043401b89aa1e1c00d80d4810f3ab4371824501f6054c2c1903f096e3af432d86590c5637ac043825101aa006c08a83d701be002443e823306060ad40f885db0971021e81f80870fb23f6c2774251a07e1f6404882c50e6d091607d8e11167e0ab406a801b00120c0c48c8423048a114c4d28b970336159414f42459b86266c0cd829e81ab03ec16e82ad02a61c7c0e386c51c5e035477842118c56) (ReplayFast.packedGroup 6 0x3dbc793852482ff3b240bf40ab8a1602aa0bfc0610082001c5c7817f059a3f6c00380d50fb2224206ac1cb0afa097400380d5028905fe0038bc902f3159421885850cb218645e190e517510186020811f000e2f1c0bc817f000e2f1c26f8bd3156a245c0038bc7179a144c81e863f1bd601820bcc041023e001c5e3817902ff137c6818c3682f3010408f8007178e137c5e68b950652047c0038bc709be2f3416b827717a6144c14d85f50b9205e42128f390112006c7ff417989be0b5c0bc844f097a050c0498d6f1e0a35da0bcd01d204a03ec156850b062a12ac00440ab894e0c5407f84ab03661b2c00482610e7d01865e9826d1ec2137c5e64041875a018422d80ab0872010408681791502416426f85f682f320a47088562821b001c097814880ef142c18a84ab01fe06cc365800920261cfc1ad810c808305e4055843908ba116c1d6851f018e19842d084df02fe010482c807720862a0a0bfc161031208220b0c50b062a12ac07f81b30d96404c0b041798156114c00380f28293424454540f39efa405a055c11f000e117c22d80ab027e03cc5a38e111ffd04fe4648e1116f902ae08f80aa81e7142c61b901b062a03fc07d84ab03660022055c0830156137c0a44083800e408a03bc8ef052e2362030c083075a047c26f845300ee3d9c21c899b0a3e018203bc45d08b6137c08f80f300ee05e409f8b8110522d4209fc439027e388a0bcc4390d92161409fc3ad0cc2168429482270a46144403b9063167e142c18a82e9027e0ff203bc43908be114c1d68ebd20b219842d085230a52087403b8b69105205fa03bc56108723af432c8deb07e6198c31283250f1a24443f5866b00ee08bc3fb40f388a62f0422984df02922eec1d685130a4619042f5845d08a630dc80d8b3d0e120c54079850b01c2131439a81971a3229620a4c453075a430c1369041177504fe2558bf48113026c75788770ff1020e003813f0292072c041808920f1052609f80071a0641e209fc11f000e04fc2be81cb04ba41e40a280d5156d04fe1d6813f17322e7c5ce843920b104fe22983ad17c22ee42368e050a262eca08fc579000e13ac71682cc822f001c0d340fd8a12209c04583b9055a22c449840e381023baa06dc2b50355020e164811f050d011628082eb108e381c3e083bb06b2064c24b402f8d0a40a412982e71cb60b2423b400f8c8219bc0f54007805e001c007804480df110c08d880d04161c6a022d12d08f500be00380990146011427683c500e601b400c800b096e00bc191837d0e8d0116003800f029100964038019002a002c00b880d0e5604fa003c0071d5a003c0128045000e020c037408f989a396c23b408383961b148968fd505d61f041dd849707420e6460e40818c5218ac6f5864103d5001e0038045225a00940078083096e3f541dc808104ad020e0418045004a0544007912d011e11547e78bbb027a2bfc5c582451555023e5488b8516fe2e0c573824516c1020e003808f0afa072c68e8045014a44b4012800f0105032615688dc8107020c7ea408f89c6003c00f8025008a44b42be80a50396001c78782b5011e097415a8fd508aa3f3c12b813d11d62e2c555856b055a0454256851105c9023e25b8a91170a2e0c573897f120e061c5b04007800e023c0228025001e08ec89684b71faa032412b408f811e0114037d12d00dd023e271800f004a011400380db01c6029489681cb0afa118c2308887011e2b5a071c00f004a011400380db225a072c052857d003e038c230897108c6023c42540e3801e0094022800701b6072c02280a50afa44b4012800f08c6038c0da88af011f020c045808e81c7118422a8045014a15f428181cb01ca1444184912d004a003c1e5842901c619bc7e7856b0b260ad41438aab022e0ae40418a4a81c718ac30984bf04d20faa06dd12d039602942be84b715222e145c18a5121f6036c18181b1225a02940e5857d0106045c7db80fd04ad036e5b0856b003e25fc1268ae70f7e07cc28180e50a220f1c2c983a9075e0e943378673165618ac2fe85a1010612e486b852502b2128c11581e8800f01148968025003e003c858800f004a011400384e301c644b40a8851f01b5039e22a8bba81b7036c5228b1f15ea2c5c47c8921049a0f2c0cd8e5481b7007c06d8a55174e1e845d0824d2186066c24f8e5507c217ba06dc30907962f8406d891b11ca127c12682ec81c744b45c28b7f120e29442b4819b049a39540a88fe481b7115406d4007808a44b4012801f001e001c4a789b312fe235c4db893b0572038c4d885130ad20452071c01f225a253c2be80a5039626342b5811508c2144410a8970800f003c022912d004a007c13b80e301ce05e40a884831f9e001c52d8a45147e091452a4007a18607c40038a9f121a068c5d041f194e62c5c47c81a38572144c08a400787960934184842905da118425084a3093e001c48d417984ce2f8c5ef891d14be127c2b4824d0bde0f8417640e795222e145bf8b83120e294415c8ec081c7003c022912d004a15f405281cb034607c40718af5153e2434116819b1bda08e40da40e3801e009402280a503e244b42be81cb034643440078025008a44b40528fcf0ad6072c2be80e714e623e407185010cfd039e126800f004a011489683cb1f9e15ac241801f04ee0c2421482ed08c2))) (q (ReplayFast.packedGroup 6 0x110c05281cd047a1d1402b85a717b2144c21b8f6f1216371a022c02f0042006c022801d89be143422181cd0039011601780210882001c10640219d92001c01780211c22011436740218042011601781cd11ce01142c1801b000e023c045807f1e7d022e0458237105e0344174408f805e07344738116808b006c866804480bf073408d836b0256017c069825080ff116c02b4045800e0114182802f000e385c21e86ce808b00bc70a8007178e062c7cd402f805e13a4017807f09da001c041804514722f642188ebd0cb218640d190e509c6031a041cc4d003501fe01784e900fe00bc276801b000e020c5a5846108ca2df441388c8810713b400380fd041901fe03f84e9005d01fe01784ed010500be764802e808315a46cd402f80360104626912d00fe00bc003805701aa118453e407f8082006c017912d189a02140038097000e0a32020c02f000e0104367405782922df2020c01b008201fc76584ef0afa072c1534041800e2244017c041003600bc77780eb0a1e022c13782ad000e44b46268bd9008a021402b8e75147213bc2b5857d03961ce426d8511011e16147198661056a1684734852304b60e8c064408f800e44b404281ae8083006c0178c4d225a010400380ab011e1aba055c0070f91015e23980568083006c0178c4d023a052c017c007003600bc05b80ab17b20104022842d024d031e11e8bd6816f022c11b82e91dde055416280eb222502ae2cc801a808b1aec5ce40419e7e2f1a017c0070289008600388908037006c010804102a1008601784e9005e0104010801b000e10140228a7d0156209c06d40ab800e0084020809794fa1194357404580420104003802f0036138c11e83b90d7610c406386590c320114413849704e60522022c007008200bc010801b0d5e22e4047402f8082008400d804501e600bc26f809708aa0cc406386591bd619842d080ab052e02dc4cb81eb132902ae5568aa9079a2a9c54a80ab14d100be01781d281e701140208021003603cc04e81b3034a13ec22488570d960c4a079c0450082008400d80890351025e19880c70cc2168485b818915022a345328a850d1614ec055408988920222022c0970089036e2308148812f00840208097000e052422a81a28157159421885850cb21864330863506523dbc289840f01b6134204bc77d00350116003802100821abc022846514f90116003802100821abc022808f88c60522022c0210b06079c00d40419d92001c00d80412052011444f8847011d011600d80450036001c020870c805f03ec18a904a8043025c26f802e803b111400e8020805f006c04b84eb005e073422184450e8a00740798fd480431d1408d84430ab2280c096805f0042107c17980aa81e70734221836b0a16017c010831101570784262402f812e13a404b84df0156025c01784eb027a13ac07980e781ce2dfa079c4eb01e610545b040f389d63f542758813021a13ac28580f3023e2f841948fcf045a144c08a82db1ae203d46ad411f9fee2a42086c4eb11f2241c2148329123e23ac0ee840b0cea3d82079c33d0c0a42f41bd40ab8036025404b84490112074c1444097812e03cc00380ab16f903562308b4a8157001c7ee409780361df400380d509da232404b800709da232400d88b90155035600380d50f9203ce896801a81ab001c00d8095119203540dd80aa81ab006c04a84ee815711945a5402f803602ac27580d5005e01147ea40d58156006c27586e304ad02ae00d8007225a01040d7409788c62df203bc461169d010622480968037006c03b8041000e13a4581401b81aa01dc0558041023e2c1c4ad829714d6137c00d81cd1a06068200dc4df160a2c1c58580f3084a3ce4044801b0f0903ce28981331b8d035603b8041000e2c0a03bc0d509d201dc06a80ab0082116c0b08c7880ef01dc06a804109be03cc22d8d0315d103ce03b80d509be02ac020845b01e6340c57240f388b6340c0798ae280ef0354055804100ed03ce2b0851302da061a03bc0f308b62ba422e807715b103ce26f845315f62bac217846d1b8e144c57e40d581560104003895d052e29b47568007008202ac4ae829714da2c4c587845b15c204bc577842f08da371c22e851315aa035458640ab8082047c5848041023e1dda020c0f302fe001c0558f3f008213a439e40f381e613a40bf81930156001c079817f1792138c0bc8b8e81e702ac0bf8041000e2f1426f810d105e03ca086cbd109be2f2c5c984311c46196430c90e5175903ce0e684ff094e13d2055c0f309d203cc26f80ab0082340c82740f3815605fc079845b0219068e5528297132503ce75680ab02fe0104003812f0db902ae05584e902fe001c0d1845301e5068e75680ab82fe010405584df039610e45d285850cb237ac0038bdb173607bc1e78bb4815701040bf81a308722e942c286590c3211740d380ab209d069e5a68b2f16aa439459d41a388722e942c286590c32001c5ed8bd5173643945da417f800e047c0208dc10a0a408a030c33b1b9d0106020800700c205fc0d18f3f09be340c10741a3808201840bf819309be047c0d181cd0343046c7e88fe116460ab46e48187084a101c0d082c90381061e75e8efd030d068e030817f0326137c6814193800e04bc166417f800e0104030817f1e7e058475485de82c3058432641878a26) (q (ReplayFast.packedGroup 6 0xb616b8143002600d411f804f05ce33ec36c81730f820e14094805f02ba39042e280b9009600b46668cc5071a088c0ec8ca8805b0b5c0a18013006a08fc02782e719f61b640b987c1070a04a402f815d1c8217242de85c5017203ec07b804b046e0144016805502a900b6000802d1c8a09fc0364051848234c419f8237047e0244037806b0b6216341bc8cc303b2088c028406f97fa0a3c65d406d83b2318a02ac1431c82171405c814f00aa31a463681d9071a088c63140559c82171c2d680b900f601e41b0836500aa07e418f8ef3195d017e0a1805f190e32046418c7f00d602e40ef81d918e631d40c1822319be132402685d30bae058c2d685cb029e024c63083a7090d017e0a180b100da0d1c02f8027050639cc09285a502b60e9c2d68d0100f6053c66e406d9a8234dc0ef81d91a1e345414181830ba2337a02fc34703be3432027c2e719f61b4a023c6d900da0db2022c14f18d5003e1ce800e8083104c01bc66d189500d61208002802701cc1cc800f92661f02001c007002600d40018ad70f06003c22e8b090dc627a201ac003000e3aa401a800f0f06211457386e319f1002607f8691062a0ab407d81a50011004e7648034800713940078003008a008c003892312be13ac4b2895d0a26015c31f90ac8007004c70a800280271394022800f006e092c02f8013009e15cc0078045089a112c56f84eb07962c0c0208046809f11345824013806e120c00984eb08962b8c0278b1880270b5c009844b08b62ba2009c01308b613ac2258ae080bf13ac022806f00be2c640388ae31b7a1ef2038c483009d017e037800f008a00dc02f90811b7a1f5a02fc2d7093e004c02f86291f820f2c5748dbd1111017e390830308b61eec5744013893e15cc125846d20ca144c02b829f00be1a6433886290c7e0f2c1d583b10c4e1c8477585250532066c0ce81bd002501be022803707f201bc2758070805337d4014912280e3003c706854b000e01140388b0b160a2c0c02b8629043d01c66fa9123072603c40f183f080df01140078071189a13ac0374071801e01c45828141103d01c6022800f006e092c2b983cb008e017c24f84eb001e2c0c0a0870c808f008c58c84eb189a2c4c0238e54806f001c383870b13c2279c038803709d6277a038cf6120ca119c77289dc806f144c24f856f0cde19c4339862b0c4e16847758d43099a14941328199033a0cac01b85e706a6174a037c00715d22b8457189d711e2015c0cd813a809f187c1e5800708b62774582824b0083127c02f400f808a007c020800f000e013c14b860a809f001c4df829314e5003e0208007001e26fc12584eb09ca29b453a8a6f093e017c02b8629009e1c8202bc5130ada37ac31180571e0d017e289856d0c5a05dc338827b1e0d013e1ef804f0896299202bc27b0531013e1e4830307be0fbc532400f800e0a4427584e513be27844f38569093e038c040800f0e42099418185e707920f7c7a789d68083001c49e86d70db6248c14a896312ca0aec2b6804f12ba13944af85131a6a127c3fa869501021c8408a86710ce619dc02080330c4e168413c827f030606f40cf8d430a4a18b42e682ef070e0b7c11886090b62165c1968475019a059a027c93d000e248c14a84eb12c50116003804f13c62584022802314e1013e0278b1b000e2642027c04f160e015c4428dbd10f1015e3dc804f89d62c3c58e804f14e2008c003896113c6092c2b6844d1c2a1c3c71280030a962c5462688f70336395477583cb0c662b942f88fe31c85013e00389e3008b007c14889608007000c00f89568007000c577800713b20a4c2758af48007013c25b8007000627641488a6715ee011457884ed15e605940cd8c4d11e5013e57b804515e2001c4ec829305222bd453384ed15e605940cb819b11e608dc0f64045803e255c00389d90526139457a403784323512012c007091100860278480803b066c00f89348037134c78240199d72029a00bc38f015a20242e940158c72136a005c3a10b69001e00f801d000e008400d80a50142006400a800b002e1a7403740218036046c050802103963ee43a1402180360084022801b1c2a0092010c0190dbe2984395400780360074010912d000e00dc26f801b000e0074010912d006e015c091807300da0cc42a6810902721a7c2c286610c1e1184372850b0b360e041d183031bba1bd414b876080af006c8968007006e1a4467d801b0aa233a2010c01b01760082022c105010d00de378875d052e207200ec01d09be006c67d80070d4500be2b28f8a8043006c0038860803b006c05d801d189a006c67d80210016005c003881d037200dc78c84ee803b006c01784e9003a2194591402f8042006c0038811103a00bc00d80070ff6011422d87b6808b0284242402f8036001c3fd87d5085e388c32c8deb10460054005807117da41942888897102d008600d80a3013201cc0368019002a002c00b80070af21c3c2758e151d9613b43fd88110ef620343ea8323102e0f141d6832906fa0d9c3cd401d8d221e4a00dc01b0ffe006c00e80071c3e0404386401d9c36006e00d802f003a142409a8020803b00bc00d8021008a015c00d8021005e0074022c50d09be110c02f401d804200740a1802f0882001c7ee813e803b008400d802f003a011402bc083005e008422080070dfa) (ReplayFast.packedGroup 6 0x2a6c00f80cd1311019e04a8067003e2622033c0670069033600382911415019e00382931415018e003801f005a299403184eb1515018e00f802d00c61394546406380c62a3c549801f005a25044e1849f0a2606b4114819b14ee1664474406380c613b45484063803e019a023c063008d031e03181108093018c02440c180c6123a05dd123089237d41c985e8816f3e1423f409988960262058c443008102be2358471140d025604c8055889a0152035c007125501a60038a1880cb2c040358bc100ca13ac5dc406580d62f042728069177a007c4cd824b00ca01ac5e080991c2a112c5c681fd16dd01ae00f899b000e40ca032c065155901a60038a1c80cb001c8304025803e138c27682410049013e1638137009e054c0aa87cd1e120aba031c00700d201940318297003e1b42034c063052a0192033c58300590196032800700c600fc0338ec90fcd019e22a845700ce3b243cc40678a023a7412987b480cb019400f86d480cb018c00382930e09018e032806700c60302032c065012a01a400f86b080d30254032800705221ad2032c06700d6019403480af01623a842f1864b08be13941928281101502c603580af017613b440040af80d602bc058806500d23a842f1864b225a1394192903d0a2602da058c291225a13b439240af800e007c03586d1003e13942768701064a017c37b406780ce02c40338063015e1a22060c4590ea102ee033845f08a61a5a05bc2910e5d02be14880ae8163007c33d40958a06191c035c0bb00cf019c058806700d6007c37d406b80c6019c148876a80cf019c3ce8f2d0f2a115c3f040679db2018c323809500ce11340ab83770935019e22680670c8e041c03580b7018e02f42ab80c109c227b424d910500223a42063c09502ad030624d85af018102de260831c812b03e4033406b8ee611843b74067818e11042ab80671dae01ac73d806500d21e643c486bd0ede0c24100406b88c2115c3d540678c8e155c05b84ff012a1d6c3e9806708ae1f9a033c06700d60194034879f102a3a842ee87e70c4208d441040958aae019c035806500d23c8c73d85dd0c4202543c78791046a1e8a04ac4570ea20a4404a8716816f39ec35e84570d81018e05b80630193113404c40c783fe191a031c06301771aa422c87f080c7018c34287c308aa1fc2031c6c705ce02dc031806500d23b2440d801f000e1bec3948f230336092c2f085dd0bda17ec13582a501c21cec07482eb1cb6110c0008c4b0df2125c1d98446816f02ec05b84530fe102ee40280b780aa0262058c0070e5102be00386808157007c4bd40a7800e1b0a037c01f000e160c01f806f0b06114c03f4083802e020c4d540a588ce124a051cdcf0c0a3752050c895032102663f68e17038a256204bc1410081024e01a8007007e0092047c8df007e2382045c0771e0d02261d184671cc1021e34880888107001c7a3407f800e0dc203dc44d028101e6276800280e3007c4ae800713be000c14984ed1621002600480791346001c01f80711339002676c800880f301e44cf84e500e501e603989a509da26844a38007125a34d44ad807709d6267203bc49f0a2619bc33886730c56189c2d087211a860cfc2914073800e34fa038d0cd0011017e2b8851300e5002600489a309d6256c4ce80711342017c4cf8009134638544c28329134a260c6ed405f8012268c2ba805e80e70aec08a4071801213b44d14009a022160c003806f133a0104004893880df001c01f8d3e80db1854292405f9c1a01562258040803b007447040538a26042c82d852280a3001c4f8404f858e0ba200ec01d145501360038a34808f053410d85e48083010401184f7008e30dc14980070615011e3ce8b22808b001c00f8f7280830824020800705220c2a020c01f09ed00de0038882806b00d4003801f091100d65dd803508b2232a01ac03501be01dc2548b7e806b094c073402d800e3dca00cc01913d5005e00389ca8027001c19c898d1fa6283a007c18f039100160038a288003090411f800719f6003c0f181d900260b9c023800101e2033c0988e1501ee16a475a84ee800308fc173804702e6013c0038cfb001e078c0ec81df000201040028d6d1ae232546ab8d531a0e02d4111827f1d1900160f1823705ce05cc0038041025203ec01a8241047e013c67d800f008e34c4000824f03b2077c0a1802d068e34246b98d551ab209fc002802709920d8400b846f19d900b60f182e702e6001c020812901f633ec3e08385006a090411f804f001e011c6988001049e004c0ec81df1936325c6478c91000a0bc40c18cdf06c20d5c2e9400183c6000467d800e800b014c18e400185ce05cc120823f006a013c009800719f61b640008037008238441a78d311cf63ad418e400185ce05cc67d87c1070a08fc36c8035009e004c0a182d70252017c0028d890002009c087827f005a077c0ec8d78805b077c1a381d91af5001616b8013006a08fc02782e719f61b640b987c1070a04a402f800519aa331c667806b03be328c01681d9195500b60ae81830446132402685bf015e0114646400585ae004c01a823f009e0b9c67d86d902e61f041c2812900be05740258143017239042e485c50b7a17540168051000a076402a400584fe044c7228329000a070a02ac1df193901466668cc519420e3411181d11951)))) (q (q (ReplayFast.packedGroup 6 0x1c3c2af857500ca13ac2768031000600ac5548aa7152a144c03b80530b22022410b402b802a007c03f800309da001c019802b125500ce00a801f00fe00940018065089a13b427580310e1e15d42a58441000e01a41488a17140a1a1c75888548063001c00a801f13263d44552402f8016380a015c99709d613944c9899500ca01dc69a4025802a007c015802515460a44004402588be0092015c007063100960038015003e210c437829110b100560038014803b002c6f94015812a0054144801b801639ea00ac01f0856006c00a82a88037006c00e80871049007600d801f05263aa4398401b8586007c7a1401585260c62008c34b0005002e00585570ab6157403c400d8612000a005c2eb03b2002c00a85590aae14bc277400b802a0044006801d001615642ab855b03be078c2718bef17e2001c00d8237047e023c13f827b17d22fdc33488a10db2125c227401b800e005428880110006002c11385590aae156c2ae804d010600b400983cb061210a45fc8eff122600bc00d893504d201b41f5401b800e0044005827f04f62fa45ee8bf6802b07640f180150022002c2ac85430aae162c2798dfd019e00942774015801615042c581d901c9004600580111bfa150c2c5803c8023003400e85590aae077c0ec8015186230ec00d853509de34c4263872705460d84610807d0506004460485a3040e393c0c28c428037077c00a8c3103b230ec0c1855d000e009c0068003001615642ad858b18b2314c05a831d1226016c1b085a30b4a01f42dd8e4f0b9e30240df8031144a313c60883e717ba3a2c0a78c150c9e306200ac1df001a000c00585590aae156c2c5834706920d0c00a8c3318aa316c013831d1226001c227836100fa120c0158a2507ce00cc0908c1700b2156c2ae8c230252006c32940338906157400380590ab6056461184970eea39f400dc1431d150056001834306920d1c0ef800d003a002c11385590aae156c2ae85351a62144439382a306c201f400882370106013401680130a4e3bfc1e58641005e18ac30984bf07d6118c07082691dde212a006c1df03e600540068011001606dc00d8d8f08a100460f180c5003a000c2ac855b0a6a34c43938531072a2d7415182e7090619540b986f902d604a406b85f3002230245f28343180d00462ac855b0546035c2f9804b02b2000c2a1832f0b661bfc0a1818100222fec6188c210fde3052008c01117de2fe46018be917d60bbc01980cb016100461a18c2f0eea307a006c1e3006e005401581f3000600445ff8c590692316c0ec800c806f078c0ec8037001b156c0058557089e10940f98015005602fc0038039204202340068174807307cc00a802b002202fc001800b0ab2150c2a085570ab6157424b846700023a5401680830026136c1e583090c36024a01bc00b0aae15740038959093603c46138072802302fc005858b1bfa21b41bd8091002200ec328800b0aae156c24b844f026100ae001800b0ab2156c2c58c0b0056301c18e826f06fe302417a8347064600e45f2402b80060d340f18be4802b00dc0f98075002a078c038801d0016162c1378dfd0c72181428b82a2802b005403a8003001615642ab855b0b1615740f1802b0706029c5ff8bf906960da40d88c0100a202742278001092d029e001800b0a86162c6298dfd007b006c279402b80ea002c2ac855b0b160c741b0826f06fe2fec61882f5015a17642f985a5182216b40158c20802b01d400185590ab6162c193803d00b202b41a1834700e2315461981d9063a0dfc2ec85a31c9e13c400a4071803a15642ad858b018a01c201ec32700ea029c01e40b18812031a053c0c5003a15642ad858b03c601c629a82471a621c9c1ca82a305ce13c432a82c7070204a469185f2807b0c9c00185590ab6162c0f18bff067e2fe418e837f05ea17cc5f3803d065213c40128d30806f01d4038803680f300b422a807e80e301c42ac855b063a155c12f85f302ae095a038c0070ab2156c18e825f0be6055c161870c806f01d4005858b006e01e413780a700e101e600585430b1601e40388dfd09f1029e01b80030686029c0fc81e317e5029e0f18bee80f3000c1a0834303e615642ab855b0362027403c81f9186a111c5f74079988a111c5f94071986207e46214037985e07e4620401d8ab615642c580ed0f59005661e80d119c63172005c00b00f2001c005854719ee218a005c01d09c6002c0be8e3f0aae156c2ae8036801700742ab855b0aba00b40ef81d900e2002c22d80731462110c00a84928017155c2ae855b005a00742a185410016116c3c08a3100e500562a185410e4e005200ec559003a155c27740798ab60104021c44301d100760f18241044e076429a800303be14bc1fc85590aae156c0538035003a2fbc61483e5187200f4264834d181e30c4617804305f100762ab8079014e08ec0ec85590aba16dc00e80b11cce090c16983b70866314413d8c3e8163156c05840d1987a31742648c58819f2fc45fd84c91809029e29785590a86155c2c5855d0cbe13cc76e80a7088601bc04140a78a82151473382ff083101e60ec858680e3162c10981f4800701e400180d100e2033c27e8007007e3adc05340d189d2000a067c00315fe13f4067900b0409033e71589e8819b1154016400180020baa02ec05d05b20b6c6ad406780ce) (q (ReplayFast.packedGroup 6 0xa440258a328043000401080310051012e0008055002e014c22584e500da00ec0038a11005e372c016849b0051005e00084ed001e001c00b82bb09ca012c02880410076112c03680650d3202bc00a4065941a01ac5114051a1560002025c001001e0b6c16c8055000e0144517803b0a52192431290ab00ce2884025802d0921005e00084ed00aa003c00384e5002e0a44032869513fe00ec225806d141a00bc6e5802d1bea288a032c001001e005c14890ab00020134007805500a200ec033844b000e2884025802d1baa02dc6dd401780020154007801f00ca01440f28021002d01960008055003e1a544be803b089601b44c5802f1b9600b4855800880ab00041ee90ab008101460038064801f000402a80011c4a01340398007001e00ec03680131b9600bc4e6807500a2367203ac03b000e09ec13f8dbb1a7a05bc06c400f8002013403187ed001d014603980071bca076c0ea81d91b4a33446c180b31b59003e026805100e60094003801300ea372c01789cd00ee003c28e8dd6801f013400389cd00ee004c1e580791b76003c6ce827f084e10340528ab0801f0134167800f039d01e62c7827d1baa17fc69e4077809a001c7c28dbb0c5e09f413d8d3d1b3a3bdc1428de5056501d60268f051dea0cec6eb8dd51f0a3bb2028c001009a01cc56284eb157e0144009802f1b9642f40368dc5001a018a039c00109ca000470a800100ea13ac0394075809a004c0198063005a00bc6fa8ab080e701340098025000e007c24d8071809a00b40048ab3155e00a44e48ab11bb615b4289824b093e0fec738406f80aa0002014c01f009a00a4004406d807642f417e406b805e00b46e5406988e20052032c9fd052202aa02fc04d00c6017c148897d12f625e40178d35093e0c6a02fc04d00c627fc4fe89fb005e127c1128d4280b711040004059809a00040318007003e11048394053809a007c00390ae80a33854000404f8ad215ac033404d809a01040648000809b0264000404b80ce28842368a32808700ec020403f80ba00d46ae403d9c1a0002005c8c500550006005800080771624708800080173b2400d8053000a1404005402b9cda1252005c01508ae00ac0054039a1823e141e24003867e000a01bc345000500d61a08002805f0ca4001402d885a000a007c18d038e003a014c007144d008e1d68002802f00c4004400b803e012a000c0070036002c232801f0002013c02c80511d5a02ea005c00b0036000402c8029009d002e00f803d000e00b41488ead008500060008059009e3c6c21d816907a6106c2bd805b0136005422c804d001603bc00b400b80b2016c00080230af60f4c28084ad0d0a002a011c059009e106c1af8df48003016c02c802300b2000c01a804f000200dc21d841b0606005422c803f005e013c050803a806f000401a8037002a116401c801508b2000c238803b005d00de01b803e808b0204390402f805e0112011c087009d00060008022806b000401a405b80020a2202cc00104ad014e0009024809f000480e404d80021aaa025c00112e1011600088cc8087000443a403f8002233a01ec001109500e600088ae805b217c000c007000100ae01c8c4d0072098c0158085005900ae1318039003a00aa01cc2630072112403c80070036012a01cc2630072055c098801b017900e600a814101f60332015c46100a1008e0118abd0056408c10680071d5a0b9c0bd829d000900ae811802b00462af440e8042805700540a3902300462af400a8455005611245be40338852000a011c2d7003e020a009c7490026001c4e2801f1286008c54e84eb1542000c2728a9900ce015c0d68513011600ec31f819b05820afc29180c10a49008e2768013803e004a005c00b0a31005e00582f6800b002c2c6400180163b5400280010b0600e40224005800a0b0c07d800500de0b0c2249107010a0dd2002c001003e005a000c03f000200cc149885c800300cc00084a9002a0a4c01f8453143d0006019803f145a00f475e86610b4200fc75680230b0601041758001044e125c1d185290009012e7568102807b109404b403988aa0052019c00b00463ab401f892f0ace000c4d480330b0a19842d08e7b12da0ea41da403788b20052019c6f1087210dc00486e312f100c62298014804b002c76f4015807a00c4012803309ce2aa400389c7002a2a8c77290ab00ca137423383a30ada41045534015807a00c400a8038806700f40018031004a00cc1d190ab15460eb42768aa8806700f4018803700662aa201cc45b00c500de01e8031154a00dc55384e5004900de0128065007a000c0188053006e064401c8a94807b00f400ac0251b7a005201ec041004a01ec00a403b80ee3d8201cc3032072018a01bc00300ca0c240c84031803e00dc018806a806f00940328031006600dc00f899711aa017c2728994806f002c725403389da0092018c291004a0194003803321563b9427684e50746119c01880688067010400380250066019400a8e11166e008427284ed140a0c0c5098a1704b201a2019c025000e0a442758a14804342142a9844b1c22037477285af004100c634c8a16804b00940038031006600fc7648a148067007c1498007007e3b244c94031803e01fa015c4950936013c2e0402580363f54812801f002a12a403f4015804a005400f807f0882) (ReplayFast.packedGroup 5 0x7c02f4017804a000c007849501520364020401183c60026001800f004a075c0548e98800b3b2403b8025003e0024008805b011e001402980171aba078c0eb40178022016c24a8173002d001601280110002152c02d8003001e448c1f785af01e200140ca4011803e00940048003001e01dc01c80a9008200ec03680d9011e445474c801905b60b640f187548013009400f80770006003c0048011008601540548039009601e4302808f222a00bc2368db880231254012805b0006003c1c980f100360652004c01f004a012c03b80791d92020c24f80730ada01f41258003001e09ec004805b0002023c2a5802f099e18dc2f383cb00c612542d7821101e2065400e806a80130094025807700f2000c007801f015201540448605011e445401680908007022400383a31d9201dc012801f004e126c049804f008a008c00480670a26000c00880351e0e19c431384cb093e287c148807e8023004401b4035806a011c0348012808f0b6c6b7806d008100d66ed804705b601fa011c0450126013c1d18023011e00bc016846d008e012401a82db00e6020c13d827d093e133c30e84108093022c0468060808f35bc77a8d74806b00d477a8396804f001c1d18ec900ee009400f849b004e000c022c081008a0a445108023145d011603c8023010d009e00f802507463b2424d8077000e0c0c01b8093217a35bc05c8045008e36dc0af81e3199203c40ef81d91b9e36046cc8389004e08840244047804a01dc764800706060e8c24d90bd003e024c01b8d6f008a078c45040459b560b7c0228dd10cca373c245808700fe0154032872100ae18a2022cdab07460e2c2908055010a122c0238dcf011a36da01bc037008a017a038c0710025024e0148023136a28dc148804a8007000c017805e812300bc2368dce8103002401189ae80b3014c02f8093001a0162022c02d001200a403380710522287c0228a2080cf288c148805480bf004c033808f01261c84040809080a700cc02f80528127004c5048291130d023e009808f141900161b9800481232844148898e811f0a444c54035806a36dc6dd80031b6500d60478db5006a36c2047c011006e36ba026c46908e200a201cc04d0071023602680b680031c3c000408b809a3e12044c7ed0001021e0268ab0802701340094063809a018a042c04d0ec5020e0268aba80ff0134557407d809a253203dc04d12a101e60268ac080ef13940004075809a2732039c04d139d01ae02688ec80cb01344e44055809a2aca028c04d13a5012e0268ac88063013455f4021809a2b1200bc04d1f0a1202007c00100aa005c02984e5001e001c00f8021109a))) (q (ReplayFast.packedGroup 3 0x3742005c0090006003c01280a9222a00040098077005200b4051804d002900260008013000a000c0078ec9004a007c01e854b0a92157c01582a3092a05cc0b88015079e002c004803100a201ec24f824b05da0c0c00683ef00c5002e0008003001e01dc01280750232140404f8de506be18f41f7803300c5002634c84670929000601280010006003c01c805b001500060448003001e00240618077004a005c210839300020f0c2a5854900220fbc1af8373013d0046001800f0012030c0128017084201dc0088d5d1d92007c02c40178006003c01280770c0a004402e8d5d007e3b2400b801908060ffc7688d0a8033) (q (ReplayFast.packedGroup 1 0x14043802100ea00b42368dbf04f636840ed8e98800b000c0078025001202a4000801300ee18140028ec9003e00bc00585131d32030c1e2839500e2) (ReplayFast.packedGroup 0 0xde001c04480010006003c03b80250026002401c80a9222a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21868 : (runProg 6 (evenMask 217) (s21868,get4 s21868 0) p21868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h76 h80 h84 h87 h94 h100 h109 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21868 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5471,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2196,Z6014,Z2196,Z2196⟩,Z3611⟩,⟨⟨Z288,(R Z4996 u100 100),Z288,Z288⟩,⟨Z1358,Z5606,Z1358,Z1358⟩,⟨(R (R Z2453 u109 109) u127 127),Z6758,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z4063⟩,⟨⟨(R u76 Z482 76),Z5268,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1706,(R (R (R Z5686 u100 100) u109 109) u127 127),Z1706,Z1706⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7181,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4311 u127 127)⟩,⟨⟨Z811,(R Z5381 u127 127),Z811,Z811⟩,⟨(R Z1975 u110 110),(R Z5782 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3069 u127 127),Z7548,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4691 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1146 7),Z5489,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2240,(R Z6322 u80 80),Z2240,Z2240⟩,Z3733⟩,⟨⟨(R u71 Z324 71),Z5016,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5624 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),Z6799,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4098⟩,⟨⟨Z545,Z5314,Z545,Z545⟩,⟨(R Z1761 u100 100),(R Z5709 u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2888,Z7241,Z2888,Z2888⟩,Z4350⟩,⟨⟨(R u84 Z891 84),Z5400,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2023 71),Z5809,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,Z7627,Z3335,Z3335⟩,(R Z4550 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4942,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1226 84),(R Z5522 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2274,Z6462,Z2274,Z2274⟩,Z3827⟩,⟨⟨(R u71 Z364 71),Z5037,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1572,Z5644,Z1572,Z1572⟩,⟨(R u116 Z2598 116),Z6860,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4223 u109 109)⟩,⟨⟨(R Z651 u109 109),Z5342,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1820,Z5732,Z1820,Z1820⟩,⟨(R u121 Z2949 121),Z7286,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4424 u100 100)⟩,⟨⟨(R Z940 u20 20),Z5432,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2077 u100 100),(R (R Z5837 u109 109) u127 127),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3428,Z7798,Z3428,Z3428⟩,Z4582⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4969,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u121 Z1280 121),(R Z5586 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6714,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3862⟩,⟨⟨Z440,Z5220,Z440,Z440⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5666 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2697 116),Z6923,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4272⟩,⟨⟨(R u7 Z714 7),(R Z5360 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1924,Z5759,Z1924,Z1924⟩,⟨(R u57 Z3019 57),(R Z7454 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4452⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5449 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u46 Z2143 46),(R Z5868 u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3530,(R Z4623 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4670 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z5475,Z1108,Z1108⟩,⟨Z2207,Z6074,Z2207,Z2207⟩,Z3642⟩,⟨⟨Z292,(R (R Z5001 u100 100) u127 127),Z292,Z292⟩,⟨(R Z1389 u92 92),Z5610,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2461,(R Z6764 u80 80),Z2461,Z2461⟩,Z4071⟩,⟨⟨Z486,(R Z5276 u127 127),Z486,Z486⟩,⟨Z1726,(R Z5691 u100 100),Z1726,Z1726⟩,⟨(R u126 Z2813 126),(R Z7197 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4322 u100 100)⟩,⟨⟨(R u65 Z840 65),Z5385,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),(R Z5791 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7598,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,Z4515⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4706 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1186,Z5496,Z1186,Z1186⟩,⟨Z2244,Z6350,Z2244,Z2244⟩,Z3775⟩,⟨⟨(R u71 Z331 71),(R Z5021 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1487,(R Z5629 u109 109),Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z6811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4115⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5318,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1773,Z5714,Z1773,Z1773⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7260,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4363⟩,⟨⟨(R u84 Z901 84),Z5405,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2042,(R Z5817 u109 109),Z2042,Z2042⟩,⟨Z3355,Z7701,Z3355,Z3355⟩,(R Z4558 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4947,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1235,Z5532,Z1235,Z1235⟩,⟨(R u76 Z2281 76),Z6506,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3831⟩,⟨⟨(R u1 Z392 1),Z5045,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1585,(R Z5651 u127 127),Z1585,Z1585⟩,⟨Z2632,Z6865,Z2632,Z2632⟩,Z4248⟩,⟨⟨Z657,Z5346,Z657,Z657⟩,⟨Z1827,(R Z5737 u127 127),Z1827,Z1827⟩,⟨(R u121 Z2955 121),Z7329,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4433⟩,⟨⟨(R u84 Z947 84),Z5436,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2083,(R Z5842 u127 127),Z2083,Z2083⟩,⟨Z3471,Z7818,Z3471,Z3471⟩,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4980,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1302 28),(R (R Z5590 u100 100) u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2402,Z6725,Z2402,Z2402⟩,Z3875⟩,⟨⟨(R Z461 u12 12),Z5237,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5671 u100 100) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6937 u80 80),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4280⟩,⟨⟨(R u71 Z742 71),(R Z5365 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1937,(R Z5763 u109 109),Z1937,Z1937⟩,⟨(R u57 Z3029 57),(R Z7461 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4462⟩,⟨⟨(R Z1046 u53 53),Z5454,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u46 Z2154 46),Z5962,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3550,(R Z4628 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4676,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1126 u94 94),(R Z5480 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2214,Z6142,Z2214,Z2214⟩,Z3663⟩,⟨⟨Z296,Z5006,Z296,Z296⟩,⟨(R u28 Z1395 28),Z5615,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2479 u64 64),(R Z6780 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z4084⟩,⟨⟨(R Z515 u12 12),(R Z5287 u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1744,(R Z5696 u100 100),Z1744,Z1744⟩,⟨Z2825,Z7218,Z2825,Z2825⟩,Z4330⟩,⟨⟨(R u65 Z854 65),(R Z5390 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2010 71),Z5797,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7605,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4926,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1202,Z5501,Z1202,Z1202⟩,⟨Z2250,Z6374,Z2250,Z2250⟩,Z3782⟩,⟨⟨(R u7 Z339 7),(R Z5028 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5633,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z6848,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4191⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5322,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1805,Z5723,Z1805,Z1805⟩,⟨Z2914,Z7265,Z2914,Z2914⟩,(R Z4368 u127 127)⟩,⟨⟨(R u84 Z905 84),Z5410,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2050,(R (R Z5822 u109 109) u127 127),Z2050,Z2050⟩,⟨Z3382,Z7771,Z3382,Z3382⟩,Z4564⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4954 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1265 121),Z5549,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2321 u61 61),Z6586,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3837⟩,⟨⟨(R u65 Z418 65),(R Z5196 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5655 u100 100) u109 109),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2638 u52 52),Z6874,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z4255⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5351 u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1836,(R Z5746 u127 127),Z1836,Z1836⟩,⟨(R u121 Z2962 121),Z7392,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4439 u109 109)⟩,⟨⟨(R u84 Z997 84),Z5441,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2099 57),(R Z5851 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3498,Z7829,Z3498,Z3498⟩,Z4598⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4984,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5595 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2413,(R Z6749 u80 80),Z2413,Z2413⟩,Z3883⟩,⟨⟨Z472,(R Z5248 u100 100),Z472,Z472⟩,⟨(R u1 Z1672 1),(R Z5675 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2761 117),Z6955,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4292⟩,⟨⟨(R u71 Z749 71),Z5371,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1957,Z5768,Z1957,Z1957⟩,⟨(R u57 Z3033 57),(R Z7473 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4474 u100 100)⟩,⟨⟨(R Z1070 u87 87),Z5462,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2185 u110 110),Z5978,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3570,(R Z4643 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1135 7),(R Z5485 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2236,Z6266,Z2236,Z2236⟩,Z3716⟩,⟨⟨(R u71 Z318 71),(R Z5011 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),Z5619,(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6788 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z4093⟩,⟨⟨(R u76 Z526 76),(R Z5297 u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1757,(R (R Z5701 u100 100) u127 127),Z1757,Z1757⟩,⟨(R u117 Z2854 117),Z7224,(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R Z4340 u109 109)⟩,⟨⟨Z873,(R Z5395 u109 109),Z873,Z873⟩,⟨(R u71 Z2018 71),Z5802,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,Z7614,Z3319,Z3319⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4937,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1220 84),(R Z5508 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2259,Z6398,Z2259,Z2259⟩,Z3787⟩,⟨⟨(R u7 Z343 7),(R Z5033 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1557,Z5638,Z1557,Z1557⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6856,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4204⟩,⟨⟨Z631,(R Z5328 u100 100),Z631,Z631⟩,⟨(R Z1815 u100 100),(R Z5727 u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2939 57),Z7274,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4414⟩,⟨⟨Z915,(R Z5419 u100 100),Z915,Z915⟩,⟨Z2070,(R (R Z5827 u109 109) u127 127),Z2070,Z2070⟩,⟨Z3417,Z7779,Z3417,Z3417⟩,Z4570⟩⟩,⟨⟨⟨Z141,(R Z4958 u109 109),Z141,Z141⟩,⟨(R u121 Z1274 121),(R Z5564 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6634,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3858⟩,⟨⟨(R u65 Z428 65),(R Z5207 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1611 28),(R (R Z5662 u100 100) u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u116 Z2649 116),Z6892,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4266 u100 100)⟩,⟨⟨Z705,(R (R Z5355 u100 100) u109 109),Z705,Z705⟩,⟨(R u117 Z1900 117),Z5754,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7418 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4446⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5445 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u121 Z2123 121),Z5860,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3505,Z7847,Z3505,Z3505⟩,Z4614⟩⟩,⟨⟨⟨Z268,(R Z4992 u100 100),Z268,Z268⟩,⟨(R u28 Z1343 28),(R Z5600 u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2434,Z6753,Z2434,Z2434⟩,Z3947⟩,⟨⟨(R u76 Z478 76),(R Z5256 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u65 Z1695 65),(R (R Z5680 u100 100) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7017,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4306⟩,⟨⟨(R Z780 u12 12),Z5376,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1969,(R Z5773 u127 127),Z1969,Z1969⟩,⟨(R u121 Z3048 121),Z7494,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4490 u100 100)⟩,⟨⟨Z1082,Z5466,Z1082,Z1082⟩,⟨Z2189,Z5998,Z2189,Z2189⟩,Z3586,Z4650⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5472 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2198,Z6018,Z2198,Z2198⟩,Z3619⟩,⟨⟨Z289,(R Z4997 u100 100),Z289,Z289⟩,⟨Z1379,(R Z5607 u127 127),Z1379,Z1379⟩,⟨Z2454,Z6759,Z2454,Z2454⟩,Z4064⟩,⟨⟨Z483,(R Z5269 u109 109),Z483,Z483⟩,⟨Z1712,(R Z5687 u100 100),Z1712,Z1712⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7185,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4318⟩,⟨⟨(R u1 Z814 1),(R Z5382 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1976 u110 110),Z5786,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3071,Z7557,Z3071,Z3071⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4692 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),Z5491,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2241,(R Z6330 u80 80),Z2241,Z2241⟩,Z3756⟩,⟨⟨(R u71 Z326 71),Z5018,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5625 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2516 57),Z6801,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4100⟩,⟨⟨(R u76 Z576 76),(R Z5315 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1762 u100 100),Z5710,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7244,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4358⟩,⟨⟨(R u84 Z892 84),Z5401,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2030,(R Z5810 u127 127),Z2030,Z2030⟩,⟨Z3351,Z7639,Z3351,Z3351⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4944 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1227 84),(R (R Z5524 u100 100) u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u76 Z2275 76),Z6466,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3828⟩,⟨⟨(R u71 Z367 71),Z5039,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1574,Z5645,Z1574,Z1574⟩,⟨(R u116 Z2602 116),Z6862,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4234⟩,⟨⟨Z652,Z5343,Z652,Z652⟩,⟨Z1822,Z5733,Z1822,Z1822⟩,⟨(R u121 Z2951 121),Z7287,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4428⟩,⟨⟨(R Z941 u20 20),Z5433,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2079 u100 100),Z5838,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3467,Z7799,Z3467,Z3467⟩,Z4583⟩⟩,⟨⟨⟨Z194,(R Z4971 u109 109),Z194,Z194⟩,⟨Z1288,(R Z5587 u100 100),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6718,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3863⟩,⟨⟨Z450,(R Z5221 u127 127),Z450,Z450⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5667 u100 100),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6929,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4274⟩,⟨⟨(R u7 Z716 7),(R Z5361 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1925,(R Z5760 u127 127),Z1925,Z1925⟩,⟨(R u57 Z3020 57),(R Z7456 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4457⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5451 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2145,(R Z5872 u127 127),Z2145,Z2145⟩,Z3534,(R Z4624 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4671 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,Z5476,Z1115,Z1115⟩,⟨Z2210,Z6082,Z2210,Z2210⟩,Z3649⟩,⟨⟨Z293,Z5002,Z293,Z293⟩,⟨(R Z1390 u92 92),Z5611,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2463,Z6767,Z2463,Z2463⟩,Z4072⟩,⟨⟨Z491,Z5282,Z491,Z491⟩,⟨Z1729,(R (R Z5692 u100 100) u127 127),Z1729,Z1729⟩,⟨(R u126 Z2815 126),(R Z7199 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4323 u100 100)⟩,⟨⟨(R u65 Z843 65),Z5387,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),(R Z5794 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3204 126),Z7601,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4516⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1191,Z5497,Z1191,Z1191⟩,⟨Z2245,Z6358,Z2245,Z2245⟩,Z3776⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5022,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5630 u109 109),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z6813,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4116⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5319 u109 109),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1779,Z5715,Z1779,Z1779⟩,⟨(R u116 Z2905 116),Z7261,(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4364⟩,⟨⟨(R u84 Z902 84),Z5406,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2044,(R Z5818 u109 109),Z2044,Z2044⟩,⟨Z3357,Z7714,Z3357,Z3357⟩,(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4950,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1239 57),Z5540,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),Z6514,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3832⟩,⟨⟨(R u1 Z398 1),Z5049,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1591,(R Z5652 u127 127),Z1591,Z1591⟩,⟨(R Z2634 u52 52),Z6866,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4250 u127 127)⟩,⟨⟨(R u46 Z659 46),Z5347,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1829,Z5741,Z1829,Z1829⟩,⟨(R u121 Z2956 121),Z7366,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4434⟩,⟨⟨(R u84 Z952 84),Z5437,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2086 57),Z5844,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3472,Z7823,Z3472,Z3472⟩,(R Z4592 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4981,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5591 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2404,Z6726,Z2404,Z2404⟩,Z3880⟩,⟨⟨(R u76 Z467 76),(R Z5239 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5672 u100 100) u109 109),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6939 u80 80),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4282 u109 109)⟩,⟨⟨(R u71 Z745 71),Z5366,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u46 Z1942 46),(R Z5765 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z3030 57),(R Z7463 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4463⟩,⟨⟨Z1054,Z5455,Z1054,Z1054⟩,⟨(R Z2160 u58 58),Z5966,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3564,(R Z4629 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4682,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1127 u94 94),(R Z5481 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2222,Z6178,Z2222,Z2222⟩,Z3708⟩,⟨⟨(R u7 Z304 7),Z5007,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1398 28),(R Z5616 u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6785 u80 80),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z4088⟩,⟨⟨(R Z518 u12 12),(R Z5290 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1746,(R (R Z5697 u100 100) u127 127),Z1746,Z1746⟩,⟨Z2830,Z7220,Z2830,Z2830⟩,Z4334⟩,⟨⟨(R u65 Z856 65),(R Z5391 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2012 71),Z5799,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7607,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4927,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1203 u20 20),(R Z5502 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2253,Z6382,Z2253,Z2253⟩,Z3783⟩,⟨⟨(R u7 Z340 7),(R Z5029 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1499 u125 125),Z5635,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6849,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4192⟩,⟨⟨Z599,Z5324,Z599,Z599⟩,⟨Z1808,(R Z5724 u127 127),Z1808,Z1808⟩,⟨(R u116 Z2916 116),Z7267,(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4370⟩,⟨⟨(R u84 Z906 84),Z5415,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2058,(R Z5823 u109 109),Z2058,Z2058⟩,⟨Z3384,Z7772,Z3384,Z3384⟩,Z4566⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4955,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1268 121),(R Z5550 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6602,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3839⟩,⟨⟨(R u65 Z422 65),Z5198,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5656 u100 100),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u116 Z2645 116),Z6875,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4262⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5352 u100 100),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R Z1839 u52 52),Z5750,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2963 121),(R Z7404 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4440 u109 109)⟩,⟨⟨(R u84 Z999 84),(R Z5442 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2112 121),(R Z5852 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3500,Z7831,Z3500,Z3500⟩,Z4599⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4985,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1339 u94 94),(R Z5596 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2418,Z6750,Z2418,Z2418⟩,Z3884⟩,⟨⟨Z473,(R Z5249 u100 100),Z473,Z473⟩,⟨(R u65 Z1689 65),(R Z5677 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6968,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4294⟩,⟨⟨(R u71 Z751 71),Z5373,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1962,Z5769,Z1962,Z1962⟩,⟨(R u57 Z3034 57),(R Z7482 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4475 u100 100)⟩,⟨⟨Z1076,(R Z5463 u127 127),Z1076,Z1076⟩,⟨Z2186,Z5982,Z2186,Z2186⟩,Z3581,(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4687,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1137 7),(R Z5486 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2237,(R Z6294 u80 80),Z2237,Z2237⟩,Z3718⟩,⟨⟨(R u71 Z319 71),(R Z5013 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),Z5620,(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z6792 u80 80),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z4094⟩,⟨⟨(R u76 Z529 76),Z5305,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1758,(R Z5705 u100 100),Z1758,Z1758⟩,⟨(R u117 Z2863 117),Z7226,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4342⟩,⟨⟨Z882,(R (R Z5396 u109 109) u127 127),Z882,Z882⟩,⟨(R u71 Z2019 71),Z5804,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3323,Z7615,Z3323,Z3323⟩,Z4532⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4939,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1221 84),(R Z5509 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2269,Z6422,Z2269,Z2269⟩,Z3789⟩,⟨⟨(R u7 Z344 7),(R Z5034 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1560,Z5640,Z1560,Z1560⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6857,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4206 u100 100)⟩,⟨⟨Z646,Z5338,Z646,Z646⟩,⟨(R Z1816 u100 100),(R Z5729 u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u57 Z2945 57),Z7275,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4415⟩,⟨⟨Z917,Z5426,Z917,Z917⟩,⟨Z2071,(R Z5830 u109 109),Z2071,Z2071⟩,⟨Z3422,Z7787,Z3422,Z3422⟩,Z4571⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4959,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u121 Z1276 121),Z5579,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6674,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3859⟩,⟨⟨(R u65 Z430 65),Z5212,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1612 28),(R Z5663 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2665,(R Z6902 u80 80),Z2665,Z2665⟩,(R Z4267 u100 100)⟩,⟨⟨(R u7 Z707 7),(R Z5356 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u117 Z1903 117),Z5755,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7437 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4447⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5446 u100 100) u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u121 Z2125 121),(R Z5861 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3519,Z7850,Z3519,Z3519⟩,(R Z4618 u127 127)⟩⟩,⟨⟨⟨Z269,(R Z4993 u100 100),Z269,Z269⟩,⟨(R u28 Z1346 28),Z5601,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2449 u109 109),Z6755,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z4059⟩,⟨⟨(R u76 Z479 76),(R (R Z5257 u100 100) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1698 65),(R (R Z5682 u100 100) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7059,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4307⟩,⟨⟨(R Z781 u12 12),Z5377,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1971 u110 110),Z5776,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3058 121),Z7496,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4492 u100 100)⟩,⟨⟨Z1088,Z5467,Z1088,Z1088⟩,⟨Z2190,Z6002,Z2190,Z2190⟩,Z3589,Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4667,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R Z5473 u109 109),Z1103,Z1103⟩,⟨Z2200,Z6026,Z2200,Z2200⟩,Z3620⟩,⟨⟨Z290,(R Z4999 u100 100),Z290,Z290⟩,⟨Z1381,Z5608,Z1381,Z1381⟩,⟨(R u46 Z2455 46),Z6761,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z4068⟩,⟨⟨Z484,Z5270,Z484,Z484⟩,⟨Z1723,(R Z5688 u100 100),Z1723,Z1723⟩,⟨(R u126 Z2809 126),(R Z7191 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4319⟩,⟨⟨(R u1 Z817 1),Z5383,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1977,(R Z5788 u127 127),Z1977,Z1977⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7579,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4698,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1149 7),Z5492,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,(R Z6334 u80 80),Z2242,Z2242⟩,Z3762⟩,⟨⟨(R u71 Z327 71),Z5019,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5626 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6809,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4102⟩,⟨⟨(R u76 Z581 76),Z5316,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1764 u100 100),Z5711,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7257,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4359⟩,⟨⟨(R u84 Z894 84),(R Z5402 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2036,(R Z5815 u127 127),Z2036,Z2036⟩,⟨Z3352,Z7678,Z3352,Z3352⟩,Z4554⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4945,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1228,(R Z5530 u100 100),Z1228,Z1228⟩,⟨(R u76 Z2278 76),Z6478,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3829⟩,⟨⟨(R u71 Z370 71),Z5040,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1580,(R Z5646 u127 127),Z1580,Z1580⟩,⟨Z2611,Z6863,Z2611,Z2611⟩,Z4246⟩,⟨⟨Z653,(R Z5344 u109 109),Z653,Z653⟩,⟨Z1823,Z5735,Z1823,Z1823⟩,⟨(R u121 Z2952 121),Z7291,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4430⟩,⟨⟨(R Z942 u20 20),Z5434,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2081 u100 100),Z5840,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3469,Z7808,Z3469,Z3469⟩,Z4584⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4972,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1290 28),(R Z5588 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6723,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3866⟩,⟨⟨Z459,Z5233,Z459,Z459⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5669 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6932 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4276⟩,⟨⟨(R u7 Z725 7),(R (R Z5362 u100 100) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,(R Z5761 u109 109),Z1928,Z1928⟩,⟨(R u57 Z3021 57),(R Z7457 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4458⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R Z5452 u100 100),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u46 Z2149 46),Z5954,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3545,(R Z4626 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4672 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1123 u94 94),Z5478,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2212,Z6086,Z2212,Z2212⟩,Z3653⟩,⟨⟨Z294,(R Z5004 u109 109),Z294,Z294⟩,⟨(R Z1391 u92 92),Z5612,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u46 Z2465 46),Z6774,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z4080⟩,⟨⟨Z493,Z5283,Z493,Z493⟩,⟨Z1734,(R Z5693 u100 100),Z1734,Z1734⟩,⟨(R u126 Z2816 126),Z7208,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4324 u100 100)⟩,⟨⟨(R u65 Z849 65),Z5388,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),(R (R Z5795 u109 109) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7602,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,Z4518⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4726 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1197,(R Z5498 u127 127),Z1197,Z1197⟩,⟨Z2247,Z6366,Z2247,Z2247⟩,Z3778⟩,⟨⟨(R u7 Z335 7),Z5023,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5631 u109 109) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6815,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z4118 u127 127)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5320,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1787,(R Z5716 u127 127),Z1787,Z1787⟩,⟨(R u116 Z2910 116),Z7262,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4366 u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z5407 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2047,(R Z5820 u109 109),Z2047,Z2047⟩,⟨Z3373,Z7723,Z3373,Z3373⟩,(R Z4560 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4951 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5541 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2287 76),Z6518,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3833⟩,⟨⟨(R u1 Z405 1),Z5054,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1600 u87 87),(R Z5653 u100 100),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2635 u52 52),Z6868,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4252 u127 127)⟩,⟨⟨Z663,Z5349,Z663,Z663⟩,⟨Z1831,Z5744,Z1831,Z1831⟩,⟨(R u121 Z2957 121),Z7380,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4436⟩,⟨⟨Z958,Z5438,Z958,Z958⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3488,Z7824,Z3488,Z3488⟩,Z4594⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4982,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1322,(R Z5592 u100 100),Z1322,Z1322⟩,⟨Z2407,Z6730,Z2407,Z2407⟩,Z3881⟩,⟨⟨(R u76 Z469 76),Z5244,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1659,(R Z5673 u100 100),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6941 u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4286⟩,⟨⟨(R u71 Z746 71),Z5367,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1951,(R Z5766 u109 109),Z1951,Z1951⟩,⟨(R u57 Z3031 57),(R Z7469 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4466 u127 127)⟩,⟨⟨(R u117 Z1058 117),(R Z5456 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2177,(R Z5970 u80 80),Z2177,Z2177⟩,Z3566,(R Z4631 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1128 u94 94),(R Z5482 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2224,Z6206,Z2224,Z2224⟩,Z3710⟩,⟨⟨(R u7 Z305 7),Z5009,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1401 28),(R Z5617 u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6786 u80 80),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,(R Z4090 u109 109)⟩,⟨⟨(R u76 Z522 76),(R (R Z5291 u109 109) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1755,(R Z5699 u100 100),Z1755,Z1755⟩,⟨Z2833,Z7222,Z2833,Z2833⟩,Z4336⟩,⟨⟨Z859,(R Z5392 u109 109),Z859,Z859⟩,⟨(R u71 Z2013 71),Z5800,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7609,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4527⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4929 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1207 u20 20),Z5506,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2254,Z6386,Z2254,Z2254⟩,Z3784⟩,⟨⟨(R u7 Z341 7),(R Z5030 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6851,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4195⟩,⟨⟨Z609,Z5325,Z609,Z609⟩,⟨(R Z1813 u100 100),(R Z5725 u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2923 116),Z7269,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4392 u109 109)⟩,⟨⟨Z908,(R Z5416 u127 127),Z908,Z908⟩,⟨Z2059,(R Z5825 u109 109),Z2059,Z2059⟩,⟨Z3386,Z7777,Z3386,Z3386⟩,Z4567⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4956,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1270 121),Z5557,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6610,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3840⟩,⟨⟨(R u65 Z424 65),(R Z5200 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5657 u100 100),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u116 Z2646 116),Z6877,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4263⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5353 u100 100),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1842 u52 52),(R Z5751 u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7406 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4442⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5443 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u121 Z2117 121),Z5854,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3501,Z7843,Z3501,Z3501⟩,Z4600⟩⟩,⟨⟨⟨Z247,Z4989,Z247,Z247⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5597 u100 100) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2420,Z6751,Z2420,Z2420⟩,Z3885⟩,⟨⟨Z476,(R Z5251 u100 100),Z476,Z476⟩,⟨(R u65 Z1692 65),(R Z5678 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6978,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4296⟩,⟨⟨Z774,(R Z5374 u109 109),Z774,Z774⟩,⟨Z1963,Z5771,Z1963,Z1963⟩,⟨(R u121 Z3046 121),(R Z7483 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4478 u100 100)⟩,⟨⟨Z1077,Z5464,Z1077,Z1077⟩,⟨(R Z2187 u110 110),Z5986,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3583,(R (R Z4646 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),(R (R Z5487 u109 109) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2238,(R Z6306 u80 80),Z2238,Z2238⟩,Z3721⟩,⟨⟨(R u71 Z320 71),Z5014,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),Z5622,(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨Z2507,Z6793,Z2507,Z2507⟩,Z4095⟩,⟨⟨Z535,Z5310,Z535,Z535⟩,⟨(R Z1759 u100 100),(R (R Z5706 u100 100) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7231,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4344⟩,⟨⟨Z884,Z5397,Z884,Z884⟩,⟨(R u71 Z2021 71),Z5805,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3325,Z7623,Z3325,Z3325⟩,Z4535⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4940 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1223,Z5516,Z1223,Z1223⟩,⟨Z2271,Z6430,Z2271,Z2271⟩,Z3823⟩,⟨⟨(R u71 Z361 71),(R (R Z5035 u109 109) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1566,Z5641,Z1566,Z1566⟩,⟨(R (R Z2584 u52 52) u58 58),Z6858,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4211⟩,⟨⟨(R Z647 u109 109),(R Z5340 u100 100),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1817,(R Z5730 u109 109),Z1817,Z1817⟩,⟨(R u57 Z2946 57),Z7283,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4418 u127 127)⟩,⟨⟨Z935,Z5429,Z935,Z935⟩,⟨Z2072,(R (R Z5831 u109 109) u127 127),Z2072,Z2072⟩,⟨Z3425,Z7788,Z3425,Z3425⟩,Z4578⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4960,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u121 Z1277 121),(R Z5580 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6686,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3860⟩,⟨⟨(R u65 Z431 65),(R Z5214 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1614,(R (R Z5664 u100 100) u109 109),Z1614,Z1614⟩,⟨(R u116 Z2694 116),Z6910,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4268 u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z5357 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u117 Z1909 117),Z5756,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7440 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4448⟩,⟨⟨(R u84 Z1008 84),(R Z5447 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2136,(R Z5862 u127 127),Z2136,Z2136⟩,Z3527,(R Z4620 u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z4994 u100 100) u109 109),Z270,Z270⟩,⟨(R u28 Z1347 28),Z5602,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6756,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z4060⟩,⟨⟨(R u76 Z480 76),Z5258,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u65 Z1700 65),(R (R Z5684 u100 100) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7073 u80 80),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z4308⟩,⟨⟨(R Z783 u12 12),Z5379,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1972 u110 110),Z5777,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3059 121),Z7508,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4494 u100 100)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5468,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2191,Z6006,Z2191,Z2191⟩,Z3591,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,Z5474,Z1105,Z1105⟩,⟨Z2202,Z6070,Z2202,Z2202⟩,Z3639⟩,⟨⟨Z291,(R Z5000 u100 100),Z291,Z291⟩,⟨(R Z1388 u92 92),(R Z5609 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2459,Z6763,Z2459,Z2459⟩,Z4070⟩,⟨⟨Z485,Z5275,Z485,Z485⟩,⟨Z1724,(R Z5690 u100 100),Z1724,Z1724⟩,⟨(R u126 Z2812 126),(R Z7195 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4321 u100 100)⟩,⟨⟨(R u1 Z823 1),Z5384,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),(R Z5789 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z3105 116),Z7597,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4514⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4702,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1182,(R Z5493 u127 127),Z1182,Z1182⟩,⟨Z2243,(R Z6338 u80 80),Z2243,Z2243⟩,Z3763⟩,⟨⟨(R u71 Z329 71),(R Z5020 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1485,(R Z5627 u109 109),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6810,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4114⟩,⟨⟨(R u76 Z587 76),Z5317,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1765,Z5712,Z1765,Z1765⟩,⟨(R (R Z2903 u52 52) u64 64),Z7258,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z4362⟩,⟨⟨Z899,Z5403,Z899,Z899⟩,⟨Z2041,(R Z5816 u127 127),Z2041,Z2041⟩,⟨Z3353,Z7698,Z3353,Z3353⟩,(R Z4557 u109 109)⟩⟩,⟨⟨⟨Z88,Z4946,Z88,Z88⟩,⟨(R Z1232 u87 87),(R (R Z5531 u100 100) u127 127),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2280,Z6502,Z2280,Z2280⟩,Z3830⟩,⟨⟨(R Z386 u80 80),(R Z5041 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1582,Z5650,Z1582,Z1582⟩,⟨Z2613,Z6864,Z2613,Z2613⟩,Z4247⟩,⟨⟨Z654,Z5345,Z654,Z654⟩,⟨Z1825,Z5736,Z1825,Z1825⟩,⟨(R u121 Z2953 121),(R Z7298 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4432⟩,⟨⟨(R u84 Z945 84),(R Z5435 u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2082 u100 100),Z5841,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3470,Z7809,Z3470,Z3470⟩,(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4979 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1291 28),(R Z5589 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2401,Z6724,Z2401,Z2401⟩,Z3868⟩,⟨⟨Z460,(R Z5235 u100 100),Z460,Z460⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5670 u100 100),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2703 116),(R Z6933 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4278⟩,⟨⟨Z728,Z5363,Z728,Z728⟩,⟨Z1931,(R Z5762 u109 109),Z1931,Z1931⟩,⟨(R u57 Z3022 57),(R Z7458 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4461⟩,⟨⟨Z1023,(R (R Z5453 u100 100) u127 127),Z1023,Z1023⟩,⟨Z2151,Z5958,Z2151,Z2151⟩,Z3547,(R Z4627 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1124 u94 94),Z5479,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2213,Z6114,Z2213,Z2213⟩,Z3656⟩,⟨⟨Z295,Z5005,Z295,Z295⟩,⟨(R Z1392 u92 92),Z5614,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2472,(R Z6779 u80 80),Z2472,Z2472⟩,Z4082⟩,⟨⟨(R Z514 u12 12),(R Z5285 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1743,(R Z5695 u100 100),Z1743,Z1743⟩,⟨(R u126 Z2818 126),Z7210,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4328⟩,⟨⟨(R u65 Z851 65),(R Z5389 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2007 71),Z5796,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3231,Z7604,Z3231,Z3231⟩,Z4519⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4730 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1198,Z5500,Z1198,Z1198⟩,⟨Z2248,Z6370,Z2248,Z2248⟩,Z3780⟩,⟨⟨(R u7 Z336 7),Z5027,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5632,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z6823,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4120 u127 127)⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z5321,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1789,Z5722,Z1789,Z1789⟩,⟨(R u116 Z2911 116),Z7264,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u84 Z904 84),Z5409,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2049,(R Z5821 u109 109),Z2049,Z2049⟩,⟨Z3375,Z7769,Z3375,Z3375⟩,Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4953,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5543 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2289 u100 100),Z6574,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3835⟩,⟨⟨(R u65 Z415 65),(R Z5056 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5654 u100 100),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R Z2637 u52 52),Z6869,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4254⟩,⟨⟨Z683,Z5350,Z683,Z683⟩,⟨Z1833,Z5745,Z1833,Z1833⟩,⟨(R u121 Z2961 121),Z7388,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4438 u109 109)⟩,⟨⟨(R Z969 u87 87),Z5440,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u57 Z2095 57),Z5850,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3489,Z7827,Z3489,Z3489⟩,Z4596⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4983 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5593 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2409,Z6748,Z2409,Z2409⟩,Z3882⟩,⟨⟨(R u76 Z470 76),(R Z5246 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u1 Z1663 1),(R Z5674 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6951,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4288⟩,⟨⟨(R u71 Z748 71),Z5368,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1954,(R (R Z5767 u109 109) u127 127),Z1954,Z1954⟩,⟨(R u57 Z3032 57),(R Z7470 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4471 u100 100)⟩,⟨⟨(R u117 Z1067 117),Z5457,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2183 u110 110),Z5974,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3568,(R Z4642 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1132 7),(R Z5483 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2233,Z6214,Z2233,Z2233⟩,Z3713⟩,⟨⟨(R u7 Z317 7),Z5010,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1407 28),Z5618,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z6787 u80 80),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,(R Z4091 u109 109)⟩,⟨⟨(R u76 Z525 76),Z5296,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1756,(R Z5700 u100 100),Z1756,Z1756⟩,⟨(R u117 Z2852 117),Z7223,(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4339 u109 109)⟩,⟨⟨Z864,(R Z5394 u109 109),Z864,Z864⟩,⟨(R u71 Z2016 71),(R Z5801 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,Z7613,Z3317,Z3317⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4930,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1219 84),(R Z5507 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2256,Z6390,Z2256,Z2256⟩,Z3786⟩,⟨⟨(R u7 Z342 7),(R Z5031 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1554,(R Z5637 u127 127),Z1554,Z1554⟩,⟨Z2560,Z6852,Z2560,Z2560⟩,Z4196⟩,⟨⟨Z628,(R Z5326 u127 127),Z628,Z628⟩,⟨(R Z1814 u100 100),(R Z5726 u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2928 u128 128),Z7273,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4394⟩,⟨⟨Z910,(R Z5417 u127 127),Z910,Z910⟩,⟨Z2064,(R Z5826 u109 109),Z2064,Z2064⟩,⟨Z3388,Z7778,Z3388,Z3388⟩,Z4568⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4957,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1271 121),(R Z5559 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6614,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3854⟩,⟨⟨(R u65 Z427 65),Z5206,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1606,(R Z5661 u100 100),Z1606,Z1606⟩,⟨(R u116 Z2647 116),Z6878,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4265 u100 100)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5354 u100 100),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1894 u53 53),(R Z5753 u109 109),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7416 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4444⟩,⟨⟨(R u84 Z1002 84),(R Z5444 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2119 121),Z5855,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3503,Z7845,Z3503,Z3503⟩,Z4610⟩⟩,⟨⟨⟨Z267,(R Z4991 u100 100),Z267,Z267⟩,⟨Z1341,Z5598,Z1341,Z1341⟩,⟨Z2432,Z6752,Z2432,Z2432⟩,Z3886⟩,⟨⟨(R u76 Z477 76),(R Z5255 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1694 65),(R (R Z5679 u100 100) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6988,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4303⟩,⟨⟨(R Z779 u12 12),Z5375,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1966,Z5772,Z1966,Z1966⟩,⟨(R u121 Z3047 121),(R Z7485 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4486 u100 100)⟩,⟨⟨Z1079,(R Z5465 u109 109),Z1079,Z1079⟩,⟨(R Z2188 u110 110),Z5994,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3585,(R (R Z4648 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4690 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),Z5488,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2239,(R Z6318 u80 80),Z2239,Z2239⟩,Z3722⟩,⟨⟨(R u71 Z322 71),Z5015,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1447,Z5623,Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z6798,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4096⟩,⟨⟨Z538,(R Z5312 u127 127),Z538,Z538⟩,⟨(R Z1760 u100 100),(R (R Z5707 u100 100) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2878,Z7239,Z2878,Z2878⟩,Z4346⟩,⟨⟨(R Z885 u20 20),Z5398,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u71 Z2022 71),(R Z5806 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z7624,Z3326,Z3326⟩,Z4543⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4941,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1225 84),Z5519,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u76 Z2272 76),Z6434,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3826⟩,⟨⟨(R u71 Z363 71),Z5036,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1571,(R Z5642 u127 127),Z1571,Z1571⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6859,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4214⟩,⟨⟨(R Z649 u109 109),Z5341,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1819,(R (R Z5731 u109 109) u127 127),Z1819,Z1819⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7284,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4422 u100 100)⟩,⟨⟨(R Z938 u20 20),(R Z5431 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2076,(R Z5835 u109 109),Z2076,Z2076⟩,⟨Z3427,Z7791,Z3427,Z3427⟩,Z4581⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4964,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u121 Z1279 121),Z5584,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6690,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3861⟩,⟨⟨Z436,Z5216,Z436,Z436⟩,⟨(R u28 Z1623 28),(R Z5665 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6914,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4271⟩,⟨⟨(R u7 Z713 7),(R Z5358 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1919 u109 109),Z5758,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3018,(R Z7441 u80 80),Z3018,Z3018⟩,Z4450⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5448 u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u46 Z2141 46),Z5866,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3528,(R Z4622 u109 109)⟩⟩,⟨⟨⟨Z287,(R Z4995 u100 100),Z287,Z287⟩,⟨(R u28 Z1349 28),Z5603,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2452 u127 127),Z6757,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z4062⟩,⟨⟨(R u76 Z481 76),Z5261,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1701 65),(R (R Z5685 u100 100) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7141,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z4310 u127 127)⟩,⟨⟨(R Z784 u12 12),Z5380,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1974 u110 110),Z5781,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3060 121),Z7518,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4502 u100 100)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5470,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2194,Z6010,Z2194,Z2194⟩,Z3610,Z4662⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21868 ok21868)
