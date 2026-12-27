import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s35143 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8412670144302153367576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 8265105215404137693238) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 118211661586583) (lf 999917876343980120) (lf 118211661586583) (lf 118211661586583)) (lf 25636487262)) (node (node (lf 9731940489) (lf 116558702510164) (lf 9731940489) (lf 9731940489)) (node (lf 135252212498582) (lf 8486484176279750525014) (lf 135252212498582) (lf 135252212498582)) (lf 123710025162959) (lf 3375473)) (node (node (lf 119307280507029) (lf 8855473075661373751336) (lf 119307280507029) (lf 119307280507029)) (node (lf 4765294601) (lf 972874285662797832) (lf 4765294601) (lf 4765294601)) (lf 131407277777063) (lf 12081004679)) (node (node (lf 3422855203) (lf 1008906384169500726) (lf 3422855203) (lf 3422855203)) (node (lf 16040730831) (lf 972874286870757402) (lf 16040730831) (lf 16040730831)) (lf 62129856929895) (lf 1080989264223535204))) (node (node (node (lf 1122439) (lf 8855464059666025971736) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 1080963974181027894) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510288983) (lf 972891881472720976) (lf 6510288983) (lf 6510288983)) (lf 3277107)) (node (node (lf 14161191059) (lf 954862088324022312) (lf 14161191059) (lf 14161191059)) (node (lf 105015911309487) (lf 8486511200076538052698) (lf 105015911309487) (lf 105015911309487)) (lf 15101321425) (lf 3416479)) (node (node (lf 102815008792731) (lf 102266796605494) (lf 102815008792731) (lf 102815008792731)) (node (lf 7047159817) (lf 7969885227341442498568) (lf 7047159817) (lf 7047159817)) (lf 9076870067985174806694) (lf 117659824906326)) (node (node (lf 125905692598437) (lf 1026932877306921036) (lf 125905692598437) (lf 125905692598437)) (node (lf 123709085556881) (lf 936857584882286662) (lf 123709085556881) (lf 123709085556881)) (lf 1080995317645164718) (lf 7527028270378879615000))) (node (node (node (lf 1269899) (lf 117659288174678) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 963882478497087564) (lf 12819226795) (lf 12819226795)) (node (lf 123709622509781) (lf 8191327254005001420868) (lf 123709622509781) (lf 123709622509781)) (lf 3424597)) (node (node (lf 810733705035423890) (lf 8633895973994342301736) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8338874188302428700867) (lf 1035953266674679908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504007363) (lf 1008889888475185176)) (node (node (lf 88521223348365) (lf 981896880496263244) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509461699) (lf 1044923083876270092) (lf 129206509461699) (lf 129206509461699)) (lf 66527500738601) (lf 963886877550231636)) (node (node (lf 100617059360931) (lf 1053959972629332054) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430134467) (lf 1044931881714122790) (lf 14430134467) (lf 14430134467)) (lf 132506789224625) (lf 1053936881006100504))) (node (node (node (lf 1187975) (lf 131953476206704) (lf 1187975) (lf 1187975)) (node (lf 1080961229026295952) (lf 963886876543598676) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610245066907) (lf 8560226109981379395658) (lf 122610245066907) (lf 122610245066907)) (lf 3514795)) (node (node (lf 118209782145171) (lf 8265105207707556298792) (lf 118209782145171) (lf 118209782145171)) (node (lf 125358554316997) (lf 7969669054559328321544) (lf 125358554316997) (lf 125358554316997)) (lf 127558718603460) (lf 10470088824)) (node (node (lf 14966579351) (lf 1053962171115716698) (lf 14966579351) (lf 14966579351)) (node (lf 114912724082885) (lf 882802294054748182) (lf 114912724082885) (lf 114912724082885)) (lf 61030076604459) (lf 117656804851798)) (node (node (lf 97318121824421) (lf 1080989266974998628) (lf 97318121824421) (lf 97318121824421)) (node (lf 117112082825364) (lf 8560172049193664806954) (lf 117112082825364) (lf 117112082825364)) (lf 8121147447) (lf 7822239225953552613400)))) (node (node (node (node (lf 1204363) (lf 8043744270026546003992) (lf 1204363) (lf 1204363)) (node (lf 102815948431523) (lf 963870383869182006) (lf 102815948431523) (lf 102815948431523)) (node (lf 135804116066455) (lf 1071984266475061352) (lf 135804116066455) (lf 135804116066455)) (lf 3482023)) (node (node (lf 10805715081) (lf 123155772276832) (lf 10805715081) (lf 10805715081)) (node (lf 991287) (lf 8412724221582542372950) (lf 991287) (lf 991287)) (lf 1008928926708973774) (lf 3482023)) (node (node (lf 88520954912905) (lf 100067639132214) (lf 88520954912905) (lf 88520954912905)) (node (lf 7047159879) (lf 891817188951375880) (lf 7047159879) (lf 7047159879)) (lf 131407143526599) (lf 123156846141536)) (node (node (lf 11476983971) (lf 1080963978207559734) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 107763951992900) (lf 14966972615) (lf 14966972615)) (lf 7449960495) (lf 126453166309478))) (node (node (node (lf 1122313) (lf 1053925883742339096) (lf 1122313) (lf 1122313)) (node (lf 96768634470564) (lf 963886880972783700) (lf 96768634470564) (lf 96768634470564)) (node (lf 5973401625) (lf 1044953873557291096) (lf 5973401625) (lf 5973401625)) (lf 3408201)) (node (node (lf 945840594210685075) (lf 1026919682362081320) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 105015844126878) (lf 1026940569861783642) (lf 105015844126878) (lf 105015844126878)) (lf 15101272225) (lf 3441023)) (node (node (lf 120409073885339) (lf 1026920782142144566) (lf 120409073885339) (lf 120409073885339)) (node (lf 12101532535098593280008) (lf 8560199052099731406856) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 7047274597) (lf 125356406300772)) (node (node (lf 1026915284316102818) (lf 963886880570130516) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1080978823360118928) (lf 999913477223727184) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1657386792662138960) (lf 8412471985918548705304))) (node (node (node (lf 1206973497100812292) (lf 131952939335792) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040583343) (lf 8855464088253328293964) (lf 16040583343) (lf 16040583343)) (node (lf 123159866687700) (lf 8781695121958818873412) (lf 123159866687700) (lf 123159866687700)) (lf 3424599)) (node (node (lf 954862087519273109) (lf 7822338313941447966760) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 6778626117) (lf 1080992561483350122) (lf 6778626117) (lf 6778626117)) (lf 8634112179769926238370) (lf 1035911486507892760)) (node (node (lf 86321998758028) (lf 981901278542774356) (lf 86321998758028) (lf 86321998758028)) (node (lf 8634004080183119200394) (lf 7969903243938975268876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7584161833) (lf 1026937272333533268)) (node (node (lf 8486285992611741450374) (lf 1026940573888315482) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8043744303020015894674) (lf 1044939578295517222) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974931) (lf 102266662223896))) (node (node (node (lf 1302667) (lf 1008906382558887990) (lf 1302667) (lf 1302667)) (node (lf 1482900) (lf 981901275053113428) (lf 1482900) (lf 1482900)) (node (lf 122060489244826) (lf 8560289163674697580624) (lf 122060489244826) (lf 122060489244826)) (lf 3457381)) (node (node (lf 7896026202252887867526) (lf 963862687287787560) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 118211393151171) (lf 891800696276959240) (lf 118211393151171) (lf 118211393151171)) (lf 127558718357668) (lf 918826692289069096)) (node (node (lf 123705863954589) (lf 1053965469650600032) (lf 123705863954589) (lf 123705863954589)) (node (lf 114362968260804) (lf 909831588400414742) (lf 114362968260804) (lf 114362968260804)) (lf 1630361895557480490) (lf 1035947770391609434)) (node (node (lf 128104984289447) (lf 126455917772902) (lf 128104984289447) (lf 128104984289447)) (node (lf 103367511432038939215151174) (lf 107764891648068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986798679) (lf 8486322012608304431128)))) (node (node (node (node (lf 1597587) (lf 8265123213309972791320) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 8486529194683838267446) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076770979996205891734) (lf 1044942878441013316) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227913)) (node (node (lf 14027071633) (lf 128653330415722) (lf 14027071633) (lf 14027071633)) (node (lf 991257) (lf 8855464093750886432854) (lf 991257) (lf 991257)) (lf 1004422578034032798) (lf 3375481)) (node (node (lf 720660063086346376) (lf 117659825176662) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7047094341) (lf 1071961174046523400) (lf 7047094341) (lf 7047094341)) (lf 135805726941351) (lf 100067638829110)) (node (node (lf 1351717) (lf 123157786034272) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 130853696176238) (lf 1712209) (lf 1712209)) (lf 132507192090799) (lf 756690509506084888))) (node (node (node (lf 756688309946753158) (lf 819747501627588648) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1433647) (lf 117660227403862) (lf 1433647) (lf 1433647)) (node (lf 53332287332377) (lf 7969885260326791331908) (lf 53332287332377) (lf 53332287332377)) (lf 3195211)) (node (node (lf 117108257235091) (lf 98967321772072) (lf 117108257235091) (lf 117108257235091)) (node (lf 13624713411) (lf 1080983765390327898) (lf 13624713411) (lf 13624713411)) (lf 6913040483) (lf 94568201642008)) (node (node (lf 6862900449933387776138) (lf 117660227829846) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 99740291233317385788735498) (lf 8191327221019652587528) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129454243881) (lf 12080734328)) (node (node (lf 1368103) (lf 1035944474608189524) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 1044953871544025176) (lf 5839167571) (lf 5839167571)) (lf 16175194345) (lf 756688308335345688))) (node (node (node (lf 112711552868493) (lf 112162266906700) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849705) (lf 8855491109851092566092) (lf 132503030849705) (lf 132503030849705)) (node (lf 123159866671256) (lf 8560226107782356140102) (lf 123159866671256) (lf 123159866671256)) (lf 3440987)) (node (node (lf 87421443301523) (lf 918826691014000680) (lf 87421443301523) (lf 87421443301523)) (node (lf 117111747289283) (lf 5534689829625983565832) (lf 117111747289283) (lf 117111747289283)) (lf 1603338648727339044) (lf 12080873607)) (node (node (lf 10805829787) (lf 1053958872580833364) (lf 10805829787) (lf 10805829787)) (node (lf 1679437) (lf 720658413683654676) (lf 1679437) (lf 1679437)) (lf 132506789404841) (lf 1053958870097805396)) (node (node (lf 1384489) (lf 119858848006234) (lf 1384489) (lf 1384489)) (node (lf 1531270608053633044) (lf 7674737338654227218470) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2023651) (lf 981883685014552600))) (node (node (node (lf 1433735) (lf 100066028093494) (lf 1433735) (lf 1433735)) (node (lf 3691307031) (lf 1026937271326900308) (lf 3691307031) (lf 3691307031)) (node (lf 1826911) (lf 8781695132953935151192) (lf 1826911) (lf 1826911)) (lf 3457383)) (node (node (lf 1677910037) (lf 8412724196293774934056) (lf 1677910037) (lf 1677910037)) (node (lf 963883583311200390) (lf 792723703497785352) (lf 963883583311200390) (lf 963883583311200390)) (lf 108203214782563847118798918) (lf 963862688562855976)) (node (node (lf 123705863938193) (lf 126455380901990) (lf 123705863938193) (lf 123705863938193)) (node (lf 114362968211596) (lf 7453367393773962166294) (lf 114362968211596) (lf 114362968211596)) (lf 131407411765419) (lf 1026943869671735392)) (node (node (lf 128104447385737) (lf 1080966177365033014) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311441748119) (lf 972885283463430212) (lf 119311441748119) (lf 119311441748119)) (lf 16577650871) (lf 954865385785163800)))) (node (node (node (node (lf 73735) (lf 8634085116382599184408) (lf 73735) (lf 73735)) (node (lf 8633913991695816810634) (lf 8634112154473037873206) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53332287348821) (lf 1044943977952641094) (lf 53332287348821) (lf 53332287348821)) (lf 3162391)) (node (node (lf 3422724115) (lf 94569275260968) (lf 3422724115) (lf 3422724115)) (node (lf 12752216218) (lf 8855491115348650704982) (lf 12752216218) (lf 12752216218)) (lf 193520556818520) (lf 3473785)) (node (node (lf 972865490711134344) (lf 126455918198886) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 7046995977) (lf 7969876220142187741192) (lf 7046995977) (lf 7046995977)) (lf 9076870068535266394278) (lf 112162266767436)) (node (node (lf 99517413499043) (lf 954875283268862028) (lf 99517413499043) (lf 99517413499043)) (node (lf 7584096337) (lf 127556100817000) (lf 7584096337) (lf 7584096337)) (lf 131407411994799) (lf 85772108496920))) (node (node (node (lf 106507) (lf 100067102130230) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 126456320426086) (lf 11879702695) (lf 11879702695)) (node (lf 8120967257) (lf 8560199085085080240196) (lf 8120967257) (lf 8120967257)) (lf 3457357)) (node (node (lf 99516339658901) (lf 8043600163634562908200) (lf 99516339658901) (lf 99516339658901)) (node (lf 14161600707) (lf 1035951067651424352) (lf 14161600707) (lf 14161600707)) (lf 15772459235) (lf 819738704125280280)) (node (node (lf 8043618172539877081226) (lf 128655344107626) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 120410282221763) (lf 7231799293808627335180) (lf 120410282221763) (lf 120410282221763)) (lf 66528037642341) (lf 100064618807350)) (node (node (lf 127004935774371) (lf 981902378591273046) (lf 127004935774371) (lf 127004935774371)) (node (lf 14698586323) (lf 972874287541846052) (lf 14698586323) (lf 14698586323)) (lf 16175194289) (lf 954857689203769368))) (node (node (node (lf 918828891648401546) (lf 123157383184480) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132503030800529) (lf 8265105231896812109908) (lf 132503030800529) (lf 132503030800529)) (node (lf 1558297154224275482) (lf 8560289158177139441734) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375457)) (node (node (lf 118208171548823) (lf 8486457129393218813992) (lf 118208171548823) (lf 118208171548823)) (node (lf 116561924366530) (lf 855766401699463176) (lf 116561924366530) (lf 116561924366530)) (lf 128108474425541) (lf 116558702633044)) (node (node (lf 10671579287) (lf 1035945573582946390) (lf 10671579287) (lf 10671579287)) (node (lf 44535388872717) (lf 104464343285782) (lf 44535388872717) (lf 44535388872717)) (lf 128108541542568) (lf 1008923973604081750)) (node (node (lf 7046766631) (lf 1080987067951743072) (lf 7046766631) (lf 7046766631)) (node (lf 117112149942421) (lf 8560289140584953397286) (lf 117112149942421) (lf 117112149942421)) (lf 2023543) (lf 1053941279052611608))) (node (node (node (lf 1695919) (lf 12483526776) (lf 1695919) (lf 1695919)) (node (lf 135801968320663) (lf 8855491114249139077204) (lf 135801968320663) (lf 135801968320663)) (lf 6376087639) (lf 3457387)) (node (node (lf 5972893717) (lf 8634103139577201721384) (lf 5972893717) (lf 5972893717)) (node (lf 8486466157489704943750) (lf 7674593206973476683784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407277777123) (lf 1053934681110429736)) (node (node (lf 1008894837821505680) (lf 918834391621926966) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449731143) (lf 7674755344256643710998) (lf 7449731143) (lf 7449731143)) (lf 130857655943338) (lf 123154362990688)) (node (node (lf 1044928033423917192) (lf 7896161326730020814902) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 135804250415303) (lf 999907980739330118) (lf 135804250415303) (lf 135804250415303)) (lf 1693419988264484952) (lf 8855355973274968883224))))) (node (node (node (node (node (lf 1204359) (lf 8486457120597125791768) (lf 1204359) (lf 1204359)) (node (lf 96218878664867) (lf 8412679167994082541622) (lf 96218878664867) (lf 96218878664867)) (node (lf 135804653068487) (lf 1044953872617767000) (lf 135804653068487) (lf 135804653068487)) (lf 1974497)) (node (node (lf 10805715085) (lf 117658214137942) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974220062870) (lf 8634058128869695373398) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123710025162911) (lf 3408241)) (node (node (lf 88520954929289) (lf 1035920281325846568) (lf 88520954929289) (lf 88520954929289)) (node (lf 5973352519) (lf 999895883427069960) (lf 5973352519) (lf 5973352519)) (lf 135805324288199) (lf 12081004683)) (node (node (lf 11208532131) (lf 1026920782679015478) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 8191327230915257237530) (lf 13893198023) (lf 13893198023)) (lf 7584211051) (lf 1053968765970890854))) (node (node (node (lf 1237127) (lf 1026904285978066968) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 954875283671515212) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769431) (lf 1044949475510779984) (lf 66526963769431) (lf 66526963769431)) (lf 3211591)) (node (node (lf 10403111059) (lf 963869287578779688) (lf 10403111059) (lf 10403111059)) (node (lf 105015911309471) (lf 8855446081551400173658) (lf 105015911309471) (lf 105015911309471)) (lf 123710025113761) (lf 3359103)) (node (node (lf 120407194837147) (lf 954863188104085558) (lf 120407194837147) (lf 120407194837147)) (node (lf 12101532535098593296452) (lf 8191246156226359771144) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 1908841) (lf 119858848129114)) (node (node (lf 125906229469349) (lf 1035940076561678412) (lf 125906229469349) (lf 125906229469349)) (node (lf 132505178579089) (lf 999907979665588294) (lf 132505178579089) (lf 132505178579089)) (lf 1076488969238724782) (lf 7822176175558769311768))) (node (node (node (lf 1400971) (lf 125355869569124) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 8634058123372137234508) (lf 16040452267) (lf 16040452267)) (node (lf 119311441764505) (lf 8560262135479863541828) (lf 119311441764505) (lf 119311441764505)) (lf 3473749)) (node (node (lf 954848893111279762) (lf 8855256902879259574312) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1613893) (lf 1080989262948466788) (lf 1613893) (lf 1613893)) (lf 15504007331) (lf 1008889888743620632)) (node (node (lf 720662262378037388) (lf 1008918478260535372) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129207314800843) (lf 936845488912203788) (lf 129207314800843) (lf 129207314800843)) (lf 7047258153) (lf 963886877818667092)) (node (node (lf 127005875298467) (lf 1080981570393604182) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134419) (lf 882809991709884454) (lf 14430134419) (lf 14430134419)) (lf 16174948529) (lf 1080958478770372632))) (node (node (node (lf 1302673) (lf 12080873592) (lf 1302673) (lf 1302673)) (node (lf 1080961228892078224) (lf 8265123246295321624660) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122610245001371) (lf 8191327257303536304202) (lf 122610245001371) (lf 122610245001371)) (lf 3375461)) (node (node (lf 118209782210711) (lf 8412679160297501147176) (lf 118209782210711) (lf 118209782210711)) (node (lf 1630279) (lf 8559964864919107715080) (lf 1630279) (lf 1630279)) (lf 127558718603428) (lf 98967321894952)) (node (node (lf 14966841503) (lf 1080983768879988826) (lf 14966841503) (lf 14966841503)) (node (lf 114912724082829) (lf 891809493309505558) (lf 114912724082829) (lf 114912724082829)) (lf 1630363545429098570) (lf 117657073287254)) (node (node (lf 92919941079177) (lf 125356406145124) (lf 92919941079177) (lf 92919941079177)) (node (lf 118761551593620) (lf 8560181056392919564330) (lf 118761551593620) (lf 118761551593620)) (lf 974951) (lf 7896026202248525037592)))) (node (node (node (node (lf 1335435) (lf 8265105198911463276568) (lf 1335435) (lf 1335435)) (node (lf 129204227498147) (lf 8634058111277509328950) (lf 129204227498147) (lf 129204227498147)) (node (lf 9076798002144061571270) (lf 891820491110137924) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795)) (node (node (lf 11879456905) (lf 1035953269090599012) (lf 11879456905) (lf 11879456905)) (node (lf 8120623129) (lf 8486511197877514797142) (lf 8120623129) (lf 8120623129)) (lf 1008928926708973726) (lf 3391859)) (node (node (lf 119307817394325) (lf 12483723436) (lf 119307817394325) (lf 119307817394325)) (node (lf 5973270537) (lf 936853185225162760) (lf 5973270537) (lf 5973270537)) (lf 131407143526567) (lf 131952939196528)) (node (node (lf 15235080355) (lf 100067638706230) (lf 15235080355) (lf 15235080355)) (node (lf 16040714439) (lf 108863463620678) (lf 16040714439) (lf 16040714439)) (lf 110620845065368920025317422) (lf 128652189565034))) (node (node (node (lf 2751668233) (lf 1080947481506611224) (lf 2751668233) (lf 2751668233)) (node (lf 96768634470540) (lf 981901279482298452) (lf 96768634470540) (lf 96768634470540)) (node (lf 66526426882073) (lf 1071975471321563224) (lf 66526426882073) (lf 66526426882073)) (lf 3424585)) (node (node (lf 1220629) (lf 1035926881616838696) (lf 1220629) (lf 1220629)) (node (lf 105015575691422) (lf 8855473103149164445786) (lf 105015575691422) (lf 105015575691422)) (lf 15101206689) (lf 3473791)) (node (node (lf 120407194820755) (lf 100067101835318) (lf 120407194820755) (lf 120407194820755)) (node (lf 1663051) (lf 7969930263337716285448) (lf 1663051) (lf 1663051)) (lf 57731273498665) (lf 126455917895782)) (node (node (lf 1026919682362613922) (lf 981901279079645268) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1080987069898670224) (lf 1044949473497514064) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 202317723713640) (lf 8486258962213521129496))) (node (node (node (lf 9887797105876965343236) (lf 11544002680) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715651750) (lf 1026932873280389196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008925627905638552) (lf 8560199086184591867974) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3490135)) (node (node (lf 1237015) (lf 8043699242826365239336) (lf 1237015) (lf 1237015)) (node (lf 6778691653) (lf 7231754255613330292744) (lf 6778691653) (lf 6778691653)) (lf 1876069) (lf 1080947482513244184)) (node (node (lf 87971467526284) (lf 1008922876307046484) (lf 87971467526284) (lf 87971467526284)) (node (lf 8634058124478226456714) (lf 8191327223218675843084) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121032745) (lf 1026937272601968724)) (node (node (lf 8486322021408760414342) (lf 1035947773143072858) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1531272257522516036) (lf 1071961176059789350) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 811091) (lf 918833290231250968))) (node (node (node (lf 1433739) (lf 1026920781068402742) (lf 1433739) (lf 1433739)) (node (lf 12148048020) (lf 8412724220483030745172) (lf 12148048020) (lf 12148048020)) (node (lf 122060489179290) (lf 8781695128555888640080) (lf 122060489179290) (lf 122060489179290)) (lf 3506533)) (node (node (lf 7896026205551489900678) (lf 8265123222106065813544) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 127007486173379) (lf 936836692550746120) (lf 127007486173379) (lf 127007486173379)) (lf 1892455) (lf 954855489039663144)) (node (node (lf 123705863954585) (lf 123156846018656) (lf 123705863954585) (lf 123705863954585)) (node (lf 936861435992506508) (lf 972881983183716374) (lf 936861435992506508) (lf 936861435992506508)) (lf 13355938164155175485482) (lf 1053962168632688730)) (node (node (lf 128104447402121) (lf 1080992565509881962) (lf 128104447402121) (lf 128104447402121)) (node (lf 103367511432038939215151126) (lf 118760007925848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986798647) (lf 8633895965198249279512)))) (node (node (node (node (lf 1597603) (lf 981868289704280088) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 8634103147273783115830) (lf 129205167022243) (lf 129205167022243)) (node (lf 9076798002144061472918) (lf 1071964476205285444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244301)) (node (node (lf 14027202705) (lf 98967590600744) (lf 14027202705) (lf 14027202705)) (node (lf 8120508441) (lf 1026938370838528086) (lf 8120508441) (lf 8120508441)) (lf 1843297) (lf 3408249)) (node (node (lf 7969714099905612644488) (lf 119858848432218) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5436383241) (lf 7305793433487435923464) (lf 5436383241) (lf 5436383241)) (lf 131407143297191) (lf 112162266251271)) (node (node (lf 95119098552483) (lf 128655344173162) (lf 95119098552483) (lf 95119098552483)) (node (lf 6510223437) (lf 114361961283664) (lf 6510223437) (lf 6510223437)) (lf 132507192058063) (lf 94568470216728))) (node (node (node (lf 83572548509830) (lf 1035920283741765672) (lf 83572548509830) (lf 83572548509830)) (node (lf 7449468971) (lf 119859250659418) (lf 7449468971) (lf 7449468971)) (node (lf 8120901717) (lf 8191246189211708604484) (lf 8120901717) (lf 8120901717)) (lf 3293515)) (node (node (lf 99516339626131) (lf 7527091329569755938856) (lf 99516339626131) (lf 99516339626131)) (node (lf 14161584323) (lf 8486529217773582450784) (lf 14161584323) (lf 14161584323)) (lf 7181475939) (lf 94568201674776)) (node (node (lf 8043492070650799079562) (lf 123157785968736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 113813212455107) (lf 8560262102494514708488) (lf 113813212455107) (lf 113813212455107)) (lf 8121032807) (lf 102266796335158)) (node (node (lf 56628540153895) (lf 1053958873117704276) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107603027) (lf 1071975469308297304) (lf 6107603027) (lf 6107603027)) (lf 132507192074449) (lf 98967590469656))) (node (node (node (lf 112711552966797) (lf 116560313417812) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390276241) (lf 1053954471044661324) (lf 97318390276241) (lf 97318390276241)) (node (lf 1794139) (lf 8191327255104513048646) (lf 1794139) (lf 1794139)) (lf 3473755)) (node (node (lf 100615582834835) (lf 7896161319033439420456) (lf 100615582834835) (lf 100615582834835)) (node (lf 125907840311491) (lf 720657313366704136) (lf 125907840311491) (lf 125907840311491)) (lf 13134550210374361710628) (lf 12080873611)) (node (node (lf 10805829783) (lf 1080980470345105492) (lf 10805829783) (lf 10805829783)) (node (lf 44535388921925) (lf 7969669061156398088212) (lf 44535388921925) (lf 44535388921925)) (lf 132506789388457) (lf 116557293224020)) (node (node (lf 22542605918217) (lf 1026943872423198816) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531272257522401300) (lf 8560226090190170095654) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2023635) (lf 1008905282778824728))) (node (node (node (lf 1695879) (lf 116560716070996) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 8634112170965712289876) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 8781695136252470034526) (lf 53332690034775) (lf 53332690034775)) (lf 3359083)) (node (node (lf 1677910025) (lf 8634085125178692206632) (lf 1677910025) (lf 1677910025)) (node (lf 1035941177349128326) (lf 792724803009429512) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 108203214782563847118798886) (lf 1008898684568207400)) (node (node (lf 123705863905425) (lf 128654404157546) (lf 123705863905425) (lf 123705863905425)) (node (lf 7449747535) (lf 7674728322658879438870) (lf 7449747535) (lf 7449747535)) (lf 129207851638955) (lf 1035951068658057312)) (node (node (lf 128104984289417) (lf 7822338321638029361206) (lf 128104984289417) (lf 128104984289417)) (node (lf 122610110881991) (lf 1044942877501489220) (lf 122610110881991) (lf 122610110881991)) (lf 135805122822326) (lf 963872585039921176)))) (node (node (node (node (lf 188423) (lf 8855446045267516456984) (lf 188423) (lf 188423)) (node (lf 8633913990596238000266) (lf 1035927977907241014) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5973401685) (lf 1071965575716913222) (lf 5973401685) (lf 5973401685)) (lf 3277079)) (node (node (lf 1812127763) (lf 819754099502661672) (lf 1812127763) (lf 1812127763)) (node (lf 104466155389082) (lf 1053959968602800214) (lf 104466155389082) (lf 104466155389082)) (lf 193520556769360) (lf 3506553)) (node (node (lf 972865490711117960) (lf 128654941454442) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 7047159889) (lf 8191237149027105013768) (lf 7047159889) (lf 7047159889)) (lf 8781695141208057757862) (lf 116560313245780)) (node (node (lf 125905692565667) (lf 963882482523619404) (lf 125905692565667) (lf 125905692565667)) (node (lf 123709085573325) (lf 891820489096872004) (lf 123709085573325) (lf 123709085573325)) (lf 1080995317913796814) (lf 774711505085333528))) (node (node (node (lf 352267) (lf 12483657884) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 128655343681642) (lf 12819243183) (lf 12819243183)) (node (lf 6510288921) (lf 7969930296323065118788) (lf 6510288921) (lf 6510288921)) (lf 3490125)) (node (node (lf 117108525703317) (lf 8264961092519480180776) (lf 117108525703317) (lf 117108525703317)) (node (lf 15235342531) (lf 1053965466160939104) (lf 15235342531) (lf 15235342531)) (lf 15369789635) (lf 954846692946640920)) (node (node (lf 88521223397525) (lf 131953878990960) (lf 88521223397525) (lf 88521223397525)) (node (lf 129206375243971) (lf 7453160222693544607756) (lf 129206375243971) (lf 129206375243971)) (lf 7584161893) (lf 125356808953956)) (node (node (lf 100617059377319) (lf 1008923976355545174) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295916739) (lf 1044931881579905060) (lf 14295916739) (lf 14295916739)) (lf 132507191877809) (lf 963864888458526744))) (node (node (node (lf 918828892453707914) (lf 125356406440036) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 797232803100295312) (lf 8412679184486756958292) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1558297154224209946) (lf 8781650087062056714310) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408225)) (node (node (lf 118209782161559) (lf 8634031081983163662376) (lf 118209782161559) (lf 118209782161559)) (node (lf 125358017388738) (lf 7231799291609604079624) (lf 125358017388738) (lf 125358017388738)) (lf 128108474425509) (lf 117658214260822)) (node (node (lf 12819095707) (lf 117659287879766) (lf 12819095707) (lf 12819095707)) (node (lf 1495239061920104516) (lf 972865490509299734) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131957033582760) (lf 1026938371845161046)) (node (node (lf 57727112241161) (lf 123157382889568) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311307415701) (lf 8781695105466144456742) (lf 119311307415701) (lf 119311307415701)) (lf 991351) (lf 1080962876816883736))) (node (node (node (lf 7600842271574581133446) (lf 112160655999052) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 104465886920854) (lf 1053958869091172436) (lf 104465886920854) (lf 104465886920854)) (lf 123710025195735) (lf 3506539)) (node (node (lf 5972893705) (lf 8855464068462118993960) (lf 5972893705) (lf 5972893705)) (node (lf 5436399685) (lf 8560054936911655288840) (lf 5436399685) (lf 5436399685)) (lf 128108608643239) (lf 1080956278874701864)) (node (node (lf 1008894837821472912) (lf 954863188640956470) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027448523) (lf 8560226081394077073430) (lf 14027448523) (lf 14027448523)) (lf 129207784521898) (lf 123154631426144)) (node (node (lf 1044931881915957384) (lf 8265096208204882935862) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 119311441649815) (lf 972888581998313546) (lf 119311441649815) (lf 119311441649815)) (lf 210014640652382) (lf 918817894920978456))))) (node (node (node (node (node (lf 1335431) (lf 8634031073187070640152) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 8486466144289054965814) (lf 102816082665643) (lf 102816082665643)) (node (lf 122609976533143) (lf 1071975470382039128) (lf 122609976533143) (lf 122609976533143)) (lf 1966304)) (node (node (lf 11879456909) (lf 1026940572277702746) (lf 11879456909) (lf 11879456909)) (node (lf 450601) (lf 8855419057754612645974) (lf 450601) (lf 450601)) (lf 122610245099727) (lf 3441009)) (node (node (lf 119307817394327) (lf 1053934679835361320) (lf 119307817394327) (lf 119307817394327)) (node (lf 7047094343) (lf 1044931879700856840) (lf 7047094343) (lf 7047094343)) (lf 135805324288167) (lf 100067101990966)) (node (node (lf 11476967587) (lf 1035927981933772854) (lf 11476967587) (lf 11476967587)) (node (lf 14966972619) (lf 999890387479543846) (lf 14966972619) (lf 14966972619)) (lf 7584211047) (lf 1080990363735162982))) (node (node (node (lf 1368199) (lf 8634112137980363456536) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 963882482926272588) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348761) (lf 1071971073275052112) (lf 53332287348761) (lf 53332287348761)) (lf 3293511)) (node (node (lf 14161207443) (lf 981883686088294440) (lf 14161207443) (lf 14161207443)) (node (lf 105015844192430) (lf 1008926171352268890) (lf 105015844192430) (lf 105015844192430)) (lf 15101272273) (lf 3383707)) (node (node (lf 102814874558611) (lf 963870387358842934) (lf 102814874558611) (lf 102814874558611)) (node (lf 12101460473105837752328) (lf 8560181037701221892104) (lf 12101460473105837752328) (lf 12101460473105837752328)) (lf 62129454243941) (lf 123157383012448)) (node (node (lf 125906229502117) (lf 1080976072835465292) (lf 125906229502117) (lf 125906229502117)) (node (lf 1080987069898670284) (lf 1071965573703647302) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1974385) (lf 7895963151853741735960))) (node (node (node (lf 1663115) (lf 126455381196902) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 981896877006602316) (lf 12819226791) (lf 12819226791)) (node (lf 123709622509721) (lf 8560289157077627813956) (lf 123709622509721) (lf 123709622509721)) (lf 3490133)) (node (node (lf 954862087250813074) (lf 819747499211669544) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 55531042021443) (lf 1053968764695822438) (lf 55531042021443) (lf 55531042021443)) (lf 15772442819) (lf 1026904287253135384)) (node (node (lf 87971467575444) (lf 112161729740876) (lf 87971467575444) (lf 87971467575444)) (node (lf 129207314768067) (lf 7969876222341210996748) (lf 129207314768067) (lf 129207314768067)) (lf 8121098345) (lf 1008922873824018516)) (node (node (lf 127005875364007) (lf 117659824750678) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698569923) (lf 909831589474156582) (lf 14698569923) (lf 14698569923)) (lf 1085498367650955440) (lf 94568201519128))) (node (node (node (lf 1433745) (lf 918834390011314230) (lf 1433745) (lf 1433745)) (node (lf 1378131176212152338) (lf 8486484175180238897236) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 120410684874907) (lf 8191327260602071187536) (lf 120410684874907) (lf 120410684874907)) (lf 3391845)) (node (node (lf 6715326495144419672198) (lf 8486466136592473571368) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6912925767) (lf 104464343171080) (lf 6912925767) (lf 6912925767)) (lf 1044961022799544484) (lf 98967321927720)) (node (node (lf 8191210140627843104918) (lf 119858311135322) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713566560397) (lf 936845489583292438) (lf 112713566560397) (lf 112713566560397)) (lf 1630363545429098538) (lf 1008926172627337306)) (node (node (lf 128104447402149) (lf 1053968768722354278) (lf 128104447402149) (lf 128104447402149)) (node (lf 1761367) (lf 8191327239711350259754) (lf 1761367) (lf 1761367)) (lf 974935) (lf 8264961083723387158552)))) (node (node (node (node (lf 1597579) (lf 8486466127796380549144) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 981884782378696758) (lf 129205167038635) (lf 129205167038635)) (node (lf 8191327264458147414166) (lf 936856487383924804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3383707)) (node (node (lf 14026940553) (lf 125354795532388) (lf 14026940553) (lf 14026940553)) (node (lf 335897) (lf 8855446079352376918102) (lf 335897) (lf 335897)) (lf 1008928926708908190) (lf 3424627)) (node (node (lf 119307280490633) (lf 112162267037772) (lf 119307280490633) (lf 119307280490633)) (node (lf 7047012361) (lf 972881982244192264) (lf 7047012361) (lf 7047012361)) (lf 127008828350631) (lf 11543830648)) (node (node (lf 15235113123) (lf 116560716267604) (lf 15235113123) (lf 15235113123)) (node (lf 16040845519) (lf 114361021759568) (lf 16040845519) (lf 16040845519)) (lf 132507192090855) (lf 131950456012912))) (node (node (node (lf 79790579942186610048679940) (lf 94569275555880) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95119165653132) (lf 1035944475010842708) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510288981) (lf 1071984267414585448) (lf 6510288981) (lf 6510288981)) (lf 3457353)) (node (node (lf 86321931657363) (lf 1053941280126353448) (lf 86321931657363) (lf 86321931657363)) (node (lf 5033746499) (lf 1035947769116541018) (lf 5033746499) (lf 5033746499)) (lf 1013431976446263456) (lf 3506559)) (node (node (lf 120409073901723) (lf 112162669690956) (lf 120409073901723) (lf 120409073901723)) (node (lf 58829979623499) (lf 8191291192222633558024) (lf 58829979623499) (lf 58829979623499)) (lf 66528037642343) (lf 128654941151338)) (node (node (lf 1026919682631049378) (lf 1008922876843917396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1080987069898653840) (lf 1071971071261786192) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1657386792662138960) (lf 8633832914803465977880))) (node (node (node (lf 95118293082253) (lf 100067639001142) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524526761) (lf 8634112166567665778764) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311374647448) (lf 7969930297422576746566) (lf 119311374647448) (lf 119311374647448)) (lf 3359067)) (node (node (lf 47832447000599) (lf 8412634124301227360296) (lf 47832447000599) (lf 47832447000599)) (node (lf 55531042086981) (lf 7453115184498247565320) (lf 55531042086981) (lf 55531042086981)) (lf 55531981545509) (lf 83571944390680)) (node (node (lf 2080595991) (lf 1026937274816561236) (lf 2080595991) (lf 2080595991)) (node (lf 8634058123378647646346) (lf 8560262104693537964044) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132506789404901) (lf 1035944471588290644)) (node (node (lf 8486322024707362447494) (lf 1053962171652587610) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1531272257522515988) (lf 7305793449980110340134) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 679987) (lf 954862087250280472))) (node (node (node (lf 1695883) (lf 1035927980323160118) (lf 1695883) (lf 1695883)) (node (lf 12148048020) (lf 8486511196778003169364) (lf 12148048020) (lf 12148048020)) (node (lf 120410617757850) (lf 8560289168072744091736) (lf 120410617757850) (lf 120410617757850)) (lf 3359079)) (node (node (lf 7896026205551422750854) (lf 8634058103580927934504) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 127008023044291) (lf 972865489569775624) (lf 127008023044291) (lf 127008023044291)) (lf 57731273252903) (lf 954855489308098600)) (node (node (lf 88521223381137) (lf 125355869274212) (lf 88521223381137) (lf 88521223381137)) (node (lf 114362968260748) (lf 1044939577221775382) (lf 114362968260748) (lf 114362968260748)) (lf 131407411962059) (lf 119855828107354)) (node (node (lf 97318121808009) (lf 128654941028458) (lf 97318121808009) (lf 97318121808009)) (node (lf 122610110882003) (lf 122058542809182) (lf 122610110882003) (lf 122610110882003)) (lf 16577781975) (lf 8855256894083166552088)))) (node (node (node (node (lf 873787397950750854) (lf 8412724187497681911832) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 6862972516324592599178) (lf 8855464076158700388406) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9076798001593970114710) (lf 936857586895552582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293453)) (node (node (lf 7674638256168252833928) (lf 819749701456150568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015911211163) (lf 8634112172065223917654) (lf 105015911211163) (lf 105015911211163)) (lf 53332690018385) (lf 3424633)) (node (node (lf 972865490711134356) (lf 123157383315552) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 7047159877) (lf 7453367386077380771848) (lf 7047159877) (lf 7047159877)) (lf 135805189808295) (lf 112162266734668)) (node (node (lf 99517145063587) (lf 131953879056496) (lf 99517145063587) (lf 99517145063587)) (node (lf 7583965261) (lf 118760007794776) (lf 7583965261) (lf 7583965261)) (lf 132507192058031) (lf 98966516727832))) (node (node (node (lf 92368641532038) (lf 92369446699048) (lf 92368641532038) (lf 92368641532038)) (node (lf 7449468967) (lf 123157785542752) (lf 7449468967) (lf 7449468967)) (node (lf 5973385241) (lf 8560181070686570725444) (lf 5973385241) (lf 5973385241)) (lf 3375437)) (node (node (lf 117108525670547) (lf 7822239234749645635624) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235326147) (lf 1026943868396666976) (lf 15235326147) (lf 15235326147)) (lf 7181492323) (lf 98966248153112)) (node (node (lf 8043618172539944263818) (lf 125356809224292) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 120410416455883) (lf 8560289124092278980616) (lf 120410416455883) (lf 120410416455883)) (lf 66527500754985) (lf 954863185621057590)) (node (node (lf 88859811120685952419553286) (lf 1080980470881976404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107619411) (lf 1044957170078908510) (lf 6107619411) (lf 6107619411)) (lf 132507192074417) (lf 819749700382408728))) (node (node (node (lf 774704907479523466) (lf 117659825045590) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 132503030833321) (lf 1080976068808933452) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232909840411) (lf 8560262136579375169606) (lf 52232909840411) (lf 52232909840411)) (lf 3490139)) (node (node (lf 118207768879251) (lf 8265096200508301541416) (lf 118207768879251) (lf 118207768879251)) (node (lf 125908377182403) (lf 7969660047360073564168) (lf 125908377182403) (lf 125908377182403)) (lf 1603336999258325028) (lf 100066028216374)) (node (node (lf 12819112095) (lf 116559776251988) (lf 12819112095) (lf 12819112095)) (node (lf 44535388921869) (lf 891800697082265620) (lf 44535388921869) (lf 44535388921869)) (lf 131957033582820) (lf 116557561659476)) (node (node (lf 57727112241189) (lf 1035951071677956192) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311307530437) (lf 8191327237512327004198) (lf 119311307530437) (lf 119311307530437)) (lf 1859795) (lf 1026919681288339480))) (node (node (node (lf 1433759) (lf 117660227698774) (lf 1433759) (lf 1433759)) (node (lf 135802505322663) (lf 8855473099850629562452) (lf 135802505322663) (lf 135802505322663)) (lf 6510338139) (lf 3391851)) (node (node (lf 5972893719) (lf 1008898683561574440) (lf 5972893719) (lf 5972893719)) (node (lf 1035945575395639430) (lf 7231871349203642138632) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 108202919607636519910162470) (lf 1026913083346157608)) (node (node (lf 725166411895472272) (lf 131952939040880) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5302214727) (lf 7674737329858134196246) (lf 5302214727) (lf 5302214727)) (lf 130857656139978) (lf 1035951068926492768)) (node (node (lf 792726454291169416) (lf 8412634131997808754742) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 135804653084887) (lf 936857585956028486) (lf 135804653084887) (lf 135804653084887)) (lf 8121147481) (lf 102264782913560)))) (node (node (node (node (lf 319495) (lf 1008889887468552216) (lf 319495) (lf 319495)) (node (lf 8633913991695749628042) (lf 8855491097756464660534) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882133) (lf 972888582937837642) (lf 66526426882133) (lf 66526426882133)) (lf 3309863)) (node (node (lf 10134659219) (lf 102266662354984) (lf 10134659219) (lf 10134659219)) (node (lf 12550750362) (lf 1080981566367072342) (lf 12550750362) (lf 12550750362)) (lf 15101321433) (lf 3187075)) (node (node (lf 1269787) (lf 131953476337776) (lf 1269787) (lf 1269787)) (node (lf 5973352457) (lf 8560172030501967134728) (lf 5973352457) (lf 5973352457)) (lf 9076843046387410583718) (lf 116560313278548)) (node (node (lf 125906229436579) (lf 981896881033134156) (lf 125906229436579) (lf 125906229436579)) (node (lf 132505178595533) (lf 936856485370658884) (lf 132505178595533) (lf 132505178595533)) (lf 1080995317913796782) (lf 810740302104297496))) (node (node (node (lf 614411) (lf 112161730035788) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 954875279242330188) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769369) (lf 8191291225207982391364) (lf 66526963769369) (lf 66526963769369)) (lf 3375445)) (node (node (lf 117110136316053) (lf 8412535045109425029160) (lf 117110136316053) (lf 117110136316053)) (node (lf 14161633475) (lf 1080987063925211232) (lf 14161633475) (lf 14161633475)) (lf 15369789603) (lf 963853892201398296)) (node (node (lf 88521223397517) (lf 12483657848) (lf 88521223397517) (lf 88521223397517)) (node (lf 129207314784459) (lf 7674521151578461880332) (lf 129207314784459) (lf 129207314784459)) (lf 62129454227497) (lf 12483387512)) (node (node (lf 127005338443943) (lf 1026938374865059926) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295916691) (lf 855777398829170726) (lf 14295916691) (lf 14295916691)) (lf 16175145169) (lf 1008900884732313624))) (node (node (node (lf 81605370723245044590002182) (lf 126455918067814) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961229026328744) (lf 8634040113371674230868) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1558295504352788506) (lf 8781695123058330501190) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440993)) (node (node (lf 100615985488019) (lf 954855488033030184) (lf 100615985488019) (lf 100615985488019)) (node (lf 125358554259650) (lf 7305586267904576503816) (lf 125358554259650) (lf 125358554259650)) (lf 125909316706469) (lf 125354795655268)) (node (node (lf 14966579355) (lf 1026940573351444570) (lf 14966579355) (lf 14966579355)) (node (lf 1495237412451287052) (lf 999887088273571862) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 131957033566376) (lf 1026938372113596502)) (node (node (lf 57727112224777) (lf 1035953270701211748) (lf 57727112224777) (lf 57727112224777)) (node (lf 118761551708356) (lf 972881984525893674) (lf 118761551708356) (lf 118761551708356)) (lf 8121147495) (lf 98966248030232))) (node (node (node (lf 1187857) (lf 963886878959517780) (lf 1187857) (lf 1187857)) (node (lf 135252682399910) (lf 1080980466855444564) (lf 135252682399910) (lf 135252682399910)) (lf 123710025195727) (lf 3285391)) (node (node (lf 88520954929301) (lf 1026913082071089192) (lf 88520954929301) (lf 88520954929301)) (node (lf 5973270597) (lf 882802293115224072) (lf 5973270597) (lf 5973270597)) (lf 135805726957799) (lf 92368037412904)) (node (node (lf 1008894837687255184) (lf 963870387895713846) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14027448519) (lf 8191327228716233981974) (lf 14027448519) (lf 14027448519)) (lf 1071985919098699946) (lf 1035953267681312868)) (node (node (lf 1044931881915941000) (lf 954863184614424630) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 135804250415255) (lf 1071967773800644682) (lf 135804250415255) (lf 135804250415255)) (lf 25636552814) (lf 7896161310237346398232))))) (node (node (node (node (node (lf 1597575) (lf 954846691940007960) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 8634040096878999814198) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804653068439) (lf 1044957171152650334) (lf 135804653068439) (lf 135804653068439)) (lf 3260675)) (node (node (lf 14026940557) (lf 1026943870812586080) (lf 14026940557) (lf 14026940557)) (node (lf 450585) (lf 981902374564741206) (lf 450585) (lf 450585)) (lf 122610245099679) (lf 3457393)) (node (node (lf 119307280507017) (lf 1080956277599633448) (lf 119307280507017) (lf 119307280507017)) (node (lf 5436399625) (lf 882809989696618504) (lf 5436399625) (lf 5436399625)) (lf 128108608413863) (lf 117659288035414)) (node (node (lf 15235063971) (lf 1053942380443287606) (lf 15235063971) (lf 15235063971)) (node (lf 16040714443) (lf 96768433061930) (lf 16040714443) (lf 16040714443)) (lf 7449960551) (lf 126452897874022))) (node (node (node (lf 1630343) (lf 1035911485232824344) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 112162669264972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8120901719) (lf 999917877283504216) (lf 8120901719) (lf 8120901719)) (lf 3375433)) (node (node (lf 14161240211) (lf 1008905283852566568) (lf 14161240211) (lf 14161240211)) (node (lf 105015844192414) (lf 8486529214475047567450) (lf 105015844192414) (lf 105015844192414)) (lf 123709622460577) (lf 3408255)) (node (node (lf 120407060603027) (lf 981884785868357686) (lf 120407060603027) (lf 120407060603027)) (node (lf 12101532535097922191368) (lf 7674755336560062316552) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 66527500755045) (lf 125356406268004)) (node (node (lf 810742502202319010) (lf 112162266611788) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1008921229322190992) (lf 1044946174962630730) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 62129856913489) (lf 8264898033328603856920))) (node (node (node (lf 1155085) (lf 128654404452458) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1008918474770874444) (lf 16040452263) (lf 16040452263)) (node (lf 123709622493337) (lf 8781650085962545086532) (lf 123709622493337) (lf 123709622493337)) (lf 3359063)) (node (node (lf 954862087519248530) (lf 102265856655400) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 5704884293) (lf 1080990362460094566) (lf 5704884293) (lf 5704884293)) (lf 15772442787) (lf 1035911486239457304)) (node (node (lf 87971467575436) (lf 963886880033259604) (lf 87971467575436) (lf 87971467575436)) (node (lf 8043708269824413548682) (lf 8560172032700990390284) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 66528037642281) (lf 1008922874092453972)) (node (node (lf 6715398561535624495238) (lf 1008926175378800730) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698569875) (lf 972881984257458214) (lf 14698569875) (lf 14698569875)) (lf 974947) (lf 819754098428919832))) (node (node (node (lf 1695889) (lf 954863187030343734) (lf 1695889) (lf 1695889)) (node (lf 1482916) (lf 8634058127770183745620) (lf 1482916) (lf 1482916)) (node (lf 122060489244874) (lf 8560262142076933308496) (lf 122060489244874) (lf 122060489244874)) (lf 3424613)) (node (node (lf 7895918115861830975622) (lf 8634040089182418419752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 98531217821735768159698950) (lf 882793497022201864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 125909249589412) (lf 102265856811048)) (node (node (lf 88521357631641) (lf 1035951071141085280) (lf 88521357631641) (lf 88521357631641)) (node (lf 114912724033677) (lf 972874286602321942) (lf 114912724033677) (lf 114912724033677)) (lf 1630363545428901930) (lf 1026940571136852058)) (node (node (lf 97318121824393) (lf 1080990366486626406) (lf 97318121824393) (lf 97318121824393)) (node (lf 52232641372183) (lf 8560289142783976652842) (lf 52232641372183) (lf 52232641372183)) (lf 974903) (lf 8412535036313332006936)))) (node (node (node (node (lf 1335443) (lf 963853891194765336) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 8412724203990356328502) (lf 102816082649251) (lf 102816082649251)) (node (lf 9076798002144061571222) (lf 972885284402954308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761)) (node (node (lf 11879587985) (lf 126454307160166) (lf 11879587985) (lf 11879587985)) (node (lf 991273) (lf 1008923972329013334) (lf 991273) (lf 991273)) (lf 1008928926440472734) (lf 3252619)) (node (node (lf 119307817394313) (lf 116560313548884) (lf 119307817394313) (lf 119307817394313)) (node (lf 5973352517) (lf 1044939576282251272) (lf 5973352517) (lf 5973352517)) (lf 135805726941383) (lf 11543863416)) (node (node (lf 1017906985415508131) (lf 119859251150938) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 8781650092566125297862) (lf 118759068270680) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192090831) (lf 131950724448368))) (node (node (node (lf 92919001391241) (lf 98967322066984) (lf 92919001391241) (lf 92919001391241)) (node (lf 96768634421388) (lf 116560715776084) (lf 96768634421388) (lf 96768634421388)) (node (lf 66526963769429) (lf 7674737355146901635140) (lf 66526963769429) (lf 66526963769429)) (lf 3490121)) (node (node (lf 99516071190675) (lf 1080962877890625576) (lf 99516071190675) (lf 99516071190675)) (node (lf 13356277955) (lf 1053962167626055770) (lf 13356277955) (lf 13356277955)) (lf 1859683) (lf 756688309341978648)) (node (node (lf 120409073868947) (lf 116560716202068) (lf 120409073868947) (lf 120409073868947)) (node (lf 99740291179273090748661770) (lf 8560226073697495678984) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584161895) (lf 12080701560)) (node (node (lf 1026919682631073957) (lf 1026937275353432148) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1728595) (lf 999917875270238296) (lf 1728595) (lf 1728595)) (lf 202317723664464) (lf 8855193843688383250456))) (node (node (node (lf 112710479126669) (lf 12483723420) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030849709) (lf 1035940072535146572) (lf 132503030849709) (lf 132503030849709)) (node (lf 123159866687640) (lf 8191291226307494019142) (lf 123159866687640) (lf 123159866687640)) (lf 3391835)) (node (node (lf 84022336846697872777953286) (lf 8633995053186144632872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55531042021381) (lf 7674476113383164837896) (lf 55531042021381) (lf 55531042021381)) (lf 1603338648727339076) (lf 92369446821928)) (node (node (lf 6375596055) (lf 1035944474071318612) (lf 6375596055) (lf 6375596055)) (node (lf 8634058124478159274122) (lf 8560289126291302236172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 128108608659625) (lf 1035944471856726100)) (node (node (lf 8486322024707295297670) (lf 1080983769416859738) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12544182333624451366932) (lf 7674728331454972461094) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1666396739890462770) (lf 963869286505037848))) (node (node (node (lf 1302663) (lf 1053942378832674870) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 1008922872817385556) (lf 1499191) (lf 1499191)) (node (lf 999919527894007962) (lf 8781650096957661364312) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424615)) (node (node (lf 1253401) (lf 981877085797302312) (lf 1253401) (lf 1253401)) (node (lf 127008023109831) (lf 1044923083607834632) (lf 127008023109831) (lf 127008023109831)) (lf 61029808136231) (lf 963862688294420520)) (node (node (lf 123705863938201) (lf 1080990365949755494) (lf 123705863938201) (lf 123705863938201)) (node (lf 112713499443340) (lf 7305793441184017317910) (lf 112713499443340) (lf 112713499443340)) (lf 131407411962027) (lf 1026943869403299936)) (node (node (lf 128104984289445) (lf 131953475911792) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311441748167) (lf 936856486444400708) (lf 119311441748167) (lf 119311441748167)) (lf 16577781943) (lf 819738703118647320)))) (node (node (node (node (lf 872488965) (lf 8486511163792654336024) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1026920778652483638) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1777753) (lf 972886383914582086) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 1543675923) (lf 102266125484072) (lf 1543675923) (lf 1543675923)) (node (lf 12752216234) (lf 1035945570093285462) (lf 12752216234) (lf 12752216234)) (lf 1585320401457315920) (lf 3449251)) (node (node (lf 972861642219094152) (lf 125356406571108) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5973254153) (lf 7674728314962298044424) (lf 5973254153) (lf 5973254153)) (lf 9076870068535266394310) (lf 112162266251275)) (node (node (lf 125905424130211) (lf 12483723384) (lf 125905424130211) (lf 125905424130211)) (node (lf 62128917192781) (lf 122058542678110) (lf 62128917192781) (lf 62128917192781)) (lf 131407411994831) (lf 819740904289386520))) (node (node (node (lf 92369178402950) (lf 12081004700) (lf 92369178402950) (lf 92369178402950)) (node (lf 11879702699) (lf 125356808798308) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865689) (lf 7969903274725300846660) (lf 66526426865689) (lf 66526426865689)) (lf 3391821)) (node (node (lf 117110136283283) (lf 7896026211044618059816) (lf 117110136283283) (lf 117110136283283)) (node (lf 13624729795) (lf 8855473106447699329120) (lf 13624729795) (lf 13624729795)) (lf 15504023779) (lf 98966248185880)) (node (node (lf 8043618171440365453450) (lf 126456320852070) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129206509478091) (lf 8781695088973470040072) (lf 129206509478091) (lf 129206509478091)) (lf 7047274537) (lf 1008906381149601846)) (node (node (lf 100616656707747) (lf 116560313122900) (lf 100616656707747) (lf 100616656707747)) (node (lf 14430150867) (lf 792724804888477732) (lf 14430150867) (lf 14430150867)) (lf 16175194321) (lf 102266125352984))) (node (node (node (lf 918820095555379338) (lf 119858848301146) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 132503030833297) (lf 8043744303011894837332) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275530) (lf 8781623065464292442182) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3318163)) (node (node (lf 100615985504407) (lf 8412670153098246389800) (lf 100615985504407) (lf 100615985504407)) (node (lf 125908377247941) (lf 720658412878348296) (lf 125908377247941) (lf 125908377247941)) (lf 1603338648727093284) (lf 12483526795)) (node (node (lf 14966595743) (lf 981902378054402134) (lf 14966595743) (lf 14966595743)) (node (lf 42336231399437) (lf 936836693356052500) (lf 42336231399437) (lf 42336231399437)) (lf 1080992019110461608) (lf 1008923973335646294)) (node (node (lf 2751782921) (lf 1053965470187470944) (lf 2751782921) (lf 2751782921)) (node (lf 119311307530389) (lf 8560262118987189125158) (lf 119311307530389) (lf 119311307530389)) (lf 16510632146) (lf 1035926880543096856))) (node (node (node (lf 1695903) (lf 125356809093220) (lf 1695903) (lf 1695903)) (node (lf 135802505322647) (lf 1035944470581657684) (lf 135802505322647) (lf 135802505322647)) (lf 6510338135) (lf 3441003)) (node (node (lf 1677893641) (lf 8486529186987256873000) (lf 1677893641) (lf 1677893641)) (node (lf 1035945575865442438) (lf 7305658325498614562824) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 108203214755541699262988326) (lf 1035920282332479528)) (node (node (lf 1008894837821505688) (lf 102266796671030) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7449731147) (lf 7969885235038023893014) (lf 7449731147) (lf 7449731147)) (lf 130857656139946) (lf 1053965467167572064)) (node (node (lf 1044931881915957412) (lf 918834387595395126) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 122610110881943) (lf 972886382975057990) (lf 122610110881943) (lf 122610110881943)) (lf 8121032793) (lf 8265060162915189489688)))) (node (node (node (node (lf 581639) (lf 8486529178191163850776) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 1053942376416755766) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106603545) (lf 1044946176975896650) (lf 48934106603545) (lf 48934106603545)) (lf 3309867)) (node (node (lf 10403094675) (lf 918833291304992808) (lf 10403094675) (lf 10403094675)) (node (lf 104466155389082) (lf 8412724223781565628506) (lf 104466155389082) (lf 104466155389082)) (lf 123710025179297) (lf 3219847)) (node (node (lf 87421711769747) (lf 12081004664) (lf 87421711769747) (lf 87421711769747)) (node (lf 7047094281) (lf 7674737322161552801800) (lf 7047094281) (lf 7047094281)) (lf 9076870068535266164902) (lf 117659824873558)) (node (node (lf 99517413531813) (lf 1008918478797406284) (lf 99517413531813) (lf 99517413531813)) (node (lf 132506252353741) (lf 1044942876427747396) (lf 132506252353741) (lf 132506252353741)) (lf 1080995317913600174) (lf 6715371531134182948888))) (node (node (node (lf 1155211) (lf 116559776546900) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 8043744298613848326220) (lf 11745452199) (lf 11745452199)) (node (lf 8120901657) (lf 8560226106682844512324) (lf 8120901657) (lf 8120901657)) (lf 3391829)) (node (node (lf 117110136348821) (lf 8486322021404397453352) (lf 117110136348821) (lf 117110136348821)) (node (lf 15235375299) (lf 8855473108646722584676) (lf 15235375299) (lf 15235375299)) (lf 15772475619) (lf 981868290710913048)) (node (node (lf 86322065875085) (lf 954875282731991116) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416439491) (lf 891800696545394700) (lf 120410416439491) (lf 120410416439491)) (lf 8121032805) (lf 1035940073810214988)) (node (node (lf 127005875314855) (lf 1035945574119817302) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698602707) (lf 972874287676063782) (lf 14698602707) (lf 14698602707)) (lf 16175145137) (lf 1026915283241828376))) (node (node (node (lf 1187979) (lf 128654941323370) (lf 1187979) (lf 1187979)) (node (lf 1080961229026328720) (lf 8855401042256591503444) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245066955) (lf 8191291228506517274698) (lf 122610245066955) (lf 122610245066955)) (lf 3490145)) (node (node (lf 118208171532435) (lf 8043744278822639026216) (lf 118208171532435) (lf 118208171532435)) (node (lf 1026937276964839618) (lf 7674521149379438624776) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 128108474179749) (lf 126454307283046)) (node (node (lf 12819095703) (lf 1035947772606201946) (lf 12819095703) (lf 12819095703)) (node (lf 1495239061920055308) (lf 1044923084547358742) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1925227) (lf 1035945571099918422)) (node (node (lf 7046766601) (lf 1053967669210726500) (lf 7046766601) (lf 7046766601)) (node (lf 118761551708308) (lf 1044939578563952682) (lf 118761551708308) (lf 118761551708308)) (lf 8121147479) (lf 7527091320773662916632))) (node (node (node (lf 1140957193) (lf 1053958871507091540) (lf 1140957193) (lf 1140957193)) (node (lf 135252682399894) (lf 8412697199984778100822) (lf 135252682399894) (lf 135252682399894)) (lf 123710025195679) (lf 3309935)) (node (node (lf 84122774184073) (lf 8634112146776456478760) (lf 84122774184073) (lf 84122774184073)) (node (lf 7047012421) (lf 936845488643768328) (lf 7047012421) (lf 7047012421)) (lf 131407277777095) (lf 92368305848360)) (node (node (lf 1335331) (lf 981884786405228598) (lf 1335331) (lf 1335331)) (node (lf 14966989007) (lf 8560262110191096102934) (lf 14966989007) (lf 14966989007)) (lf 1957999) (lf 1035953267949748324)) (node (node (lf 1400875) (lf 8043744286519220420662) (lf 1400875) (lf 1400875)) (node (lf 122609976631447) (lf 972891880533196880) (lf 122609976631447) (lf 122609976631447)) (lf 25636552798) (lf 8265096191712208519192))))))
set_option maxRecDepth 524288 in
private def p35143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x58c65c40c984ce03226cbc5a10b3e365625f857a9b27163c03d4d91811634da6c7c09d01d9363665982dc9b170e346654d8984ee175a65cc2491971361e25f851c9b0b0dfc247403b802e01fc01d4d8386fa0e9a6c0c2af05b135fe00982da9afb32fc0d44ccb84921682663c0b30d4b065400a46a1997e06b234bc38b09151a360af8689813a039233fc00f04d206b233ec64d08ad19e604080348c2b021c1b380588c1f0abc16e403b8092185401d409b8032183c04d467384920aaa206c091074d0cbe07382e78be209f2100c40d081d06d62918cca809700e4025402d863a331a00cc019005900ee01d8200809300e4024403d807a0cba00fc01f05cd007600e81b48ce30e5c1ad4331807a0cc2337c6970d19199e34b866e8c931a5c324462b8d2e18aa330c6970ccd18de35086368cbf198432f46558cc21952325c6610c95191633086448c77198431d462f8cc218ba336c6890cf119a634486708c731a2431c462d8d1218b232bc6890cd1188635286728c0f1a9433642658cae19fa0a6c67d0c420992000c6070001026e04d801b029935360128d4c99d3010c6744ceb808633aa64ac027192932b60488cac868f01141a3405b807e016a02cc03f00b1071e01281c6869301141a4434d808a0d320e7c025039d072e01281ca839300940e441cd804a073210ec043043908560218214842f010c10b421980860862646c0431919086e021821a85e7009c17940e580460392075c02301d503b601180ec80af00fc02b40e9804603a2073c02301cd31fe0208c7e826701040994131808204c209bc041026d0bd601382f485ef009c17b42f1804e0bc265ec2b7197931e60128c789af7020469b461982a6008c07e86189af3131400a4d7782de18126bac4b90af500ce0118103011200ca17cc02705f135ce246848f1ae30efc2364d6f81220ea26b6c47712ad35ae00882de9ad301040ae8630806b008401a4d67813e00526b2c0d30151358e0c181a8947f090c2d1469f811234da318c09306fe01ea1f3c3e7147d185e24f84108273010430b81388c47188c34f86309ac3010c11b807a869701141a54d5f84ae01ea1a7c045069d012e00b804a8d170e8c03d45cf8d421a2c2e74d5d8b8209826adc185045535661118d57830a069a309c183034d184630886129aab0ed423984589a5f00946974d5384760aa26a8c1510295187e12282a88c2b187c32b86149a9f0214112825a80ab00fc042822500a9353611c81c68063018c03780308c17182c3224d2f847234ba1d6c3ad0931352e353864f8d42193a34ac6970d29352632586610d5918fe350863e9a8f057c1404d458bca11dc2ff4d39810634e2351c6a50d46345a6a1c38100f5350604086248d1f018c03480548c231a3c30844a782aa0244253817a9a7f0ac41b8460d8c1a1a8c2ff4d3d9902198a312c03f00a91876246840a8c37187432b86248c2f003c10e40cf808a0dec03d405d80ba185c30d80ce9a77161c48c4d39807e050402a414d829a033a69bc02100651a760108030826b010409a4619813a0392307c6190d3a183a65dc045197534d635386758d4219d2699c041014604e2698c025048a34be0c181c6806f008401b4d2d804a09140c181c88d0f1aac2d586098c121a1a695c5db0bfa320e64185f89a53004c0d34d27884e1eea692c39106d1348e0d18266854f010409c42a5854e01d41524d2180ee0aa266fc4390732151466f4d1f8316175a305c60b0d35347606d82809a37013c1b84d198bba14cc2fc4d178bb617fa68ac2910f7d344e04881789a2317a417283e89a1f058c1548d0d80f2123a685ccbf002934262f385fe9a0f02e41344d05817e0f7a681c4970c7e1a8432d4d0182da33fe05d814499fb0edc2218cfb81760f7a67cc0bd04d133de21082e518ad1a3634685ce8c831a5c3204cf58c7a1936352864c99e71934352869099e30fa431e86478d4a191a677c00f00221322676c04f02e2051a675c241042933a611f821699cf0b5c1b44ce5867a0da2671c5fb0b52338635186a50d01337e2fc8cdd892e0eb634a86970cb90e961d280670759336e20d8cd987620f2a66bc01105b133560c2829c99a70a6414e8cd180860614120821699430adc6504ccf808a0e0c15b834e999b02740604ccb99962cac1828b209997331c5978309163d3326301855c998f0c6c1818b24998b009c17985ed05e1330e0108089021200ca30dc67d0c3533060368073002932fe0c385d6881b17b4206802707060bca65ec02707060bc265dc385069d32e61c6807a996f02841e44cb58ba217542074cb385660ad42eb4cb1811200840878032995f0274061417d80c201bc0bc417782fa018c0bb4cad89460dfc1d54cab80ea05e2654c021011607b401a4ca7811e097a652c0af03320052651c23d0b4132860228383068d104e20985d30819327e0d184e8992f01141588c96993b0df4245c027055e0bca244c48b00ee122264dc021011a00d264cc021011a00ca64bc36106f60d1a64ac37d05e1324e1e083c304ce32460ce8014991f0ffc1f68114991b062410a4c8b8d26199635086649913174c0df8280990f174c0ac815b04fd3216196845c99071a44640c6a50d4531fe053813298fb0eec1de801498f706840d288ae98f3062411f81ce98ef11cc1da845698eb10841c982e50645) (ReplayFast.packedGroup 6 0x17c47504b27964a0bf458e4acf964e0d5c5674f659eca0c7418f8c549ecb31341908c509ec70bfc58b4f61896e138a3bec5330a7e1df27afc5d50ba21042194c3290c5f18bc34d4f5d8aba156c7adc4b709cd147e25884ce8a37147c2e8851a9eb30edc70c4f578a9a17b479a4f558bb617ea7a9c33d0ae93d4602983709e7f01bc03080ef02f63cfa7a7cc811a113d36183830516693d2e08c81171e9302e40be4f4783a62c027a0c07300de009c011848f1e8212327a2cf45085210ec3ab4f458d82108435e4f43804e008c1db84109e830efc2084ad781ea2b5a79fc02316a2008456b80f115a52d4607b80f316a13cf609481449e771b1c17286bc9e73009479bc02305011b8e35a828d0dc53cd601380251e6712dc28e45738ae215cc28b4f318baa063a797c29904393cb666082f29e5712fc2be4f2980ee019c082817a8c67019c03285a28b170d94230c2b1068d099623082a6807b00f42c582650c653c9e1e08f25857e175a791c06100be3c8615880149e3f03f40734f1d866a372278dc28d11611fb614887ec9e33051c0a5809f054d3c5e1c3856d057e0d2278ac66d0ca53c4e01281c9001601ea788c7e90a4e1f9a787c5dd0bf13c361db8f0b8be2175a784c3bb05b53c1e1658f058966133a781c0db0be23c061df84671c7a105277fc2c90a7e133a77ec1551ce9098e23a82630b9617242b18d350bf5098e23a82631dd13bee216853b1df30b2c7124ef7867a0dba31dc5290962133c1ad863b0cd538b671684e09deb12e410385769de717c42054ef1866e0db2777c371094a0f72776c583096638e42b14eeb816e09aa774c47508ad3b9e029822a9dcb111c7154d95808a010c6ca4ee38cc21a12770c03f008608b276fc03f008606941164edd808a00fc1b64edb872a16a259ec045008211aa59ccedb167a0d4c59c4edb86aa0d5c5b9476588f211dc3b24ed9990217f2766c045008635d401f800d1d993b5e32283ca9dab0b6c1f04ed38afe17f2768c6931d9f176c2fc4ecd85ba0dba765c1a1044d3b262208e0a9d8f011401f839f06d93b1625984d09d87148c2714ec1865a115a75fc4311d7b0ecc1e64eb9808a010475c4ebb865a15a275cc3b908d93ade00b801889f313e42eb4eb587560db2759c47508b13ac602280411ae13abe01f804102de051a756c03f0082051a755c60b07993aa601f804102911cce39e82890e653a9e11f818903913a9611c818303c20722751c8d705922322750c0db076e0f7420784110712122a311c18d0bad0dd62eb818d05390cc60c181e50391007e1ba82ad003e188c1984e9f893e123a74ec377055a13bc00f4e9b8bc617f274cc08f1d2f055403d4e9582ae01ea749c38b05ed3a4611b821f1d1f061410a4e8d802239cc63e80c29d172c140eb8bc09d131a8c3484e878a6631c45eb84ef18a9100e1e084030576175a73cc0231cf13a161df8dee9d071104682c3b71a093a0625984d49cff39d403d8041053939f630486989cf7352c22c4e79804e104a73bc513039d012630880489ceb010c120807a9ce71304738c5ef0bad39be03380650b3d39b6028822a9cd7019c01a4e6982b2028c0764e6787120bda71ec3831c79399614a8cea9cc707fc14b42638caa1ab4329866d0b06158c2e385fa84bb098c032825c9cc3014c0a54e5f872e338a72ec6870bf9396e25884d09cb313cc72bc6070cc539361d88e4c9cab1064729c4771a8a394624c8e4f8cbe1ab2726c4191a8a0f34725c6410d5139262a085f89c8f0efc2344e45813e04c2721c5830bf9390612082aa9c7f0ee41ee4e3d856e0bca71dc5231c73133c33086769c6f014c1174e358322099a31ac63506b938ce30485ae9c63021c02c4e2f86ca38b615882d89c570ee41ef4e29841a389e094829c9c4b18fc33284cf0b960f2a711c3b11c4318fc1e54e1f87720f826efc0531bbd38760d2826c9c37014c09481489c23176c25c833d08ce38442ba4e1985ae0f8270bc0db1c2b17c420a4e138be209fa708c57f08e217ea707c66d0ad138362ea84e105660b62705c3b707bd0f3e16583ce9c1304a4703c33d08d9381616b84e69c0717c406d827e9c0306941334dff841a0a726fec5830acd37ee25c85749bf304a414c4df7867a119a31ac6210c6937d631f84771be7196c24b4df18be2036c221840e9bdf04a42344ded897a00526f5c47508b537a612082a89bcf067c1334de5897a378e25d80149bc310bc1e582c31bbf0dc41c8849a9bbb0ee42334d5f849e357a6edc17102d201ea6ecc5390bf1375e10685769bab12e42714dd3841a0a5a6e8c185042d373e05f826c978b1a5433b4b6996d209c45e24dcd896615a222ec3b308b934fe1a58d3f069d128e04884a29b9712fc2ba4dc9890a371e1df84669b8b056405181309b87118463f4dc18476096a6d2c08b1b490fde07280ed07ee046c1f884669b7f175c65f8015097606b26dec3bf08f6119a1fbc0e501da0fdc08d4dbb826204d405384669af3131c6bc4db98a12143c2eb4db78992175a6dac23b04bd36ce0aa81749b630aec15c85d69b5f32cc16c4dad86fa0bca6d5c3810b4136a61db83dc9b4f0554154466f8cde194422b4da583e600d26d1c38b05e535760498d5c9b43008c0af807a9b3f05840724d9d847a16e412f4d9b897213826ccc079074d128e25181789973)) (q (ReplayFast.packedGroup 6 0x160c7ea4c45a06a311282fc65520bb0ecc7744cf387663ba42178cf31d9d0fa61e583e905f6125a82dc015208b0f0c2eb5035870e0e7481a9044836b105420580d508a100b60da802ca0ab0ecc82a845ca06b095481a500790ae218c42d882f200e117282cc9cd13ae27b41d9842f20af3ba482accf50795414e23a8d16a08b1714301904499ef29dc67b8a60951711e45455051813a0a02827c8a7209b0a3c4ed504b885a41244e28cf713d141262ed85f91a561a4c2c3864f137e31dc4e550458a4640d42a88853208a217a823c3c301c23852822c859085a218c42e90438b0e34aa81fcd1920630b2c7128692a00f176c8034c459fe231141a782b1206140ee27084e7044640b2622cff1188a40ec81f5041a086410281dc223069e0ac48218045040a0d3c003903aa0870e8c1b850419dfa0a6281fcff1069e001c622822f008a0814028903b80f640ec81ec2a31fd140ee10482051e5d40e64f19037851e22a281ac86320670a3c41750318442170c1b8500799e63922622cff1200e3112817c4e1205b16f41b8502b8c9a1962622cd3f069e0ac415f8371188a40a62de84e0988b16f442b885910c6216c23a853f188a409e1658852a0430a3c4534d3f873e34fa803cff1069e047415882bf0656088c27381ff10be214c42b885b08ba383e2598e0f0ca53fc67f89006a03710bc1e94ff1808a0ce419a80532036409c0918465024e3fc4810901f00a6011411782371ac208746ed83a11f5a06347308371082e02ac16186230bb20b74271852320520f4c4c650298c8a1a6c2fc8996a04f05240a38469078e409c810822ea04f407c0478d6102ce03127f8cff10c0940967e489ec9b1f363c08c5021830a402a80fc00500e2087280dc0530672011410281290412386c742814708d202840a985d30532055480d80149fe3014c19a8339008a3fc480f8ff100a605240a3846901424082811c07502f5408680580c502ce407280fc1270246402c80ec005030a357c1174ff180a6081409482091c363a140a384690142054c2e98ff105323bf40aa901b804a401280cc2e509e1401e7e89007109d15ae25a85870ad5405e0c284e6a02b0b2c66d50138c8a1a6c76750118c7a403e6408d44a01b0bc4290500b843a01c400a500788d20f1c2e99007053140262c18d2aa00f08241028335008a0ce47f88da1002a0094037900585020aaa6ecc9eb1382277c2ed841d1bb1159e2b3858313c1400e35585fca0030a244c14fff8a9e09827fec28f18f53fee14788ae9ff3161474d4ff782a201ea559c53315653cfe01180211e7e044435a4ff5841204bc00a4ff3978a3c3a7f8c06100293fbe2df84e29fdb1a4c2fc4feb8a763c1a7f4c8631fcf0a244264fe5831208fc10e4fe3813e031a7f0c6950bf13f7e4f68fdd8512261a7edc27b0be53f664c4828913dd3f4619c8fd09faf0814096807a99ef161c67b47c78fba0a243e34fd58b0e279a7e9cbc51d9d3f467e8812f109d3f4602286d1002a08244274fcf885e10644e24fcd8e5e3f2e14487109f930a3c4564fa5885e10c43ee437782a205e201ec377007919fe04e867e9cb3149472c4f718bc63dc231dc2c90c753a862218ea09f230e447d24f63861a3d8a7b5cf691ed5098e2c182629e370a4478d4e9984763a6274fc1571d3d184e0f186129f0305747c84f1f9d923e020a9c1531e3d3f1e2928e5a9cef091c73b4fc582c619ca251c1570945012e03f804a84cb05741324dc382ba370a646c23f19193eee7dd80589f8715441794fc186960d2400982bd1bde086a7dfc21700f20d227dec12908d53eee0328067042e004c1a44fb9871a090c03d4fb782523e627dac00f03553ece04e80111c160b720e5c183039534be0f08d2e9b1f03ac6c7811a9f630e340b1848c9f5f18fc1e647c985221f225a8c2cd1d012b565a88ae101e22b52568cb5101ea03e45684fad8126023c2564fab8be217bc17a4fa98a7614bc2a28ac09f4f3e9c2f885ef1ccd3e9e1c485d71b620bc4179850d08093e961838f7c9f4717bc25b85169bc7010413b80a31bc6175a0dacf6503693d9e14e821f19a500b67b28b2f005a2cca7b2cf671ec910162f8840505013e862a4854511f92d1e5a38b1d0033005c00c4265814e09927cfc08100ad3e7604e80ff01853e6e41e8843059a20fa7ccc3b908d13e5e0ae8e449f2b175c6598f9389860052641c5db190617ea674c2af192901260c48ce8803301fc02480189f230e14231848c9f1f131419d85749f1b057c155459d8306073a2cdc59b00f216727c5c20d045139662588e5b0b0a39625a9cad501e62d4a212c41f084a10ac53747419f161d1421187409f1710bc20e87569f131b0421786cc9f0f0bec5964f8587660f2a710c693076638827c1c3c90bad3e060118027082601cc0378e2b09193dfe039806106ce0e9c30183a89efb3df4189831918a13df6617831f18693dee2f8828295d71384574c5d507c12b9e5738aeb05f62ba27bcc02700423de45898b1f06222c927bccf63163a0bec5974f77804e00942f6851c95bf0bec56f4f63860a3d8a7bace7d0b513dce030813d06ca015a7b8c58509e13dbe01380230baa174420a462f8c1617e2191c62f06453db6184831516253dae7b58c31064230d27b5c317063231527b4c301061a0c2c6214f6786160c1c1868c669d43) (q (ReplayFast.packedGroup 6 0x113c2f68f269feb26242b390750412014c7f88885008a31f41f080bb1dde113c4c4856720ea08240298ff1110a011463e8eef1ace18127f8c04518fa0f741ef82b11f6702d400a4d6780a60824022907518fa08146678fb3110a3d441bd83a300f604848208146910b011415883db002a04940a44567841201144c4907518fa159c16b83dd082e22143018eef0446381427484b70a46359c4318fd51a553f862c38c5a9acf27ac4f6908313c922164c485671ace1814104804520ea31f416b83e107ba08147f0844f01623fc22b3c209131207fc195885f110a180c7fa84170acd40ee23c8456910b0824022898920ea31f444286049feb011483a8c7d07ba0f7c7fa82b1069e00540338077016205d27e9c34f06f60dc27d9c04507ba104c1588fb3002922166b38209040a26240ff885f110a3f842278205041207fc4429075008a425c1029075008a0ac419983e102160404086903b207a0592443c0b11ac9221683a8ccf008a0cac1ee83df05860d84158834f002a019c03b80b11a6e05e44428dcd0cee198478285230059221644690a3110e3f4c44250a3887210fc40a5097869e005403b80b1053202a406982aaa07701ec6af8051074602527f0d075199e110c81d8fe0a12302c400a4fe181823f8281dcccf0022411c1a78299203b01dc1554fe1808a0f8415880150152411c7c682989fa711d45d74d678412262483a804518fa26241049075008a3f4c6b38fe105ae0f8404f8133002a03040318077057e111c1d584e704460dc27f0c98920ea08246b384171fa607fc195885f0acf218443185670bb619dc2a28fe09acf01141ee83df0562359a7fac3dd06c212b27e9c989041241d40ff804506563fd480e809f002a0ac47e983dca03b0cac1ef8fd3882e217c431885b0a7e3f4c6e6500b80220d3a53fc47714fd3fd6104804505ae0f8404f8ff1802a0afc81d4c45826601dc1a74989808a0ee419c833508d2262480f8c4500a6049c091900b030a080c80e822f00f6023c0498e611ea20f6c7d686049fa334dc0fd4c4587723f4423449898672011414a8ff5004a008c13d8fcc81b3036420941399fe231144c4813900a6417c84582a70292051c6bb80c4a117003c008821d20c701e41a7505f80ea01dc8454df38482377e0ad82a89a7f193c6f949918022031209cc989027226324c7c9b711430a3c45041399fe231144c480530c0604e40ff832b1a7e263c84d899113a642442a990209a7f180c09c81ff065627444c889e3212215344ed906313d126466e6867b20be264209cc0530656377c4f68d3f212e01e403b8138a143003c1534989988a3fc44c4509589be08ba843c289142941d600390a09bfb0f0400a4dd988ea4174327865b085a12624c4c209040a07fc1958dd9213a42548518989136a41d44db4989a0ee333c1959087215a37f44c450ad9bfa27ba851c9d120ea273a84ac053008a0cac4e6872d136627ac6ef89ed0766428c7a8909706f60e8484a4e4989c2139c0d0855a9bb308140ff832b1c92376485885670cea421c34189af136a26dc29c90ac8acf15a42598566a16327244e889cf0a7237f485690af8c421a02843c3b300a6011419586770cf6190432a845d023a052405583d105863d441bd834f000e004484350ad8b063bb42d482c307223d4283cc5e70bf937660298ccf0656277c4e689b313d627b46ef85db0a72425c08e845d0ca21a546ec85f905220a2420b9078a12f425c0a350ab936e42a6144897aa1330a244bf50878292051c062809120a7059c03d4e49840a333c0ff832b213242a472489af135626dc25985690cda1aac8298603135939263018053065639241d98e0f2136274c25985690cee19ec320865508ba115c08e84790292051c14c89bb015605541e682910556105c84387d29c1f278c70789da9c930cac4e489d1138e12cc21785db0ad219dc34a8e491d9e0a2445285230a4e25fc4e581bf0a3542a61c3834f056216dc7a85099939a42644d950a782da0312852c5c70bf1428e16184330a8a404c1e5509d80a6180c84f82d3213a4286039834ea13f014c7a8902d06f6138415f834e9bbf27346ef89b2a13b0114169834f002a019c03b81250292051c056817a9bc31a4c34d863f0cbe37823eac2910fa9426e1d9905d0ca2193c320865b1bc1426619586031bbd425e0b7905985221f626efc9ed13ae4164217905d0586193c32d8ddea12b048403d4c45988a213a849c6450cd54246847821d00f20d3c15f82b109c1423e0c6818509c542362f7827ca1170874009834ea0d326ac83489b2a1131514767508781b6104a842c52d1e1d400e2ea85d108153d6e2c390030ad531ee2a285f893130ecc219828f051231ec4c490850d2618fc33a83cb0ad60b0c7ad89e6a10b3b3c2918fa31a32279a841c5850a5a34aa840c159014604ca4c2c289130941fe1448980988b31140ff832b10be21846fe85830cda1aac431907d8bb617f283dc5390b5541e620987d901b6261a83bc3870b3d41d66fe85830bb6400e33690029c1f383c82e50739e4e0d3a838d05d07661944320842d079941be33a906d8d0616a262dc47918b541ae2f185850bf541a64da82631359418e82e8f150ad529e68318a78a0cf024c1305065854609fa62dc2e518b5418e2c28a72a0c3160c2c38a74a06b11d423b8a569fab) (ReplayFast.packedGroup 6 0xdec64b834f057e40a288dcccf096e153480284e1070e0b4c1a7509d88ea423266eccdd1d9d426e03c807721c93fce12a822e8927180c2494dd99f7e149c7f94493827226b424989ab08ea26dc195908d1362426c48781391bb20954450509b892604e41a682bd1ce642aa846cfbf1a6a1c02810c2cb1e0f3c1c76bced70cd5405e1d88a86a00f3da44d34cf38a2e14842a881c68273180c09c4c47897a405a09cc49302720cac4e689ed2236275a09cc60302711f4614887d086bb0ac416e413989260d7409c8ccf21de0d3c1c3834d073a40141958913122a417423a911b0caa27a435687018b0e178c2fd413986ba124c667832b02720d2c1a6837b070e0afc15890051c5a148c2a9870113a2276c4d390ff08ea0b1c6234701a09e10bc6798ecf13961c043494139a00e124c84e813900a6066c1164f5b859a3892707c1bf21190d761ae84930656244c48f911b1229376680381391dcd0d76249832b06ba383c4e88dd913b5383e249832b200e04e40298ee704aa272484d902093930a3c452435d999e0cac1a5834d00f20dec1c382bd1392278c4d389d113b60ecc707835d03fe105c7ad8fce939327244e9899f138e0ecc219835c939310bc4e484b32236267416690e10a4615042e28255114927264e4911ba0ba11d432a86ad1a2d0d7616683cb0c86195c31c866d16a20d746e68191008e07fc11651198be23c9a88bc0830c49445614e90b90265444e0ff8dcca1ab43543355111854639d2887c4770bf544363038690a21712d42c390189bdb37b427150eb8872252a380c6751f7d0fa632f864b0c8a17941d8847707d1124e380849321d620dc853d0d7066a04a471384690baa334c14c84e704820d9410b8147214e001477e51098bde0a02883c4650bad1c0630187008e4f01d40ba47018e02124c4b987010656278c4318e851c4e07fc6e6866d0d56276c6a289c48e03124c48d90eb066a124c1958fc10e021c9a882c0850b891c06380883702523a147138299122207fc12082a31b9a39fc3368ced0d56351448a4727a1ae216c39381291c4e0a6412082a3220739fc853c04f028e429c0a451018be2036c20750ff8b0e27a287ec25904a201ea87dc04904f943e629f8f06a1ef161c4ea50f59f26175a878c0db037e17c414050eba1d6389c24988369e4b0af479250058a9a436c28d85c51f4634ba7e0c28912113efe25a85870ac53eee7df8fbb00923f040948e85028e01e403b846902920a642e98153200943ae87884931f7e43ac0ff832b133226cc4d784b31b9a19dc4db86611dfd43ce0b780c4a1e3124c7df90eb1f7607fc195891b122e243441b82cd1b9a04a40a4867708d202ac32083af07a13efe00780111f7d43ae87590ef80260afc15890ed89ce13842a981a6a1d70d24660818d030a431616c84e6a183008c20a4493a18243142498852a023149c7874f5b9de643a2249c60309263d6c80890e3209d43a685b90e585560a5a249cf5b2182431424990e52021439e02b822aa1cb218c81990e384aa06841145011a182431442c90c1218a217c86090c510c63d6c86090c5053a119480850e1899e322c76750d58c8a0f4a808c42f219e438442d8fe721c643548088854a1c717bc86ec40b21ba1052870c42f10b6217429390429f3f38947684f69851225e27adcf6921823d6c7cf50df9c2a3bcc86ec0db08a13e7e86289ed051e22b40d0855304aa07f47cf822ea18712dc2a684e10562430a86dc4b70a9a138a86cc28f113d3d6e7b490c1218a07fc195886321b2176c7ad50d9a1b221722b5c32b0ad619dc34a8d18a1b312dc2a68e2ca1af0f1c09784688c770e4c31d50d590a22154865c2cd19b13da630190c1218a433c7b483bf2195433629f89dea197218c144884d0522385c3ca4fd78bda145a7b4d0c1218a214c43190cf008a432c14c90cd06f60d2400382b11fae02342248433161a305c2de8f68a1a7277c2a088aca19b430486590cf2199434615e8348a19f0adc1c18348a19b4304862886310a6112417084331842305c17d8c0ea1970824860829508d20f1c15e90c2a19322ac45690c78b0e3a6a862c12908d20a741e382bd0412430e6608348a18304e47139007827242dc80350bf889200b2803c8530272401c14e50a39162412e142898aa00f42fc8038603027242b48518ccf026600441a78079070e0aac823885f209608ac11685bf089232a4016504b8c060cac1b2904b0b7e0154274504b8b8a148c2a684492096216285fc139052d42f6099829ca00f180c80350bb82a2055414d49ff851227fa85cc2a3052d401e8038139216f0a5c0ad829ca00f04e414e81392146333c08e813300220d3c14b80790556411c4298011069e0e1c1ce8ccf02720cac42c885f1f9e42dc12a9006a16f08a42e28fb50a461544224904aa16b0a74859c2972163056c09950a38c06428a856c3630b8608aa851c853008a04e419c8335053a217c096812f08ca1b446af90a3002a08a41158363052e09242e28cbf10b2148c431842f1d9e34ac3488587190221746a285ed10a9428e6af8e6d00f5425e15e80a719820d3a820c36106f60f741dd83b9069d40f61bd83aa9feb152c29988f69ddf17b429049898b7e00b22b3c98920ea01141048c7d0ace014c7f888851ea20f84777837b01760d3c15f8ff509ce138484e81a10ab6)))) (q (q (ReplayFast.packedGroup 6 0x175a8adc071042d456614887d2a2af455c3e9842b1375455e21e84230f9d43b68a482991fc305540a248af8a8a152c4574c5b8a8a27aa442c605091222148988fe1089e0f741f183af0ba617541dd83bd017e13842738cd305ea43b429185b10aa60474090818319ce039c62d82810872428a7f0c489110a44c405d83e307c2105c1d785d5077613842738cd305ea148c2d8811d19f2316e7f089ed13a2271487f8c5b13d13f8676786930c9e246c4868c851225339e24489c7137627547f089d6910b339c442803b1c0a067405f8cd3212e0f8214dc04100860a6a8aac05f00d205ec7565153802a4546092914e972f10fc213880a892b2e5c24a8b92a29705b40a58081022545260a28149010605ea680c0bb0292340402c4fd39fa60dba8a0c37b069d44fe11b8216a2730fd4890914ea26f0b5c1588348a24312f42eb511b865a098a88ac4731a7e31da7cac5ed1f29317e1c98c5ea1f717bc0df84b70a9e1462869c32d2119339e673836f0b7a138427485d522a2334a861c5d5097a12ec7d983e0a15b12f425b8f2ca0eb334c274503b87020eaa814c5850a5a16a271ccc810e01325e28e851918e70e2c1784c4f870a3e042468c4582c60a624b7c47504c642344b74c3d8732338a5f3c4790bf522162ea888497b30ed481d4b4f99a6139a59ac2e51ee12cb6158834c910b0b5c1f09075097a0afc8a7834f013e01dc1bd91530265192609d81328ad7148c270403b8c0615ac4f6856b00763efc1a682b1057a04e442f83e1017641622b3c0e5082905fe61e8c4f06022cb201dcfbf0ad604e432489cd13da275c48d856708ea00ec6228c971c7100ee09c856b123642b47df89ed20ea014c7738f51045a16e412b85bf04aa2214869803502fe060c5a78bd917ce2cd46398235007519262b581391f7e40a416b89ed13ae19247a88567188a38e61f091151fb919264e684752052446c4f289ed226e38e41d783b7223e270421c86491a21427e2f985d6988b41d40228c45041231f284dc29504f9418e2df822e9f7f04e42b58fb710bd33ce12881f494ff11d453f456b8c0644847df834d057e0af4009834b070e01e42b58ccf065627444ed8475211a27a47398cf3131617b44e28c77209319543568d089f7f15ac89089d113b604e483a8ccf065611d47df8567215a218c0298ee71ea208b42dc85bf110a060c846851b13d13efe2b5891e9a97352c6f54f59a1f60a5a71cd0291c7138ee2f784c30bad38e616b906307c20dc409f829c9bb302143124d4d88f211d45474c9785ae44e22b5c6032242325c1a682b1057e0af4009834b070e01e483a8ccf02720cac2b58d4d1fe20f8420b80bb1bb21f5c7398cf31acf17b42274d4d869a0af4008834b00ee01e41958133223a452442e456ba242325c1a682b1057e0af4009834b070e0dec83a8ccf027215ac7f883e1082e02ec3ea85db0656401427085230bf21a4c33a8fbf0fad15ae09c9121192e0d2c1a6801100ee42f41a682b1057a0044009856b2186216a2b5c1ff07ba105c2b5885c8faf0a443eb4c97827244843018ccf0656325c0078013069e01dc1ce83871a9a082485e8053213e3d44773822d058609542df81910306146c4e490391c723a044ea8661223d35368908c9700260d3c1c3839d00ee01e409c860320ea333c022832b106e35346b382c31c7238ec48c4d6780260d3c1c3807700f2333c1b88f592092174c2ea8d67123141261f0813f05320dd415585ef123135366a689169c77450425981ff0092373471d851a9c7312cc7df85271c71359e2908d67009243927acc32b2239359e2ea85d3227d3536009834f073a0cac16b911b20c612f41b8829d09c204fc2918f5907c6447420b904913a9325e09c91210c0641d40228c9718fa3534029909f1fe222141b883e1215a02ec6b3844e9a9b04e4022912120ea325c63e8ccf0656159c84d84cb096644e41ee83e1082e44546ec885d0a7e3b3c34986650cea13442b181910afe08a412a85bf1a9a146a84dc04520ea31f484d913907c24454800509ba15a011483a8c7d06560b5c88d83dd07c2105c88a909b069e0afc27085231d9e1a4c33a914a91470a3c451514b9f7e217288ad115013e0a7264bc1392242180c83a8045106e452c64b8c7d22a9325e667832b06f6325c82085bd0b6e0d3c20b82bd057e0f8405d844f122e37647eb8918a2ab41d48aa8365110945561b883e1027e453a8a9c045002a0ac41b89151827e0f828a7c29d0532090410b514d8176113a8a5c2d721de418c1a7829d024a33028a4ce73228f0aac14c51458726125a858cc8b0bf131161de8c4521620a728a1c0bb15d5427e16b909ea0c743bc8318c46a283130c89e82970ba60aac89fc1c30a4122164428ff0a27b003c7ca82970bde0aaa622c3bb077a311414f513b86360c541848c2e951311e4544513985620d941a7822b045a01dc12a8fb5217944de16b902921de0dc41a780670c4944b61dc912ca26b154c2745133897a065c2715131896e1534270512f8bda175a896c3dd22570ac416d512985420a5a893cfbf157144961bd9123870e1712890c1391f6e218c09c8fb71fce04e41dc90d71f6e011419586d1223a217487ac5ef1ce643d288fc47509271aa468b41398272124c4d9511d8b0e3efc69a8e9a988f311c10b509d935626b484e89b0a053) (ReplayFast.packedGroup 6 0x1a6c8648ecf20950fb606290ec81f309dc3028f6f05a604a4090812501f20fb40208f81091a01cc03c837f071a33046f6836d0b8a065c6a743ed84ee18147b782d3008203e48be812102520b0c442813907da3d5c81685d10be20a5c27182ab0ce601c411d91530b8a065c1b38fa515a242ac1d9891287db1814442813904ee3dbc169804101f245f409082c3075e174c2ea84e3052e0fb473c9153032e060c647836d073a0e8c2db807b0a320a845688fa59b82276c21689b69b8310e421989ac9a0310cc4fd4ad186da0e445684c8f8ba6181402783670cf237042e286730502100401643ed84ee18147b782d3008203e42ea84e30ba60ebc1618885082e11441f783f107da0db42e185b71fae323c0cb8d00991f0db41c881a703060a04568d0ab079618f431f8c810cb6432424d904c87db010409f813d0222008433c819722a503e613b86051ede221426c85bd0aa603e47c0836d027e04f433c83ed0bae0fd42f8840702361f1c5688ad487db0ffc1f68c8f21822b447d24ad3903a10b440340f98c0a154c2de888502720db433c813d027e3efc20b811b1f4a03e407d8ad29f7f18142a982771ede16f4442813906da19e409e813f009e15342d884df09b2048402082d320ea3efc81685f1052e456c107800519ce0fe4204811b15aa1f1a83ac679027a04fc02090a71cf2046c8a990750802430656a87b2a0eb39e40928121082641d407250a788a20fc40885075809e0484020838f19ce07048b94fa58f9a3e943e9502d824a01048908f2d2182454a7dfc1210082175c2f882ab00e201e4122917322a53dbe7b79075205a16f401f836921de434c14e4f6f910a04a40908f6f091a3e041bf83689edf0494020813906d216f427084e90baa17447b78dbe9e7f2aec5478ab905ca161c62b4cf7889229bc67b8a7a84ef221413b90a7025231142478335217611b41e3807300da0b4c00a829d211e148c2e98389071a1754024852122ba11c479f80ab1f7e3a244db8e4d138942ee1bf833506d1429e8538fbc9e7f22148ae8277025205140a48f3f1c5e3ef4236847102ae174c2ea8d73053a453c1c4838d0092423c29085231f7e3a2472989c49d133a247674fbf93ae276c87b8c829e7f09dc094814504ee04a430290bb02ce3cfc7de8369073a35ca79fcfbf1d6b0e142474d3f807e011402f806d1d69339e0278e2f06ce0e3c03d427799ce12244428d3f0892181479f82770912221430281391a7e11247e6914722e109de09c82d322ea45f414e81250276031413b913d8042008c08c4f3f910a112489e91610042008c030806f1e7e045c0bd51618c0a221469f844905a645bc8b8513d9a7e0b4c6738ea922fa122444286050272112485c829d227a45dc8b08276a27b22141698ea922fa0a7409283c9052e0a8485c848902723cfc0a5827722a644f41b38d7b05ea00b2673c8851a7e457422482d30c0a122409c854d0b7a16c42a982f506da339c33c90c322bf2cc4629830718c945768af842d087245728bed08f22b545ee00783c9224145ce002818f041e01ea212d15f085a10e4403842514c1457e8b9843322bd45e60a28e690229456e8ad9152a2e729642138a6ea2e3455424488850c0a04e469f82d322a6003c25e83c9018a175c8bc90ed0be637b4847812103060a5c89e867300f20bc428d514785a645bc65b9179228e45c48a95147808201a40359146a2e302b4169800b211e37b48b8829d22e639a408c517985a615342de85f306da448401f9152a2df3aa48a9800f097a0f242eb85f321b6334c0cb8e6922dd45de09e817b07460db28b6c36d009e01ea8b0c0230042045a13bc2d322da32dc8ba82d322a644848b880ad22c237b48479173052e09dc08c51758082002c8a7517385a6334c020813f22a60db40cb8c9aa2e3059c69c816d02760db414c829d073a39d28b0c5bd0aa613641b685d70cf234e409f9161023145b61698ea922a6003c25e83c90bae12f48b684e3211e065c14b827722df045c8a58034a2db16f42a9836d0cf2046c08b813d22c309dc14c50bba2c205ec03a8c47217545860488d1aa2bf106c547515d8842298269fc4891a7e1812869cc4700e2083c8a94d3f910a04e41b78369007e170c2de84e109d212f425d81a71a03454c010802503f522168b288851a020ee47db812908da0e1489b4d018c0a221416a82d71a7e34041db8cfd22aa45747ab90d3087210ec3ee50d3a1a645727abd0db1eae17b465f9152a1a7401c1c9915f13da27444f4847521a5457e87f84970cba1a5468c87d6a1ff11d484c4d3f910a0b5468083b719fa17c478691552242453c8a9812100e64582680c88505ae122448a90c322da34fc08e914f053a3404669908f089e436c29185b10aa640948af90ff18dd34fe8b690c3121a0e4c69f89b913820cb48154d3f9a7e244a8b6c43922d710844e24d3f9aaa11cc69f5169896a16042b2514d8fba0a1c4c5502b892e40ac22d513987ba45341f04885910a0ee47db812907ba11b462283852272123a8b3c51d0a2e06f42cf5165817e09a262fc32d18bd430e23b847513713dd61ca8f74910b18144428cfd2262455486184e10a46154c67e83b707c202fc78683dd082e457c85150c3876e0f8405a84bd0976430c660916380de45862468f6ea2bf1f5c821891aa2bb45644ed4fdb9fb6)) (q (ReplayFast.packedGroup 6 0x311423581390c09353e6a79098a303258448f517b890e39024b0d165086225848bd464d9d020cb4331864d08b52586459849312c210bc8a8c5db0a7e45428bfc289117145f6669813b04d145ee21891779a0e0a443dc5171851222d2218c431123d3afe2f88d1c886310c44b54d55878213048974b51859a43545a8443192aa341c3e284311166259423a84990cb618fc3278ebf1aaa3aca8adc3c11ce5412623a90491d65454671a9126a1ef047487b4f239e460dc2893c5f919163b1288fc437083a202a844c2910fc141368498b50a0870b8c28b502ba1263a0233ec67d0cc53eee76c86809ef30e441b64f578bca0ed423c8e7b0bfd35b600791509aab02ac08e90ec91db05ec4764d4f87722992330c6610cb934d672885fe9a4b2a0c69a860099eb14f42d54c378cca3a02542c47508ee2a125a7c58315052d1623a8d6c95a317942f3897c901311d423b8808950712cc2b2437586ea453a533c1291f7611aa532c1291bde11b46228eb494a702240a54a51873214ec77d906c948706cc2794a0b870e3c941a7496f9e2a158a22cc96f08b125a62948e5a92c719346aa495f865a0b347c290550c86047433691130539255e2169020929336c417c4943859a3e1484984d692830b34783493f881e10441c4848c91e70b1c61d8c3706aa2d121adc39506b523b6062814491d7004c8bd426380ce123a07cc0f904c622ce0949176910b39344ad481980ee0e9a3bbc3c119211dae14788b28ea30a443e147098656349235fcd0710311aa6322896289cb16ac528868087db0f042eb4263a09a2214131860507da139453788ed0aa60a3c46a44e587da098c302904d09ca2aec3bb876b0aa60a3c47944e587da098c302904d09ca2a9435f8553051e23aa272c60512d61c243b5854d08660ecc27286a9218e259a1f6c263209a22141f6893f14ce1d4453d847508721dac2ed8523075a17e249fc3ed04c618148268885127e29a447684390a4615347678a5314c924fe302888508ea255447685230a9a10e46418587129d23b63b582911a0e1aea1f6c2630c0a41341f6893f155e1afc2a9828f11d924fe249897287db4134131860507da10b44b286bf0a46153476786911902431c4af46bf8ed60a4468386be8ed72b4409291751eae138427182d319210fb61f6849388ea0ecc217849309cb19044b143ed88ea10b41f6854d0b7a13944b8465186560b0c1b444e58e024234353832b0c7e456c1b443ed885a11d48ba8ad1023a3acc328864f0c82196c7c2849705860c4c1c884e11ef23d5a131c88504c6252c131904d09ca0fb44b444e5954a0a44683881087db098c1f689430a460b1c4b584331c423b3a1f6c885209a098c8ba83ed023a04942728a470522341c3fb44e5865a0b1c82590550ca610cc8ae866d09ca449a131c8850ed625044a4895104c60cb449f426388ea148c131908d12ae10e47678695223d255e53b854d14f925063b5852312ae2504216839312ca3b3c34d89ff8cbe126a4abc76b0a4611d42168d0312ae1a4c767894492af0ecc31f864f07962d3c759476b910a41348ba83ed023a04943b5894912a224fc23a832d07264234815915d0872139453b476b910a41341f6811d22ea38344ab842d13fe2abc5218d4f0ed60e4c6fa82891eae2a0c7858a0a93ff0ecc67a8963a2e20f324abc957128241344428957085a0fb40928e0d22ea0b1c1c98df512c613947b789ff150d294e3488a519902431a4b1c95f12ca14cc8214957910a41341f6812512ae04741d984751d66194432a864f0d2a1904356865b0e0210b48b983cb092e0b0c18891311d9e293a4abc3ed023a255c4b0842d08ea3acc328864f0d2a196c24b839314a64224528495787da04748be894107da04748be9175058e0e4c6fa896312ae139625b85ed1eee175c1e084e492c70e4c1d2859b12c6160c63585450a5e2ab28bec3b308ea3acc328864f0d2a190432d842d22e60f2c24b839906223b3c52a517799a6099a272c2d9192213928b9c4751a0537d62168df519b545c605582689a070b1c1c9842d1a063e124b7c6510c823e124b1c963065a25ba8adc2c31f090fb61f6915aa2df36c428e4e41853a390414c51618c0e1a028adccd3229e40b42725147846e0a5a623c5830bce17ea07cc0f9110a41340948c46a27f0e141a44c47988e0a7287bc0ab0289434e2ef862f19b543261638cdaa18340a473e9084a13b061489f505d86b618e4321505787660cb421682c720ad41364428fa501f2413448a8913213a194448d890d065a417284ec6411f0a41a6163890c969f047416183ed169d41364428999135626cc4d6832d08ea0e4c834909d209a40aa22cc3b308b1311e8a78013041e0b6462350a7828a05240418058a0eb036c7bd504d823a1534568504b87663212816c01305b13efe1ff85d699eb33d47594f6f896e39c2759c3b31d65236629988d89eaf12f425d91529a9f0b1c5214c8f886a2b4a44dc289051e226a46cc54b11b109de25e819709cd03e607c827715a30fb466984e287db12f48a7427781f20a6430285530a9a148c07c82771ede0b0c44283ed0be20a7412082ab1f1a01dc0b181550916104c0a28417015642ac56883d287db18142a9854d04ee3dbc26c852301f20b0c44285d7075e0f0c14e83ed009234747d290ab07962b4631e86451902) (q (ReplayFast.packedGroup 6 0x3c620b8c7c1097215ec02283871282138427182b1034206940cd81710b1a16440e48ce1068e16e41158fff009a005403d8127078e11a42438cb902c23f6a7ffcffd114d33862dc8ee682e305c43024941897215ec1c38941045216d4670494182e2137c4a091310c09250625c857b070e25042d885a09a2b09ec4534a4588ea25ce53488b3148925060b885910c0922ce1c988b28b5b273c4ec89b522e626920b8c4b90af60e1c02287c10c0633840d0819b02e225cc2d684e105620d1c4a085ef0b323cd468a49418c0613841588387068e250402285a100e200540938469093a3fc471645ad897215ec1c3860319c21f040d081710afe148c0d285ad132d3ff6011806f1e870aa413d45ad834206947fe828f0b5a0e5444f4d159bb6005468a81271cbf01340a34d259bb601ec0268f189a2b01ec091847f002a33b61e384688b5b3ff42d685db1f7505c60298ee7067a08f4130806302e23c62670c22d09c608a4026823d1ffe328a4b9c1a112a306944534941870e01142e983c7002a01c479a85a0914f226c85147c1841a389c3e041b3914e27544d68981133e27640d982c7072a2f3a459c2c7085a30ea3e0c4b9041a15dc2bd838712820d1c15e82b109c21f0427381a5034222cc8514941897208342bd80450aee014c773833b045a08f42dc81a103360984030808f125700540928146916712e410685770af60e1c1a382b1057a139c27081a1034a1f0444d47c3853a0a5c09086728f83001c10690b91ce60a5c1508ccb1cfe16d4026822a86eb2a945438a45156211dc2f28e5e841f45f4133400581f2180c1e784171256083c002837522ca109c48843758f82247a002c00522ea03e476483b70be23c341ee83751e8643cc168911e8f834594107c3cf041e25444b984370f82341c48d420f879e083c45984370f86250448e47c39a0e1f0c4a0c5830bb641ec6708e42916745dc487420f92560f3c459891e800b03e4094820f19da0a748a7829907360014888420f82520a748a78d25041e3452459c417116603e468391750e1a10d42f8826704d23d6466982a3054204ec09f8940925703e430183cf125640448b280f9082e40ac3e35011a02224ac1e78433215140466839010a31f10cc21f87b8a02324ac1e7918f086e40428c7c923050e1ee28c6c433087e20123fec427086610fc3fe518ba316107421b87baa317251c21587b894bb10cc2138a5c94af10cc2138a56925724ac48f4d2581f231140b484ac925745944aa897312ea34944954dd18bda146221ad18b086a37428c5ca610852201a6e8c41b101d2dce6e8829696df25544ad841f0f892b6e5b98adb060e2dba8c4c4111b3e102a1e7c0f90c060f3a8bdc4b31dfd447e2648121027604fc3119129128140ae67e80bb02de45ec7348144879f462c88f902b079e246c29f84b323120f8c16190e0a31302ec8c4518b879e03e4223911f205641648c4c53f052240243ed47c785221f1a2b4c1ff0ad1461e094846c92831afc4a0518582d204ec720517b817604528a9c5e3152d1f7678d87dc8ad30cac2b4515180ca018c155511fa056247a879d17522a541ce15782f4a0db12cc2b1502ba2ca0f3a728c529158d254e11d82aa879f0f3c3a8c60301f10f3e3a8891d079e1d44728891a8ea30f3c3a88952a0331a941334751a032341c3a850198a723fae8188ece92a7254c6838f93852220124a9c9531ca314e48044d258b063fac69e907894cf160480c443188f63a121e7c431079d257e332906c886325cc07c8603086119068158f84886325542188640928312b4240907306d919de87981488c8325944ba83b31cf50f3e1e789550c8225944a2895f12e5190607c860312e604a414e804903fe453c0c6801312aa03e4533847108fa0d2423683af0ba634942bf85870b062b1c52a85190a4625021e7c97301f2180c1e7896512ea160c4ad85e51ca10f3e4aa80f902520a6414e81ff0482345423f81691bde3ef40a283af065602ac6e686770c820f3a7c4c5e50bce282273dc2cb0a763c1a728c4791ada17ec08e86a71ca20a726b6c5e508f20ed473d85fa829b019c2484001829a000268ad17501f204a48a78ced000a01ec19a847d1f7929b61d983b514c11afe1d0839b00f510c609483bf0d7d03e6536843101f2245c6838d1494db10c407c896c88b7158c78a845a902f17541dd8c968fa317b42eb87a789823e4a3a2c4c303721472218c4310f4d1afe1ba85f122f510c68b287d10e8a275c21882910d7d1d163a287a78fa224523a2d15108621f446b6917504ce341c0c8911f051e1e9c40b8ec50cc632048638745086e1ef240bd11f0a4e1d1421b8f89230a205a3a2c74514da46166aa86a4a23f447c52c842b0ffd1e9e46a84370f4d45468a88430a307109c4dd518185a20f82218c7d10862276a881c2db1a93004c0d443eb9a920faa218d1650861404614487b49ca307fc33a8a828fa3460421c87d08f670a443d947d18fa2460423a8d4f9ca2345a4b0c4b10a4e404464584d08fa346044b08d4f2306440c1db85f106ea04a467e87d0a207460c6a78961122635b409483bf1d0a0a648a7846d090e121415080050026440c1a451539ce638ec8a95183a302258448884231ca5353e8c08961230a46044b08d4f2305461684c917b825245ec7425183a302258484c81291c82) (ReplayFast.packedGroup 6 0x3bac02991a1009a08a48d791a9a11e46a42e251af85ce0b5470b84d90a4608a475382670fba229c82784391e1a40d417a844f0ba60f7c09f846d0912430c3eb8d2b18a613bc5ea5035850246bc13e4c8f8726126a173ce171dd6014c16c84bb09c616fc301845100a60b6415982af0026335c33c82291d4e08742de807500f20904173915d01ce123c8af827b08ce2024148919285cf0b9c13380c485cf0b9c7454ad388ee2a1a405d035101529be6478ad3087629ba8d4cd990439385e70b8229049e46a405d85bf09c617448dac4bd039246d28d6c015236646b41c751b592a23a2a8d9c01500f6059c08f8144a35b1224093846ca353385c114805305b212ec7f74e179dd6014c70b8079043a004c16c80bb04d6265c44ec28f1139385e775901f009a19e401f8e17017646a41ef84471c2e02ec01f8679009a3bac80f91a907be33f475391ab08ce013474591ad028a04447ed91b181ae0a9a8d7c24102be0aa28d6c1051dfa09ea8d5c489234a123a8d4c0bb18fa0f54101807b02ce046a70bcea71dd6014c026867905b2004c15782b3043a01d41208603074e385c2368467027e123c83a8e8a9ee728ec2c38a389c2f123433b88a714c6385c8ae915f1deb430c8274eeba34212e46fd85771dea180c71782b11d4e082c7b9807300ee33047f88de91dd646a42278f0d114d46a677588a7234f034c13d4fdb827a028c0884f739c5e013433c803f0b163f6c7b98dcf0dc53dce03780231c5e162c1dc80bb19fa123c2348f7302213f6e1dc807b1fe2048c1ed8fdb08d146960918167028946868d091a30b7208a28d1c243043a16c484751a1897216c4271519f812a051c08f807aa33b047c05681670285414e2f890449a2b0ed423c8d10917322e423a88ba8207040c2c681710416081c3e084b920a616c42db84e109c60b540d081a50446368c0e482d5008634548be8021005945f663e8015016a0f7a68ac3db029605240a88ddf054e028c68a50538206180c2c681710afe1f0425c905309c2138c70681a1034a088c8be8fa51d22335c161919d180529664d389db136e274452c8d02a33b46643ee9197015626dc1e9863d190228ca8ccc28f0a6622aa8cbc14b0292059c153517d85b20abc66b84491ffe0a9c0ae917d114d414e2d881029ef7036c880841307820bca78ccfb1091a12240b08f7a9467180474d8aad08ea2ae21bac47508b106ce0568014820705c42b88207097206cc0d084e709c6153c2d08381071a07a40818467078a0ee416c41e980a60db2081c1710f82081c0d984b90342138c2a785a100ee37a41c5838d070201cc29184e703a2082c021857f020608846d281e906ea0b5463e8cc10c0a02d478c84a907bd0dd61618cd7054e414c8cb8375232a039c13d8a33086a0a4414484270fc50dd68ae8a3322ba09ec07380ef1a560dd459880191695465e20982e701ca465433b8fa5146519de05c826c820705c43e08207036612e40d084e30a9e168403b8de907160e341c080730a46139c10580430afe040c63c8267232e0b5463e8cc10c0a411c05a85d707be09e422380a9023a1f2433b519784ce0b6415991971de646648ae9195086a466e14884270f9d46666958a591801465e20b90a3089a341c6958a5917d9428e2f88dae94c7114470b84488207019c271854f0a46139c0818cd7077a02d41ef8605088e298a081c0670586330416a810314c6428c302919582de12b2851c417146734ac85186a7146628ba851d0790bfa178c50d4a338c7e3e14519410380ee0a9c033810314c734dc0fa4a5993a211e44e24811902611e4407410383ea09ec07f810302890dd66a683749017296423c8a62901320244088479101506ce0d990a3114e45d605c8d5d8f3e464a0d9c171040e15c40d984b909c63574273820b008646548ba4f1b9e360a3c3ce51958006156c66b8c7d1edd3576029822f1aba0db28c9d193050a0a1c3d851938fde0a34462479f85220a24147879ea2eb12e40d984e709c605c402182070416156c27e85010f823ff4879ccb30029428e25c81b309c605c402182070ab614042cb87c12146013487991750c094646091846ca2fb038c70a4a27945e28cc5138d03146945de5148479145519de33b8a32a2eb3ff403d8ddb028a44460ad815904f5428e1038043045e098403090a2a1e706cc745c26d114d06ce0b8820b040e1f040d2822321e606ca0ecce8b03be076457950f3914e44442d081c900ee37a413d809d21e5447e05085d6a22317bc61e50f38292028c13d4f898bb63e22851c14b1bb61812829c14709521812815c06700ee05ea808c03502da00da6a3c157091d33860b69052987b3dbc05380a5014209fc6d38142836705c43e081a50416081c02181b3187a351c00a8ce11e693ffe0a48d6d01893f6e0ab81449adb051c08581489a8f05c43e084b9040e06cc61e84e1034a351c2888cb29a8f0abc28e8ce18bde229a61ec1a50a0213f4453895184fa351c1544941990e051a33bcd6d146106ce0b882230f8206942b8820b040e15fc25c85a10392019c03b8381071a33041c58de90366138415982d5006a119c15386771282254470b90be95a304140a241b380ee069426f82c11ea2174c1dd83c5078219dc13e85230365250603b8067018a16b60bd8142836706cc56885ad218630f233bc2a70cee))))) (q (q (q (ReplayFast.packedGroup 6 0x180c01f84d91b42066c11182251e3217147bf83a718fa378a78cc29d052e1f0c09282a11982168a6d0c4d905ce1f04026879d05aa0b5c301803f09c617542e884bd1bc60e9c78c8229053a0a5c12781211b420aac0e482809e33088410291b89bc701cc66086e3a2fa02d452c44d985ce1e7416a86030cf200fc29184d909be16fc11482091bc645f401186e30176045a6f1c03f082e0f6c1ea85d70bb2296400a904f114e3c3469d872e94b304940548145020a43b23cec2e70c0638bc3ce90db14b2088c07c858d1bf529662a690db1c5e180c6ba80f900a601340cd822505b238347bb8e730f851e7671782e70c0619e43ce80f90c2a37ec52c85b11a0e114478c86150cf240d252cc2e70c061e7407c8e2f126337ec2d889308f3b0b9c301867900a60b64009800709760acc52c84e3034a088c11291bf114e45742248cb3053a0a5c09e813f1bc609d408d8ad503b21e7252cc2e709be099c291805305b20acc71786030586229c65985f122ba355c8c38a5882cb0484151816701ae0592173c60305cd3d360598c9085cf0b9c25b854d21b600fc7a690dd0c2a401416b82d500b201840318067010a45f42e2800f033a163489b91af054e429c1ec8fdaa00b3d3486e861505ce153486d8679007e40140168027055e31a2802cf4d21ba1854173854d21b600fc0d3801303060b64027900504b617142c988a70bde457e13e8da10501401686d8183002612dc2a680790b2a40146e882f0a1bb0b9c25b854d21b600fc0d2819b21ba0b548be8f350ba63f6a86ec2e70a9a436c112804d00a6066c7bb8593074e19e416c9035855e00b27a6c2e70a9a436c01f8f4d05ae0f6c1ea90350c2a0164030806300ce02142e2858d226e429c86e8269034d437600782a71f2a46dc6ee50359e9a0f5417384b721b606947edce71114d3dde2a685c5074e01e41be851b1f46071a7a6c4511a0e3d321f7c3ef0bad3d3617384490bda12dc2a68f7721b600fc7a681a7001e060c6df83ef0a393d3617390db089217b425b854d1eee114420b82c3007e014c026819b05b2383415785170a3a15fc2ca8593038e01ec86e815d02ce11c424381450156289c4508f551c97392c1e94f199b4600b201ec56100793c5e224845101aa02b47ed80a89d1734846fd4b9788722e5a6abcecf0d2618fc45083cb0762228a69dc5f90d2232046a288a292270a0405285d6912f414c00a461f80ca018c15442e7807e0b9c30a861f010a016412d82d705a601c403c82390476225c301891319ce31a664880b304d1316662c8f4d18d1244e1798679005a229c224907508a1225e2df861f85ce185401f861f0b8a225c71782b106ca0e1c02c8f170b1601842718913017e324409390a6922719e469d48978c3e0b9c30a86030b8a19e44898267033a46d40ec8896922719e449888a70c663ff402c82d71226138c69dc1a7030607644494d218af6164410a4ce789c612ec25e826b126702cc00a4931897215ec6ab84e29227185433c803f0baa12ec25e84b91b4600548da891314c600b2489ce8b071a049c78c461f85ce0b0c26c84df0c3e38bc1b2805900ca018c0338dcf0552162c4538f0d0c060ee4291848f08d204fc1ef841712263b3c5f6895b08ee25aa489c6990c5a24dc499893118ea24b230fc4df04ce40d48d384df09b20b9c69d8e0505a6180c29185b1209e229c30a86790c3e244c17a844922ba457c23b88a312b5244e01f8ffd1b8e17c448985d708ea0f0c00a818f0382471467384131c2634841794ce7807e10040718ce6a38b105c744893c8c3f229c30f844922ba0ff4602461f8be2175c1ff8e130502058c30f4ffd804a01c47fe4d3ba34e136429182e70cf20164032806300ce0aa430188a7209e34ec8e38f0d239646bc8e251cb80b2018c1ed83d5089e429c7ed91c988ce0a9a8e3cf0d091d34ee82788a705b2004c15981c91a76437423391c5968a2fb269dc8a708e2123c83a87dd1e86320c69d891aa38725ac2168954a383059c0b0811887fb24dc2c3893887e30ff41f885d6a06b469c26f84d905ce19e4024821900ca01d403c805909160d9c702860304ce229c82790350ba617c4247844922ba119c5a2915ea34f16c46fd4f43a31e29ba6fac96b08ea2592173c2e70446137c11284dd1bea38bc0b89125226d05c60b885769beb0b9c26e822509be088c0cd81a5009a014c33c803f1aea180c45391bf1bea0b548d380bb1e8617147bf80151fb6034c63e80a89e8746d47a151a7889e1b8c8be4f43a34e168c03b8cc101a63d0a8d3c0710492469c00a51b789120ee48d04df5a09e0b0c16c844922ba0abc8e085c507220e9c03c807703920aa40ec8c29236e37d446c8cf6a38300b41c083a6a37f46fc1db8e0ca1bb17c416c82af21b946fe78588a6a37b114401651bb86fe0e9a8dcc5a30b8946de474853311c946d612381c8a343122423681231dd7123c1c6837f0b893a2e1c68d7300ea168a70bc13d027e046a173c053007e3bac1738e2f056244dc1a6807300f201dc1c283b91b9e0aa42348603027e049c1ef8015097a138c2df82290c46385c22785f11d15385e67e904f17da11dc4518a3085cf180c1738e172342093c16a803f236a46dc05f86e322fa12f47f751b587b6113c74585f10b7e46d427151b787be17547f751af877211b409f8e2aa343) (ReplayFast.packedGroup 6 0x339c1098f18a2eb25ac16c876d068a0acc8c350a1a14208528b1c6330b89457e1e28466a2a70a9c0a34f21808a3c827a6cf4d0666324289bc12501660522892d10521de44fc891ce0d08ce449473c41b58baa12f486f873303694416877834d069e43761ce9122a18b35c46c2846aa0e302e40bd425b80be01ac12d501789763dfe16984e09e9b02cc093814886930d2425d8e2c9e8301146f68127028d3cde28d8dd1197933b60938cec9de70efc7854e79a1de0d2271cc237047a15da5a9c4b90b7e16e47168dfa9033018c40c4ae182b2039a46cc121028503de21988d881e32d4c07b80f115c137d60ac80a301c9378e0ad82a69ab3003c0d34d3b966231041898c649927324c6fd4d03891209940ae85f1054e028c49f4c9389723484568c013218928c603c821492cb12e42bb857b0b1e22d687783468edb25144b289551bea340a173c2bd068d072e0e5916503960b9c898803f0eda3bcc45a8603009a229c56884e7146217542e884bb097a3a9c1028de322bd2b4601f8d5903360a7414b813f05420f8419885d31e6e31f23b6c6030ed92a1e140827d113b057c073476d83960b9c3b684e70baa0f8405d889c8edb072c44e80bb114e3ff40e582e7007e0f841f185d3076e0ee41de8c7d089e060c140876d15a129b62ed8d3a92e712e40b8476d8cf204f409f82a707c20f8c0ac83b70222113a0e5c2e7226200fc0e586031c723bcc2918f4d04ce38041348d0709b603e409f84510b7a0a642d8876d22ba29bc6498f0b0f3d1db6700826901663dfc6838451027e02ac01f8e79232637ec195819d0eda3d043bb879d12d62a1c353864f12e629b47744a878bfe35146a68a868edb1de43b690710ea53dfe01f8ce5066601640308c909cf337ec683845104d204fc0ce8e01007e39e402c806122a231a43bb8333057a175c2ec8f7f0bf139e67a08ce5066e01bc2468ecf1cf23dfe3488c811a2e0a444044f4d828204f468390ec9a0310e468047778eee3c2a779c60309c23bcc25c80f88eef414c3bb4f419f1e24cc0a24e398396180c1739131007e22d43e08ef30a46229c7d28f4109ce28c42e884bb097a3a9c1408023002a034c71c87dc9e83229c7d2904f0a46014c111829d052e04a4150833109b238e42ed8ebf1a753bce3e0804d00a6180c898803f09c213a425d84bd0446089414e8125200928c62df8228916b180c51880f88397180c0e5414d80c605323cec5e522a5072e33c803f03961e7420b8fa504ce3ad463488b50046464c05c81169927174c6498f411cf11e763ce8267007e072c75a8ef29e7f341c2284ef39a0e357275ac2691ffa3d32518c4b909ce13846ac8f188f3b229c17391310f3a139c25e889d1462347606d8ebf1c2633de12281c88f3b229c0e5879d034e003c25e818319ee34747858a319462413a68ec8a70ba60f2468e889c99ef069c453867919ee32fc2f884491d6a227644e87dc9d6b385c23491c11ca73ad42364cf7a09e0efc518c89d1ca628c2460c2490b4522561c482f2910b105c209915c836b17442ea81b51efd0fde25c8dfb0af6061469041cb8f3a0b9c89886790026004425d84e709c2069c0e585bd0b620ccc45c805900ca018c041861f0392230444a9193017204441fb832b110a0a144634895851e0a2444a48c19a0e0cba45cc33906d1221650f911d14350cce1a28dfa8397004c3ce82e70976139c0d384e10022001c8989017043622148ae83c111720ccc0e58f0b0549072e0278679007e33dc0e588c1116b0a3c1448433116933de785915c9173069c02c806500c6187c0e482a7214e02e4537832f0f3d221600981a70a46004486e88b9054a341c13480ab0b7a16c41b48e3d057a175c2f884511c7233dc4428f3e9c730a3c1488d2b0f56161c3d648b98026004486e83330436069c8828333009e148c0038679007e3bcc0e588b91183464c05c85b10b7e092c03d8167028a056408848b99d9e0a3c1448691117e22e471c88c09de7341c1348451028216f41b48baf1c7a0af4779880905220a346a688eea20b44142464333873a0ccc1b4510580ea05840ae81570392051413d9174a1bb069c02c806500c6187c0e482a7214e02e46ae832f865e09ea80bc0130f3a0b9c25d84e11d16016403282151e3316c42bb4e8b8976004c19d8e8a8f8716f41b4479d8c06380478c84b9097a1f0c029803f0f39187603a807905e61872802ccc1002a0e9c03891b89fb70bfc5904f7f9982458c00a4f779b5a368c2e24f198f86014c173803f09ce06940cd822302e21e7682788a71ffa00543ce8a69878e049c5348da1a27e11b2534c46708d20d240938cc0916729b480b8a688f87180c25d82e709ce088c0b881a509c244c4453904f00a636841e285bd0bae17c422488b30f860cac1608fa708cd36863ce904e94b301ec243c4871263048c23447c3913a1f0c4f648b388ee26a4459899a8f8742344f4479d913a13664db89ed134e415c4e842e785ce180c3ce82d709b215343e180f90c2a01642c691048f87153486d8603009a066c11182251eee16542c9829d052e1f0c0908e7f0bde3cd226cc79d05aa0b5c1738603007e136407c80590972018403180671b420d1c2bd8931042602fc6e78c9118fa29648be4da182520ee423491c71c8113663ce84d9034a373a26cc2e70f8201343ce82d505ae)) (q (ReplayFast.packedGroup 6 0x6dc0c74d518b8616e48d64d3b80b2429c0a5815102f50cc62df8330992734dc0fc4a6d94da477c032902a98b301647189162987b3ff48538ea91b7e034c08f828104fe06ec154479d8bb61e72288c5110bad301608681fa95a7001c16c4a6da3be408c8154989897238b4649492b8aa612dc0df8d81094d227e228844914c641d4396c16305511b8e03d8d5102911366233846d1b92057403d44a78bde14720e5cce1028e048403d8139805e0252081c02f03f501c60388e0100e2072c09c8103094e0b5c75a819b06de01141b8902f0b86175425d84b904560f8480f8fb2894f0b5c1b8839f06de1f0401d90411f02051c6b684a70531040e09c80710396040c89890db0a9a12dc16a819b114e1f742f780bb19fa3cd464b8ea9029613648be81c502ce0414154827e8ae317bc198cc7d0bad040e09c81cb0662229c3ee8ffd0176180c081814902960f840b383b9077a0a9a081c071027216fc0e582d50ae205c41988015016a05240a5812701461b8c03c824f081a0d1c11585c5020628fa371cddf039209ea2dfcea901764552198c13900e2072c30188a70fba02ec67e91a70292052c0948125091216fc1f183e1020a174c2ea827f0502138427382a1066116fe3ee80bb238e33f417a814b202215c40b880150046464c08b84170b7e46643c385370df916fe8278a6d154a31622b8c5bf21290d2663e86e3002905c625e819b09c504e603881cb114e04e489890db0a9a12dc2f7819b1e6a0d2416984d902e21cb42b8822a8e5b3f948f385188ae3436c0cd854d0bde3cd489882d309b2093c8f28c3d1e4105c62f784b702e2081c6ca8c3d002913668d38f6f002a029c0508148869304e42a688a722620b647068e728273180c0e580710fba0d2409c88a71ffa13642b8889f0456010c753908f0e5a090413d80d3202e005244fc8a70fba0d2409c8571039601c47fe84d9049e1cb4116819b1952227c8f2472da11e08722b8c1cb00e216fc11784db09be40ba26cc5711fde08ba09cc3490fba229c03881cb0c061f048ec8fa5234e04e41b7836d05a60e7464d85c30b6e08ac1178ea7030a081475f81d90892301426c8ce11255136639685870ded04e609c83851f02051c14e81671d4e3afc24743498fba229c03881cb069208ac1178ea7030a13643018fa5131208748eb8065048216f426f803520ea11248d74989839601c43ee84d9069208ac7538603045e229c1038989020637ec2d88e0d23aa11b46ef907493130d2403881cb04563a9c26c820709721f7430188a71ffa08bc0c2804315a638b468e85bd09be2624670814b028e02b46ef801504f60d148d8498988923e948278067068600d469d44d980e2072c1a4822b1d4e010c3ee88a70c061f041028ebf1f4a26247338e0d230e1364450828f2332472c6ab4e67839601c43ee83490456010c30187c1040a3a9c4538ebf131211247d2822f030a148c2de85b109b6137c82b80071cce0bdc67082c1028e174c84d4e6788923e948278067006a418c7338fbd1a77430c69d506385820e3c1e28488a0af1f7475388a71d7e010c17a905720c600848089175052a051a831d04f0fba3a9c4538ebf00863014831872d0b0e29b43c35063802a33848cf5057871e33045348488931304e41c28ad3114b01bc2474349914e01c40e58257049e0d24831860319523a942df85c3114a13844a8c5d112a122964538ffd0fba0b6400682af114a338403d9111028d22963ee88a700ee0aa483a90be913f1f744538e3d1a3a11242e18988869301c430187c1209e16fc7068349230e136414788a1114a22b482b889ea3cf16342ca821ca3cb170c1b651e380ca408a8f0c151054d477e0a591b9828e027c062502ba05610348dc434982720e141a44d4d824e02b40a44571833612e40b88207205e010c74882d309be00542b8919d0d170e743454ad3870a3e046708146954b35345698aa4a3bb3ac48edca690029437653b858714f515c60f485c521ba15c451f4fef89723fba8ecc5bd0b7e42547a851d79d2208740328079048647428eace0d097205c47168e910206468423351d1874e1712831c22d20c6138c84784b9148946be6078c2106262c32568c4bd15a1464e0308073074d45d600a812505313d361e082c09e7f03540544f1b80820a9c03780149d6b08b411784e7049e12f425c821c87db17c41f64e8b815a3592522c22d045e093c10e4103820637ea038c07122ca47423eecf1b0fb901c603891d50c0603e449e4a27851a201a038d1d10396180c8ea917500e23a2c75a8d07232501c625c91d122ea324c71685b10aee16f402291d50396180c8d784e7033a08540388f4d1e7e25ac5228a26a2eb47548e886031a0e45d437e828d0d994756148828f23a2341c3cd4eb59ffa099c0ce8d071d6a470402f806902f5474e14c81551c814746449891e89b3136482751cf834e47360c18ebe91270a3c44951c18296051c05991c09dcb02ec77251cb858e227a8e3c2d507760f82877c58d0aed28c6877834c916b0fdc4b288b5030a28c2822c5ed2089471623691c1808200528dfc4b921b615342c683f70aee46de6468f36a35f0b641588c9387ee324a8bac1cb22e9469e0208043053945d689b870f235e45d48d351af92d61c3c25c84e109ce16f42d88f4d06e21db28bac2d322e9469e25c8c91002a) (q (ReplayFast.packedGroup 6 0x122446c914b022e04540f1813d06da0e7464a91b30462092c1528249113e00f4156d15d089225ac552403d97ca314c6378c6d17aa318c27682ad007925ae861896a925701c4081855322660b4c00a80a70146047427188a50272086c4bc9053014e0a942eb892b0bda0fd44bf86331b3a24f483f90ff17d925fe1618fa5014e25fc1b38f1703da17124bfc36d072224f4854907f0936196c31f8f85213125e608182d305860cac6678cbb110a437c48f90a920aa42624b2c3c7024e11b4717814892a3174c054492b815a028c125c117022a078c0f6813d0495236605685531c5e44140a481ed0146045a125c36d02960e742db824b19c104e608180710aa612e409c88b585ae138209cc071020622942a991330972138427183f71c5e0d8419b88b506620114790919d00f6338412c8138916b09442c885c4914b040c038855301f212e427091a705ae22942288c05116a0084012802703f6170c01648b58aa612e427082d305ae44cc8ba801505420a8c092905321da227c17a88b51bf6163c2db916c916b38bc1b091df198600b2452c0f9020601c42a984b909c2469c16b9133114a008401280271f9a07ec75f85c3217d22961699175002a02b4092829d0292051402783651dfa163c6fd46a3802a02b409281cb87863cfa081c0710aa644cc08181a104aa438c86d84e909c608bc02185d1097612e402686031b5e40140018349234646a2081c603020506ce25b889e820701c42a981030dc644cc0d980f90662072c75c91da839701c42a98103036644cc37181cb096e1a8a35bc2910d6d1a8e07c83310b7e00548be80b5082e429c05186a3180a113c69d861f1c251a8e67e86a3113f17bc0df8c968d47247c83f90c31a9d196635186588edb020402c43319ffa3f320e5c0710aa6040c0d980f903963ff489986e30b7e00548be80b5082e0cc467e891f122a2d1473c46e389760b5427043319f66096469d41cb80e2154c0818c0501762bac08180710aa6301467e85f31f9a44cc0e584dd0661072e08180710aa6301405d91c7036628c47e6913309c6175405d83df19fa0bd42df81cb18b207f4658814a839709641288d50836701c40818553226612e427084e305aa06cc1dc81cb0dc60fdc7fe8ff11e420d0c77983db19da049c24780dd01511b8e1dc8eb9230e3edc1a48f0d068622920e5c10300e206cc75c85530972138416a84e322663f34602917d0692005405d8cfd07ee33b409383431d3e123c0a1806300b106ce2a984b909c20b542719133116a259402183490042009403981fb08c216e46fd410380e2154c70681032262436c25b892b1c5a180c16c82af001a2b4c66b8f95036611b423381232342123c0f085930a3506ce0d9848908923e946008979154906ce22481ed03c2227c28d41038c0601c42a98e0d226606cc0e580f90dc6316453681031ffa25443b6915d11b125468928e0d224646842f880db23ba104425d88ed855e138246cc10300e2154c0e586e318b203e42068a6d224a44cc0d98e0d0eda468446c84e10ba212ec61e80ad198225444bf85a323a1236607c82c319ae0b64157919712fe23b446c497fa32e01d40dd82a703f604240a3495180c605b48a948ed83c6042407f827b1bbe051a46cc0f9232e02ac600880b07a600b431f83910cb6126c48a476d8be2440406d8d03127e059c0a3410380e2154c0e586e3224a38343b691232342072c03885530dc63834892840d1f4a1db489184711f9a3164536913312fe3ac425d84e1196617640818065237617142bf85fb123e1ab432f849920fd040e2ce810309b11b8e0388553039603e412c825100b223644a88ffd19ae0b640068989018a23b4371498980e2154c0d981cb01f2096412888d91ffa254416c800d081a07b44c488ed80e2154c46c8251039603e470681b304b23ff44a88cd722663c8416c800d055e23b420681ed14a611b42338d690059294e24485b90b860e3a4c4c07b19c2035c08c496b9d0e2752476c4d90be2437c2088d0301b6038c47648d980e2154c1288259039638348998fcd0eda236427084bb12d629a48e248d999ae0b64790800d196613642f9440d89d2138c25d82d8839706cc03885531c1a12e44c484e109c638b466b8ad305b237ec2bd800d055e163c2c888d922ba2d4c6b691a11f7a32cc0e580c514a62064718840d1932039c56a814310123fbe14a8bec94a700b469b8d7b14a5072e67081cb023209e40fd48d9801a23641f68d6d98f207ec0e58c058f8e45320e5c02f00b20e9c0e548d983da227e2dd802c836701c42a98e0d2266114422488d901f2227c62c8d6d0082301427484e10ba212ec4bf8ffd036630f2602c44905b212ec1f68c049cf3353c48a4c0580e2154c16c88d9113e112465983f522461db244fc8d901f2112403885532266094444f84e112a212ec4bfcfcd23ba1db24b5ce79146229a4660489f80e2094446c80f90892154c706913319ae2b4c16c8f2109760abc27181e1113e32cc1fa84670edb25e43b6896a92f342a4144898112fe45cc4bc48d9889211440388553097226242708e2d15a60b646fd857b001a163c2c88b5311b20fb463c48d999c207ec602802f00b2236403d4fb398b2052c81580651a751b0e21c843f0d85254627484e103c2254279ac27b03c2138c75ac5d104fd399e25e81971b7f) (ReplayFast.packedGroup 6 0x2b0a687c2490b3d342600682da9a07056c14a8dba999f0ad416d4cc381260ea265dc06300ee0ea2658c0a501d932560ae81309797004416d4bbd977a15845e54c9389c206aa24ac495172908fe0c4823f038d2b860518ae098df02240bd40eb81d6318e0318d3685f30e0c15b82f898b3079c01a4c3d8a5a13da4b0c4b712c12f966bd81f497ab02740744b6f81b604625a9c0bd04d92d160e181a695a70054057826894db1304176851c94a70ec420e90130799252e8e68d1c8f7b068c8998c9f09c609ac15a80af00290afe2ea846908da0afc89f47b992961ef421787b8929710f421b894a9463462c5b74989872a0b244bfc5a91dc6133a4bcc539059610cc26b8c8b18f525ae25f851892cb19a43554323864617e24b0c54f09c525461a28466927f3fe469e8fc6914b31e40fb4563a0de158a3bcc0bb19fa46aa3a0c211040a03e239ac13f02651c46021823f00f5063610c8215031a15d235ec4b90aed1aee397817d004a008c14482810e21026e25f8dd6802f01fc00b809a82fb18743bc872f08461c7c35e817d0c3a1de4397843d085e105c001913d01823c7c35d46bd8ef21cbc2e987350c3a10f421184170e8233ec35e47358c3a1de4397843d085e17c4144873519fa1ae23bcc72f0ef218747e585f108ee1c7a3bcc2890e2217bc39585331d111d5e19585748e6f0c0461f46c188ee1af230ec61d0eae1b0439b85f11e711dce2388e888edf15fc6954725804a008c379c5d105011b0614487788c3b229420b87790c3a1bcc49f86c105161cdc3928f3904ce348c2f781910ede25843b9493f8e4a229449f810b04d124fe45283e500460084495c111017a1122452c779114a0a4436048a58046008408c81171e921c923f5ceab0bf11d9633286751cb62a0c0c881ff04511c1e2f78f388d172ba4273461d851e1de230dc2690355184e2f18e5884631544118460b80a60dba0a9c09d02a501760098e8c8037006c02e401d89de3a7430d801c8b5b125c72785fe89db09540cf81fc8663335c06141b583423d8208fc60b2191040e14887ea81bb111c1ef40c588ea3422038c07500ee167a01ec0711a4601c4081803d00a606847f9403d8c0601c408185532266229401e82d70dc613842ea83e1016a029c1988014814f00fc022836e807b2294198803d00e2040c45285532266029c89884e10baa174425d80c501ba047c0da801519da42ec2478161180a343c13f41b580820114236411f88a23ac47af801501c2301206ec103014e44c4038855309c212ec06288a5097200f42288fd3009e35ec06e915d01bf3dac58c8fdb1665037689984e1097612e47e9803f002a03142e885d509d2114430e81b502723d7c65d859d1fa2037c3188368818b38f46d68368814f00f422880710206154c89982d3018a029c2ea84b709ba037408f8ced024e22542368e2f066a04e424781571e8104e60708f5e823f17442ea80c508a204e48ae848905ea047c6368c5307ee0c1464c8c64855b377c13f40dd81ba01941288d3703f904e630e80dd01e303842088895081d03760e78c9304b207da053c0710aa644cc081803d05a6031422880a7078e33b4093846d06c20cd46028ef301ba123c17a80631a6e00b2053c0710aa644cc081803d05a6031460280dd20a6457405340dd913e17bc0df80d181c20a02053c8a500e2154c8998103007a114427180a701a20b4c0628c0501e2027406e914881e30b4c2288c0520a60bd424485530272187c69b802d073a23041fb82ad101209d488f80f087ef31b4629830d166104e62448c050aa63cd4600811f90120a4455240d18aa646fc1fb8e2f06c238f40168d370112051a053c8a500e2154c8998103007a0b4c06280a3023e138c0048451014e301444f82f501a209ec30f8ddf04a23f42068c61303761a2c01640a7814e028c08f8451127e17c460240c5802a0314020803f00be01a42d6403d820601c42a9803d05ae450a01ec8a5066201c40818553226600f427085d5097604e406880151982072e020804500d235cc59e413980e2154c01e84e10976175489888a5226604e40818fd3007e0054056892b039602a406980d505ea122422482a5049641fc8618c4118da0bfc62941cb815a01c42a984e109763f4c08f80a3027a072c2248114839712ec2e885d5226225441b4839d1b5a12340da403d80e2040c2a9913305a600f42ea81cb01a23c848e240d1815a33b409380a908da03540688335091d072e01e810305a622940e5800900d201ac03690ad055212340da844922ba01a4036848d184e1d9438341cb807a13742ea810305a60b0c45280710aa637b4056892b039602a406980d5089213b20e5c5d10146072c08e893d215241fc1ba909892a3333c65d8414925702b42e885d5082e457406a893f023e02a246cc0d30501072e140827f0376377a01ec103114a01c42a9803d007e01141b6806900820114862803f00123ffc8cb81470b86330c0fd8fa500da01a42468c010eca072c0df8f7b0e41072e7e0873c807b01c4081855322660b4c00a80ad12ca01c4081855322660b4c00a80ad09c6229401e81cb0892457427680d312a2045c0f1828089db12241528fc104972a9461341cb802a02b40e5423184a216542e2403d80e2040c2a9913305a6005405684e3114a04e410d83510b4a028c495844922ba)))) (q (q (ReplayFast.packedGroup 6 0x17c479c824902c6051c15481291f620ffc3018d8a87ff09240b18147055204a47d88fc5071a124414a812500822c5425f858d0af634f435f83711e42070c2f88249071a0a0420288f707fe13e269ec2e71ce60d1a58ac24902c6051c15481291f620e343018d0e826f12e48d5914b1dee061411191a8826304c409b815d08cd0d5658b835516292dc659c8b70919b34f475188cc9323264416e52019b620bc28ffc00f01851c9e0328726a3fb003c0098ded05b93a8e1638ea2a3f702cc3d34d3d85963a8a623cc471a7a3c126fec0a11bf90df624084ad06fa104a5a0c09f02650d5e5a08357173d47e604f8151026547de04180569f530f1c1e28c909ca341fc4ed458b8af608b41c3858a957f3ea4561853f0a662afa561cfa91ca22b0a498c47f126139462658fa91ca142c68d9853f216147d600982150436090c7c751f3801e06a28f8c20d045947be1cb85a8a3db0edc1dd889e8ae7393c73c8ca10ae5419606b9064a3d7163404d4d938b22364a8f4c2cd099d479e70980e10029477e26082ed0a2d476e1c884ac9d2b00440604aa1808a0e1474a4a81950211dc5504aa3950a2a8a55bc475156d47660088346a3af174c13f51d580ea07228e8ca6f06262c824bfc525096225fa667cdfb199e15d28e6c9e50a5a27aa8a9c02522a5472e1db8c44a38b110c70551bf8b0214bc2d44143824a0a741118142941f0b0c195860a9403107486548bb815a3982149c5ef051246fc68387e5052622ec6918a0f0a7e0a242f791bf0bda280413480bf13f602ac52951bf8bde41fa8d9c53f09ad46c60b1848ea35f08342bd51ad9dee0b4400a84c7042646ae19e857aa3531894032808719ca085a8d1c01518fa46028d0c36906de467e04386248c930544134809f0c91467655285faa32f174413e51938342258274bc2491d2d1cd61b28b2c88ab027c39a43e788aa0f9a2ddc23d0b76097a8b9c59b0b420e1c2bd516d86ca01628a9c18321e5453668f81c8a29712e42734d438126350a1a7c469069d09ce28685150bad028e05182730531144628585109a8708f46a151498b760eaa311c6230439446e03b80630755029601285d71966029463e83c896b707ac5ad4c5981163162735c4bf1ce12d6e2838e6b05e52bce1c6859e95e3060c0f181c88113022401a445f870a117a30bc617082913e627e84f895af01340a54a6f94de2c641838c3a94df0bec1808b2a94d729bc3ffc433087e10e43ff4a33818609a240fc291103d1f2e3e58291134d25ae2fe85db1465167621b843d14d50fbe1fc83ee839b16740e648e591ca2bb40798b5a91cb03ec56b459d8b3a07f23c2c0e30be2103a3c0c0db08911da688d822c8e9f2a5c2a088e4891b04b414c41dd8b1a25aa0edc16b0959075624681cb00f5074e0e981d503b62bc20eac1d303ba075457946fb860e0bec58e46e7862231320dac1b5053e469c14786e6836b1bec69186fb036a00f43b488368e770edc89746fb853e14fc37d470b817e3aa237dd1a70e7506d63c081b50e9e1c2a0dac29f0a46152c29985450df606d43c246d78dae1d6605c8ea88e8f068c4b047438e86107421787588e871d0c21187468f030a7c29f85450f011da612a8768a2870ec420e83cc8e9f151414f46d7a34e1b5a364c6c9086e1d3a3a5c6c5086e1d2a89fc2d7014d446e005911b035544f6758912581ce09fa88dc255035925be196896f08ad072e03681ca9e5701140218f2a9efb06fc0fd4ecb9b2e15e25dbc523061a3df23c1c2610455076e0ed81dd176d1dd601f804304551da601f80431d951cfe3c287750f061da488d873e853f010c0209123053e1cf2891c06b00d2469c1545111808a010c2bd5107837e09542a881f6a20b067c33b4ae985ae2ba470250ff8a7e177c87650ef80220f1464ac46d192a119a876d0b11e093aae29f8eaaa18b088411d829d02b601ea776c37106da0b0c1958eeca17f42a4856c209052d42a600a812f0531426e19a847d08cd425625c8011041a375c6ba829d070e04bc1a3506f808601146ba5063841a3e2c1169057810a015a82ac4bd033638124c4c53b1311290e5218266a083148465e8574a05f19e4088502b83d60442811c2cd1e0918461c38cca80971844025501f9916134a809c5210aa940461b38056a00b09440dd81fa9fff0ddc14c4ffd810a052a22dc32d08b537462ae8dd09fe712fc2bb4a43841a084c0d445eb8bd6290a7edc253045d3f2e026822e88bf0af422f834e9f6709f4140815f12263c340734f9788da3e5c2334f9f9c4a3fb27cac20905393d260d28f609e8306842714f3f86262fc2622c2d707b92f0619e8fbc97770b1c29f8f9e960b05746224a678a5e299a0e9cb051782074c5dd4887877204bc4434f35876e3c7e2f880db08213c5e23a8f5487d717941f585fe9d83111c1f14df1876e37c233ec3b309660b34267832d0cf93aae87c8433216133c666c83b119e13a761da8ec09d1b036c08b4e87a20e0a7273cc4bf21dd0d8e1b18e309cb3027c05084689c9f16346e54dad8f320a243cb4d9d8ba609f23a2c5ed0e8a29b400a4d8783c6060c1398245038d0bde1be82f69adb154c6ea4d51837e07da6a7c2c9099d23de2cf8d870b4114d669d85351a9e23ec29688f69a9f149c29c89008a6b14d42a08547157d34ee69d88fd0a76241a69dc5490a86) (q (ReplayFast.packedGroup 6 0x32da296c837109e083485b884f106e17f46eb852d0ada0834872452d8b32164429688608bfb15b441b884f041a12fc14b90b70556092468b456d906e213c10686d30da242e414b82a10ada3e2c8f8808500f60e1c25f852d10c2364c9188578870f46bc1c38dd68adb213c41b820d052e0a8485c86d10ada46bc6eb838710c639fc2fe886122e60a3c72e882f0342216a2fec837109e083436986d11abe489402890bd23b240ca2b6c191109e20dc10684b9097e216c42e85e30ada15e42bf85fd0d4e199472d852710c515b625f856d1a2f217443185dd0a5a218441b884f041a1b4c36885790d7a375c42d85d5098a149c6ff90b7023a0a2442692310322396c33186570f2a0a3c6408699105e345c2fc8de308e2105c097910110ae3d5c42a52319f16357c19b90628d031a0483d452d90ba14b442e858510ba48be2d5868199d21a02296c52d10c539764278837013615fc43185390bb639728ecc2531f16018402f83451bc604bc6ff50bd80ce018c8ec90bc9c9306844b084b91c9148b6353906aa45700bc0b98094a4531f6c4f75227898e082c2bb5225841a08aa7dcc19f04d92d6e0f58b5b0a0e004c01a806503913cd60218fb8987311e44dd4bc5a10a2f148b4488f807637722a0c541106a149c41945418a5615044474be198922f842b08c38996b3cd465a41c7806a01940e34947884e10cc4a3440f877e103a4fcc96d12ea24fc4b847e393f248943f7841d0fc5489620f8437141127e63f089f9085627f2911ce41054948862eb8269014243ca8fcc2690bae0f646c651f7830606ac012804304d243cc05b8d8ca3d30eec1de86a51b9d435616690d523d1477e312836c9fa7014c7e951cd870e11826a7c5290962353a6dfc20b098e36fa8a4c20b031d443e62285d51c0943be10584c7031d429620b8114a143178c23a85fe9a6734cc3494397872e16ba84bc3b7238a110c4ef9091055e0f72808c387068d1e1624187849feb00440634fdd8baa3f2607080a89d3717c474d4f9f8f92265a79ac8951ebd3ade2cc8dca9d371044723d1d7048a1f626f1c1930029371666b80c680ff01fc75b4d338c7e3af2674cc811d35169e5c685a717211e563ca829110c5333655c8701157508066de847b077e391c6e2820098c7068489a47db85221f6a62dc7d513c5313621c8980864715141914a598bc629621f4c41b07d130be2f2910e8df70c1437d4a6f867243ba534c00f14d10016265800494db024c8a449ed8bda477a2ddc0930b7527ae07f8ccc93bf110c79a47fd8bda29b2388c0250e2113660a091f6827704ec8fc415982b234ca043c08720210176006805c846b0efc26c401d846a007235bc6b70e6110d63fe843493af14fc7fa49cd88ca425a4e0ccbd19d20db24d9d09913a1264e0088c6301c9261e158836505b522b614a806300ca378c850809f15ad1f662e982808e131c24537830b06060bf458b47098e121f6418b830f163d1f66617831d16251c266268c308cb302d43d345f78962149c20e8fc88a8f0b342178f9e8a1302f48e2443d8872451432d865d0cca1a548528efe875b151c4eb89ed18b610f423b89c108ea27341448987077e0eb48e689eb08ce00ec14887d91e0614fc2a589df115a00f428490fa887b27b41d685f70a8e275c24c865913d90eb64f6854713ae10f44e0842308ee0eb221ec54713ae27b421e8c5b075a11d44c989cc887b27b462d854713ae10bc21e89b30fb237c47ee43ad93da151c4eb83ad1d9d115e24b870908ad484e0698110a3a33bec76851cd8b4a151c30250cfa19e3772866c3910b5d3c0623b85ac8a130efc2f88e471b8a385478085091ce13a1623a85ac9327217c74289929f93424c66c4c5b88e2176c2a389d713da10e448d8c5b1f9247342a389d704aa3a242d683910b8a0e3451f90cca39b148c2a389d713da10e474450598386063a62dc9eb0a8e275c66f89ec93cb0ed4688454793da122e82c848b1366180c4f5921308e2151c4e090250512261c87889e5239a16148e84547891626cc20e921308e2180c62d8e888917151c1448987204a111c9098481076e43c42458f348a8f270448d86030a8e484c23884271d11122e24583dca43b02ec08d5219888e33ea2a3c9eb0a8e22b44f591cd0a724862909d02513da180c62d922113be0a44144921d0fb2261c4f290f113821f644f685db0c0627ac2138c7b1d121a4c23c863f139a217c80a9212a443246c8c989e5243b180c4f589ed243a270490fc427210548764f68289130e0a443ec860313d637c44d9921b8866420a90cd19313bd485e17a8c54a42b11142095093a126133a909cee5136547462198c82a35312c429484f0977710cc5dd4c4da3a23132564d1a918f20a5a563d213158e161c56452138b061614562521186720b4c1b7514987024522907c5ed0821296625a858709e50d0e26c834314b128fe0d090db1baa28fc871520d8aa63d02905c33d1f2e0f1c061495f8b06257c78242438af615d412185a09f773eec2d4497f8b0a25fa904c3db1321481e6ac80c6a313104404e9188a40b084c0c752038252453a8a6c27f050209148a651a9848a073a79cc15b05553a8e4a582669b17358c1334d3d895e171c7698576962b106486548f7858643fa343cd790af51806343860087ff09240b18147071a3f1415481290922) (ReplayFast.packedGroup 6 0x1c0108291051e1abc6f386b08043009c01180210d9a1d843c3842905ca2c840798b76800f099c6838cf90dc21c1c01180250fb21c94785828f004e001c36786d90dbe1b6c0d1843305ca0b7436e82cb18610186011802100e6018408c407380e60a2414886b880e71ce414386cc80c301840b7806f05121b52037c17d0e720a1437e8de70e1901860be8023004201cc7a5806f00c2008c010817b11ca1b3414486b880e71874039806f00c2009c012802300421f643928f0b0e0e1a247a2848f02f6239479d86c118a505f60be86bb0042008c39782910d6a04640b786d0891732043018ff90f1905f601180251f9a1c9488482810be2122c0be46e78762105c1e6448b882e1cbc395871f052214cc68c86b51a563a2434984470afe161c23c863f0e36122c39190c91ea61c52344c06f00c2008c0108d0702f224ac08c462d8b0216a2314cf530baa37da313c41d19b1186e2588525099d16261e3857184260a7229bc5710a6e150c560457191fa14a4481437586ea2cbc39b8c5089eb2b1c616445983ca404a1fdc2c921610dd67c886fb16490dce1ce83a303a90c9e16b8aea864b30b460f856117bd0bbe890905a846712f40c184e2800700440018269198e099a024c22f0091076e22281da839f43644d341c780823fda04bd0c31872271a01ccd3b0a7e3e842a588fa80530abc0108029012e00e40df81c3006a00dc02f80d3002900e600d8b5b055e00a404b8039038e03ac17880ff020e01dc65883de838f31640148097055e2d6c00d802105de0fec11981c71a6e018c3444097855e41cc1798409080201e40338d3701b6347c0e74029855e2d6c00d80210052316404b832520e60bcc7bb806d00f2073c8fe8443238a04241be8604864b025c62c82af16b6006c0108039046601b40338035037231f41394233855e00e428a82f1076e110c0e380bd0162347c00a8043007e089c3814097855e008401b8d3700be019c17981b9012d071e7058038812f0abc17982f10a1a331482d40399ec20b72014c0391a6e008401c8035036e0abc0df8f2d001241cc0f38897095e0f0c5ad8f7705e622547d582c305c6006c0d88029220237c420b810d088a36346d7826b0152375478e811d012e071c11986290c5a18fc34c89b11f0a2ab41e585c918f508ce19383250a8a0e6455c41c794ea2aac55b8458812f025c0e385330bba0c9c27b86070c4d071e55e8a7d06ea2ac204bc0970a5e0c9c31486270c7e181c27a84f70b0217241e58a7a812f1774842910d187900e6157802100be019c17982f10386143444b401b8042060c0f18035038e00dc02f806500ce2bc400d8b5b0a1a00e4157889705e100e62f7805f00422cec6d88ad28037060c0f181c7006a019457885ef006e0234031805f195219e4010801b0a16025c1198d0716e2225c2eb8c7f00720534134922116f204341b5837287cf0bfc37343799886315417d8c6686e70f9c5b3403983c608cc01c8036846700840c181e3038e00d402f806515e2006c2858ca9011a140459d85710bde069c33c8233244a2dc46d78a0b06d908ce0f18ca9006a02340328af1003614040448b8d006a018c0328ca9011208cc1548b9884670c145c5414f98a631941828c6c812f060c0f181c7006a0194578801b0a16022420b85ef011a017c0108b71112e175c63e915d00fb0534256403981fe09a200dc18303c6071c01a806515e217bc01b808d00be02240108d1709f62d8400d803906060bf45ce403983c600d404680891742006c0f18183038e00dc01a806515e217bc010805f1a2e13ec5b08089061e2e6a00dc1e3006e32a41bc801b021a2fda00dc37903c619e40448b3f0c360de42c4823303c600d40328af1004200dc02f8183038e345c27d85ef01de09bc03e808900722d545d2809706e6006c0a78b651745186e1bc81e3006a02346548bf486f3078c01a806515e2008401b805f0306071c68b8679195202342f784fb16c2186c5a181e3006a01945788021006e017c0c181c71a2e0224654807d011a09bc2f784fb04662d842c4861b16c603bc01c8b57175a025c1bc801b029e2ea45b2cb71112e05325b1c10d17fd2d860c184df23f206aa30dc1e3011232a417d8b888b1300840f1803500ca2bc401b805f0306071c68b808d19522d8c2c48b6516ce043430d84df05f62d825b1cca903c600dc5b1810717ed16260f1803719522e1a119c1e3195202245c581e3195202245c8802103c600d40328af1006e017c0c181c71a2e08cc2f7808d1952162418182fd17de137c8fb458983c632a40448b8f03c600d402f8183004201945788037038e345c27d85ef0bae2dc404680670cf2043430d826909be0dc417385750b1240925c3cd87020e2faa119c1e3195202245c88233170d2e060208c8716e22d021f3cbf717e230045fd8bff17020d4c1f34ba79ebe225a1abc357174d282663e83e0912f0fb444b48b7916e0a2414288e8916f22dc1478a0896f3011415e8ad296e3175c1e3c3c7078a005245ecb71142e0a3c45e4b7185120a1447e483190620a141478870906320c41448834967706ac25b8c92857b0af47394b3996722dc459d835916f1238620e842f11c139760aa81789a2f17bc0c18fa30a2e06ac2608ad2905f160c615403181fe027401880e68bfb0284063459189723adc121456d87b2))) (q (ReplayFast.packedGroup 6 0x14fc0b089dd103e341c445446f878e11ba54fcae104f52a265448a9e890f0efc243418d831a15e273acc9b023137f601a81109bdb0ee47cb4d938e1a175a131c06304c536463868e709af3388c3534cc7820a0a02662c8d30846235265cc80b1ea92b561048228915332dc56a88088b270a84151807a85070a0c151859285070a0c57082988b270a04288c0e7013a09a20b0c8a902c233e46c9450b8baa130468f83de82c335e428585ef198a37f42c985112362123c0b0827e8a2332e42858d79115237f466285ef0b2648046c98ded0a22070c2248cc7036a254465983c51b22314c17f8c409bdb06d429184a7098637b26fec8a91b2617bc2918dfd038639d42608db10a2d39d60da89509bfb17bc0da85230a3614646d884c312a137b626089509bcb1c346f1c3df07ba0b4459f4dbb898636ea6edc48f02ba11b232cc5d50cb20f7a6ddc5d509822cfc1ef4d918a9614fc53f88f09b0f0f1c23345139b1a0da2285c50b1b76364c4ef85131d7d142e65c8d791b2236ec6c38e031d7e3ec42858ef29b2732e46c34d919af232e40da88a91b7636440e1851321be0f046c94dbb8a4627b44548cb9036a36440e18d9392a2361a6c8ccb91d7e361a454ccb9051e14fc4544d87851e0a4429f87a89af3180c6624d738baa143420a4d698d5e09a2663c54b0a7e10cc46b4cb9997243c46634d618882357e16d8da89a87175420084a68f9f1f3c3e6842b13511f3e20e84370f9d32e665c8cc7998e14fc3ea4aab81762aaa69dc3b90d4132e60df85ef11b206d42918cb89a4b05bc90e4cc58a7e3312556c1731559347e05b80149a2f11e41da828101960faa685c0b51411339e0c88e3699c30f1c5694cc784ce379c0da85230bde06fc140867f0d961e9c6d884a6998b15140da852300722afc2f781bf0522208475f828101a632e63d384a71b62227a658c0d3002932ae4898a86994b06dc0ca81f88e3709a438d8266873f0e7c1aec1e906ba3d42649caef225d32463528c8b87821f42643c26719a609a463ec09f018531a638686b498b30cec8d04c55868a46ba61ecdff024a1c1a61ccb5507bd00860108fb6983f04a46fc86bb02c639025fdc4411b51103e23d840e97eb0d142ba4bdf80a6051a5c5c23f1e6d2b3e5c58053159d2f3e0b7814502b204525d6c5970b3201ea5d4c6630c422a0a5d3c0b7174b0edc3e84ba387c209ac1de83bb033200525d0c24d04a601ea5cec065195505d6033807702e92b3e71583df077a1ae2566c6cf0af905f659c80f302fa2b3c1a9835915991ae635c814897373c241f14b91966603cc5bf4b8f84c2089a5c6c05302920494754826b03322aaa5c5c3e31e120f7a5c4d0cd1ea12e1e8968ddc970308a4116808504c12de60fc8d9103ed2dde2ea91ec96e3056c7f04589a3fe09aa003c0070b1128260038a0896cf001c79a4b65800e2e9a1b9c00706e52d8e0038b8096c3001c5b843c7800e0f1a44bc007112d0bbe00382ee96b7001c84b4b57800e342a5aac00723d12d0e0038de2967f001c8484659800e19621a1c00706852cee00390fc8d0f001c3434b25800e3ea2550c00715412c8600391fc95e3001c8f34aef800e37f23d3c0070f4d1f4600387d095d7001c8fd4ad3800e43d2565c0071b25033e00380ce9583001c8794ab7800e350a556c0071d2d2aae00391a294eb001c8624a67800e42fa522c0072151282e0038de483ab001c0ea49c7800e416a3a2c0070e891ef600387bc92a3001c5694933800e4772495c00722e91a8e00386a291f7001c6704235800e08d23c6c00719cd0d2600383488f0f001c790477d800e47023bbc00718d11d8600387768ebf001c8be46bf800e1afa3adc0071a491a9600386a48ea7001c6f6474d800e3fc23a4c0071df91ce60038d6080bb001c02e4737800e39d2397c0071d311cae0038d5e8e4b001c6ed4723800e32e238fc0071ad118c600386308e37001c6524715800e324203dc00700f5005600380148e1b001c63e47078d9e375a37eccbd0a411bee6dd846a8ddf14e416686ef0dd51bde05c8e608a8f0b342a386ef8b8e172476b84ce8dd73d6c7f646e780a608b2370c3b11e0d1b7e0038e07025e0cf414a86868dbb001c8d646db871a35ca010c0211c551b6600381290b1237ba36ac007078e254400a46d18bae1b3e0038d788d9b02bc365c00720311b1e00381950d4a13145b846c1809a489235dc0071c4e37bc10483c68d7347840a546b585a20f72358c29502691abe0038932838f001c029822d1c6e093c12b8e610292071c1ce81e9066e0e1419a8689148a09ac01d4689801e08248f0461d811e08dc130448b98f615147ba4355813a039a0bec355159505ee1808bce80e712d4533406f81e62bba030c4b121c1009e0668b38804b0b2c25890932029008e645851e8043127c79e400782fa001c03980210512341c36a402180de001e003817d004a008c3ec87251e1609a40108027089a02fc370402782fa001c01087070f0e008c01287d90e4a3c2c3b08269015633e434487530dce122c31e402184d202ac1338023004a1c1c3ec87251e16105c148828f004233e401386f70ebe1d340d1877d14a5009e68c86930cca18fc01386ef22861baa013c191034625a43ad91430e91008620b844f0d8e420c30186ca800f05f4012802300c21f643928f0b0e0e) (q (ReplayFast.packedGroup 6 0x3c2e78380490a8a3f625c1cb831c953c1e72580490a463c1c8c98f4911353c1e72590db1e0e068c01e8f09809220c2783ce4b1d8700f441b4e978a7e15148434a5b884e10cc52d4e4b9c9614fc14480491251397612a822f1af607f2725ce4b0a7e01246f388bc9cb3099c1348195015e324e3d38c92900310fc21988009c9714fc02490008a331e9c28c4d598306072269cc76d029534a6033825e9a2708f40fd4cc584a600bc0fe42399d4e08e265ad11f01852d1647d814a93cf036c90a456b878602920b0d219227101262a28161009215ac5a289e691db12dc0df88ed1e652d162b581610a4617bc0df8f33096e2d14476c8ed113d2d162a281610ad601245a289e78a66348c4f34c9b855e2d925a2c523096e06fc3fe9053168930060cb8014968b06d42919133002925ae386896a8ad701242b588e0920303fc3ec4239839208e411448e18a9615142998900915f2384662456b8a4605842b580491e9222ba2b5cb451936058425b85ef036a099c0ce8b611ede15ac659856d04d12d1664d8161096e17bc2918c011a522d1464b4c9b82c2326c25b81b5193b1d841334c9b980205842f7852319362d147994c9b980235640b084b70bde06d42b58e7122a610043ec456b82c212dc2b54c0182c22e0e25b8ec296fb12dc6c84b4b9cde40ea024c6030091298e68f8e1c92d72cfc06e4967959617123d5c0870f55005e4728809002d1f3614887cc802f2d2c5988b7d002e2e0a4accea7236a15da3dec0e122991eae02b808522c51e4606b82a304f517f66d3827a86ef0a3c3c840f1a23e045a02ac62500aa458a052c5f101e101260b085fd014a0ddc0248cf9014a4662113c8191a2503de04385c4809302941bb8161036a089c0698a0b044e058405280490f5600f43de826902c2148c01e80a5009238343d5822701b603dc7ce8d8917d6148c270907301ee2c342e18f648f7b036c0b0852309c241cc27180d701ee38346e287bd19523b5a3dec9590235089e0b080a50092148c3d580f7007a06d40f184e109c60b0c8168cd701120b64055894b055e1ef413d8967006a32a464d82630b8a15fc31986d5044d259e08c815512b305e4048802c8f7b072400d8b9d02311eae2918e9708911c560da85231416138a024c161009217f601e80a50e2a068c2fe4753836a148c0c3471584ce0584052803d0bfb14cc42e4049809202941bbc2910467152c29987aa83c717441194187802a282c7bf408189d20b4c3a9404982c200f40da8523030e298c2248cb505a60204899801501a601242fe8117022a00bc0f183770fb202a22fec161030e298c2248081009232d416981b50a4644cc00a80d30f7a029483982c322ba00f405585fd1fc61c540178ca903c609ec4ac85c50afe1c8c234822692b3058465a82d3036a148c0409133002a034c024871503c609ec654803d14c61ef47f185fd030e11248ae8361073a11b48d8809718011c560b08cb514c6148c0c38449014a41cc016808102c2061c5318449196a0b4c0da8523226600540698119014a41cc01e87bd1fc617f48ae8361094611b4291809707ed01260b08cb505a606d4291808122660054069818714c61124052803d09c6174475a88d90e2a00bc0f380491cba0452024c5231baa41cc1618a6322ba11240da80ab009217142bf87231cb2089e291814f12d6392c405404986ce0124113853312ce253c72689588e2b07f408c82591cb902060da8161196a0b4c052818720e6298c8ae8449007a148c64e84dd0102034c06b8715002a031c8478d39193600d465485c50c6646ac1e48ed79b122faa69cc449036a148c08d8b9d115200b2040c1b5193a022404080af0e2902060448a630a46481c7f181711a72046473a8035010232a400d85c500ca018c13d822b0c6608341544d39836a148c5ce81c904f605546d38179115237fc12b9162993b06d429184e30ea617542e88c9c8113045c044811484670a0413f823319ed32d60c3816114c611240da852309d213842e88cb518c6282c46c80d30376006c08c827f022e34e40aa8e9991520dc265ac0a502c2148c27085d10baa06d45058c9d81a64532531c1b50a460c9e37182d7064e138425e8b3e830f05840c388c18886472a0c3c161014a036c01e81b50a46061c17784e105a623048998c9d16c9230674c816085df12ec65a418782c202942f8803d036a148c0c382d31dae44cc75f80150376380c1e18c9d14c6058c4548f07071a230425c82ee9e0f06d429185c504b22cec12a838523bd327671e8c9d1eee096412a91de9daf05840528e998a463a5e68e82331d7d061e06d85f1014a05840da852309d213846cd85d50976061c75f827f037607847bb8a6302c622a42e2838d118122a61d1839d00f5061e0b0852309c213a40c38d1d014b05840da85230bde12dc74b8e9902c244c405281b50a46383466b8ad2814b3a5c0b0913121b612dc2f7803d036a148c16b82d30892457464b81c300362d842448f6f014a3b5c0bb88a9175d3bf6033807702f13b5e0b0913121b60b4c0da85ef0a4612dc74b8c970386005416b84490036447c5b080a5022d3a5e0b0913121b612dc2f781b50a463a5a74cc6e3192e070c6c84e979ede414c8a98d4305012ace29f8ab299df33bc8294e7f84aa3e2a40fc26323bd05862998160902b2054217880082c3) (ReplayFast.packedGroup 6 0x2dce0b68ad6914b229c8c981a106c7095487185531149044e222816f0172052c0a2876d02260d8c0ac826b00b201948a88b7286c711146de847b06c646522f5c4b50b0e17aa3b4c043007e1da41154f998fa2156a7aece51085e42aa770cee10e563f2c03d4f55807a18127a4c8530dd6214237bc16f0ded24ae05e8e1c886324ac21880149e8710cc21389a890fb109c43e4a5f884e297a3d5d1930aa61eaa798c6791b4a08ba788c55308193c2678489a9084626b2622d13f20aa1c346224da18b063b6a6b9c2d7188a09dc3864d258dc625aa63cc29d216e2d0256ac01304aa2d0c56a4be5893a119a5dbc62f21912e0e0b78e612432111c5cd4b5582de02ec22391788fc302e470e4797877236847cc410382060a24148879708661f823cbc28905221e5c8b287c694330b4c45c410382061e7a501cf5d09d127c60ce82668c3b38dc30e86e6924f2ba47028923816a282a218c12516e2488a141cf510f0e07a2081c28902062864144828304661f1c5aa8b8314062edc0d18ecf0d2618fc4f88e83086209ac05589231d7a249a5dbc2891706280c5db823313e340244f84bb7879e24a25c1c60316ab0a245018b3581f2248250ec39506bd24961cc862c8fdb16048f747bf8bda0edc2208b8285073d5411982890f8e0a0c2a585f90d3219a43df8a03143a24943f6829100e61fa250ec03d1071280e6f387c68f7f08cc3e382830a9617e434c86690d26199414487bf1406287484490f91251280e2a58a031d56422250ec19f1427095450e478d9dbe1e32503c70d04123cc23dfc7c7051228643df854b046617e434c86690d2619945aa80bf176e0f841ef82c3089e281c78286031405281e34c86691426180c5034a638b023b6a50ec229045e31e45f24a19852236b2508cedf0dc605c45314a03942a284450980731405281e50c8a1d140e12c459a4d059e2220da177c4b705dd30f68d38c3c971b02fc5c64b21888e34924ebc5d11ae51aee59e86ba8a8f10bc2a3453793ae14da21ec53f08791ac60058b2082b7056c35841db8906076a2b6c2b30ad9324611d8ca696ab1c2c5aa4a69802229a253ac3bb2301162e2c5857694cf00fc53a4343877e0d0a36eceb90db9291614d8a44913b109c87f4841930a27a2354c6a92385205614d8a6680e717a403947f38eee099a2b4c6e70ad2182a3dfc50b0f8d1aa621990ea8b1306442c4450b8a16379c3a3850b0d52379c7a48cf9128d1d1e683883a8d53379c285823304ce341c6918191108e210c2c4c5db224d142e1418de70b121aa420b850b107634147a1450b882e142c3ff46e19a3e382a354c5891bce08cc37080f91272459435446e19bce0a0c41d86e10fe516266f382830b121d1c741918e8e8f16246f382831076469c7bf918e8b13379c14182330b1220ec49c8e830d5324bc1338191034624d476291270cd6172435445899bce0a0c8d386e10b12099c669812519211b868d38f6304cd16266f388470506469c7bf823304ce06440d18843224e17242f0902121110a0e6f38283107616242f781bf04d209f414080b31139162614489208507379c141918b085745943c9842b10810a0e1418de70b121d1c3df80050dc11efe6f382830f260a2c41c45899bce0a0c7db85891a460f3c370c7bf051624a22c4c233108e1b8442181a30b1209ac40a80c28dc3132c4208f9b0dc220fa141c5ef037e0a0a7dbd1651f6d3f362c1848a9f6f379c3f9c28910711fc63f8841d086e1fca3f8c7f1085628a27d8c1bd049a07d27d5c0511fb53ea6117822d049a08727d0c24d03ed3e762eb8cb307b20b624f9c2cb13e53dfe1db8f7f1d913e462618f069eff02dc3e8450ba34e142a47bc42711ed3dd61618f049ecb469c5d3cba704d13ac675883bf0fa13d8e2f781bf050203848ad86a49eab0a240814f4b99f22e5a61cc70b017e30e27a4d1a71cb11f8e14487e29e8b0eec3654f3b8776347a788c0f912152bce2bf9042837306e47884567837a01c457985668b1306742c44f3981d22f541de83de8d9b1b341344f299b1e057c08c4f118412063a4bdc981085e25ea784c42f083a26ea725c5d30baa459a544c15b0ce529fe53f8a889a5f0a6414b81210e8201ea237c12d08dd2a2e0968b0508d52a06096846c940b00ec23541cd839a07ea2a5c5dd0a952546540847515152386024828905223c4240ac1a3229e027c135459d8b3a2052461c267032a35a245fc5c51a5e146a445c26711163ce4669488b96e6099a436c23b228d1d4e133826923e6030a119c23311863cec55f8d2311c108ce46182330a6614fc024803d1e51152e2ef85e1140908ce1198f3b036a148c72586e30a96068c8998d1f04d5152e299854b1186012445f42338a46230c11987531e763c240d1840c8ea714cc29f888a846721b47258f3b1a463cec46181b5051608cc133819d0ea600444a8486d8a66230c024886c9e530a245084749824a24ac0a4829d028a02a402684a91e521d2245fc289117d1eae12a8c6303421eac1174f3b8a66230c02489849e6b3b2474a8d5e8a171cec261850a8fdb0a243f64bb78346373a58fc1a30ced03de11280f696272edc7b18b1306222c7a799c443076e1ad459f91c49e4305742474f0b896e1cea783cd1f04d12e0e7648d5f05da4622461cf0b1e0e392c024854b0a8a2e0c0d182891185)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29b45ed8bd30dba20941ee82af06612f6e03a806304bd2f4e0998e408d1b37d4346829897a30a441438870979b2cbc55f8555054a05dc5cc4a7f891220246134a6f94de072c00a46498c92420408c486b853239a432481188eab17e434986650c7e135c1e9894c8e8721ac29c8a7e88331d0c3aa877b08321d8a5e3c21516352ef61a28c949723444444b4b8b898a2dd466085a096f70cec2bd4aa7870a15e24ebc70d196920960ca86c707ea1b523a2ce5308d1159e57787450bda2cbc2b389ec867f275c5954235890e0cfc11a46f9a24e396c412449389262a9a208cdb108211ba637486f50df22d443764b3584ce06646b4401d98d62dec5e98c61003a3142437c86f06212c762ae85551916230a30bc6190c2d2b9e2208bfb1966357a542ca8515cd2c5e2208bfb055e357a583cd95165d2bfe26285d50d9a1b3c22880a48a1b32d4434850c8817102c20a433186ea0cc40164afd85c20dd2205c10108150c766c191bb08250c5e5838afd062e0c745f74afd95fe0c3c57e4b07966a2c02437d03505b90fce1f990ce86630f6c19847af90de241221dc43b087e2222190c3ef06e90c560168d8106232c741888321062a0c6c58b40df81be3dac7b6897a86032c1c3d7830106263052583cc0d160e0c1c6054b2f897e2cae8228c8b0029118623082428e7712fc39d47ad8f5a1ec258ec311163a0c5c1878b2e963b2c7418e8c3e9617156c271431f901231b20a9cb9102a62ec210cc55d18720b820c7c219031d0c6602783aa86230c7c18c831106262cca18ccb2b0632319a584c58d1c9e2e2c73c48779272449c43b47af96120bec58547ad8f5a40243d74ae3972203ec07a8ae2903701141588f068ff312243fb880918c91fde3fc881b072a1fda5b4ccbd1d2637ea56ec809178d0cfe19f807a82fb0dac56e817d16d209c45de417d86d627dc0be87ee95bb2ce443d4adb84e2260e56d898315b92b7e415853b10452b7656f8adc978f122463647f987260e643fc4bbf972e23da5dcc04506761b3200ec27100392ede16e801114651ed613887b4976732f4639857c96471e1c2bd4acd87520e04067806d159929b61d28a6d1f1d2c6e8b9857693eb2c6c7c38b2293e727cc4fa4b8396ea328c8b984c519812dfe7168d7496eb15dc2bc80450d9d0c7e6218c3b063e2c625aacbbf1e8e2ee25a4c00914652cd679f8bfe9653088c14e4b278a1e36c258fcbc704e22daa589c27113e92a3674982c080df01bc5af4a5d94ba2a6c20d8a7a82f705ec5464afb98862ccc06f831305ee319a57cc27116fd2bde8d38b6095eb1dbc290498193022f84180892a95d32a8c28e4ab1843e4272554c503154736c4660920083af075c5ed4a8d95f22bd417d8af682f705ec1898307179905ee0bd8bd086eb2c4c1ba4a8581e62b6c4c1c31306022dd24c0cb2915f6158459b497b9ed62c9a495cc5d189615845f14929925214ec5498479155124a654e8479156124862c18fba91ef23dc21d8421101d23de40e8429151d21968d38269116e2192435ca8510d522de2608f9090df234419688ee8a931524297890290d72a3423c8aa290d332bc134450d8a1a0a02433c011018521961eb85d684db0324136484d8a4a12c486a47778be2111406d840e8cb3282c786465180b238c403e45698cca19d4782865120d9152e05d8b8287830ee43cb82b108d90d66093801486a71964786411386a60d645a440b9851202e443781038206341c7ef80b98512152c4268869109a219c2b481030172152c7008b1f02263abc133877700220f047cc9016909b0a244848289109a02e42a588670ad2040c222886502de229c8558fd90866464c2c1859b1765219e301856881730a2405c883910ce38042a540b990ce152c2b4810302de02e458f8145029639a481748678512213443290ab051225f41d8841d0bbe15a40818867046605bc4848e6101561faa433c865051208cc4be90ab200e177c20e8bb690cb152c2b482890206219c3f6ccfd16a9152e4328289020622dc2b481030a962194144886b0ad20a2408187ed022620e2435c86b11ed152e43282890206152c45bc7ed1251152e14488650a9615a40818233116e23de3f68838916f05bc05c8677028a064473490a5224d21ae37b80051241219643290ab2002176c7554865820633e48008289020615a4426844719fa02ec4be88f707c51a5689f8ae91c0a02c4505456985121a5408185690fdb341c6f388308d2b2cd441c45698d2a15a47ae88a71ca2341445291931fb2261484283991cfa46fa34ac6950512040c2b482d710ce341405d860b1ea2471c70f91408ad3394421c8695051208cc76886750cca260c68284b31e0a3b1416181910ad2213234ac8650512040c34a87ed10d3380441c47ed8fc22cd234ac86910ca0a241198d05130225ec4538f6923261fb44c286850d2a3c3a2a5c5df116e142c2a547ed914e22948c98fd90fda2612434c8650512040c119886719fa02ec59a8e1d1fc5219e41c892b109921967f682890466040c7f88cf910d22194435854710cd3fc60818d071fdb0a2442682331fda39447b490010a8e42aa7f6c289020608cc67e8fe392fa26047f0c4231fb711dc7444783807e017c0358782899f199431f84cf0b960f4215fc129057d3f2e20e86ea9f6f0ec46f04bc588662f127cdc2c31711) (ReplayFast.packedGroup 6 0x5f616482cb147905d64248843107a1bbc41f413b9056209c49f882281d719fc07440e58baa444438640c98d9e163484f4027957211dc54b401d819234dc031801d04da067c075401d803a032434f8d37011a009c033915100c6019402f808b04ce06540d181f100363c1c38680110d6a0f7c1ee82c310360abc15a8ac10bb2067c0c88603095a039409d8bd31b7a2fac0ba84fd061505d6214843f12b504ee74783170af6365c24880b911223bbc5618324804f009c136819f019234dc031802701d720ec1348c7d1c81039633f80e4804f032469b808d22a235ec031806500be022c34f801d088203ac09d826704d2390414b8de7032a068c0f8801b1a3e02dc1eb83db0266085c36e84c50c061b1c1a285f3058236e401380cd17921ed45b640cd82fa2b7a013c287004e05d459c85a71442033454e40278a7e15145248a15004e2a42143c29106ae05d614389f68277032469b8d7b011620ec0cf822e81930324134868d1bce04ec0ba80c3013e390414c815507e505d600e8603019209a405b91a704ce065400e813b0e1a0f745608d1f055e206c35a81a31bce127c0ba84ec89fb349c8588b1f0fcd13b616184ed19762f4c2508b8689db12b401684710a46155427e8dcb017220a44158823188e1fba24fc0c904ce469c0ca870d027609a468f86b50346379c05b83dd15820abc40d868d11ca05d60ba8727111635bc016855509fa372a09dc0c904d2099c0d181951bce469c00e813b0186113404f8cd31c822cbc301849580ea2f6c276413b9bce04ec3c9430b95be1fec4158395175504ee00e8603027645446d9830a8277032413381951bce007414c830b04d202dc8d38727093e04ec36a888a86170324134801d0d1a127413483db08820c2c2528a84861709a405b91a704ce065468f8de7056e36c46ee85f30a2a2f4c2818bdb03f5032639980c881f730745ee85611855032607d883b1f72067c06442f385e6185a0bec5450a7e208207dcde704d205f405b8f4507ba125469182db1afe0ad4158830b0e4e186410a857b01720a943cc80f381f62dac0798b0c81f703d407d8ad8861700740be80b71e8a0f7424a8d2305b60ac415782b51afe143c79c88e50c060a9418587bf0af63adc10a47bf81721e62287c0b702fa00741528bfb092a2c5c3df860306172afc2aa8b0f18320c2c614449585a21b2a0bec17d04d10c6e50584e682fb007422083db07ae02dc13381950d4a0c6c10d84a501722f5415287f7056e0aec2eb88910be6143c139850303f637640be431b816e099c3528195003a11041ed83d70d9e175c2f9831b07df175c15b850f04e62aa42be8e9103f50c6e25287f6803b00748d38732862f44b46f6401d862e007418d8c8706360fbc24a463394d62faa24aca6b054a05dc5ca43ef88a20c6e00e81770c0a0c6c134888b0d1a019469b83ef07e723943c943ef84d202dc445807517a6099c03286251a6e09443468195017205dc3fc83db159207ec2de844f06e20fcc5428798863709a405b860507de00740bb831b193218cc0ca86a50e1a1ad424a87e48c673264412449590320394472431b816e18141f782a5003a02e40bb8267032a1c343f2849511ca2e4c69b8ca903e217145cc863306360c146dc8c168fcb02e43fa4495854a05dc6cf849514690fbe1348267032a3c1c302801d02ee0fbc64c85bd0b86219415280b90fca1f12432c01101d20394645807503990fbe13381951e0e0044302801d07de34dc65481f10036171431988b71ace1ff457443ef87b61fdc15d83ef089d20962de85c303f91fe66b3886489db15540e6401d803a0c5e0cf831709da18123f2cb5901e62b92276c19f1426154427643179a6e35ec045822e803b0074228826704d2030c04f8869034605dc18b8e4100c634dc3f2431794d611440bb83168fef0a9418047e985e6368c71e807903190c5e152831719321f964728dac8877154473c84bf1c9e16348db433184b22faa18bc31710de07bc5f5431799522faa00ec267032a1c347838011098a007418b8d37195207c4046806322a217142c6883b17a6175c36a85f307ea2fac21d8792862f007413381951e0e18ec26280110e1a068c19885d7062e113c2f985511c9e163489682b7117e20645e943178c7613140ca8f65062e2b241a285750b621f7e2dc81fa8663099c0ca8f0700221c340bb87f7104a03a4198463b85a2316218bc26900222f4c26281951eca2b240d188190c760fbc157831103de0c5a31dc01117a6206458280630d1a05dc20983db098a0b0419587f902f6260c13887df0fd21f9431d87e6904b007413381951e0e13140bb8a6d10360cec02d8195098a29b415b833b00221c34597882500ca096410a8095039a16cc5ba4825854a2092536cd210ae9209626282c106020d041d347f9898a23941f783db05822a141a0833b074d007613381951e0e004400e883b0ff234dc03182630daa2f4a3fcc011098a1c343fc834515021b54247838d0ae91fe6008817717a6446c00880e9177e113c47286b50ff11fde0088bbc86630a945df844f11ca29fa00ec267032a3c1c008870d034607441f28bcd04d23d945648abf0aaa1a341988d371af60234032806300ce2f4c2d086dd068a20941ee82af003a2f443fb433184ce06540d18bcd04d23d943868f070aaa2b2400881fb1bb2)) (q (ReplayFast.packedGroup 6 0x68c8a54113803a341c1f3802d002639dc089819f16f1044e1f3801d005a45940098e7705720e2c1d2845114d60dd43b689931b72044a1f3c02d09fe155217fc045056e230a016c01d005a0bfc30285b10b6e0db48b28d0707cd0c1660b8c21060a30a21f3cd7b23790dfe053860b06f3230c262831da3ea2dea17fc01d1a0e007402288c30562459430282a508a229ac6078c1705f60bfc2d885b718450c3e233846d071a3c82175c06500ce16820bdc59b0d9e15bc0358b8a805b0074683802c81931db4087814a805b00740bd82a5005a03241754309898a29b2175d165007a0b8406f81bd99320c3a064d1650b66154c53582e10e1234dc03380c8805b06f40164247847a097a016c01d02f645941d2830f005a0b8469b81a31baa39ba0dec01d02f645941d281bd03e2099a0dec7091a460b820bdc01d22ca11420b5c16b048e344a0b5c5a11a5207320a7c2cb01ff176c85840ed925e24e45a8892c81b31c240f8830e819303241d283a70b66023406f40c98e1210a4187401d803a127c8d38de70d9a05ec17580c9055e4682064c2eb02f6127c8d3801d0d9a0044064860301b203fc5e980ed078a119c84d816b04b201ec1848f8f0172348c8d386cd029e17cc2aa8abf158e32cc62e8c7105fa31220a7c471234e1b341e282670322004c6918de7098206f457b82c10a3617641618523029e1a9c2fd88910b0625d2184cfc516ce0a5a12cc02f02e604620b5c0c905d6127c8d3801d0d9a004407f8bd3078a2f920a7c66509ae210a07fc01d093e469c366801105d6032406c817b0c06004c6918cf91bce01d403b8b0502d61a3c2378bdb11163e3c262836d06de090c25282b309f203fc6038baf06122fe207fc0ff02133a5c49440ff863a2ec206cc4451b7a03645e940c985d605ec24f91a7003a1b34009826904ce348c67c8de701fe0fd403a806300ee2c1423783e711163e3c27681f1003604242bf84c504d202ac00891a722ba09642e985d90582032416183ab06f2053c3a18bb084b3457413480ab0bae14741d78baf154a176c8ae880b154a0dfc12c43f580222f4c1e28467091e01e41c68f8f11150f9e07f801d19f2112212cc5f919061a4c7d7880a81ff127c8d3801d04d21b340098aef00221f44175817b015633e46f382590ba23d3416183e71a82043401780ff01b2104c5e984711e3a07541fa86a9017222041e9863d0c7e320432d8ccd1ef2125a1fac21116f50f9e00e849f1bce469c366817b04b209a40098aef05d600441f380d917a6119c2038119222e128c1b640d9960a03621f3c2eb093e469c00e86cd1bce05ec12c85d11e9a0b0c2ec826900262bbc00887d1082e0fd41f3846717a50f9e24f91a7003a1b340098ac902f609a405582670322348c67c8de700ea12544458f8f0afe0de43aa85230fbd0dfe55985330a7e124a1bcc88107a63b6431e42eb82f6127c8d3801d0d9a00446f38bb90672222c03a8bd284b33c9465991a083b7146c2dd81fa82f705ec30181da84a3106c53841db803a127c6918cf902f609641bc8251234e1b346d882b9056e00446f381db0be609cc1758375005e0ea418e82e106fd0dd618a8cc303f5076e6de8bd31976076a128c17b04b20de424f91a7003a1b346d882b9056e09a46f3810d06ea09cc0fd83e71c9e094444543e780222f6c5f28bd286ff2124421883d02ea14ec0be854486f3127c8d3801d0d9a36c415b80111a46140c2aa85f30b7a076c6de8bd286eb11142f9425982f6180c12c431d928e212a12cc01d093e348c67c82e102f609a412c91a70d9a004418e80df005e0c3c65d83a917a60dec1bf915e861f0de489d830f187e0c0c61a431d821a0ba6252837484b3127c13381e503e200746918cf905c205ec6f391a70d9a004400982690aaa396412c84f519762f4c6c783c502e632b46b7846700f2033a12cc101094a0b8428a8838844f210c41e82cd20ba0f4a0bdc01d093e348c67c86051bce016c8d386cd0026089c564817b07ce38f46d885f307f210241748259063a20fc35482e111e620f212cc1fb023209643978ffe87cf05ec00e86051a4633e4170826904ce143c0868ca901fe0c742e2837922760c3c4428fc518210c7624f8269003a03fc017810d0c0a089c8d386cd0022099c6f38819063a0e9c5e985f300f21b1c445437987ce0de2287c17b093e469c00e86cd002618141138ac91a4633e41708de703f6094412c888b01be131417084491e9a0d041d3837482f7127c8d3801d0d9a18141138d2319f209a413381911bce07c40bd82bb1c7a36c42f983f9081204645ce888b0b6215d20bdc2e102f608c62de870882f7148c0098ac905c202ac20b81010b7a20fc0bd89830a1e09c41e986430c8a195c34d8ecf09ae285a113c267234e1b3467c8de71cb215442248561044e0adc1758e4f111601941d38230844f146c45f801b044e20646c745618b1a16544454545872a30fa1f3c3e718760c14618430f861e0bf4628451595b605ea287c17b13060b2c1638b1289fb0d141604113957e0b841bc8c6718862f5c71e811315f227ca27ac1f115521c22276c86b02aa3ca224fcde7107510a60f98bea86af160c53e43258aaa2afc563859b18910c5e2aa8abf09e9092e224915d0912092a136c17d04da29c2185cacd15f90a1e4b48e81158909b616382cb1495) (q (ReplayFast.packedGroup 6 0x12c42794301803a012441d91a704d21b3405782f30bde06fc3d38db115e90bfe1c6824285e700741338191057301242ed85f90d26199442188491f8e211215bc5a904e70e442b4423d847a0de2125d1a70c76347a10cc7010b0e1d943534217876e1ad43704215a29e2d040edc075042e42da0e6c48108c106f65c482c30c3506e6238857f0c5105ee2ce817c821304242f9416b898606e2089ce3d0d2e15d207dc8290b0620aa07ac3df1c16174c40b40f39c7a1fa4009830881d7105c6d48bbe805b131c01640e99b0a207a06cd03d06dd03366a08c991a6e03341b6806300ce098c16883d91c8a0d3a066cd4119320dc2016c6cf02f6010c5ba401d805a180c00e409381d61ae203ecbb101ea2d7a00ec07d019a099c134801d1a0e1a3401691850346379c04981031116019469b8555157e01bc3e2409381d2007406682690166099c8d386cf1a0e00b48c281a31bce230c8b2807d0aaa2afc06c8f8f012634dc8a88b988127099c0d182e1032a2b240fd886d012503a60668269003a341c016918504ce068c8b2807d0aaa2afc22684351761024e6f381cd04be019c049832106e9033603e80cd0b36007408182a51a460c5a066c01d04d202fc059826703460654683807d01f617cc07480f31982252406640f39a0e17cc05f8267034606446f38cb31e4a0dfc07989f8819b155406640fb803a09a40598267032a01f401680fb11863304020803f2222051c2ea85d105e503ee00e826704d202cc00680bf0346341c6f382a500fa2c7455f80d91f1e0b8407d8c10821311ec36a40fb84da463c08940f38fc6044a075c05900c60a9a06cc16b00fb00b400e80fb01b245941348de71a0e348c5ea918500fa040c4458065086a113469b83cf11ca208a03ec0fb005a007406c91651bce341c1349185234e230c10d80eb17aa11343e288e51a6e326403e40eb803a03648d388c304ce348c683916501f603ac0798f8f02120bfc6e541098a36006c22682e101bd03ce07580d91a46007468391a71186459401680fb164e086c21a844d01e645447e28d3707ee04243b740f3889a0a640908597175a12447d68bea81d703ec00e80d91a0e09a40598267032a348c8d388c322ca148c0f78435089a2fac8a8819f0ede3e3c10c83a909e9036600e8de71a0e0364461870f0d660a2c38240d9803a09a405f80fb1bce099c6918d0701d60a9406c80f3057210d42268db904e62c7c12540f3803a099c6f3830104d202fc07d8d231a0e03ac066c2a5086a113418280cd193203ca06cc4c1003a09a405f80b301f6099c683819501b20ae41f78435089a0ada06cc4c10602007413480bf016603ec6f382671a0e065406c801b0a36166410a844d164606f206cc4c10602007413480b304ce06546f3830b01b2323459180de81b307ec0ed8e9116460362185c01d04d202fc68380fb08990c0600e82a51a0e03ec13381ef04d202fc21a844d17d50ade0f682a517d5033615280cd1851092e1528103143e20bc51040fb803a03ec8d38269118602cc64540fb805a00747418de704ce341c1348d23032a02cc75880fb056e230c6608f1b007e017c035814704be0c047e88e7704950c06035806900be010c2f686170baa392c28e8ecd00360c2a15bc00d05da159a07dc01d04d202cc13381951a46379c2f6802d163a010c006803f008a01ac036877d01f613fc125cf2b02061c3a07dc6170baa365c22c402d803a00b48d3916504ce09a44618de71a0e02cc07c84c501f63e3c3028b750aea1d04792824b0be600b400e9165234e230c68382690d1a379c07c84c501f615d410d8c4f056e1144209424b856e15444f688bf0a36112c212881903c20aac5f5421b82520f141a2846c833f01e480e417d929a3af44ae416b85d634dc0b540fb805a00746838de701f2099c0ca91a7118603ec3028561159205f419d85b70b720db40278fd082fb00b400e8de701f2459413381a31a0e114407d86050b1e0b840be91511a6e0e9c188417d805a0074683916514d611448d383311a5d03ee2d88604805b00741258de7003a181401e802d02fa067c0818013054a086c18082b1055e0ad407d8a371ee630b42948a3881f700444f6851b0a2e099c6838d67003623dc07480f301f620a2180c103054a459464f8a3708120c044f68f72860345742248407181d067e6f3830e82fb181401682a5003a15440cf830f020605f418082b1055e16f41b6804f08523dcc1fe442983e219dc69b43018c0a05f400e819f005a0c3c08185530aa20a948b28a370812437416585bd06d20adc6058301126e13bc0f58bc28813304c203c2cb145d05f600e8605033e00b418785530aa205f48b282e087fb306c6128307162105f608182a522ca28dc0be83fd18250c3e00880131f1e0c245ba8345061d067e2a8819e861f0854032807500b20c3a1fcc4b109e2395c26843f5a0c229e21f3c5d30ba20b02187c2a70d7241c40a3411391c23b3c3498935125e3d6c496402d803a00b417f8113047a230c157837f061e16dc1b4430f855e2d2c1b44113803a044c125c8c3047b1d648aa4113803a00b417f801305764594089830f02060ae4157838b054a00f4136824b05da168c11e8be8861f393c536819f833e44145094113803a00b48b282b905fe0a9408981030b360bb4125c30f0495044e01682af0226) (ReplayFast.packedGroup 6 0x2401f805f00d23ae469b80e7002d03368b28269016e03340f681b7150e17440ca8cf3031d07b66348d1e82f733e4079c17d01e6180c8ae40f381e6016c00e82670322012418b8934820317040fa40f3803a341c02d80490bb60c2a076c34100b6099c0c8883b1a0e09a405580ed125e10dc3db40ed81da24d203ec1951c063afc06d81bb0036369c0888cef00f903962fc86930c7e19948938e5b152a29348658a7280fb17c470180db22461cb444b8aef002a0aec20a405b84ce065402d807d04d203948b2824a81cb05f403e8603234e099c0ca801d01ca2bfc5c840e582fa016c03e860304d20404133801d0092112c21280e501e6054c00d82df054631bc5d840f38f260d3c56e40e584d2469c0f281f105be0a8c15088a901ca230c2d88f8e81cb219c5db82f50e1101f602d810104ce06540be801d00fa2e440f784c5191a039413480b71a3e2dd401f80450b6e0db2072c603047a065413480c301e60c5203ec05b0202099c0ca801d00fa039405b826881cb0dfc188407d80b60404133817d003a012421a844d0c0609a411e8177241631f4434848900fa05dc13781d103ca07c413d80170c3e189203ec07d063d016e0808267032a05f400e804904de074411881ef02f64594072805b03da469c1348d1f0c0602dc0bb83ef172e113c16f82a3044e07c45d842df953e0a62113c3551682005a0f6c34102f70074133823103de04040248435089a05ec0f6869f176107b61708afa82f705ec00e8267046207bc080817d03e2089a0bdc01d04ce08c40f78101086a07b413480ab0bb606440be80490c060d3c2fc86930cca18fc198817a844f1134434860302ee0fca0f7c1950be22e44140827d098a038489186a483db05f4133819505be040400e804903da10d42268c03020205f400e82670462065416f8269089a03cc0f881ef0c0602cc1bf86a5061e16cc38441ef90d209ec1408ceb0ba23c620f6c1ef03da089a118c10104ce06540be801d0092079400d823122ca03941ef91a704d2180c78380b702ee131478685d704f201bc1f7848910122ed21f7c2010daa0d14540858f091d0f7e1188341a2ca20ea118c2670036079400e8101032a05f40248231234e0d045c8860315fd0d0617082268463099c00e819504622e44080817d01e60c5451986cf0c06455218ac2691722131400482b9208e127457f423182fa099c0ca82df00360794080801d0092089e21a844d15f5040667c8227003a08c4133817d009204048d386cd0c063e3c2bf915d1a5504060ca810104d202bc5dc831114da0c06891919683c32b2c2bb4101846206540f0860304d202bc5dc831114da448c20c8eb502022faa113c01d046233e411342319c060c0489180110d99089e133801d032a05f413480af044e1d1c8d386cd0f2208c42c78acb167600bc2d881fa84631b3c3c8820116ea15d4108878719420d0403d8b3b005e180c0fd84490461089e13480af04ce02ac00e817d03ca006c3a382270b6e0c5468385db0092105c2fc869310860f6641f8f5b10790f3e2c9829886130f1c27e427585461232113d1a70d9e1b3400d81e503c2341c0ca817d040217142ba839106563c9413a82990c92105c113883e85bf35ac16f878706110dd62e888d8802f122400b431d801a0b7405343118d9e0c7400a43019c063afc89181b70d9e225a17ecddf0e5a11a2100cb7500861b3c5fa801482fb00741008311003a080417e817d04ce06541808375075300342648f0c86eb09a40ca80b70be22b041db83748603007410082fd04d202dc18042fd82fa0bf4215820086ff01a4891911101ce3ad21bac41707b90bf667c820182fa007410085ef037e142c13e84bf12260bf4655915b22461b2a17ec50b037e17bc25f891304fa44240af841700923afc89182670d4a1b1c6d8915d064214842ed857f0b2e2eb40a68aad23b63eea100c17d003a0124100859b06ea28c42f8837f234e099c7ac8cef0d9633446598f271b6215548c68be105fa24aa1bfc17d06ea099c0c88801127624fc49b43798e5a384a1bac20102fa105c00e8d070e8e469c13382690d9a065410a83c706ea17c46d88f1e86eb251c0be43218866297a100c17d082e007410091a704ce09a40ca832114622e4457784c5014a1b3a1a7d1a70436230a190c17d003a08048d38267032a1b342628897128d08060be801d0e8e1fc42f88267032206545c884c50402230c89186c90e9609f40d8861312750806100801d02fa1d1c3f88267032a2e4426285d5082e1ee43c28135005a0ae47ee420184ce00740be87470fe217c4100826901660c82100c01d02fa1d1c3f88267032a2e44262841704021ee215cc0a1014905f600e817d05720c462f781bf0a1612fc67c8fb2857305f41338191003a459415c4301805a3c32179c4d10cae1a6418885f882fb00741798d0704ce05f42f781bf221209f40af851122463d8a0bec01d05e6099c0ca819104d202ac18091a71ad201241a783cf24063b3c349863f02f90d3e024821b0bb617e4349863f02fa1994198c4d11cb6172c31f83cd129d0c0600e82670322012418043218d8e01a4891913c862f176c2fc86930cca0a4437c43018602177449b43018bf21a4c3328300862317742ef829110190c0649d89351f8e24da179c01d06020bcc0df886922110c2e71a8876860b)))) (q (q (ReplayFast.packedGroup 6 0x134642f90c710b9103e25c914b01b617c4222840f0b16081c08989e71e3e1cb48eb44c98bbe17744df44a388660fd20c5c5d104fa1244069818a893f036c2228116892f0a3c45741cd9de607344f34495897241bc44b44939d7e11140f58e8c892317548a640a5814a1962247cd9d07b912068398b2d071d11ee1db8df113be2254215c2d507b910a62ad8108882341645be437382361e04088428b841236420f1c54f1aa1030676483b708823a5405280c081930434064410983c6138a081c0db088a0bba074c57f197103562f88fbf1c25001e133823301aa001c14480e9007a040c44d87c71ed23f648a591930fda0b0c626828b108103a6144800701aa099c119810311363da48a580e923260b0c7ec884102123404145c4111ca1042644d919319ae40b416190ab020612e483787c712e6081c084837281d3099c6b6889a800f001c08180d4800f001c133823322960b0c0748c4d11363da47288d6d05151046198908485173f644b083311e1e2102074d14b0586001c06a82670466178414580e9082241fc44d8f691ada17e41988fd888230aec67e834f88721f4a074c5e122960b0c00380d504ce08cc01e84110bf21a4c34c86370c120d3a003c0d5020610a406a826720de452c44d87c712c21fb4003914b205a258425c842b01d1001e85582c3000e0dce219837287b71d7c386801507b61d22237c2d50ebe00541ed8437824a429a084c16f086e04247ce443795ae05141a181270be62b0220cc9cf134a26d420c83ac885741bc8a580070972258466b902d178e01e43c38590800f04a414c80071262488a214c03d01a9107627389230d15106682590f71d790cc634c86090d2618dc1984415884e234a208c2671b81102e4cc8f8513390fde1618c74857710e48c140d584ce229c203837f017212e46b6896108160fdc2048fab082e02e425c914b12c2044c16982d720de099c2c582bb040e00543e38fa501aa104c241848100f50fde05c914b080e0b5c1fb840b817225846b6914b080e0b5c1bf82c30972099c1b98409867a3d4c8d78243071a01dc37d407f841a162a025c04b00fd101e1bf826701720ff6831884e87ef099c7a143f38416489c6ba8597068d0fbe5118cd914490f7e2f689c6879f23247c288ca875318dc338437f84ce20da1b9c9851fb242ac4d98e2121090d3e05c8e511fb23da4198c67123de0cac19841c19d4e07045c04341895a0e3c39243318afe37ea192cd7702950c7e0e19204862f070c82c91091b3a035c6f4431588663e12188c7a322861e92187c28f22e10c2e05981990d5e2b0415e860a86130a3c3d442df9e4a182a15dc20b0b150ae60018ea284971bfc37886ed083a1ba20c5c18b141601ac0e4423d808600fc02f806b171d08c60018d7c844f38f46d18578842b12fc82041ef8006290a0f6c0af0029076e5d48ec4832b32fc6db418f91a214f452a4141850a286a00ccb3300322d32080c8db11f2233c47f88e7059a17da06ec0dd0f4903b613381991e0d037620e87a2803b1c3406e401781ba17545854003802e000c08091a7003a379c2f781bf221209a4133809d1ec62a1c049cd07109501f604990a6800701f400b8101234e00746f38d2304ce06540a0889701da000c367818e83471afc1b64141820200741348de7234e01f40a0860301da230c07c8f8f0676163c2db836d027e013c1e74141820209a46918de7234e01f400b80ed1a0e459400188c30282063e002896c82831b3c7c7833b0c0a090c1c68381089a3bc40a084ac82fb083463c40f3878e0ce42368467232204fc6c2836c80fb03b40808267034606546f391a71186459400b801d00fa225c262875101e501f600b81011bce099c0d180ed04d202ac683916502fa03e4301807c82fb03b4080916504ce068c00b8de704d202ac683834f00fa180c225842509122a9413682e1188101f6518807d12e905ee6ef8da7028d040600b8de7127903ce170826d064903b600b8de7109503ae53082e514ed03a65e3807908c1038e1848014819b17542628ed480fb25144b88955109a25b202dc5770af213141a340179bce348c00b405599663e0a00bc17d002e1544285801d0bde06fc0ee401780aa00742f8801704d2099c02d8cd3013e469c0ca80151e4e05f43a882151b7a2b04024807d19f23774075877280fb016c00e801700aa17c4134826719a6027c8d38195002a36c4577804918fa3c7c20584170ee5015602d801704ce06540ed826919a6027c8d3801502fa01543018751042a0ce41e380e908cd01560be8603003a016c00b8267234e065402a916519f21c342ed819100923d2c22785f907ba1a4c1618843186e211a02ac05b002e05f43a8801d02fa016c13381910092180c2ed915d01ca210a00bc05b003a05f4076801700fa015400583a880ab14248b285f104d202dc02a8c99233e03341688f2706dd033600a86a5036e0404652405584d202dc8b285f10d960b441b882670c4a01540f2861f04f901f60be8603003a005c2f8817d01da01f468382690166099c8aa86cb032a2bbc22888971b62104406685bd2006038c64c900506e501f600b801d00fa114413488670572030a066cf270a2501f600b805b003a01f4133401782fa03cc00b86031e95005e0be860302fa03b400e80f322ca016c13781d102f605dc22780cd0082) (ReplayFast.packedGroup 6 0x10462088fe6892b09a40f78c788927396c674866288ff35fc0d6447b93aa151c4d8446f8bb60b2421c90b088c3294c46b440784ce101c003885a887f06dc75f4407880e099c428440784ce101c21f8854880f14b442f840722f621643358393087227fa0aec47902b911662ef8fca887f213c41b82c9113a418c42f4407880e17c40038bbb15ce214a20ec291051e1e821f7c99907de266a20ccd331d9d0dde148837687a30b341e84411800620c2207c28912f9103681482fb1ee10fd603a824103c10fce2bf821487df0b2c00b4235801a08d21e9c003006d0ef60058ad486ff00442b5416199fa05821a7c15f0a210d36001894a8683130c82c431f834a1e3218dcc631c910bd62628b7a85b30eec35a42d588b21572159cea91689091e8d38c1e846308c435040258a76009211ecb3d0da9078e2f28f0082b722b40ad41cd8aa628fa042c08514cd016602c89a482bb0ed44b7414d8586282208bd1af070e0d1a054c0b304d5019e1068dd7216e2eb458d405993b2151c4da40178866434a003c267002e436c010919321b21f7411e84b709c6139c00382330152016403390250226228c2138ecf0d3218246d089948227277c2838ebe8153001c00b802104ce464c86c87dd096e139c16184e3046622842198d571d9e036c349869b1e6218fc32f83d30156045c2228c8f209d0296130814d1f59019e25b828b0821016625b82d501520fcc5be402184ce001c00b806700b2140c3ee8021096e2df418b8e708043001c00b806700b2099c28187dd096e3c3401084b7063e2df2010c8371a0a242c05280bb004102a61dc8e70814b20dc68280bb02de111c1bf4067802e001c133806700b21f72033c007002e016413380a5204a436486d84b70152019c27340a98bb63f3448e40a5800e005c02c90db04ce08cc8a58067058643646ab8ecf039a2474198891480b3436c2a781e3037e43ec0fc808b048d005e00382670152016401e80170f961adc3eb87db083a17740ae83ad0b020294245401781520164089800705663d5401e8016856702ec8e38ea9007a375425c855b09fe25ac30241138152099c11981130fae177401e82b322960bd48cd85f90d3219a416c42f580b2099c159914b17f63412159c0070152016408982670d6e00f4119815d056602961a780a523350ace3eb85dd0bf21a6433482b305b30a443ed87bb00e60eb2159c6b7014a34120aec26700b2001c05487dd08de1f22089c11304ce0164054800702ba0acc13380590152001c237890a8567044c02c80a9000e099c2ad8dd502bb005c682405980b2099c0ae849280b301648a5826702ba1f743e587d7226a17741d687db0b02122a0aec0590152001c01e86051406139c2e884e902de3abc18d80ad01a640ac46c405984ce01642498059000e099c033cf43039a3e9202cc2670466019c3ee87cb0fae3c442ee85f90d32182402c83ad14c61f6a02cc059097202a43e082c304ce019c3ee8f1104661f5c2ee85f90d2618fc34c86090c6e40b40038495087d019e033815d205a335c05480590586001c1338233007a05bc0e684c905b210343c385f90566156c34986370c7e193c17a8fa9008e0d341a08418869b3abc0b78a0b0f0e086c23f846d093a11f409f8ba11dae045217ac4c90bf21a6430486930c9e18fc8c3841904720fd42d5423999b23e144dc415d815200f43028007015200f402c87c1097241bc8168cd70586099c119840f02de132428485f901561e1c34986911bf6090c31f8647071a1b541e984f480b3099c02c80070466057210dc7871b0d0736816844501b60b640068c9a82bb05748518f4282bb36bc2ec850b0bf1044e01e80a880b302a401e8059097211ea02cc05900cf3d5405440598152001c13382330c0601643e687cb0fae177421984fd1239016625c81130c060b0c0e6821b09923d0c230806700b20c9405585f90d2618fc1e9890e814b0b541db84410149005e2cd816f19fa3b9405d9219088e471c1de82f5069a052c01f8651003a33fc00b815d036e281a0e0c1c104710d0650e83ee82bb0a9c03a8cbb02ba0d02285c6911902246c863891889fb1614245446fa0de452c25c87c109fa11ba21fc995087e0fba284ccd70972052c0a28e2f05b237ec12182b300ee0e348e4447ba05a335c5e380790f0e090a10dc21b05b110fe76d835b07fb15fc3ab437f8ca2052a054c0a906fe0d3c13382330bb60ff21a7c267087e0d3a1bfc2670152001c1bf80c12336132411983fd87fa13e2054c0a90c0a02a423d8267000e0dfc06082330992217c4288861072a248223dc37f20de452c16a896b000e3754054855b04ce12e427f88368153099c427826706fe001c23d86030576132411984f9000e0dfc83180a88a070a3c372447b888611ea060cea1018113fe0db914889fb06dc90240a99ada41bc8a582d50972375427e84ff001e0ef405880d312b202a413d8e650af6473435e44ff802a084c85a44fda0de221c00a85b104261af21bfc26707fa0dfc26482331e8613e62fc869119021342249c4330f990dfe1fe837f000e099c11984f909fa13fc3e684931f4913fe133800707fa0dfc27c8233086613f642f900910c113e656887ab1a3a1f721fec26707fa0dfa27aca2922ee28b44f28a2a8927040c27384e31b8a124c2ad44ef8866214a276cf8510ad)) (q (ReplayFast.packedGroup 6 0x13dc27983ad05c615fc73f8f8f002a03841bc904681a3000c35b80710be201240c8819303ca449c1d685c101a20052030c9df1be23a842838404803f000c024801f0b46000c00f8fa5021a01c402480610aa209542ed85f90d2618fc10a822f0452013413c81f3090e3c0c24287370e2241d20f9c1f3081509e60018fa50bb617e434986651a9e11ea10ac0031f4a01242fc86930cca06441fd91b303e70b2c4cc406180e2036c26581350aa9007e08680710006012467e91590f9610e416480610006012403883e5099615543ed84eb059210f41c984390bb63b3c23a895f06461a4c00f83a8821b01c4001840703ca3afc203819122b211bc3e5407184f207cc08684cb042a0e7c03882150006466c13c81f3021a01243ed8ecf20121a641d68609219a05a210ac2790c06000c038919b0092043413c81f31d9e1a6430486930d6e014c26585550fb617bc0df82b7075a08542bf85990b2e16a439283910b16167213cc071172e04340f9800300921adc8ac82790f9a0b2c178855104aa13243eb8e370bf212c40c8901e85e3000c02484cb0aaa1f6c2f781bf14a23bec2bf8693042a17e41d685c91cf509e622782d90c0a095471b81930ebd07ce03880030f96000c03882c9233601240f980618aa201843eb41f3800601c4164919b0092132c2aa87db0bde06fc1ca85db12be122c1f983ac80e309e408684cb0a3618ec1cf84cb04f2043428d831d00063d0c31d816f1cc202b40f98053009215542f781bf0f4e3b3c30b869305e219943288e371f6201c437e81a28ca3000c0c886499d8a0eb231dc51b0c0a16f41ae41f383e607c471b461780ea1e4406b817b04f5146e029854b017616fc7308a7502ce0c9412a81c71dce064c0f28b430692034c6f4827a84f304340018049099609e42f78551037e185c2a58f431d9e1a4c33286190c523c1431b82530a360eb231bc049037e17bc33280030c6e06440fa802f0a3618a478283ac8c6f135c314c2cb0592266230cc0490006132c2a58f431d9e1a643048791132a16bc1ca83ee8c2f09e4309c5510c0917de05d80d716e209ea2f6c0bb16e509e626585550c0609e22e7c0d7050109e600185cf009217b47a184c907de0b2413c45ed8b9e11240018f4309961554264804907de1bac2f68e7f131917b62e784cb0aaa095400184c9021a01240f885ed244a385c6ff45ed9e860fbc375898c8b9f0434265855500061da412a8603017614cc2ba81e5037606dc114822f043a1c345048a6520e61cd42de85b109120e3c0b28ee08aeb000c15d80bb099201241d6912721da064416181f502c20f8c08387d88a6703342d892270aea44ac504451b9b2a2eb410a448f891e0eb215bc583056d123e2ed85ef1da60852086c0030f2a000c024810d06eb3d0c76786931df2214a178c2150b32165c35f807b1742014491542ad80063d0c02483ef10a61bbc4304279a1da0eb2086c10d0bde15440df80ff0c0a111c16c816b00860114034806b00da469c6cb82a905e2465c290416b888e0b640df85ef11b236ec5a18e0f02a209e40b58d9284f30aa406b813482a301e4124900c826b06fc88440ff837e000c26580ff088e04d4034806b234e3424154848e826b101c0c981bf0bde23645a1870d1ce503fe20381910576214416480fe821b132c2aa86030a36132c2aa82550006132402482bb0bf21a4464086d3021a07940f581bb036e04d4268410d8092000c2fc8691190209540a881f5005e04342684151800601240c881f1224e0eb42e083750b9d04d67c5870d1bc60ab42e8827907ea005459f8d6502223bf474f81511bee04d21fac2d11f1e0cec54642ad8e1a14cc06980b1055a3592086cf8b21de1c346f1810d020e29d413d86f3002a0fd46ef8d6486eb16c438383751bad173e0c98b43167e034c088827b173a369a2e0c2f505a20cec2ddc22306dd146e26585550006180c02482cf8576101c0c884c9058b17e434986650b6509be15491d6837b13243e687db0fae1f3c37585f90f961a4c34c86650c1206f20c0c9d913863edc4da40998b0a1a0202cc9b5037a26c2000c4c900923c242fc86990c121a4c31f866504de146c02c86eb1c4a266c4d187170e260b3c1629143076212c472d86930b9e060404c80008b67396c42e45a78006101c0c88861127e21722d1c7cd0f96151c8ac459189923c247a441699d9a000c0f483370b4205a42c845a180a646e4730459d85b23ab473080b50ebe2d0c2cac20b0dcd16463928ba1040e3b9a1cbc36d072e0dc22c5c3712412052a027c36d0aea15ec0278b668adf049414e42ff85fe15d22b5c0530c3a1b9c71b8e61028e081c1059067013e0984791836c8ad3064c6858b428acf04340878e608a5b38242ea852c8ac333b411e438185b21d7a139c5831c86248413986a685f73b3c34c86090cd21a4c33285db0962147c814858505f613c20c6c079066e063419b838106d1151680582a68a671c34368407180e22adc83b81e88a5b0cf47a98bc102522a2c36d439786760b7202cc059072e266228dc9bb135a28044cf41db8b0e076a0dccd2b03723a22042c19f0109145610690e88a230cac889450f8396142a1fecf1707fa3ba2285c33d235e374c2ea86de8a13273c18a89b489ff083404d859921d113f6565820089eb083469e44e385121daa18ac2cb0629) (q (ReplayFast.packedGroup 6 0x79c3c3861703450936000804b0996152c7a184c9009218a476786930cca147c4d186eb136101660dd824d03f5012e2648001003e012402588a3084e17e4349863f00b20b141728305063b22841658626860b111c16c9216858b0a3c4554059880e0644098404b89920004077801f0092132c0e885a706a2016401f8045063a029c1b6844705860e443908427169a17e4025832880b3169c02480591e863b3c34986990cca18fc334860903e609e411a89c30c4e26d213cc4cd059626c420689b4846b186c42e41f383e60b2c8d941f3936a3f1c4d84059803e000422382d9009225ac0db81931b7e07e402c82c303e622741d641f3875a3c1433286831386160c83d405987ba24041f140018092000402c8cfd03e6413c03088a100a610bc11a8ecf0d263784332863f0b960b2c269901b032202ac0e34235800207cc0e0c94b03823afa0f9c0590002132c30282550ed207cc0bdcee702f606ec120907482f7095471b81930be205ec83286a311520044141417b80a605ec70141f38002016467e84cb0c0a1da47d28255003e01242ed85f90d2618fc0988191198a09e40fb81f3036e06041a1823512650166000804900b2413c1628ea1114210bc2ed8ecf1d561a4c812863f062a06e44e442c59296101a02cc0590363469c427414d86d61c6202cc0010be2007c0248059029a181412a884f1d7e41940dd88a90ede17120c0c1bb1f4105360008ea11f4901660008ea10092101c0c88fa50bb60b12000c0490996132402c800b001200fc0a685bf0ed23c2400085f905061a640c083911c6505360a6805909961da20a6c0590992012415d85f90d26199469f80cc80b3012402c904f1146108c26485f9201e1a42095c8d90029033620381910b650166264801f00920334784812b00b209540a68e37032206c489383ac8363095477380531e124894103817b089230a20a6c0cd1e12007c02484cb08920b843148c4280b304ac0668f09099201242fc86930d3218240008053030201647cd8e2480b31a6430486930cca0162095c0cd1e12132402484f9019a01242c884490256143c427412b80923c2400f8489012e31b2066c4c9009204ac05d860504aa0aec2fc86930cca03341d685751e0a06dc0a640cd8256181412a85ed0176007c0668e611dce059c10388a912cd033609586050bda02ec26580cd1c3e46946bf8bcb09f9033626580cd0362064c1678a091bfe46bc09287868363012426482bb0bf21a4464086990cd2095400f84cb03ee06c40db8a0917961e1c667857f060a25442fd42cf832628245e587870d72088c34341318bf21a4c3328e5b07f6268a095c04905763b3c3488c8109a20124167860504aa007c23783b91c0e0cf46fb850f026204ac1318d8512cd11be024860504aa007c2448097180d102e004806922464492202c2bd1b950ea61a983738bb60796893862f03c90d4e52b8a5d1d8a19ac322831510f9085615e8e4e83cb0dcc05bc28f11b5007e00f80b70996332205bc3a90be207941a9826703320644134801f0092132c2ed80b7042a2c1c53583e50142107418e830a87cb449c3758f92850317c4133819904d2219c4348af11a5a0a0205bc4cb016e15645d28f0d224613ec8cb43a983ca007c1a983e507521094133819104d2176c10a85ef01420c2c1fd841c87e702cc14142f386e6202a072c4251d9e1a4464086930cca176c20e86eb01ca0bcc72d84f514590f96133819904d201a403591a706aa0aa413d827f0a0a07221d4c35304ce09a40cc8f0722ca079402e821483cb0d4c133819904d207941a68e0322461c6c5778e7283cb0d4c13480bd1a0e02ac02481e5234e01c20f2c35304d202bc05e8d0704ce06640c880ab03ca007c024871b042a17bc3d38b6107520de62ed8378875309a405e844909960b8413385bd04d202bc3d385b10e3617bc6d8852100361c221bcc4970bf2449c34986910c7e32041b98cb90afe3e3c43f43739d7a450c14788de82030a3c0804353803e1f7400f81e50092132c1a9837906e615641cfc8a11f4a0b2c2ed8ecf21da1a4c812863f097e16347a9831513910de6089855886e7007c024806086a7007c178c0491146413c15d8fda856f073c451904f08ee10f210ac4cb003e15620f2c01f09961572050c5ef10d228cc88480a109f6175a086cff30af6165c173407190e6294c43a4061839e413c2a388a0803f007c30184cb0aaa007c0388003009243c43ed8061021a1f342198fea821b176c024873b04e60eb2068c0e12211018600190f10d6e01243e58061080e2eec3e6844106a5018600187cb05920e5426581910326135c32b86650d321a0c2d4857f1d9e2eec6d084170f9a0eb479a874d1b95007e03880030092007c0308fa501a245643e68451059604342a882550fae0dfc25885dd1e1e3aac34983ad0cca18fc26981911c6e08a473f84ed041629ba086c003009247443ed40d1800601847d2801f00e217c402484cb0c0a09543b480d103ca07ac0dd8fab1c6e04348328e7f115205e41b98e891fea11c416e803b06d1043606880710c0a09540f282291fca06dc0dd84cb00061da40308e03112e0aa439685d5098a01dc7e190de81a33afc0384061803e01c4001804900c21adc8ac84390c0a154412a87d71d9e12c42ee86990cd203441178d7b03ea06c40dd81b714b2) (ReplayFast.packedGroup 6 0x400180e5003201ac13380690012448c1978d590bde102c00684cb1ac101c600c804301ca0004001807101333b1c3c14071800200648918e0319f2099c0c882690156000c26580711b2a0a3c12540718002006467c91231c06176c68391a700d6011400482670322000c0248d59232e36748888c9506a6040200cc0e50002132c074807101320064133819904d2000c2f880b7146621a41409109112e143419f849d027102de6b48d8d05bd006600f807100020f4c024826901d210d42268153013202dc029828f003102de0388200813301c4074800100061074148828f17761e8a038c0e50c060004024826904ce06640f385db01ca1c6c0388003013203a40c880b70bea0c841398a5c816f18bc89380b712f20b2c3138a9881330bd419d8223040e0db40d184a50956035c73a40718092000413482670332079c0578d0701d203940c880ab000601c41d4860319c20262038c0e50c0601c2080c4cb07f617e4349828f0c7e23341e740718092000413482670332079c0578d0701d2064405584cb0132338424a80708133000c26585db013217e4349866509ae0a3c466409980060c841478099106503a60008cf922ca0772072c00100060394021803f008a1dd43c191e501ca000408082670006176c0c8841d0d860fea072c0010202176c1338199032209a4001804901ca087c8b280b31ad203a40f285f122322b0430541e58156109407981e481d3000408085db04ce06440018049083a1ffc1f240e58002099c0cc8269043e45940598d6901ca181414185b71f1d039600081010092099c36783ed084a3b3c3488c810bb606640c88003083a0394375840519c203a210fc101040300040eec00306ed04060008269017a341c05580490202469c8918e0300e10406000826703ba089413480bd1a0e06640c880ab0006012438d81e702020de419c91e50c090406000826703ba087c13480af02022dd42dc8604820300040018269017a0124133819903ce125c08041dd800209a405780bd1a0e099c0cc81910156000c00f80490eea1c6c0f381dd06f20f1c53783390c0a09d4775846683e70e342e241dd8002000c13480bd0092099c0cc877503ce125c0ee8101815e0644055810119c20dca0f3c0af19260d32080c0490002000c133819104d202f42ed84cb069a125c893810083bb00043ba871b04d202bc05e8d0704ce06640558003003e012436783ed092e176c2fc86930c7e0774244849705e6301a0eec3c7047a0d1410082630e46374c7cb41c187863f220dec03516dd02360e18ebe80c317bc13e827f038632c2025c679006a02341b84001803e00043ee86b700960344030804b000201243eb86030fb606f43e68433207d06f62ee8bfb0586161417d851f12fe198c18186072351018602580010d6e1f7400f806101a306fc3fe8b7901a22d0a030c00122b210e43ee801f00921f5c2588d190d26199403087cd05963bec26987db03223972030c0010fae456421c8d190d2619946a787cb0d3218242ee84b10d6e1f7402481bd00c21f6c12a8e370322449c0e084d2837b00043ca41b7836e064c0fb404b8002007c3ee804b037e06f45bc41c1875a0b0c2e08568837b0124000919b0fba012c0df81911d9e176c34891271902123a025c04b0c0600048cd87d7096201243ed90850d261a6433286690c12103430d404b80021f7400f804922ae012c2f781bf0c0a1f7412a81dd03ee16241d6404b8002455c3ee801f00921f5c2588f0f0d2619942278eff0f9607043e6804b059609542698ce7037907068ac87d722ae3c3c349866509623bfc3e5844f0d32182435b87dd00c21f6c12a81bd0702064c71b41bd82ee2ec2030c3990b5d012e0de87948003007c02484cb0002012c28181c101b6018422281d1114210cc1658c4305ba004c1768b6483a33afc0e18b5a80c30704025800100920744030839f009601248278001038210e40e888a11da23bec7fd41d1a09e140c1db8df108e238ec21e8f33039d07060e0860300960bc20e0c04b1146177c2818001003e012430284270bf21a4c31f81c1063a17bc22382d91b76325c0e18de48383109c2ef84cb039e11641fd88a10322152c203416b8bf21a6c32f8c8f039d012e00081bf1d7e007c00081bf009609540fb81910bde0774024860301ff0aec76786930cca1922025c001037e3afc00085ef037e236400f84cb0c0a012c757854b01fe1e9c2538cbd0c1e182a07fc0010c0a012c75784cb0a963d0c2f781bf11b2007c02487a70a32129c1c586191d9e2e8431b869280971814000804906ea012c0df801f088e0b640b58301113d012e07f82ac804717bc0df88d916ee16fc0b08d7f1581000600086030046070400086030002008c06d844504b2007c02484cb009633f40b78eaf06fa3dec241807b0376060474d90750de606441718e3d0c1e332c39b857d0c1607442ee83f9094604c20e8c9a3177626c2025c00100461ddc060902710ba13bc68c86930cca18fc11a85088047000430184c900020124265804b03a2228c162854b084e22842fc82cb00450746000804b1d5e05bc077801f0092132c0e8854b1e8609340298e61028e02b476786930d321994334860903e6064471b818104f2079c2b38b470d620b743c38283056a068c1cd824302423ea20f3c1d11d5e03bc62180190d62))))) (q (q (q (ReplayFast.packedGroup 6 0x200c0ba880481d303a472d40e7950e34b46ac827f00ea039a09cc26704d202cc6b18a8681b3036467b9051150d036613f827d23aa0d52068c0d90749008e00180230d6e05ac30180010006008c0b58863123e3e7c0bd83ad04aa276c06889e90302060a068c0031f3e247c12a88630bde06fc8848e0f0aa204e406881f702be31bc1aa8143150d060e25985870e021a9c33a8a8303fe0a74773811d02521f2c22d89d0830311c423a86bb13a105ee12a92251ba637fc106804d054604c40f0416b8046000c000886313de247c7cf8067075a18140b581bf2212383c0af82a10b0612cc29d89890f96014c35f8eec82d727bc4f4858102d5019e6e98dff054204c403382530d8105d62c3849282d714949174131824a1b3a087c489154a31b2065d04d07a100be19d860a8047000c01180010e61009622280db1e5a09bc78f4023805e180c01780030002218c0b780cb13d2008c4db89ef0a4a009406d844506fa04540878f7b0156133c238922c804b000400180cb13d227bc01189b7004a2712065c02f0c060004001802321e226dc0df85ef13de265c29d91090196000443189c50762106c05b8d1707d60eb409889d082cb1794139413188e21b6205bc3b108364082017c001000618144ed802310c6247c01790f102a227a47d289a71a9e1984647402f8002000c0118605021e247c12a84cb0892457401781310c8627a432b80b682a735e4617415184aa05ea09cc5511ef904c62f781bf0aa223643d3851d0c1e2fc2087c2cb136d041e33486ab1ff10336066892482033bdc0c6831919c903fe6a28a9681eb32f44e0836e81d3198c072cc811ff100be4db802f19b2271206bc62d019b458403940b78a52147a017c9db1f9e26da011c001004600bc00184cb0a96218a04ec3bd0029008e011800300b300044314027832636fa011c02f0996008c05d8e6102ce014c53a851b0c0a095477381b706921d7c2b38059056608744548ef0804700bc04e81930e1a33ec20b80bb1412132c16d82b517961e1c16181910bda33f400080230c0a095405b80d71bba2a9401391af050e198c3358c810cbe0332013caa50996064c50482c303220b3c14386630cd6320432f8ccd14761c0401340d7a37607cc3bc40b794120b0c38680010996148c29982870cc619ac640865f016e2a94066c499199902de2658bcb043629942388ccd004e086451d409d805e02ec67e8001099602dc2448aa5019a181412a8229013a06040db81fd0e1a33ec087814501ae09547f740d79bbe2fb204ec255045202ec67e8533013a08240b282050b7a28242d884811dc1027605d8acf1fca17dc0fa8de90139033626580238c26008a064c9c51eae274205bc02f0bda02ec67e84cb1c56387c1dc91a5179635fc53280c9019a060417e80b70c0a0954114821b0f0e3f945b38cce819b387c6bf8bcb0aaa095411485330436343410e40c9a20e1812013ca4f004e451205bc1f9013b041c13d402f8006006648f80018032002c00084cb005e06a41338502805f000400c80030e05006600c802f00060004148828f0f350266148828f0621025e884809d150d00be00c80010f65006600c8001099600bc75f808d8006362a017c0011126000441b8019012e00642658001011a01247d2802e812f036c222825921e205bc1be8f7b090601ec0dd8ebe811b025c750808d1e65025e1db8cfd0be208c4203407d851e10cc20a4019800200640018d0700670a3c4164019803201240008f43005f3b3c818890e803300640008836803300044498019005e000402480330c060aec26485f90d36197c34886470d2601f430182bb01760b0c0b08e1f075e193c04c809708ae11cc48840979376025c4ea40999372272c04bc0971a2101f62fc86930cca147c48c4033817629d42f781bf0aa2227c46c84c3155500be00088930002006430280bb088e05bc90c8b211dca37941f185d5005e2f3c0a5916d000a084c2bd401980020064019807d1a0e180c4a384cb02e901f600c804900020fbc5dd890e8067000402480330006341c2ed84970bf20f6434940338002012448a890f0a8e0fba00cc00109960064223803300062d4c05e910307c500ce00c80010996007c019840680e33f541d64033835e007c223847f07ba0f8c71f83bb167e060c0c28d9d0fb231e406b89eb0c060f741dd85d50ba600cc2aa8d5303f500ce0a882a8803f05bc05d8d391641006667c8019003e132415d8001009217e434989190cca353c486401f8002012426585ef003e06440d78d3b0aa215cc07f401f8002101c15b80bb0aa206fc0fc80c901e90066000804900320aec41b801f0066413c45185df02d500ce2f781bf11b200cc0fa807100fa0f54569407d817633ec08d8c911b3900ce05d876d0192052c67d8033191101c605d816107c636746638ffd1b69007e0248001106e02ec15d85ef099606bc69d81bf11b2429c03e80f91c1e442425f82951b122ddc1dd8bb30ede0b5200cc001099601242648555057617e43498665019a04c40c8801902d6413a00cc0bb003203245cd8cfa803307e40fe81bb04be329c7fe40018032010c072800100060264000801900e201ac133800300d20024891832f1ab23654024801f04d2017c34e85db00da00fc02080e50322132c20e80b701860f943018147082e35bc43740b780e2) (ReplayFast.packedGroup 6 0x22841d884270bbe355c3f582c30156242c5018f3d11d6069a010c1430c0604ec48f80c90042065c0a181bb106e007c02481b700de077c901890a83bf065c1e384b90ac20bfc1a284631d1630020dbcf431d9e1a4c31f890f20d208e2064c91f028606ec09d8837003e3d0c064891d2106246200fc1b7003d0776223896b0e1a10aa0ebc4471ae506ee3d9891e836f02ec16b8ec0836740940e7832d13a106be06d8f611d7e070c2838b648353036c21440fb81f618020c9c00113c50636081837f031904560b7811506fa3dec5b28aef1f4d06365ad80db088a031c24f801516ca0abc27381f109c1061e21f8b5b088a061c7468b6f02de031a0c3c015202e0b4c0f884e6830711048e5413985f20bdc09c417d8aa644cc0c3416589722c6a0a1c13b1d86181209dc001122d04e68398368821f1794087411791520db2087c70112ca442a086c37f01e7031c04440e98a9e06ca065c4b90196153c45a40199a2a192c00c40cb9182032a066c1d11d41032e25c82d704ee1c3450483f5167d03262a784b7202e227a049c52f019901be2f7854f11d901762d286048057178c23b83e900471ab42ff40198d5a3512000c001053e00ac301802300320174049806f1a0e000413480bd015e1c6c0098ce104ce17bc06480cb022e31e46598ab10996157401c826d17e5032e68388788193341c13480af0e36004c67082670bde21e463c8cb3057a16ea049c02b0c06000400c802300ba032403780931a0e132c2ab8535106a032c75280588197166c56381d7166e32a402c409384d21c6c683811710f101be00c805d1a0e064a02ec02b0032008c265809300ba01bc065915b1669032e13480b304ce35246b191090bde2d5c6648d4280df0174049802b003201bc7bf826704d206645778869221217bc286833f093a483a037c05d012600ac00c802309963dfc3a9405d812617bc00c80230002132c074805d22ca099c13480b3027206440cc80ab19c222cc03781b70616032c513406f8f6223a448288dd11de107c165864080bb03a4049802b0046000402e8835036e000451380190bde21a413482670322025c00d80ab004632d427d806f037610d45a8406f8c06060429e806f02ca203a02ec01901e6024c134805d01d9032e06581ba81e7024c00c8023099609a41338d63012d03a604985ef0056006401184cb097e32ac2eb81c5038603a41338269016604e4357830b19c20af4202810d235e165c111872512821d6a074c019012617bc25f8cab0386175c4eb82688127008c0c6802b0c060064133802303220004265818101260a3409d406f95c612a403740d99c722e0a049c0e9120500ae00c809304d2099c0cc802b15de036438d8e730699036600c802b0126099c0cc80d904d22bbc07980b30fa103ce07980190056024c133819901b209a42f8886910ce271c28684511ebd03ce00c802b174e036600c809304ce0664134802b15de17c40c880230002132c0ee828101661b4429b80d9036e3b143318c810c4207940c1828d103a209c850881281b3240c0ba89048057006404982670332064413480ab0c0a008c00080d90bde00ac683871b015e02f410a84c119c206a40878489154a03cc29181df10f231e46d88ab1094e006c58140f3916602ac76288810cd619148ae83cc805703642f780190126099c0cc82690156008c00084cb012e006c07f844b084a06a401581df01e602cc1858ac104da2c62079c17715d900ae0008019012609a4133819901b203fc22580970036109401180ab03520644302814301661abc0798ce1042a06ec2448aa5021e2d44598802b100d050e0bb80a1176103fe8b2817c81b3006413480ab0046000406c80ff017a06a4295874f1572393453b40ff803209a40558023000206bc07f9165035103fe0d7883481b300640498267032209a4055800101b2341c38d80bd10f2045c0878ec50cc632040ba80ff1571045e2628116821f29ec54d8e4d1575036600c809304ce06640c88269015618140118001099603642e985d103ba112c21281a903c203cc0dd81e514ca043c0f3814312862d4455741e79bae37fc0f785b5027e08aa0f2c28d0fe903ce35783f301e616f408741e18046006413484250896099c2658c7d03c237fc7b3855918050786000887883bb008c00c800122ca20d4146879883770a343fd41af8a5606ba0c6c4cb0a6d024e00080190126008c000818d113106de1468828835f0a3441341a991ea237472688e883270004425418d851a1f120c0c907051a20aa0bec05d1a3d045e62a817c80b3166c02c40c984ce006204bc5ef012d01665638c08803300043988001004603240c084cb003201640b7854b0c0626dc16588b10a86132c2ae89ef022e0b845cf41178996014c08b86830cca135c78281910ad60eb208bc5ab0b5e160c1c883970759032601180010192150c45840c98032008c8278605030200042658059031a03242f88cfd1d7e380c83289b7048a045c8128193039e408c33186210306274423a867c832722a41ae41179c063afc8f5820d1bfe34746968129022d03264e280c9204a064c72a89b6832702ec23b85e51a6a351420b86a707c619947ba40c99bfe047409480c8831b00044cb418382520a742888d70822f004c26386e7022d060601187dc82d7257c507856282bf183431e4143851a)) (q (ReplayFast.packedGroup 6 0x3c407580c70096046a051c001004e008481c80c1096e007c42780d3022217bc0518001004240e425b801f0a46038c4c7841b09be03d4812900910c504162f78173095612a401a80f101d6021c551870881d712dc2f784df027208241a040a3810e012c0758479094a12741b48cbd014503ae5b0813a80c312dc26f82d300c239c430f8317078e32dc01a92130029038e000802701e6008481c84b70bde007c0ee819b03860d04145827d0b9e37a2060c02701e60084071844501b6030408640e381c6180c01340e3804203cc071898f022a034c0009039003e04442ad80cd01cb0b0c20d80e481c7000401380f3004240e400f86030057156c0b88d24804f009c7aa802a819b05c407584e119ee062a058d0171176035a015c0b10056009c302801f21b6066c0a140b18042413c01587dd019a263c21681150bc6036c2f884911de604ec23a8d3480570084013860501a6413c09580b1131e00ac2f791310a9a12dc16184770bca054c5798cf08057008406980b1022a263c015904e8163009c302801f0162436c25b819b1b2102c60108027022a04ac827801f0162003c0cd90550e2a043a058c021004e413c0698477022a17a4095801f016231140e783930b59034e45189c48163009c010812b0fba413c3ce80b10dc60c9c59f81cf0726038c00a80d302fa041408340e3822a1f74084810f01a61c52058c0270c0a00843ce801f0e1a0454095904f0a4602c40e78393021e136c26f884f02fa038c812816908e2223c77a417d8fba221c742813a81c70054095904f16d2038c160813b1dea0cac66e91151389043e0e78007138a11dc8a2810f0cba409431583f7229502c609587dd0d2a0b5c50480b1167e1704812816908e23bd44478a6e82d3161c0878c83138905466e28088828712dc44b413b9392274209cc2d3002a034c88f80888257413c15d916a81d7138425d80ea822b0b144f441119ff627ba082cb9d020a07242fe40a3814605fa083c1111bfa006c30f827a81e700843ee40c98baa12ec06440f1896e17bc06988d901e2006c7988f6081d713842e8812a81af05c400a40c98be21ef400a40a393ea0c1c1898c32810f12f40cd84e680df02ac04440278042000481b81928043009c301802700de00f403780a30092009c010801f0002316c4e990f102a210e44ee89a11e1e1a6c32f8c8e80df028c00f802704aa008408a81a1232648346318553000e08bc25d808702fa3ddc03740a3804e028c01e81928147007c0138255004200a40d09193241a318c2a9822f097612f40438f77002a01be2e29047071a0732014c0011119009e010801f0c0a028c03780c90342464c01480070fb61f5c0c180270dce1f341d681ff17890326064806f803e18140518021032600a403792288053111406d816f05de00a47a0406f803e035c3e58193232601bc2c285e30a5e0e547dd40d78042007c0c99193014601bc2c281a1004e1b9c1d681ff0a5e16ac85791688147181400f802110c6012406b81a12326001c0518183004e1f5c3e684330bba13e206bc8630193008400087d513c243c421f89dd16b6486c4d740a3888a10fc0c64027804e12e444b40719c8e09ba014cb6f03d63afa010c0210c0600a4024801f0042095403881a118c6154c00382d71e8611246014071805200044de80491fc2274a014c0210c0627140c98021003e483425e8c6304aa068425d80151ada154c0fb90e31fca028c75a8295054607f40148071007a1eaa038cc63058648342ea8255034208bc2a9919305ae0d9c3a285c50afe035a010c01f019206848c9802101d6001c34a80f31e8601247678691190201c483e40f38042007c06481a101d6001c34a86051e86464c2648049004e12e418d82c305a600542fc811f0d261a44204863f0c8e03cc4e18f4301e6420c4df40f399b226c468a89aa81d727bc07980eb003e03248c981a1138a2b1c3ce813909ce13a4257852313d20b9408384f082730b0c09c841b136d04e64f489b701cb3364072863c823f05bc45d40f381e6007a07ac50b00fd03ce4318067132d03ae06486050042007c0ee8e670412265a06bc4890f3a11248ae8aa5233a314c3538e2301d5032606480d7000226f44d780f313c60124767811f134103260648021003e152c08a40c9800227844de80c913a50066210801881af0454010801f0c0a05bc73080ad00a603d400089bd0a9603cc06b85ef037e1e9c290851d0afe148c6958192822b000442d40f394b6094206bc00113c227744de8001243e278a064c3990842078a010c01f004206848c980c9000e035c03792290f9627143ce8585072a14bc2d48ce30d0a11c423c866713a2442c67683ad004e08f206bc01f004206840648007232601bc4e280f324521f2c297839501ae0eb2079c01f0342418c7cf40c98c0a008400f9193034201bc914852f0f2a04e42c28927086a1134064859b18ae0b944e29009075903260b484ab0b4101be3eb89e88043000462d401f8002050c48f81bb003e111406d8021206e473c00381af221e0dfc0d4803d01e500860a1801f037610fc06d844521e2045401081430376007c222891f080e10fc0d690f1031900860a1801f037643c4222800106fe245c0818186803f050c301891f0042000481b81bb028620dc0b7801f11463fec00090370092487c16285ef1146) (q (ReplayFast.packedGroup 6 0x17942c18be680bf000c02f408f800242aa046c0012001022e0008089881e2712043c54f1c5901fe10282090d7e0a0a03ec4b90a1608346eb91af052e18446ff90b709fe31fc7354075876a11e4337407189721f04106914b00fe46ac831406f80020a92034c19b00290196000889a80c30004453405f80023572027c53f009d016605f80bb00a9013e0278001097e44442c68e4f00be018402c843b04aa17141bd8065067638dc1b0856880cb180c00183a70bda015202cc061000612fc02f80591c9e0cac2c6860300aa33f465e8ecf0a2e1a4c2e982930c9e299484c8c77081d018625f8b0900bf15448b2889a80b312fc888858d1c9e39e4265841700b2154411f805f0702226c0c28dce80bf44b465085210ba60f746bf874c80b3105c25f858d1c9e39e43a681891e6d01560008c04809f000405c404b8002210201cc0390a59012670088a680730cf47048bc115161754250804e806f14ec1648edb1dc6135a019d193097246ac7a9833d0812081c6d581e8806302ec0b7814a805702ec76040298d261a443278c8107f9009e19e81370a5a182c080402580ea018c1304021a1d2007e11d82968033023c130400d80ca3662000c01f00021b5c010400b88922faa000c0210002006400f802721e201ac034800d0012002c8d380248033007c01380db026a007c004800d00163cb406d91a7003e01b4035806900be01c40ea8e148003007c01380010e52003407480210032007c757801f00021ca483781b5234e1cf42648721084e13e200cc019003e0004394803d0361006600f8019004f140c3984019803e003400c85ef037e00a401540198032007c015906f036a01b402f8045007e0eac01387210e3a005c16182c7029900ae00f80010e51006600f800d000200642f781bf0e5200a625b854f192d006600f801920de44fc0144027804e1e22014c01f1d7206d439f8027057613242df84f8804f1e2c3b1878f01261dea00cc01f1d7200043ae87710ece00643bf4021803e0034013802b007e002c02f806900423b7c001825b0052448c2f7840b1e1612dc7b791a700e20fc4319877d04ce100434e906f00da01ac01e859f1f46137c25587088057007c0108027005217bc2058f0b169100a6001801f00da01ac034805f00123c4c891832e804f1adc00f4021803e0004362828d0e52000c37a401f8052008400f8027096e3272013c021003e00a48ad80271d7e1c6c0464029803e00a4010800304ce067406487608053008400f82b9004d008601485ef004212dc00f802b21b644c40ce8b611ede15b413440218056007c00080030042015405580bd00dd00ae014801f006201540158f6f13e207b405e8033202e3832019c523003e00a42f7802b00aa00c405780bd1ede341c0018e01096e07b45b18aa3057a00cc290857f109601f4695403384ce38042808dfb19a61d1a018c0290bde00ac25b8055012e070c0188b611ede15b42704031803e00a402a80970a02148c018802b0386000c01b81c51c023dbc79d84350142099c3f98b25057a372c019914f041e2b8401c4033886a000c01b8033069e369c01cc8e50f5a0a3c0c0881101f500ce21a80031c0209745f54031803e00a402a8097038603fc226402b804e007c02a80af00521e9c2f7800300561c6c018855d22dd00c600f8003004e015405e80ab00c202bc014802b0e36004c67082670bde071400d8031014a157401c8c031b6232cc4bd403184ce006c00180bd015601842f7855d1b6232cc174402b8002007c001802700aa02f4055804b04ba00a42ae808d00564422013c027003d00a6018801f000600a4683916500660a3c14880dc8067099c683800304d202cc07380490bb202ac8b280870bf100c600f80291a0e009c01e801f0052341c8b28435003e000c0148d07004e38048b2825d089a00dc2ad80591602300c839830d17ed00ae01881d88053007c0148e010056000c01940598ab609740c08d9b0a920162043c6930c7e0262015c01f005238044254029803e000c0158055015600a4037c60300c1012e47e8049009501860008061051e2a4c5388e4d1569018647188f11c9a235a02ac269003d00a600f80270006000429a8269015602f4025828f0051012e471846111f900ae00f8cf9004f000c0008021804223f4146882280430a44184401f803e000401380f3004240e4025816f005611143bb80db02062dbc0de8e750cf2022c8ca81470456056c06a402b804e03cc010801f0096000481c803d022205bc06985e50056038c4c7841b00aa073c8648395058e190c32286390d360d6c1af8c7b008e265c0a387c1025206ca02ac4b70bde05bc029811f028e01843e081291ede015447589cd0c1501860b78053028e02c408f8061010e3d4400a84a51cea48440ac402b8042009c07980012072007c025803d022204542ad802b019a03944c7404b804203cc013804b088a007c00090390182022406d80a30226263c29187770276218c219806f0831028e06d8445096e07440a884e08113036c22284b70bde060c0d7819b01123fd44e3404b804e180c01080d30182038c4c7841b009600040109039096e007c27082c302e217942f78b61027611e40af8f848097008406980c101c6263c20d85230096073c1638d5710c5012e00f884f004e03cc01080c101c6000481c81050146) (ReplayFast.packedGroup 6 0xf0489c40fb942203e600088a481ef002c627803a81eb154c700806081e712e41068b7e81e31aac3048cf481df3fcc0504025851e0092076d04d1629037609281c08167007c77386e704aa02ca06ccf151d7502fe29884e480fb083403e80be81af04a471380a904120f1c06691872232299202fc00112a500b601691ae802701340298e29024204941068f8b00be004c01680d88013000c004801101da47ca01ec6030079013e1068dd31bfe2a242bc404b8a7e000402780b90096023c060842f0a8e3b3c06a86930c7e0c540dc80ce809f012c00180dd0866000420880550cee06440258003029e0372025c00108224594000841100aa33f4060808b1fc2000420885270a72012c02780ac80db341c06b406b80860114035806d1d9502f60778055017a00040748fe881df471402a40eb811a278a074ccfd00a903966ad822e8027004c263820b01c9039e8a890e681cb15dc808857a81c742b407c40bf897215dc0b282eb017d02ee38580ba80e341bc03840e1a27e075a06fc00109c50376000830e81b700044c240d7800220c206ac0011ed1034e000879e81a3003c1de40cf800226ca016c4bf005903262c98dd28183000472840a3849e028a038c0c100e102de0568003004a241a05ac16f00a9026e4e889c50136269a04ece05000d026e74e83ac812b160c1d64081847e34c41144069825e1e5a028c5870bd6259483c402f8002401a012c2850135006e05e80548017180c005802f00021044425400b804a020400d86030396034c545809d0016143c02980510c06075489480b910c50096301850f0102006c0e580d300a22a2c04e800b03aa44a405c8053004a370c034872b045204bc238800301a2069414b8eb108061c8c05085e30ab2014c2e280f7072214dc33c80df1302105c2d68aba8017006c30181cb01a6002c1128267001601e612a80608017027400d8dc9217601e43018a8b00020aac40a82d122ba002a040c01b0c06072c0698025025e027454580510a1e0824102822104462d9c00a88a900f6171450c88b91b92148c1688cb322ba112404a80030ab23cc4040850516aa02e447e890511d202dc46e40958b8a00042f9855100c100962368f95078d006e19a809d008a006c39581630919006e00d8339013a118c022802519aa0052012c0c90451006e012833d013a117c19c833508c601140078a45160a0a7439b872b040a01441d1822f1d32180c91180b523623bcc2f880e1012a13740ca801b221102d63018b05001e291491181771a8e221c77985f109ba3632012c09d06720cd423180451c362f7c0ab872b1c6e3b9c66a8205002a22a405a8024813b2cf40678fbd08d6119c1e288151a060274127800121d102762358467078a2cf486b809d01a20182069ca8b06da479405188a8819f435c285803b066a0ce4067812d0e56034640a8015052a066411440cf8672435c066c29d0193082400a40498b060122063c1a1232600041b1409b8002262c04d87ef1a0e21c204dc0ef00a9017e5d6809a80ab017c02a40c1897246bc0cd9095068a0052014c3b3005102be1d08d1a815b00047ec40818396338203fc00113f60a144d6800311a901a66ed848880c737fc31240498966014c776839102d5010600090ab00060c3a01ed1a700a644dc01e8283033202bc373403d873a0e8c2c98d2e805f14b407c402586ba007e01e801f009202b47308bdf013e0104012806905a60b7a012c03d015a39845ef809f005e010471b89270102018c50584e705a6369400a82090049018e71b8237015a2f7c0208e61013e02044938049007a00bc02981290246188c1df84651b4a07a40d190670006168422480011b1d012601e80ad1cc22f7c04f80410ba6174400f807f1c6e020411b80630246030419a8ba10ab639c402440c183d21c7c2334063807a007c0568bdf0082398404f85d100fe139c1698015041238dc0408da5124e00bc012c2a702b2018c03b802520be000c0f480c10b42129408c407f807a007c0568e6117be027c017804100a601a416992110c1601fc82f82a680ff02b47308bdf013e010401e801f024201fc302401f815a39845ef809f0082014c3738ee703360684034802505064844833801f054d00be017906f00d2165400a402f85a600ba056cf55015a41bc02984ab12e63bc41038724815b014c064816702da1f840668f5106da3b7416980ad0292033c0cd81a100d2049409380c7211601e4773803d0031033e029814906da1b9c71b81c70e72187419a86891f52049414140ad807a032407e810b02da014c3f080cd06da3d441698edd015a01a4373828304062a840b38e370e720e0c209833506560b5c0b7888500023f6472889b301160e6488a40cd819a034400080ce81a303240b7803d1a7e014c06b80ad0649033e064816f007a34fc066839102da059c02980d30dce38dc49382370c62033c06882c31ca242ac7d2849b0cb618fc66d8f850116371c4d940d380a6137c0348d4d1fa5033616984bb09ce068403040c9807a015400181a50c39031e2a2921106b103061d581e880fb1f0403e40bf9c72439a05dc0bf174502ce7da85b90e0d02c61d989568153049489b8b29015102be10482130009028600088410142000c48140a58002067a051c205045502860008140813314546e982491879025e00088bc8127)))) (q (q (ReplayFast.packedGroup 6 0x1e41144023806a008c0068603008e016c07a80f280b739e4050801d032212c431480c109aa02ac3318e291902428404c4047806a008c00680ab008e028404b8e2701324474196802e808f00d4055800d1c4e003401a80ab0ade026404b803501f2007401186030322003414e811d008e3d5c02f4047806a03e43b487a71656034403040358046180c00691a70212041c14e8191034a066408e801d006a00a40928099002a000402d80971eae011c0508d5500bf0264093810f020a046a023c52b02e900d600680230002008601080e68047003401180250211008e0068603015601bc773801d0ed2170c04d400d841a0034558826700f2003604080ab008e02640408035052a00340118146808f07fc1068035010202ac14a800d01f2007404b8147008e017c0174081806a180c10682950482000c00082ab033e058c40c808301320204026408388d643442344081812e114c23a834b18be010e01280c6806b180c14a8241001a2f7c00580990156000c000808105563e348a88163009a11d402a8035008602745ae82711709010e02180ff003a07fc10680970016026423a82090a8602c404185ff0d4e199433a8ec51e0a37340c882c306561f0c0e940838bce3e2406a8443042d013601280d28047083407c8209052a09040218603057e29a40268023140a03345b082e102c607541c2838907cd017e259832d1d760b2431a400d82aa017c006406f81ea0c7c07c400d80de180c0aa800d02f2020c11582950002474a006c775001a180c048824904820a848f180a30b8a3b9c11480ff1a0e136409e8523032233540d5801d0862154400880a116ea05d404b409180aa1dd4048409b807a03dc0f44091814a23ea006c60302aa02440bc809b04823b9c006409b80020aaa044c0ab004703e407487690046014c06d800b091200ec30591e501ca00e2011c0db01d2000404d8089024e008a04dc3b9025203f2011c09b0caa17940114097804a025c00183ac800f001c081412b800e063a084c007021103be00380ee8137001c04d40b7800e02da050c0070141049e0038aa48247001c398411f800e1e3a08dc00714c104660038a9c822b001c5474113800e28f2088c00713ed043e0038a40821b001c52a410b800e291a075c00710690386003887a81bf001c44440db800e265a06bc0071315035600389fc81a7001c47a40cf800e2af2065c0071441032600388c6818f001c46840b9800e247a057c007113102ae0038862814f001c458409d800e231204bc007120902560038882811b001c4384087800e237203dc007110101b60038a7c80cf02540564065852a37ca02cc3b90131012e0bd80668093175c1c391af05ce46bc1068e8680830fc43ec40078002001a01cc2d107b500ce0538a08802f469c8f5820d0192005c17a8227066e163c1ce838e8063119c04c402da34e02bc03d839b066e144a015c11d1bfd00a60948e271bf2091c35d820501ae11f43928e5f0b25009e092802c803b025c00180ea802f469c6e9820d01921c8c55340078072007400380c700623f02003c0b9046600e4018801d20de12e40138029000e00cc056802b0082176c16383950866005c19190c10916022c17180db0afe153c7eb4033832e077402a4029804e00e400e802901c20152014c01d046600e4018802908660102014c5db0bf21a4c31f8fc10066026418d82c31f0a0102013c01d20de08cc01c8031009200a42f08055018210e42fc86930d2218fc640804b0196337c23a84770132009c70882c3075e0efc1e589a8809708cc01880290bc2030421c85f90d3218240248399003a12e401c85a90afe37ec02580870b0a036a025c01d046600c401485e1018210e42fc86990c1201241cc8039000e06842d4857f1bf61af40cb8055097241bc86080db0a9e366c3718f3705862cfc6468331019e2142014c031005210e40604029809200c401c801d046600a400381a1032e03041cc84b920de3b3c66e90c10d3211d423b8609013216a42bf891106660f7c06d40298096007402484b9046600c4060804107323b3c0148cdd0d22026423b8c811c220efc045404b8072007401884b9013a06844844049806202b201cc0650063000c03680d2803b00740248410803b015400e808d009602ac29f84110172010414484330062106404c803912ed012e025841102de3f04730804100632eec06a402b805e000c06f401d88220164046804b082202e402a8447243200c40b7802b1d5e152c2ea89870c2a05142bd801d095a084c132408d811a000c04b4071a0de142c038405b841a0a5c874819f0492016a078c0f120f10146295805081bb014c05191a723ca045c77380e502420a8c79740cf832e1c348e38e19086e300204cc02500020264067800322fd02ce3d38aeb01b902660008a0d050a274400188ee807b02cc01e809880f7164c14b82990422048403d40058a760012077c57f0b0a03ba007c4c7001e084c2b891ab216504260018001118a0a7408e8297004243a48a8822b0492042402b8603187a389c47a88ef0f5e352c0624109800200840018ee71069041e14e90b704d608a41168257027e11540058056820b0b3432640499a0e0152002c0490009040e1ab8a7a81b30364759407d80d61f0403e4101809a374c2c98dff02620e1a059c20d016503fe70080f881fb) (q (ReplayFast.packedGroup 5 0x1200bc017005200843024017802e37fc00b801f0043002414c401f8096007404b804f00ba005c08f80cf021a11d4196908d0142007c065829d03fe08246e6867b015a195401f80b31655007e086832d08ea012c00e84b30bce007c2e68ee90caa1ab40624017802e181200fc10d065a19bc01083b3023203a40364017823a007c02a810b002e41247ab804680ab002402a8dd3012d0156025801d001212cc02a86530cda398c75d4055865a37ac5ec904b022a03a403f404f803e1812025ce010009011e08780e90225007e02980090146469c6e980e3003e02a414c8283024222a200fc0091ba6011c07b91a700a6028c00f81170c1601dc090814917be23ec4c840478012374c5c68088808b1bdc02a40438b06043201fc0cf18ee046201ec005017100ee22983c8806f114c1a54035825a0262019c339013100be0978098805304a404c4023877e0262010c5e500e9004601f8100801b469c0254005800a02b406d8023001a036a002c0db000a00bc2d2801100420072002c011003a036c0068097000a02aa010c00d00ce0082008c0ff015a00cc05080db0052169403e80970022029c2c280be8023028404b84b50b0a00bc01a808b02ba026401b86430d5641ac23880112192023a008c1a10022377438a832b072a158a01bc66900e500d604b80a1005e00dc01a8098806f02841df80370656461c0554037a11a11c46f780aa806b0cb488e4033a3260182015d21900a900a600f80aa804702ac0048297001237e404c86030112023c07180c103fe1d0401180d72092047479740238012008c6fc80990c06022404780c1012e03e400e84b30532037408e80d9005d008e004860300763e0414c400d801a002c056400d81561694011800d0656009c6ff40238d4e1a0c3e0801d041a048c077907919ea035c02580a6801b048c00680990c9e2f6404580e9011e00ac22e400d8a160032010c53b072a26242e38fba801b00348f88e2920ae3e2a006c021032201c400e800d1bae15fc01b4021832201c400e84bf127e028200bc001022100460088068801b00bc00180428017374c004c017004600d400686030042002c0448107171a42dc14e80090265008600080170046180c04480330046005c01a801d012e003430191a704ce008405d8029053a06441618099024e0474740864d0cc6042c4b1810e806b03d407d4033804600340748020802f00040068023002e067c8a8803300ae38a4027834722a20eec158805702c20152019c00d008d005e17a8035002e013c02280ff003a00f40198047814643a2019c00f008a0d9400a8033013e018a01ac2571cd9008e00680350046) (ReplayFast.packedGroup 4 0x340038603011a037c7ab9049012a02f403d400f80420032005c00b001b00040089151000e0034106806b0026439c00782f5002a37fc04f82690009004e00980850021004e008800d041a489485b89528023374c006c0b70096025c00e8007000202ac001858301d603c404640078096005c30191a7003e04840148125000e01940158097004e004c01b82a100220034912801904c2052c367870716360ffc2f78e6b1f5a012479283d7005a00ec8a98040806f469c33987068057007c00b800700ca00a40908603009600742af8001033e254c6878ee7006e00ac2c18039022203c40638003000900e62c1832d17f900ae00f8017000e0194090800112a63b9c15582450abe180c0cf8d0f00960494014811d234e0434015832d223a001405080030f4e3742015cf570231001e00b800700720ebc0154039800e0a5c00b80bd003e00a4090811d234e180c025801d03fe083404b84b3007200fc33d866d0caa1aac642810f0126043201cc209040a014c35f803906e1001e00f8029023a005c301804b003a374c14b809703fe12cc00380050006011401f867b0cea19543418c850256043402185aa800f025c1d9806d000e2d3c33a868319ea021c001808e8027469c00991f0803f005c05a801e807f159475d8042803f051c14e822304ce))) (q (ReplayFast.packedGroup 2 0x1c3e880c30142380c028808c8023001c03d8009053200d40178297040a082414d8095002a099c0c8822301da0384454803306d9000600686030016022400d800d00120a5c104800f053200bc02c804b003a002c04b84b3000e0f8413582c30f0e0644018800109aa11c43318f4f0119003e000800f023a) (q (ReplayFast.packedGroup 1 0x180c0008005000601340048299005e0a5c0ff8003012e0a6c00e80070022008c009826b03221f44050854103b5004e003800301d6002404b801d0536) (ReplayFast.packedGroup 0 0x1e8003004a02bc00180250192012c006800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35143 : (runProg 6 (evenMask 217) (s35143,get4 s35143 0) p35143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h46 h54 h63 h64 h66 h89 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u31 := (R u32 (R u30 (R u28 Z1607 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s35143 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1046 u22 22),Z5474,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2230,(R Z7727 u24 24),Z2230,Z2230⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z361 71),(R (R Z5019 u14 14) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1391 u89 89) u92 92),Z5791,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,Z2432,Z3826⟩,⟨⟨Z576,Z5184,Z576,Z576⟩,⟨(R u36 Z1822 36),(R Z6835 u24 24),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2646,(R (R Z4190 u22 22) u26 26)⟩,⟨⟨(R u1 Z819 1),(R Z5320 u26 26),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u71 Z2013 71),(R Z7349 u24 24),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2826,Z4684⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4891,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z5506 u124 124),Z1105,Z1105⟩,⟨(R u36 Z2247 36),(R Z7787 u31 31),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3559⟩,⟨⟨(R u65 Z422 65),(R Z5078 u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1590,Z5818,Z1590,Z1590⟩,(R u128 Z2488 128),Z3875⟩,⟨⟨Z628,(R (R Z5208 u22 22) u29 29),Z628,Z628⟩,⟨(R u36 Z1838 36),Z6865,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2665,(R Z4280 u26 26)⟩,⟨⟨Z903,(R Z5367 u26 26),Z903,Z903⟩,⟨Z2071,(R Z7469 u16 16),Z2071,Z2071⟩,(R Z2876 u127 127),Z4757⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4928 u14 14) u22 22),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5723 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2269,Z7812,Z2269,Z2269⟩,Z3710⟩,⟨⟨(R Z487 u66 66),Z5098,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨Z1706,(R Z5855 u124 124),Z1706,Z1706⟩,(R u121 Z2547 121),Z4022⟩,⟨⟨Z689,(R Z5260 u22 22),Z689,Z689⟩,⟨Z1909,(R Z6944 u16 16),Z1909,Z1909⟩,Z2681,Z4554⟩,⟨⟨Z954,(R Z5386 u26 26),Z954,Z954⟩,⟨(R u121 Z2123 121),(R Z7586 u24 24),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2923,(R Z4780 u22 22)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4949 u14 14) u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1233 u96 96),(R Z5759 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2334,Z7835,Z2334,Z2334⟩,Z3763⟩,⟨⟨Z535,Z5158,Z535,Z535⟩,⟨(R (R Z1764 u66 66) u100 100),Z6760,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R (R Z2607 u118 118) u122 122),(R (R Z4114 u14 14) u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z5288 u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1951,(R Z7240 u24 24),Z1951,Z1951⟩,Z2735,(R Z4614 u124 124)⟩,⟨⟨Z997,(R Z5405 u26 26),Z997,Z997⟩,⟨(R (R Z2187 u110 110) u122 122),Z7665,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u57 Z3022 57),Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1054,(R Z5479 u124 124),Z1054,Z1054⟩,⟨Z2235,(R Z7732 u24 24),Z2235,Z2235⟩,Z3335⟩,⟨⟨(R u71 Z365 71),(R (R Z5040 u14 14) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5796,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R Z2448 u127 127),Z3830⟩,⟨⟨Z583,(R (R Z5193 u22 22) u26 26),Z583,Z583⟩,⟨(R u36 Z1826 36),(R Z6849 u31 31),(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2651,(R Z4226 u22 22)⟩,⟨⟨(R u65 Z849 65),(R Z5324 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),(R (R Z7436 u16 16) u24 24),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 Z2840 63),(R Z4704 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4899 u124 124),Z141,Z141⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5542 u29 29),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u36 Z2251 36),(R Z7792 u31 31),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3653⟩,⟨⟨(R Z436 u89 89),(R Z5082 u26 26),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5826 u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u128 Z2499 128),Z3883⟩,⟨⟨Z635,(R Z5216 u22 22),Z635,Z635⟩,⟨(R u36 Z1844 36),Z6872,(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R u36 Z2669 36),(R Z4292 u26 26)⟩,⟨⟨(R Z913 u66 66),(R Z5373 u26 26),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z2079 u100 100),(R Z7480 u16 16),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R Z2899 u54 54) u64 64),Z4762⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4934 u14 14) u22 22),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1175 71),Z5740,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7817,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3719⟩,⟨⟨(R Z492 u66 66),Z5138,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u36 Z1724 36),(R Z5869 u124 124),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2556,Z4032⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5269 u22 22),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1920,Z7023,Z1920,Z1920⟩,(R u36 Z2685 36),Z4566⟩,⟨⟨Z966,(R Z5391 u26 26),Z966,Z966⟩,⟨Z2131,(R Z7603 u31 31),Z2131,Z2131⟩,(R u57 Z2940 57),(R (R Z4785 u26 26) u29 29)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4959 u14 14),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R Z5766 u124 124),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7846,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3780⟩,⟨⟨Z543,(R Z5163 u124 124),Z543,Z543⟩,⟨Z1802,(R Z6786 u16 16),Z1802,Z1802⟩,(R (R Z2612 u118 118) u122 122),Z4148⟩,⟨⟨Z788,(R Z5294 u22 22),Z788,Z788⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7259 u31 31),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2744 u54 54) u61 61),Z4632⟩,⟨⟨Z1003,(R (R Z5410 u26 26) u124 124),Z1003,Z1003⟩,⟨Z2210,(R (R Z7697 u24 24) u31 31),Z2210,Z2210⟩,(R u57 Z3032 57),Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,Z5494,Z1064,Z1064⟩,⟨Z2239,(R Z7774 u31 31),Z2239,Z2239⟩,Z3353⟩,⟨⟨(R u71 Z369 71),(R (R Z5052 u14 14) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5804,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R Z2453 u127 127),Z3858⟩,⟨⟨(R Z593 u92 92),(R (R Z5199 u22 22) u26 26),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u36 Z1830 36),(R Z6855 u31 31),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2657,(R Z4254 u26 26)⟩,⟨⟨Z864,(R (R Z5333 u26 26) u29 29),Z864,Z864⟩,⟨Z2030,(R (R Z7443 u16 16) u24 24),Z2030,Z2030⟩,Z2855,(R Z4733 u14 14)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4906 u14 14),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1129,(R (R Z5557 u29 29) u124 124),Z1129,Z1129⟩,⟨Z2255,Z7799,Z2255,Z2255⟩,Z3663⟩,⟨⟨Z470,(R (R Z5086 u26 26) u124 124),Z470,Z470⟩,⟨(R u65 Z1692 65),(R Z5835 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2509 57),(R Z3982 u22 22)⟩,⟨⟨Z646,(R (R Z5226 u22 22) u29 29),Z646,Z646⟩,⟨Z1897,Z6878,Z1897,Z1897⟩,Z2673,(R (R Z4308 u26 26) u124 124)⟩,⟨⟨Z917,(R Z5377 u26 26),Z917,Z917⟩,⟨(R u57 Z2086 57),(R Z7484 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 Z2909 128),(R Z4766 u124 124)⟩⟩,⟨⟨⟨Z289,(R (R Z4941 u14 14) u26 26),Z289,Z289⟩,⟨Z1215,Z5747,Z1215,Z1215⟩,⟨(R (R Z2294 u100 100) u124 124),Z7825,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3737⟩,⟨⟨Z520,(R Z5146 u124 124),Z520,Z520⟩,⟨Z1743,Z6731,Z1743,Z1743⟩,(R (R Z2582 u54 54) u58 58),(R (R Z4058 u14 14) u26 26)⟩,⟨⟨(R u71 Z733 71),(R Z5273 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1924,(R Z7038 u16 16),Z1924,Z1924⟩,Z2699,Z4574⟩,⟨⟨Z970,(R (R Z5395 u26 26) u124 124),Z970,Z970⟩,⟨(R (R Z2161 u46 46) u58 58),Z7613,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z2955 121),(R Z4791 u26 26)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z4964 u14 14) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z1349 28),(R Z5777 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2401,Z7851,Z2401,Z2401⟩,Z3789⟩,⟨⟨(R u28 Z549 28),Z5172,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1813 u100 100),(R Z6795 u24 24),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2634,Z4156⟩,⟨⟨Z799,(R (R Z5305 u22 22) u124 124),Z799,Z799⟩,⟨(R (R Z1976 u110 110) u118 118),Z7266,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2761,Z4652⟩,⟨⟨Z1012,(R Z5428 u29 29),Z1012,Z1012⟩,⟨Z2219,(R Z7708 u24 24),Z2219,Z2219⟩,(R u121 Z3060 121),(R Z4816 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1073,Z5499,Z1073,Z1073⟩,⟨Z2243,(R Z7780 u31 31),Z2243,Z2243⟩,Z3422⟩,⟨⟨(R u1 Z395 1),(R (R Z5071 u22 22) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5811,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3862⟩,⟨⟨(R Z597 u92 92),(R (R Z5203 u22 22) u26 26),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u36 Z1834 36),Z6859,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2661,(R Z4272 u26 26)⟩,⟨⟨Z895,(R Z5363 u26 26),Z895,Z895⟩,⟨(R u36 Z2047 36),(R (R Z7459 u16 16) u31 31),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2864,(R (R Z4749 u14 14) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4922 u14 14) u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5579 u29 29) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2259 36),Z7806,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3675⟩,⟨⟨Z478,Z5094,Z478,Z478⟩,⟨(R u65 Z1700 65),(R Z5845 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2538 121),Z3990⟩,⟨⟨Z651,(R (R Z5231 u22 22) u29 29),Z651,Z651⟩,⟨Z1902,Z6909,Z1902,Z1902⟩,Z2677,(R Z4362 u124 124)⟩,⟨⟨Z947,(R Z5382 u26 26),Z947,Z947⟩,⟨(R u121 Z2115 121),(R Z7518 u24 24),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u128 Z2913 128),(R Z4774 u22 22)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4945 u14 14) u26 26),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1227,Z5754,Z1227,Z1227⟩,⟨(R (R Z2318 u46 46) u61 61),Z7830,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3758⟩,⟨⟨Z526,Z5152,Z526,Z526⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z6755 u31 31),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2589,(R Z4082 u14 14)⟩,⟨⟨(R u71 Z742 71),(R Z5280 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1937,(R (R Z7193 u16 16) u31 31),Z1937,Z1937⟩,(R (R Z2716 u100 100) u124 124),Z4596⟩,⟨⟨(R u28 Z979 28),(R Z5400 u26 26),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2171,Z7630,Z2171,Z2171⟩,Z3018,(R Z4795 u26 26)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R Z4977 u14 14) u29 29) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1387,Z5783,Z1387,Z1387⟩,(R u63 Z2413 63),Z3806⟩,⟨⟨(R u28 Z562 28),Z5179,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1817,Z6813,Z1817,Z1817⟩,Z2640,Z4176⟩,⟨⟨(R Z808 u96 96),(R Z5316 u26 26),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1996 7),Z7278,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2769 u118 118) u125 125),(R Z4666 u124 124)⟩,⟨⟨(R Z1020 u92 92),Z5464,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2223,(R Z7715 u24 24),Z2223,Z2223⟩,(R (R Z3092 u58 58) u64 64),Z4856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1050,Z5475,Z1050,Z1050⟩,⟨Z2232,(R Z7728 u24 24),Z2232,Z2232⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u71 Z362 71),(R (R Z5027 u14 14) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1393 u89 89),Z5792,(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2434,Z3827⟩,⟨⟨Z577,(R Z5185 u124 124),Z577,Z577⟩,⟨(R u36 Z1823 36),(R Z6836 u24 24),(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2647,(R (R Z4192 u22 22) u26 26)⟩,⟨⟨(R u65 Z840 65),(R Z5321 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),Z7392,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 Z2827 63),Z4696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4892 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5532 u29 29),Z1108,Z1108⟩,⟨Z2248,(R Z7789 u31 31),Z2248,Z2248⟩,Z3644⟩,⟨⟨(R u65 Z424 65),(R Z5079 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1591,Z5820,Z1591,Z1591⟩,Z2489,Z3880⟩,⟨⟨Z629,(R Z5212 u22 22),Z629,Z629⟩,⟨(R u36 Z1839 36),Z6866,(R u36 Z1839 36),(R u36 Z1839 36)⟩,Z2666,(R Z4282 u26 26)⟩,⟨⟨Z905,(R Z5368 u26 26),Z905,Z905⟩,⟨Z2072,(R Z7471 u16 16),Z2072,Z2072⟩,(R Z2877 u127 127),Z4758⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4931 u14 14) u22 22),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),Z5728,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2272,Z7813,Z2272,Z2272⟩,Z3712⟩,⟨⟨(R Z488 u66 66),Z5099,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1712,(R Z5860 u124 124),Z1712,Z1712⟩,(R u121 Z2548 121),Z4024⟩,⟨⟨(R Z699 u94 94),(R Z5261 u22 22),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1911,(R Z6987 u24 24),Z1911,Z1911⟩,(R u36 Z2682 36),Z4556⟩,⟨⟨Z958,(R Z5387 u26 26),Z958,Z958⟩,⟨(R u121 Z2125 121),(R Z7597 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 Z2924 128),(R Z4781 u22 22)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z4950 u14 14) u26 26) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1234 u96 96),Z5761,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2336,Z7837,Z2336,Z2336⟩,Z3775⟩,⟨⟨Z538,Z5159,Z538,Z538⟩,⟨Z1765,Z6762,Z1765,Z1765⟩,(R (R Z2608 u118 118) u122 122),(R Z4126 u26 26)⟩,⟨⟨(R u71 Z751 71),(R Z5289 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1954,(R Z7241 u24 24),Z1954,Z1954⟩,(R (R Z2740 u54 54) u61 61),(R Z4616 u124 124)⟩,⟨⟨Z999,(R (R Z5406 u26 26) u124 124),Z999,Z999⟩,⟨(R (R Z2188 u110 110) u122 122),Z7671,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u63 (R u57 Z3029 57) 63),Z4804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4869,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1056,Z5484,Z1056,Z1056⟩,⟨Z2236,(R Z7769 u31 31),Z2236,Z2236⟩,Z3337⟩,⟨⟨(R u71 Z366 71),(R Z5042 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1404 28),Z5797,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R Z2450 u127 127),Z3835⟩,⟨⟨Z585,(R (R (R Z5194 u22 22) u26 26) u29 29),Z585,Z585⟩,⟨(R u36 Z1827 36),(R Z6851 u31 31),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2652,(R Z4244 u22 22)⟩,⟨⟨(R u65 Z853 65),(R (R Z5325 u26 26) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2022 71),(R (R Z7437 u16 16) u24 24),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2848,(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4901 u124 124),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5543 u29 29),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2252,(R Z7793 u31 31),Z2252,Z2252⟩,Z3654⟩,⟨⟨Z440,(R Z5083 u26 26),Z440,Z440⟩,⟨(R (R Z1604 u96 96) u127 127),Z5829,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u128 Z2500 128),Z3884⟩,⟨⟨Z638,(R (R Z5220 u22 22) u124 124),Z638,Z638⟩,⟨Z1871,Z6874,Z1871,Z1871⟩,Z2670,(R Z4294 u26 26)⟩,⟨⟨(R Z914 u66 66),(R Z5374 u26 26),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R Z2081 u100 100),(R Z7481 u16 16),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R (R Z2900 u24 24) u54 54) u64 64),Z4763⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R (R Z4935 u14 14) u22 22) u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1177,(R Z5741 u124 124),Z1177,Z1177⟩,⟨(R Z2291 u124 124),Z7821,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3722⟩,⟨⟨Z493,Z5140,Z493,Z493⟩,⟨(R u36 Z1726 36),Z6723,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2560,Z4038⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5270 u22 22),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1921,Z7031,Z1921,Z1921⟩,(R u36 Z2686 36),Z4568⟩,⟨⟨Z967,(R Z5392 u26 26),Z967,Z967⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7604 u31 31),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z2945 57),(R Z4788 u26 26)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4960 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z5768,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7848,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3782⟩,⟨⟨Z544,Z5165,Z544,Z544⟩,⟨Z1803,(R Z6788 u16 16),Z1803,Z1803⟩,Z2613,Z4150⟩,⟨⟨Z791,(R (R Z5296 u22 22) u124 124),Z791,Z791⟩,⟨(R Z1973 u118 118),(R Z7261 u31 31),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z2745 u61 61),Z4634⟩,⟨⟨Z1006,(R Z5412 u26 26),Z1006,Z1006⟩,⟨Z2212,(R (R Z7701 u24 24) u31 31),Z2212,Z2212⟩,(R u57 Z3033 57),Z4809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4881 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,Z5495,Z1067,Z1067⟩,⟨Z2240,(R Z7775 u31 31),Z2240,Z2240⟩,Z3375⟩,⟨⟨(R u71 Z370 71),(R (R Z5057 u22 22) u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1414 28),(R Z5805 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2454,Z3859⟩,⟨⟨Z594,(R (R Z5200 u22 22) u26 26),Z594,Z594⟩,⟨(R u36 Z1831 36),Z6856,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2658,(R Z4269 u26 26)⟩,⟨⟨Z891,(R (R Z5336 u26 26) u29 29),Z891,Z891⟩,⟨(R u36 Z2041 36),(R (R Z7456 u16 16) u31 31),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z2857,(R (R Z4734 u14 14) u22 22)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4916 u14 14),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u7 Z1145 7),(R (R Z5564 u29 29) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2256 36),Z7800,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3668⟩,⟨⟨Z472,Z5091,Z472,Z472⟩,⟨(R u65 Z1694 65),Z5838,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2512 57),(R Z3984 u22 22)⟩,⟨⟨Z647,(R (R Z5228 u22 22) u29 29),Z647,Z647⟩,⟨Z1898,Z6879,Z1898,Z1898⟩,(R u36 Z2674 36),(R Z4316 u29 29)⟩,⟨⟨Z926,(R Z5378 u26 26),Z926,Z926⟩,⟨(R u57 Z2089 57),(R Z7485 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2910,(R (R Z4768 u22 22) u26 26)⟩⟩,⟨⟨⟨Z293,(R (R Z4942 u14 14) u26 26),Z293,Z293⟩,⟨Z1220,(R Z5748 u124 124),Z1220,Z1220⟩,⟨Z2295,Z7827,Z2295,Z2295⟩,Z3738⟩,⟨⟨Z522,Z5148,Z522,Z522⟩,⟨Z1744,(R Z6733 u16 16),Z1744,Z1744⟩,(R Z2584 u58 58),(R (R Z4060 u14 14) u26 26)⟩,⟨⟨(R u71 Z736 71),(R Z5274 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1925,Z7049,Z1925,Z1925⟩,Z2705,(R Z4582 u124 124)⟩,⟨⟨Z973,(R Z5397 u26 26),Z973,Z973⟩,⟨(R (R Z2162 u46 46) u58 58),Z7625,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z2956 121),(R Z4792 u26 26)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z4969 u14 14) u29 29),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1384,Z5779,Z1384,Z1384⟩,⟨Z2402,Z7852,Z2402,Z2402⟩,Z3801⟩,⟨⟨(R u28 Z554 28),Z5174,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1814 u100 100),(R Z6807 u24 24),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2635,Z4162⟩,⟨⟨Z802,(R (R Z5308 u22 22) u124 124),Z802,Z802⟩,⟨(R u7 Z1987 7),Z7267,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2764,Z4654⟩,⟨⟨Z1015,Z5454,Z1015,Z1015⟩,⟨Z2220,(R Z7710 u24 24),Z2220,Z2220⟩,(R (R Z3069 u124 124) u127 127),(R Z4817 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1074,(R Z5501 u124 124),Z1074,Z1074⟩,⟨(R u36 Z2244 36),(R Z7781 u31 31),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3427⟩,⟨⟨(R u1 Z398 1),(R Z5073 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5812 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3863⟩,⟨⟨(R Z598 u92 92),(R (R Z5204 u22 22) u26 26),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u36 Z1835 36),Z6860,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2662,(R Z4274 u26 26)⟩,⟨⟨Z897,(R Z5364 u26 26),Z897,Z897⟩,⟨Z2058,(R Z7461 u16 16),Z2058,Z2058⟩,(R Z2872 u127 127),(R Z4751 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5582 u29 29) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2260 36),Z7808,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3677⟩,⟨⟨Z479,Z5095,Z479,Z479⟩,⟨(R u65 Z1701 65),(R Z5848 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2541 121),Z4010⟩,⟨⟨Z679,(R (R Z5232 u22 22) u29 29),Z679,Z679⟩,⟨Z1903,Z6911,Z1903,Z1903⟩,(R u36 Z2678 36),(R Z4400 u29 29)⟩,⟨⟨Z948,(R Z5383 u26 26),Z948,Z948⟩,⟨(R u121 Z2117 121),(R Z7520 u24 24),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2914,(R Z4775 u22 22)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4946 u14 14) u26 26),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1229 u96 96),Z5755,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7831,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3759⟩,⟨⟨Z529,Z5153,Z529,Z529⟩,⟨(R (R Z1761 u66 66) u100 100),Z6756,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,Z2590,(R Z4086 u14 14)⟩,⟨⟨(R u71 Z745 71),(R (R Z5283 u22 22) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7198 u16 16),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z2717 u100 100) u124 124),Z4598⟩,⟨⟨Z980,(R (R Z5401 u26 26) u124 124),Z980,Z980⟩,⟨Z2177,Z7632,Z2177,Z2177⟩,(R u63 (R u57 Z3019 57) 63),(R Z4796 u26 26)⟩⟩,⟨⟨⟨(R u71 Z333 71),(R (R Z5010 u14 14) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5784 u124 124),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2428,Z3808⟩,⟨⟨(R u28 Z566 28),Z5180,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u36 Z1819 36),Z6827,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2643,Z4180⟩,⟨⟨(R Z809 u96 96),(R Z5317 u26 26),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u71 Z2007 71),Z7285,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2770 u118 118) u125 125),(R Z4668 u124 124)⟩,⟨⟨(R Z1021 u92 92),Z5466,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2224,(R Z7719 u24 24),Z2224,Z2224⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4857 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1051,Z5476,Z1051,Z1051⟩,⟨Z2233,(R Z7729 u24 24),Z2233,Z2233⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨(R u71 Z363 71),(R Z5030 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5793,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2438,Z3828⟩,⟨⟨Z579,(R Z5188 u124 124),Z579,Z579⟩,⟨(R u36 Z1824 36),(R Z6837 u24 24),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2648,(R Z4196 u22 22)⟩,⟨⟨(R u65 Z843 65),(R Z5322 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2018 71),(R Z7420 u16 16),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 Z2830 63),Z4700⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4894,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z5533 u29 29),Z1114,Z1114⟩,⟨Z2249,(R Z7790 u31 31),Z2249,Z2249⟩,Z3649⟩,⟨⟨(R u65 Z428 65),(R Z5080 u26 26),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5821 u124 124),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u128 Z2497 128),Z3881⟩,⟨⟨Z631,(R Z5213 u22 22),Z631,Z631⟩,⟨(R u36 Z1840 36),Z6867,(R u36 Z1840 36),(R u36 Z1840 36)⟩,Z2667,(R Z4286 u26 26)⟩,⟨⟨Z908,(R Z5370 u26 26),Z908,Z908⟩,⟨(R Z2077 u100 100),(R Z7473 u16 16),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2878,Z4759⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4932 u14 14) u22 22),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5730 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2275,Z7815,Z2275,Z2275⟩,Z3713⟩,⟨⟨(R Z490 u66 66),(R Z5100 u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1720,(R Z5864 u124 124),Z1720,Z1720⟩,(R u121 Z2550 121),Z4028⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5266 u22 22) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1914,Z7012,Z1914,Z1914⟩,(R u36 Z2683 36),Z4562⟩,⟨⟨Z961,(R (R Z5388 u26 26) u124 124),Z961,Z961⟩,⟨(R u121 Z2126 121),(R Z7599 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2927 u118 118),(R (R Z4782 u22 22) u124 124)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4955 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1256 u26 26) u29 29),Z5763,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2339,Z7843,Z2339,Z2339⟩,Z3776⟩,⟨⟨Z540,Z5160,Z540,Z540⟩,⟨(R u36 Z1773 36),(R (R Z6784 u16 16) u31 31),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2610 u122 122),(R Z4128 u26 26)⟩,⟨⟨Z754,(R (R Z5290 u22 22) u124 124),Z754,Z754⟩,⟨Z1957,(R Z7243 u24 24),Z1957,Z1957⟩,(R (R Z2741 u54 54) u61 61),Z4624⟩,⟨⟨Z1000,(R Z5408 u26 26),Z1000,Z1000⟩,⟨Z2189,Z7682,Z2189,Z2189⟩,(R u63 (R u57 Z3030 57) 63),Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4871,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1058,(R Z5486 u124 124),Z1058,Z1058⟩,⟨Z2237,(R Z7771 u31 31),Z2237,Z2237⟩,Z3341⟩,⟨⟨(R u71 Z367 71),(R (R Z5045 u14 14) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5799,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R Z2451 u127 127),Z3837⟩,⟨⟨Z587,(R (R Z5197 u22 22) u26 26),Z587,Z587⟩,⟨(R u36 Z1828 36),(R Z6852 u31 31),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2655,(R (R Z4246 u22 22) u124 124)⟩,⟨⟨(R u65 Z856 65),(R (R Z5330 u26 26) u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2023 71),(R (R Z7439 u16 16) u24 24),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2852,(R Z4722 u124 124)⟩⟩,⟨⟨⟨Z162,(R (R Z4904 u14 14) u22 22),Z162,Z162⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5546 u29 29),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u36 Z2253 36),(R Z7796 u31 31),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3656⟩,⟨⟨Z467,(R Z5084 u26 26),Z467,Z467⟩,⟨(R u1 Z1672 1),(R Z5830 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2502 u110 110),Z3885⟩,⟨⟨Z641,(R (R Z5224 u22 22) u29 29),Z641,Z641⟩,⟨Z1879,Z6875,Z1879,Z1879⟩,Z2671,(R Z4298 u26 26)⟩,⟨⟨(R Z915 u66 66),(R Z5375 u26 26),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R Z2082 u100 100),(R Z7482 u16 16),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R Z2903 u24 24) u64 64),Z4764⟩⟩,⟨⟨⟨Z287,(R (R Z4937 u14 14) u26 26),Z287,Z287⟩,⟨Z1209,Z5743,Z1209,Z1209⟩,⟨(R (R Z2292 u100 100) u124 124),Z7823,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3733⟩,⟨⟨Z503,Z5142,Z503,Z503⟩,⟨Z1729,Z6725,Z1729,Z1729⟩,Z2570,(R Z4042 u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z5271 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1922,Z7032,Z1922,Z1922⟩,Z2693,Z4570⟩,⟨⟨Z968,(R Z5393 u26 26),Z968,Z968⟩,⟨(R (R Z2159 u46 46) u58 58),Z7605,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z2947 57),(R Z4789 u26 26)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4961 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5769,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7849,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3784⟩,⟨⟨Z545,Z5168,Z545,Z545⟩,⟨Z1805,(R Z6789 u16 16),Z1805,Z1805⟩,Z2623,Z4152⟩,⟨⟨Z795,(R (R Z5301 u22 22) u124 124),Z795,Z795⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7263 u31 31),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2757,(R Z4642 u124 124)⟩,⟨⟨Z1008,(R (R Z5413 u26 26) u124 124),Z1008,Z1008⟩,⟨Z2216,(R (R Z7702 u24 24) u31 31),Z2216,Z2216⟩,(R u121 Z3058 121),Z4810⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4883,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1070,Z5496,Z1070,Z1070⟩,⟨Z2241,(R Z7777 u31 31),Z2241,Z2241⟩,Z3378⟩,⟨⟨Z386,(R Z5058 u22 22),Z386,Z386⟩,⟨Z1487,Z5807,Z1487,Z1487⟩,Z2459,Z3860⟩,⟨⟨(R Z595 u92 92),(R (R Z5201 u22 22) u26 26),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u36 Z1832 36),Z6857,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2659,(R Z4270 u26 26)⟩,⟨⟨Z892,(R (R Z5337 u26 26) u29 29),Z892,Z892⟩,⟨(R u36 Z2042 36),(R (R Z7457 u16 16) u31 31),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z2858,(R (R Z4735 u14 14) u26 26)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z4919 u14 14) u124 124),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u7 Z1148 7),(R (R Z5570 u29 29) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2257 36),Z7801,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3671⟩,⟨⟨Z473,Z5092,Z473,Z473⟩,⟨(R u65 Z1695 65),(R Z5841 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2518 57),(R Z3986 u26 26)⟩,⟨⟨Z649,(R (R Z5229 u22 22) u29 29),Z649,Z649⟩,⟨Z1899,Z6881,Z1899,Z1899⟩,Z2675,Z4330⟩,⟨⟨Z942,(R Z5379 u26 26),Z942,Z942⟩,⟨(R u57 Z2095 57),(R Z7486 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2911,(R Z4769 u22 22)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4943 u14 14) u26 26),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1221,(R Z5750 u124 124),Z1221,Z1221⟩,⟨Z2310,Z7828,Z2310,Z2310⟩,Z3739⟩,⟨⟨Z523,Z5150,Z523,Z523⟩,⟨Z1746,Z6744,Z1746,Z1746⟩,(R (R Z2585 u54 54) u58 58),(R Z4062 u14 14)⟩,⟨⟨(R u71 Z739 71),(R (R Z5275 u22 22) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1928,(R Z7075 u16 16),Z1928,Z1928⟩,(R (R Z2713 u100 100) u124 124),(R Z4584 u124 124)⟩,⟨⟨Z974,(R Z5398 u26 26),Z974,Z974⟩,⟨Z2164,Z7627,Z2164,Z2164⟩,(R u121 Z2961 121),(R Z4793 u26 26)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4970 u14 14) u29 29),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1385,Z5780,Z1385,Z1385⟩,(R u63 Z2404 63),Z3803⟩,⟨⟨(R u28 Z556 28),(R Z5176 u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1815 u100 100),Z6810,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2636,Z4168⟩,⟨⟨(R Z805 u96 96),(R (R Z5310 u22 22) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u7 Z1990 7),Z7273,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2766 u118 118) u125 125),Z4656⟩,⟨⟨(R Z1017 u92 92),Z5458,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2221,(R Z7713 u24 24),Z2221,Z2221⟩,(R u28 Z3081 28),(R (R Z4824 u29 29) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4887 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1075,Z5503,Z1075,Z1075⟩,⟨Z2245,(R Z7783 u31 31),Z2245,Z2245⟩,Z3505⟩,⟨⟨(R u65 Z415 65),(R (R Z5074 u26 26) u29 29),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5814 u124 124),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R u128 Z2486 128),Z3866⟩,⟨⟨Z599,(R (R Z5205 u22 22) u26 26),Z599,Z599⟩,⟨(R u36 Z1836 36),Z6861,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2663,(R Z4276 u26 26)⟩,⟨⟨Z899,(R Z5365 u26 26),Z899,Z899⟩,⟨Z2059,(R Z7463 u16 16),Z2059,Z2059⟩,(R Z2873 u127 127),(R Z4752 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4926 u14 14) u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5715 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2261,Z7809,Z2261,Z2261⟩,Z3707⟩,⟨⟨Z482,Z5096,Z482,Z482⟩,⟨(R u65 Z1703 65),(R Z5850 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2542 121),Z4014⟩,⟨⟨Z680,(R (R (R Z5233 u22 22) u29 29) u124 124),Z680,Z680⟩,⟨Z1905,Z6912,Z1905,Z1905⟩,Z2679,(R (R Z4416 u29 29) u124 124)⟩,⟨⟨Z950,(R Z5384 u26 26),Z950,Z950⟩,⟨(R u121 Z2119 121),(R Z7569 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u128 Z2921 128),(R Z4777 u22 22)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4947 u14 14) u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1230 u96 96),Z5757,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7832,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3760⟩,⟨⟨Z531,(R Z5155 u124 124),Z531,Z531⟩,⟨(R (R Z1762 u66 66) u100 100),Z6757,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2596,(R Z4098 u14 14)⟩,⟨⟨(R u71 Z746 71),(R Z5286 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7199 u16 16),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z2718 u100 100) u124 124),Z4600⟩,⟨⟨Z986,(R Z5403 u26 26),Z986,Z986⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7656 u31 31),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u57 Z3020 57),(R (R Z4797 u26 26) u124 124)⟩⟩,⟨⟨⟨Z334,(R Z5012 u14 14),Z334,Z334⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z5786 u124 124),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2429,Z3823⟩,⟨⟨Z573,(R Z5181 u124 124),Z573,Z573⟩,⟨(R u36 Z1820 36),(R Z6831 u24 24),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2644,(R Z4182 u124 124)⟩,⟨⟨(R Z810 u96 96),(R Z5318 u26 26),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u71 Z2010 71),Z7287,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2771 u125 125),Z4674⟩,⟨⟨(R Z1022 u92 92),(R Z5471 u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2225,(R Z7722 u24 24),Z2225,Z2225⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z4859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4866 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1053,Z5477,Z1053,Z1053⟩,⟨Z2234,(R Z7730 u24 24),Z2234,Z2234⟩,Z3323⟩,⟨⟨(R u71 Z364 71),(R Z5036 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5794 u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2440,Z3829⟩,⟨⟨Z581,(R Z5190 u124 124),Z581,Z581⟩,⟨(R u36 Z1825 36),(R Z6848 u31 31),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2649,(R Z4220 u22 22)⟩,⟨⟨(R u65 Z847 65),(R Z5323 u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2019 71),(R (R Z7423 u16 16) u24 24),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 Z2836 63),(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4896 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5540 u29 29) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2250 36),(R Z7791 u31 31),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3652⟩,⟨⟨(R u65 Z431 65),(R Z5081 u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5823,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2498,Z3882⟩,⟨⟨Z632,(R Z5214 u22 22),Z632,Z632⟩,⟨(R u36 Z1842 36),Z6869,(R u36 Z1842 36),(R u36 Z1842 36)⟩,Z2668,(R Z4290 u26 26)⟩,⟨⟨(R Z911 u66 66),(R (R Z5371 u26 26) u124 124),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z2078 u100 100),(R Z7477 u16 16),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2884,Z4761⟩⟩,⟨⟨⟨Z247,(R (R Z4933 u14 14) u22 22),Z247,Z247⟩,⟨(R u71 Z1174 71),(R Z5736 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2281,Z7816,Z2281,Z2281⟩,Z3716⟩,⟨⟨(R Z491 u66 66),(R (R Z5113 u29 29) u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u36 Z1723 36),(R Z5866 u124 124),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u121 Z2551 121),Z4030⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5268 u22 22),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1919,Z7014,Z1919,Z1919⟩,Z2684,Z4564⟩,⟨⟨Z964,(R Z5390 u26 26),Z964,Z964⟩,⟨(R u121 Z2128 121),(R Z7601 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2939 57),(R Z4784 u26 26)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4956 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z5764,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7844,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3778⟩,⟨⟨Z541,Z5161,Z541,Z541⟩,⟨Z1791,(R Z6785 u16 16),Z1791,Z1791⟩,(R (R Z2611 u118 118) u122 122),(R Z4136 u29 29)⟩,⟨⟨Z785,(R Z5293 u22 22),Z785,Z785⟩,⟨Z1963,(R Z7244 u24 24),Z1963,Z1963⟩,(R (R Z2743 u54 54) u61 61),Z4628⟩,⟨⟨Z1002,(R Z5409 u26 26),Z1002,Z1002⟩,⟨Z2207,Z7685,Z2207,Z2207⟩,(R u63 (R u57 Z3031 57) 63),Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4874 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1060,Z5488,Z1060,Z1060⟩,⟨Z2238,(R Z7772 u31 31),Z2238,Z2238⟩,Z3351⟩,⟨⟨(R u71 Z368 71),(R (R Z5049 u14 14) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5800 u124 124),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R Z2452 u127 127),Z3854⟩,⟨⟨Z590,(R (R Z5198 u22 22) u26 26),Z590,Z590⟩,⟨(R u36 Z1829 36),(R Z6854 u31 31),(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2656,(R (R Z4248 u22 22) u124 124)⟩,⟨⟨(R Z859 u89 89),(R (R Z5332 u26 26) u29 29),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z2024,(R (R Z7440 u16 16) u24 24),Z2024,Z2024⟩,Z2854,(R Z4724 u124 124)⟩⟩,⟨⟨⟨Z184,(R (R Z4905 u14 14) u26 26),Z184,Z184⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5549 u29 29) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2254,Z7798,Z2254,Z2254⟩,Z3658⟩,⟨⟨Z469,(R Z5085 u26 26),Z469,Z469⟩,⟨(R u65 Z1689 65),(R Z5833 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2507,Z3978⟩,⟨⟨Z644,(R (R Z5225 u22 22) u29 29),Z644,Z644⟩,⟨Z1894,Z6876,Z1894,Z1894⟩,(R u36 Z2672 36),(R (R Z4306 u26 26) u124 124)⟩,⟨⟨(R Z916 u66 66),(R Z5376 u26 26),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z2083,(R Z7483 u16 16),Z2083,Z2083⟩,(R (R (R Z2904 u24 24) u54 54) u64 64),Z4765⟩⟩,⟨⟨⟨Z288,(R (R (R Z4938 u14 14) u26 26) u29 29),Z288,Z288⟩,⟨Z1212,(R Z5745 u124 124),Z1212,Z1212⟩,⟨(R (R Z2293 u100 100) u124 124),Z7824,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3735⟩,⟨⟨Z514,Z5144,Z514,Z514⟩,⟨Z1732,Z6726,Z1732,Z1732⟩,(R (R Z2581 u54 54) u58 58),(R Z4050 u14 14)⟩,⟨⟨(R u7 Z723 7),(R Z5272 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1923,Z7034,Z1923,Z1923⟩,Z2696,Z4572⟩,⟨⟨Z969,(R Z5394 u26 26),Z969,Z969⟩,⟨(R Z2160 u58 58),Z7607,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4790 u26 26)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4962 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R Z5772 u124 124),Z1341,Z1341⟩,⟨(R Z2347 u125 125),Z7850,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3787⟩,⟨⟨Z546,(R Z5170 u124 124),Z546,Z546⟩,⟨Z1808,(R Z6791 u16 16),Z1808,Z1808⟩,Z2632,Z4154⟩,⟨⟨Z797,(R Z5304 u22 22),Z797,Z797⟩,⟨(R (R Z1975 u110 110) u118 118),Z7265,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2758,Z4650⟩,⟨⟨Z1009,(R (R Z5415 u26 26) u124 124),Z1009,Z1009⟩,⟨Z2217,(R Z7707 u24 24),Z2217,Z2217⟩,(R u121 Z3059 121),(R Z4811 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R Z5497 u124 124),Z1072,Z1072⟩,⟨Z2242,(R Z7778 u31 31),Z2242,Z2242⟩,Z3386⟩,⟨⟨(R u1 Z389 1),(R (R Z5059 u22 22) u29 29),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5809 u124 124),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R (R Z2475 u46 46) u64 64),Z3861⟩,⟨⟨(R Z596 u92 92),(R (R Z5202 u22 22) u26 26),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u36 Z1833 36),Z6858,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2660,(R Z4271 u26 26)⟩,⟨⟨Z894,(R (R (R Z5338 u26 26) u29 29) u124 124),Z894,Z894⟩,⟨Z2044,(R (R Z7458 u16 16) u31 31),Z2044,Z2044⟩,Z2863,(R Z4736 u14 14)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R (R (R Z4921 u14 14) u22 22) u26 26),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R u71 Z1158 71),(R (R Z5575 u29 29) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2258,Z7804,Z2258,Z2258⟩,Z3672⟩,⟨⟨Z476,Z5093,Z476,Z476⟩,⟨(R u65 Z1698 65),Z5844,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2535 121),(R Z3988 u26 26)⟩,⟨⟨Z650,(R (R Z5230 u22 22) u29 29),Z650,Z650⟩,⟨Z1900,Z6883,Z1900,Z1900⟩,(R u36 Z2676 36),Z4342⟩,⟨⟨Z945,(R (R Z5380 u26 26) u124 124),Z945,Z945⟩,⟨(R u121 Z2112 121),(R Z7490 u24 24),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u128 Z2912 128),(R (R Z4770 u22 22) u29 29)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4944 u14 14) u26 26),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1224,Z5753,Z1224,Z1224⟩,⟨(R (R Z2316 u46 46) u61 61),Z7829,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3756⟩,⟨⟨Z525,Z5151,Z525,Z525⟩,⟨Z1755,(R Z6749 u16 16),Z1755,Z1755⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4068 u14 14) u29 29)⟩,⟨⟨(R u71 Z740 71),(R Z5277 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1931,(R Z7077 u16 16),Z1931,Z1931⟩,(R Z2714 u124 124),Z4594⟩,⟨⟨(R u28 Z978 28),(R Z5399 u26 26),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2166,Z7628,Z2166,Z2166⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4794 u26 26)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4973 u14 14) u29 29),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1386,(R Z5781 u124 124),Z1386,Z1386⟩,(R u63 Z2407 63),Z3805⟩,⟨⟨(R u28 Z560 28),Z5178,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1816 u100 100),Z6811,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2637,Z4170⟩,⟨⟨(R Z807 u96 96),(R (R Z5313 u26 26) u29 29),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u7 Z1993 7),Z7274,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2767 u118 118) u125 125),Z4658⟩,⟨⟨(R Z1018 u92 92),(R Z5462 u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2222,(R Z7714 u24 24),Z2222,Z2222⟩,(R u28 Z3091 28),Z4852⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4889,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5504 u124 124),Z1103,Z1103⟩,⟨Z2246,(R Z7785 u31 31),Z2246,Z2246⟩,Z3524⟩,⟨⟨(R u65 Z418 65),(R Z5077 u26 26),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5817,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2487,Z3868⟩,⟨⟨Z626,(R (R (R Z5206 u22 22) u26 26) u124 124),Z626,Z626⟩,⟨(R u36 Z1837 36),Z6864,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2664,(R Z4278 u26 26)⟩,⟨⟨Z901,(R Z5366 u26 26),Z901,Z901⟩,⟨Z2070,(R Z7466 u16 16),Z2070,Z2070⟩,(R Z2875 u127 127),Z4753⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4927 u14 14) u22 22),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z5717,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2262 36),Z7810,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3708⟩,⟨⟨Z485,Z5097,Z485,Z485⟩,⟨(R u65 Z1704 65),Z5854,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2544 121),Z4018⟩,⟨⟨Z683,(R Z5258 u22 22),Z683,Z683⟩,⟨Z1908,(R Z6939 u16 16),Z1908,Z1908⟩,(R u36 Z2680 36),Z4536⟩,⟨⟨Z952,(R Z5385 u26 26),Z952,Z952⟩,⟨(R u121 Z2121 121),(R Z7584 u24 24),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z2922 128),(R Z4778 u22 22)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z4948 u14 14) u26 26),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1232 u96 96),Z5758,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2332,Z7834,Z2332,Z2332⟩,Z3762⟩,⟨⟨Z532,Z5157,Z532,Z532⟩,⟨(R Z1763 u66 66),Z6759,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2602,(R Z4102 u14 14)⟩,⟨⟨(R u71 Z748 71),(R Z5287 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7200 u16 16),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2719,Z4602⟩,⟨⟨(R u28 Z990 28),(R Z5404 u26 26),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7658 u31 31),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u57 Z3021 57),Z4802⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5017 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1390 u89 89) u92 92),Z5790,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,Z2431,Z3824⟩,⟨⟨Z574,Z5183,Z574,Z574⟩,⟨(R u36 Z1821 36),(R Z6834 u24 24),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2645,(R Z4184 u124 124)⟩,⟨⟨Z811,(R Z5319 u26 26),Z811,Z811⟩,⟨(R u71 Z2012 71),Z7288,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2825,Z4676⟩,⟨⟨Z1023,Z5473,Z1023,Z1023⟩,⟨Z2228,(R Z7723 u24 24),Z2228,Z2228⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z4861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35143 ok35143)
