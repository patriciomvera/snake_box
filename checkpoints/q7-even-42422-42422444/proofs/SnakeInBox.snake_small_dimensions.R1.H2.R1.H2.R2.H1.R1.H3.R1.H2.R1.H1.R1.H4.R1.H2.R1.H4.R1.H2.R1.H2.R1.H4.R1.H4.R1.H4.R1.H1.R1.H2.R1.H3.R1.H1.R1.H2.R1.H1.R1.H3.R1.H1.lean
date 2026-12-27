import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s39190 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 16107044888) (lf 1400995) (lf 1400995)) (node (lf 14564237449) (lf 7896161325630509187124) (lf 14564237449) (lf 14564237449)) (node (lf 13134604255219359170628) (lf 1103458883646619656) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827026571307) (lf 7527091322972686172188) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396644407632502292496) (lf 9150611981338590085174) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906726093) (lf 7231754255613330292744) (lf 15906726093) (lf 15906726093))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 8855234388183685070992) (lf 7822239234749645635624) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610110881943) (lf 125358687682646) (lf 122610110881943) (lf 122610110881943)) (node (lf 974965) (lf 5903633724897170210836) (lf 974965) (lf 974965))) (node (node (lf 10671579283) (lf 1053967666190827620) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705567) (lf 7822338316140471222316) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701855) (lf 8634085149367948017748) (lf 69825498701855) (lf 69825498701855)) (node (lf 1810621) (lf 999890383050096678) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 15369314437) (lf 1117009263874179096) (lf 15369314437) (lf 15369314437)) (node (lf 13893198019) (lf 9150611980239078457396) (lf 13893198019) (lf 13893198019)) (node (lf 127008828350631) (lf 134699570151436) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385035) (lf 3506533) (lf 385035) (lf 385035)) (node (lf 1053944579064422562) (lf 123155772080156) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15101206673) (lf 8412634134196832010298) (lf 15101206673) (lf 15101206673)) (node (lf 61030076833839) (lf 6494001586253917896712) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 954848892909928580) (lf 1008892087498440732) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228309031) (lf 139649252048936) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769431) (lf 139653278580836) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859795) (lf 7674755343157132083220) (lf 1859795) (lf 1859795))) (node (node (lf 103914386186381) (lf 1144000075715018776) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 9150548925446248644652) (lf 15235342531) (lf 15235342531)) (node (lf 14967038159) (lf 9150666041026793046100) (lf 14967038159) (lf 14967038159)) (node (lf 17249067249) (lf 1071964470836232254) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 10000375941) (lf 3277119) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 1053968763756265496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082885) (lf 112162400469046) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 1103490770289606676) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927837191354318982) (lf 3309935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 8412670146501176623132) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 9371954898024021098554) (lf 48933972369477) (lf 48933972369477)) (node (lf 140203773485287) (lf 5903624713299868942348) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 819742003734659206) (lf 1053941277911760948) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120606761) (lf 9150638995239772962856) (lf 8120606761) (lf 8120606761)) (node (lf 14967087307) (lf 9150539935839179931724) (lf 14967087307) (lf 14967087307)) (node (lf 8523800663) (lf 82470351912982) (lf 8523800663) (lf 8523800663))) (node (node (lf 2080595991) (lf 1144008871808172056) (lf 2080595991) (lf 2080595991)) (node (lf 15369674949) (lf 100067638165556) (lf 15369674949) (lf 15369674949)) (node (lf 12986944728738600517664) (lf 8634103170363527299168) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227913) (lf 1071978764487606334) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79790579942186610048679940) (lf 3457357) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670247) (lf 8412490002516081475612) (lf 3288670247) (lf 3288670247)) (node (lf 6375989319) (lf 8265096208204882935862) (lf 6375989319) (lf 6375989319)) (node (lf 1071986469458493610) (lf 1103500666699710496) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940553) (lf 3449251) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 9371981903129110954012) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 117661435084876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856716849) (lf 7453160222693544607756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677893641) (lf 15435874315) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 9371765739143089799212) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 8855473095452583051340) (lf 6510321693) (lf 6510321693)) (node (lf 1007675) (lf 747685503234785312) (lf 1007675) (lf 1007675))) (node (node (lf 53328528777233) (lf 1116992771199516696) (lf 53328528777233) (lf 53328528777233)) (node (lf 14430036163) (lf 116560312827956) (lf 14430036163) (lf 14430036163)) (node (lf 6913040483) (lf 9371981942711529554020) (lf 6913040483) (lf 6913040483)) (lf 3227927)))) (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 963882476215304216) (lf 15235113123) (lf 15235113123)) (node (lf 118760544960648) (lf 8634031088580233429044) (lf 118760544960648) (lf 118760544960648)) (node (lf 1099008066820260036) (lf 134699301715976) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112711552868493) (lf 3277151) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218878664867) (lf 9371765730346996776988) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027448525) (lf 9150639002936354357302) (lf 14027448525) (lf 14027448525)) (node (lf 16175177901) (lf 5534689829625983565832) (lf 16175177901) (lf 16175177901))) (node (node (lf 46732801155093) (lf 128651921014795) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 8633913988392851816488) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 136353804124246) (lf 118211661586583) (lf 118211661586583)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947))) (node (node (lf 1286173) (lf 1080992562489983082) (lf 1286173) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 8633995055385167888428) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357932668928030) (lf 8486529211176512684116) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 14093884496544902529118) (lf 972870983906476074) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 873787397950718084) (lf 3473717) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369412741) (lf 1035945568885194776) (lf 15369412741) (lf 15369412741)) (node (lf 1679437) (lf 9150620987438333214772) (lf 1679437) (lf 1679437)) (node (lf 127008761233574) (lf 1103496267310956556) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 647215) (lf 3457383) (lf 647215) (lf 647215)) (node (lf 33538124898317) (lf 131951865233436) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 7896161328929044070458) (lf 1728595) (lf 1728595)) (node (lf 110621361578709332567638062) (lf 7969786148149640167432) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954862087519248516) (lf 810740300963545128) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12282282134) (lf 9150503887250951602216) (lf 12282282134) (lf 12282282134)) (node (lf 53332287332377) (lf 139653412798566) (lf 53332287332377) (lf 53332287332377)) (node (lf 958565) (lf 720658407912374294) (lf 958565) (lf 958565))) (node (node (lf 103914386137229) (lf 963862685005709336) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 8634103141776224976940) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 8634085150467459645526) (lf 17114587295) (lf 17114587295)) (node (lf 17248952545) (lf 1071965570347876414) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774371) (lf 1080992560946429976) (lf 127004935774371) (lf 127004935774371)) (node (lf 8707800064226900869260) (lf 125356540198966) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 61030211084387) (lf 1103512760522489876) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 2214731785) (lf 3441009) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 9150539909450900865052) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 9150611983537613340730) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773485231) (lf 666609714825691148) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7896026205551422750854) (lf 12214919222) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1405189058061467672) (lf 7527082324569524437036) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 14967005387) (lf 8412724216084984234060) (lf 14967005387) (lf 14967005387)) (node (lf 7986667575) (lf 7674755344256643710998) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375596055) (lf 1026919677798285336) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 8633895980591412068404) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025179297) (lf 8634112177562782056544) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178765) (lf 8781650087062056714310) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061028098951421958) (lf 3244369) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7046766631) (lf 98966515908636) (lf 7046766631) (lf 7046766631)) (node (lf 14027448519) (lf 8855392018564662329398) (lf 14027448519) (lf 14027448519)) (node (lf 7584194667) (lf 1103496269055787046) (lf 7584194667) (lf 7584194667))) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215841098488869093392) (lf 9150666010240467468316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834291348) (lf 128656551526476) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13577312604388730732592) (lf 7969687071156861091852) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972959257) (lf 16644104312) (lf 5972959257) (lf 5972959257)) (node (lf 4094074925) (lf 9150422824656682041388) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 9150639015030982262860) (lf 1843421) (lf 1843421)) (node (lf 893021) (lf 882793492458749984) (lf 893021) (lf 893021))) (node (node (lf 123705863954589) (lf 963872580610506776) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503909063) (lf 126455917625396) (lf 15503909063) (lf 15503909063)) (node (lf 15772459235) (lf 9150666049822886068324) (lf 15772459235) (lf 15772459235)) (lf 3162395)))) (node (node (node (node (lf 548883) (lf 3260715) (lf 548883) (lf 548883)) (node (lf 12148121763) (lf 1117004865827602456) (lf 12148121763) (lf 12148121763)) (node (lf 12175202411205714526218) (lf 8634040095779488186420) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 65427989127239) (lf 1103463281961631756) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 112711552966797) (lf 3408225) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204227498147) (lf 8412553052910864777244) (lf 129204227498147) (lf 129204227498147)) (node (lf 16174948559) (lf 117660227125306) (lf 16174948559) (lf 16174948559)) (node (lf 8855504637150434525356) (lf 675614715057192968) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339626131) (lf 196615) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187605) (lf 116559507521576) (lf 3557187605) (lf 3557187605)) (node (lf 999917878962176150) (lf 128657893703776) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1007699) (lf 720657308400746516) (lf 1007699) (lf 1007699))) (node (node (lf 18143888187405) (lf 10469212184) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 7896161321232462676012) (lf 5033746499) (lf 5033746499)) (node (lf 15101321423) (lf 9371972926716181774420) (lf 15101321423) (lf 15101321423)) (node (lf 115457101795695841518534718) (lf 972870984980430890) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682362589316) (lf 1026943867054456856) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 51132458688581) (lf 9371999930721760002100) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500755045) (lf 1103464382010146836) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433745) (lf 3391851) (lf 1433745) (lf 1433745)) (node (lf 11068532865974057410572) (lf 8265060165114212745244) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14295916739) (lf 8855392020763685584954) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735787) (lf 1071931485487349768) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84022336846697872777953286) (lf 1080956277062172683) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282282134) (lf 8634040089182418419752) (lf 12282282134) (lf 12282282134)) (node (lf 123709622509781) (lf 136355548954736) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007269) (lf 7969741119849947774998) (lf 2007269) (lf 2007269))) (node (node (lf 8117414157133615939724) (lf 1116985074618007576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295802051) (lf 8855473077860397006892) (lf 14295802051) (lf 14295802051)) (node (lf 1843297) (lf 8634103164865969160278) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 1071967769371164734) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 3293511) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 92369446043676) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695823) (lf 136351656640566) (lf 1695823) (lf 1695823)) (node (lf 109412288176133265261412394) (lf 134700241240086) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5436088337) (lf 3391859) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 8412724189696705167388) (lf 4228243495) (lf 4228243495)) (node (lf 102762974708232082422267924) (lf 9371981919621785370682) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8855513644349823500462) (lf 7674512144379207122956) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143619768329) (lf 12482723851) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 8633886968994110799916) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060556353738) (lf 9150593979034708475980) (lf 122060556353738) (lf 122060556353738)) (node (lf 13872496543863466164312) (lf 7969714100451206758426) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966595743) (lf 918834384642424856) (lf 14966595743) (lf 14966595743)) (node (lf 56630687883331) (lf 8264979113515059462196) (lf 56630687883331) (lf 56630687883331)) (node (lf 141302345441441) (lf 8855491120846208843872) (lf 141302345441441) (lf 141302345441441)) (lf 3211535))) (node (node (node (lf 756683911430455428) (lf 3391829) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128457) (lf 8412526031313100505116) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972619) (lf 9150548930943806783542) (lf 14966972619) (lf 14966972619)) (node (lf 7584194661) (lf 134704133701694) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 7527046293573482151976) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775720983) (lf 123159530176596) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057660081) (lf 8781442889593360089100) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404098780955983101962) (lf 1008918473160097799) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12685107373) (lf 117659287601196) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 8265105231896812109908) (lf 15101305045) (lf 15101305045)) (node (lf 2105589) (lf 999887084515213344) (lf 2105589) (lf 2105589))) (node (node (lf 123156108132508) (lf 1144016568389681176) (lf 123156108132508) (lf 123156108132508)) (node (lf 14027382981) (lf 139650057355316) (lf 14027382981) (lf 14027382981)) (node (lf 15504007363) (lf 9150639029324633423974) (lf 15504007363) (lf 15504007363)) (lf 3391773)))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 1335429) (lf 1335429)) (node (lf 11611218053) (lf 1026937269984591896) (lf 11611218053) (lf 11611218053)) (node (lf 129206509478091) (lf 8634085131775761973300) (lf 129206509478091) (lf 129206509478091)) (node (lf 108203214782563847118798918) (lf 720652914447876108) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918828892453707908) (lf 3375461) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 837765199746654370) (lf 9371783744745506291740) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 132506252353741) (lf 128655343566906) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574823) (lf 7969687068957837836296) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525670533) (lf 819740903148535836) (lf 117108525670533) (lf 117108525670533)) (node (lf 134153036538004) (lf 126455112319016) (lf 134153036538004) (lf 134153036538004)) (node (lf 1777753) (lf 126459138850916) (lf 1777753) (lf 1777753)) (node (lf 679987) (lf 8781370836397368541204) (lf 679987) (lf 679987))) (node (node (lf 85837127663781805736230924) (lf 1035913683047514136) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161584323) (lf 8634031084182186917932) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862871) (lf 9371981933915436531796) (lf 140202833862871) (lf 140202833862871)) (node (lf 17181958366) (lf 1071953475720249392) (lf 17181958366) (lf 17181958366)))) (node (node (node (lf 9463472261) (lf 3473723) (lf 9463472261) (lf 9463472261)) (node (lf 56627600613411) (lf 1144037459110920216) (lf 56627600613411) (lf 56627600613411)) (node (lf 51132458639373) (lf 102266795671606) (lf 51132458639373) (lf 51132458639373)) (node (lf 66527500754985) (lf 1103473178103300116) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695879) (lf 3539307) (lf 1695879) (lf 1695879)) (node (lf 11611234445) (lf 8855355975473992138780) (lf 11611234445) (lf 11611234445)) (node (lf 14430134419) (lf 9150548933142830039098) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058063) (lf 936823496263729160) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84023517546408279781031942) (lf 954862086109429812) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691323417) (lf 8855464068462118993960) (lf 3691323417) (lf 3691323417)) (node (lf 15101272277) (lf 8412670172889455689804) (lf 15101272277) (lf 15101272277)) (node (lf 8121147495) (lf 891795194289569814) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846491) (lf 963864884028997656) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 9371999926323713490988) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018337) (lf 9371981935014948159574) (lf 53332690018337) (lf 53332690018337)) (node (lf 3514795) (lf 1071971067906097214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 9150341751067296202780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449747535) (lf 8412634131997808754742) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962027) (lf 87968782467104) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456909) (lf 3252619) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 9150593952646429409308) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 9150666026733141884986) (lf 119311307530389) (lf 119311307530389)) (node (lf 1974385) (lf 8781316788803793485836) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346057) (lf 15033491552) (lf 48929945346057) (lf 48929945346057)) (node (lf 12617998506) (lf 7822239236948668891180) (lf 12617998506) (lf 12617998506)) (node (lf 122059885199514) (lf 8855464088253328293964) (lf 122059885199514) (lf 122059885199514)) (node (lf 16712106200) (lf 999883785980330010) (lf 16712106200) (lf 16712106200))) (node (node (lf 999887088878043286) (lf 1026920777309929496) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12027736550504384708614) (lf 8855274923874838855732) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9445746397716005126304) (lf 9372026976508780085344) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326223))) (node (node (node (lf 614411) (lf 3539285) (lf 614411) (lf 614411)) (node (lf 97318121824393) (lf 9150395794262824747036) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040845519) (lf 8855446061760190873654) (lf 16040845519) (lf 16040845519)) (node (lf 7315693613) (lf 118755511042136) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 8486313014205142695976) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151126) (lf 131955623329876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919390896) (lf 972854491232059404) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671595675) (lf 1053958870097805396) (lf 10671595675) (lf 10671595675)) (node (lf 12684992669) (lf 128654404042796) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 9150548947436481200212) (lf 14832803997) (lf 14832803997)) (node (lf 2007277) (lf 7674638259462424887334) (lf 2007277) (lf 2007277))) (node (node (lf 1335331) (lf 15033171992) (lf 1335331) (lf 1335331)) (node (lf 14027382921) (lf 8486421107193269551156) (lf 14027382921) (lf 14027382921)) (node (lf 8634112179769926238370) (lf 9150666053121420951658) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178785))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (node (lf 1859747) (lf 16643981336) (lf 1859747) (lf 1859747)) (node (lf 14564335753) (lf 8265096207105371308084) (lf 14564335753) (lf 14564335753)) (node (lf 13134604257418382426180) (lf 1103463281693196296) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 81000834017446539126980612) (lf 3342681) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 7822239228152575868956) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716465226540220432) (lf 9150620988537844842550) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906726061) (lf 7453115184498247565320) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801122323) (lf 3506559) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961229026328720) (lf 8264961092519480180776) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 126458199326806) (lf 119311441649815) (lf 119311441649815)) (node (lf 958547) (lf 675621312126959636) (lf 958547) (lf 958547))) (node (node (lf 12550660251) (lf 1080989263955099748) (lf 12550660251) (lf 12550660251)) (node (lf 11732412989545260630046) (lf 8265060173910305767468) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825364418639) (lf 8855446078252865290324) (lf 69825364418639) (lf 69825364418639)) (node (lf 1153055660864929980) (lf 91266444935206) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 1335443) (lf 3326257) (lf 1335443) (lf 1335443)) (node (lf 12148121733) (lf 1144030862041055256) (lf 12148121733) (lf 12148121733)) (node (lf 15772278987) (lf 9371972909123995729972) (lf 15772278987) (lf 15772278987)) (node (lf 131407143297191) (lf 76974068842508) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647179) (lf 3359079) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 125354795368476) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 8633995063081749282874) (lf 16174948497) (lf 16174948497)) (node (lf 69826438324303) (lf 747672309095251976) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954862087519248530) (lf 1026906486007955484) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228309015) (lf 7822338313941447966760) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348761) (lf 128658296356966) (lf 53332287348761) (lf 53332287348761)) (node (lf 16376414418) (lf 1071938082557460500) (lf 16376414418) (lf 16376414418))) (node (node (lf 88521223348365) (lf 819747494782369816) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 8412724198492798189612) (lf 14161633475) (lf 14161633475)) (node (lf 17114587351) (lf 9372026969911710318676) (lf 17114587351) (lf 17114587351)) (node (lf 17249067233) (lf 972886377069330494) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1155205) (lf 3309887) (lf 1155205) (lf 1155205)) (node (lf 88859811120685952419553286) (lf 1080990361923141656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082829) (lf 116560447045686) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196226605860044900) (lf 1103496267847827476) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1187857) (lf 3342703) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8486457122796149047324) (lf 3288719403) (lf 3288719403)) (node (lf 51132995625029) (lf 8486529196882861523002) (lf 51132995625029) (lf 51132995625029)) (node (lf 131407411994831) (lf 6124985642184786214924) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 963857191810515078) (lf 1080962875676033076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120606745) (lf 9371999924124690235432) (lf 8120606745) (lf 8120606745)) (node (lf 14967087259) (lf 9371900864724097204300) (lf 14967087259) (lf 14967087259)) (node (lf 8523800631) (lf 1071939182068744214) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228112411) (lf 12080021528) (lf 4228112411) (lf 4228112411)) (node (lf 14295801989) (lf 7527091336166825705524) (lf 14295801989) (lf 14295801989)) (node (lf 12986944728738600452128) (lf 8855464099248444571744) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260681) (lf 130849266532414) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9739988966106397196292) (lf 3490125) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26940786663433) (lf 8633850931400998748188) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 8412670160794827784246) (lf 7449731143) (lf 7449731143)) (node (lf 1062978719843958954) (lf 1103503965234642976) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879587985) (lf 3473785) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 8855491083462813499420) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 123158993305676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129454063665) (lf 7674521151578461880332) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 15704580202) (lf 5972893717) (lf 5972893717)) (node (lf 4094124085) (lf 102266124582956) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 9150621000632472748108) (lf 6241820749) (lf 6241820749)) (node (lf 1007725) (lf 792721499508572192) (lf 1007725) (lf 1007725))) (node (node (lf 53328528744465) (lf 1144014369366392856) (lf 53328528744465) (lf 53328528744465)) (node (lf 15503777987) (lf 117659824472116) (lf 15503777987) (lf 15503777987)) (node (lf 7181475939) (lf 8855491123045232099428) (lf 7181475939) (lf 7181475939)) (lf 3277079)))) (node (node (node (node (lf 286731) (lf 3326247) (lf 286731) (lf 286731)) (node (lf 11611218083) (lf 1026932871938015256) (lf 11611218083) (lf 11611218083)) (node (lf 118761216065672) (lf 8855392017465150701620) (lf 118761216065672) (lf 118761216065672)) (node (lf 1892455) (lf 1103490769484300296) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3293535) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082665643) (lf 102265050841116) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085573325) (lf 9150666024534118629430) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906676941) (lf 5903624711100845686792) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 92368036757528) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 9150422822457658785832) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 139652339056726) (lf 122609976533143) (lf 122609976533143)) (node (lf 974931) (lf 7969687075554907602964) (lf 974931) (lf 974931))) (node (node (lf 18143888236565) (lf 1144042957273284714) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 8855355984270085161004) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424395685918) (lf 8634103163766457532500) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 14093884496544902529086) (lf 93465468190762) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 810742502202294404) (lf 1080981565829988376) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 44535388921925) (lf 9371981916323250487348) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857387475110) (lf 1103503963892465676) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 81605370723245044590002182) (lf 3178857) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068532865974057410602) (lf 136349911810076) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5839167571) (lf 8265096210403906191418) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332299202606) (lf 792708308187611144) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1237015) (lf 819747500218302504) (lf 1237015) (lf 1237015)) (node (lf 1499302) (lf 8265096200508301541416) (lf 1499302) (lf 1499302)) (node (lf 66526426865689) (lf 131957099724906) (lf 66526426865689) (lf 66526426865689)) (node (lf 958549) (lf 7969714098252183502870) (lf 958549) (lf 958549))) (node (node (lf 6936696433977169445004) (lf 1008898681950502936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55531042021443) (lf 8855464070661142249516) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699579599) (lf 8855446079352376918102) (lf 140202699579599) (lf 140202699579599)) (node (lf 1157564758855909600) (lf 936859778536783934) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 1613957) (lf 3211591) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 1117021358502264856) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854109071898132620) (lf 126456051843126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076604459) (lf 1103469879702585366) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 3457393) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 9371900838335818137628) (lf 3154468903) (lf 3154468903)) (node (lf 51132995510293) (lf 9371972912422530613306) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773452463) (lf 7231790286609372577804) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143619768341) (lf 954863185621057590) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 7822230229749414133804) (lf 1531963) (lf 1531963)) (node (lf 14967005339) (lf 8486511192379956658252) (lf 14967005339) (lf 14967005339)) (node (lf 2039929) (lf 972859989864153110) (lf 2039929) (lf 2039929))) (node (node (lf 6375858207) (lf 1080962874132037656) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 8855256909476329340980) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025113761) (lf 8855473106447699329120) (lf 123710025113761) (lf 123710025113761)) (lf 3195149))) (node (node (node (lf 9731907717) (lf 3293521) (lf 9731907717) (lf 9731907717)) (node (lf 57727112241161) (lf 7527082315773431414812) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966989007) (lf 9150539923744552026166) (lf 14966989007) (lf 14966989007)) (node (lf 7315742821) (lf 93466340605994) (lf 7315742821) (lf 7315742821))) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126824) (lf 9372062967922403770396) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1761367) (lf 136353133035596) (lf 1761367) (lf 1761367)) (node (lf 132507192107217) (lf 720652910354235404) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5972893705) (lf 17046757502) (lf 5972893705) (lf 5972893705)) (node (lf 4094074909) (lf 9371783753541599313964) (lf 4094074909) (lf 4094074909)) (node (lf 1810645) (lf 9371999943915899535436) (lf 1810645) (lf 1810645)) (node (lf 892989) (lf 891800691847708704) (lf 892989) (lf 892989))) (node (node (lf 123705863938193) (lf 1008908577555300376) (lf 123705863938193) (lf 123705863938193)) (node (lf 127008023044291) (lf 128654940913716) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789635) (lf 9372026978707803340900) (lf 15369789635) (lf 15369789635)) (lf 3195163)))) (node (node (node (node (lf 548899) (lf 3375405) (lf 548899) (lf 548899)) (node (lf 15369347235) (lf 1144026463994478616) (lf 15369347235) (lf 15369347235)) (node (lf 99740291179273090748661770) (lf 9150548929844295155764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273252903) (lf 1103464381473275916) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 774704907479523460) (lf 3440993) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129205167038635) (lf 8633913981795782049820) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101206733) (lf 123157785346106) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 7969669054559328321544) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 1105944) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074901) (lf 117659019165736) (lf 4094074901) (lf 4094074901)) (node (lf 972895731106496662) (lf 131956428636256) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1007667) (lf 7305631310497920057364) (lf 1007667) (lf 1007667))) (node (node (lf 33537050976269) (lf 954848888546885656) (lf 33537050976269) (lf 33537050976269)) (node (lf 5570650179) (lf 8265096202707324796972) (lf 5570650179) (lf 5570650179)) (node (lf 17114603743) (lf 8634112170965712289876) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887647) (lf 972874282441359408) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1409392645) (lf 3309881) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631024772) (lf 1035951066443415576) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 42336231399437) (lf 9150666023434607001652) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498665) (lf 720657312091734036) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695889) (lf 3441003) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 8412634117704157593628) (lf 11879686315) (lf 11879686315)) (node (lf 14295916691) (lf 9150539925943575281722) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090831) (lf 7453367386077380771848) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517438318590189256710) (lf 819754097288069172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421737) (lf 9150548923247225389096) (lf 3691421737) (lf 3691421737)) (node (lf 14564384981) (lf 139654083887216) (lf 14564384981) (lf 14564384981)) (node (lf 2007253) (lf 8191102048734865047574) (lf 2007253) (lf 2007253))) (node (node (lf 8117414155484147122316) (lf 810742494416699416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369543875) (lf 9150620983040286703660) (lf 15369543875) (lf 15369543875)) (node (lf 53332690051161) (lf 8855464093750886432854) (lf 53332690051161) (lf 53332690051161)) (node (lf 3350935) (lf 972891874627551294) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3342663) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 7527028272577902870556) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 139650191573046) (lf 5436465227) (lf 5436465227)) (node (lf 109412288167125515646877738) (lf 82471626981398) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5436219409) (lf 3424627) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 8486511165991677591580) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726246480931749908) (lf 8855491099955487916090) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372026984762365821102) (lf 7969660049559096819724) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2214797335) (lf 14228185172) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 8855247897879028072492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122060556353690) (lf 9371954907919625748556) (lf 122060556353690) (lf 122060556353690)) (node (lf 140754200461528) (lf 7969786158045244817434) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10671579287) (lf 954863182198259736) (lf 10671579287) (lf 10671579287)) (node (lf 56630687948871) (lf 8412553066105004310580) (lf 56630687948871) (lf 56630687948871)) (node (lf 9445746397716005191888) (lf 9150639026026098540640) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244303))) (node (node (node (lf 106507) (lf 3424597) (lf 106507) (lf 106507)) (node (lf 7046766601) (lf 8486313007608072929308) (lf 7046766601) (lf 7046766601)) (node (lf 16040714443) (lf 9371909859828724056118) (lf 16040714443) (lf 16040714443)) (node (lf 7584194637) (lf 134705073340478) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 8855211866882985787432) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106488855) (lf 125358553464916) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419117745) (lf 882782497342472204) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10404224882845128286218) (lf 1008918473160097803) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685107357) (lf 123156845821996) (lf 12685107357) (lf 12685107357)) (node (lf 15101305037) (lf 8412679184486756958292) (lf 15101305037) (lf 15101305037)) (node (lf 2105581) (lf 87967910051872) (lf 2105581) (lf 2105581))) (node (node (lf 1008894837821505680) (lf 13690830872) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14564253893) (lf 7822338320538517733428) (lf 14564253893) (lf 14564253893)) (node (lf 15504007331) (lf 9150666050922397696102) (lf 15504007331) (lf 15504007331)) (lf 3440925)))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 15369347241) (lf 1035944469373550616) (lf 15369347241) (lf 15369347241)) (node (lf 13758980291) (lf 8486529193584326639668) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798886) (lf 1103473177566429196) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 253969) (lf 3391845) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 112160655638556) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 123709085556881) (lf 131953878499386) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856897103) (lf 720650711330979848) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117110136348821) (lf 10470088732) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 128654135607336) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 128658162139236) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395718072385586) (lf 972858889278570516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223397525) (lf 1053928081825431576) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 9150539918246993887276) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162911) (lf 8855491114249139077204) (lf 123710025162911) (lf 123710025162911)) (node (lf 140754603065566) (lf 936856480001851454) (lf 140754603065566) (lf 140754603065566)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 1053967664244621336) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 8412553067204515938358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642341) (lf 1103478675661520916) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433759) (lf 3162479) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 9150503880653881835548) (lf 12685025453) (lf 12685025453)) (node (lf 1728707) (lf 9371909862027747311674) (lf 1728707) (lf 1728707)) (node (lf 132507192058031) (lf 972852293282758664) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985488019) (lf 963869285364187188) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120623145) (lf 9150611973642008690728) (lf 8120623145) (lf 8120623145)) (node (lf 16711885013) (lf 8486457149184428113996) (lf 16711885013) (lf 16711885013)) (node (lf 8121147479) (lf 936831191234363414) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846487) (lf 1008900880973791256) (lf 2214846487) (lf 2214846487)) (node (lf 14295867589) (lf 9150666019036560490540) (lf 14295867589) (lf 14295867589)) (node (lf 53332689952801) (lf 9150639020528540401750) (lf 53332689952801) (lf 53332689952801)) (node (lf 3383707) (lf 999917870841004094) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3260747) (lf 1368199) (lf 1368199)) (node (lf 8486322021408760414342) (lf 6641602571436743295004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302214727) (lf 8486421108292781178934) (lf 5302214727) (lf 5302214727)) (node (lf 131407411765419) (lf 134700912328736) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940557) (lf 3375481) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 8634103132980131954716) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 9372026955618059157562) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 5903633720499123699724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5972893719) (lf 15301640199) (lf 5972893719) (lf 5972893719)) (node (lf 12617998490) (lf 8412535047308448284716) (lf 12617998490) (lf 12617998490)) (node (lf 1810525) (lf 9150611993433217990732) (lf 1810525) (lf 1810525)) (node (lf 140754200461528) (lf 84669375168538) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1318945) (lf 1035927976698888216) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511622) (lf 9150422829054728552500) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9445746397715736690848) (lf 9372063005305799114848) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3195157))) (node (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 11879653513) (lf 9371756723147742019612) (lf 11879653513) (lf 11879653513)) (node (lf 8781650092566125297862) (lf 8486529194683838267446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315497005) (lf 5460866824533992112136) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 132503030800529) (lf 8855247895680004816936) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441748167) (lf 136353669906516) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445818464107209818288) (lf 76972793774092) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 102814874558611) (lf 1117009264881107028) (lf 102814874558611) (lf 102814874558611)) (node (lf 851282596235411612) (lf 131952938975276) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832738461) (lf 9371909876321398472788) (lf 14832738461) (lf 14832738461)) (node (lf 2007261) (lf 792724800862027814) (lf 2007261) (lf 2007261))) (node (node (lf 2886000675) (lf 15301640216) (lf 2886000675) (lf 2886000675)) (node (lf 14564253833) (lf 8633995059783214399540) (lf 14564253833) (lf 14564253833)) (node (lf 1876069) (lf 9372026982006338224234) (lf 1876069) (lf 1876069)) (lf 3244321))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 17046683672) (lf 11476983971) (lf 11476983971)) (node (lf 118761216065732) (lf 8412670159695316156468) (lf 118761216065732) (lf 118761216065732)) (node (lf 13134604257418583777348) (lf 1103464381204840456) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 81000834017453136196747268) (lf 3211615) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 8264961085922410414108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716473473078771728) (lf 9371981917422762115126) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177957) (lf 7674476113383164837896) (lf 16175177957) (lf 16175177957))) (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026295952) (lf 8633895973994342301736) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122609976631495) (lf 128657222615126) (lf 122609976631495) (lf 122609976631495)) (node (lf 958515) (lf 6125012668180596998164) (lf 958515) (lf 958515))) (node (node (lf 12550627475) (lf 1144039658738401380) (lf 12550627475) (lf 12550627475)) (node (lf 11732696719070832541726) (lf 8412634126500250615852) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 69825364418591) (lf 9150593983432754987092) (lf 69825364418591) (lf 69825364418591)) (node (lf 2089087) (lf 8781650069469870669862) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 15369412781) (lf 1008923970718318616) (lf 15369412781) (lf 15369412781)) (node (lf 15772246211) (lf 8634112153373526245428) (lf 15772246211) (lf 15772246211)) (node (lf 130857387704518) (lf 882782501033508876) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 385055) (lf 3408231) (lf 385055) (lf 385055)) (node (lf 33538393350187) (lf 126454307012636) (lf 33538393350187) (lf 33538393350187)) (node (lf 132506252353681) (lf 9150503897146556252218) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826438291535) (lf 747672311913824264) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087049461892) (lf 1053928083772227612) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691307031) (lf 8265060171711282511912) (lf 3691307031) (lf 3691307031)) (node (lf 66526426882073) (lf 131956831289446) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007157) (lf 693636810148102166) (lf 2007157) (lf 2007157))) (node (node (lf 121506840682645) (lf 11274616856) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235375299) (lf 8634085127377715462188) (lf 15235375299) (lf 15235375299)) (node (lf 14967038111) (lf 9372062998708729348180) (lf 14967038111) (lf 14967038111)) (node (lf 17249018097) (lf 999907975236206654) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1117019159478976536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 117659958689846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282196226605860044840) (lf 972858891627593748) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1140957193) (lf 3375473) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 8634031075386093895708) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 8634103149472806371386) (lf 46734814781461) (lf 46734814781461)) (node (lf 131407411994799) (lf 6272559594774731063308) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 963870385950048390) (lf 1116991672695062580) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120508441) (lf 9150666016837537234984) (lf 8120508441) (lf 8120508441)) (node (lf 14832787659) (lf 8412679180088710447180) (lf 14832787659) (lf 14832787659)) (node (lf 7986798679) (lf 7453367393773962166294) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596059) (lf 954862082686615576) (lf 6375596059) (lf 6375596059)) (node (lf 15369543813) (lf 7822239241346715402292) (lf 15369543813) (lf 15369543813)) (node (lf 12986944727638820388896) (lf 9150612004428334268512) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293449) (lf 909834883848290372) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061023700435124228) (lf 3178833) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128487) (lf 6715425576528734748700) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449862223) (lf 8486457137089800208438) (lf 7449862223) (lf 7449862223)) (node (lf 1071985919098699946) (lf 87969185464352) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14027071633) (lf 3506553) (lf 14027071633) (lf 14027071633)) (node (lf 62125695688745) (lf 9150638988642703196188) (lf 62125695688745) (lf 62125695688745)) (node (lf 9002984002601856041108) (lf 125358016593996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510992464) (lf 693631312589963276) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797321) (lf 16107044871) (lf 2214797321) (lf 2214797321)) (node (lf 4094124077) (lf 8412553061706957799468) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 9371981929517390020684) (lf 6241820701) (lf 6241820701)) (node (lf 1007709) (lf 792721502327144480) (lf 1007709) (lf 1007709))) (node (node (lf 10625473221738958618640) (lf 12482723864) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14430101703) (lf 123157382692916) (lf 14430101703) (lf 14430101703)) (node (lf 7181492323) (lf 9150639028225121796196) (lf 7181492323) (lf 7181492323)) (lf 3293463)))) (node (node (node (node (lf 548875) (lf 3162411) (lf 548875) (lf 548875)) (node (lf 12148088995) (lf 1035940071326973976) (lf 12148088995) (lf 12148088995)) (node (lf 118761216049288) (lf 9150539922645040398388) (lf 118761216049288) (lf 118761216049288)) (node (lf 61029942616135) (lf 1103503963624030216) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112710479093893) (lf 3318163) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204361732267) (lf 7822257242551085383708) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178595533) (lf 112162668904506) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906676909) (lf 666607515802435592) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801122309) (lf 98965106622488) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 9371783751342576058408) (lf 3959873587) (lf 3959873587)) (node (lf 999917878962176198) (lf 125359358771296) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 974899) (lf 6125039689778361270292) (lf 974899) (lf 974899))) (node (node (lf 18143888236557) (lf 756690501989793816) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 9150503889449974857772) (lf 4765294659) (lf 4765294659)) (node (lf 12913288357382309134366) (lf 8855464092651374805076) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 14093884496544902398014) (lf 1071950177185021994) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 872488965) (lf 3522869) (lf 872488965) (lf 872488965)) (node (lf 1026919682631073954) (lf 1117010363385823256) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 51132727140427) (lf 8855491096656953032756) (lf 51132727140427) (lf 51132727140427)) (node (lf 1071983720075411622) (lf 76974069186572) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187975) (lf 3309929) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 139648446742556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 8412670162993851039802) (lf 14430150867) (lf 14430150867)) (node (lf 110621361574202983892762670) (lf 972852292208803848) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 47830836387863) (lf 11275395112) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499286) (lf 8486457129393218813992) (lf 1499286) (lf 1499286)) (node (lf 66526963769369) (lf 136355146301546) (lf 66526963769369) (lf 66526963769369)) (node (lf 958517) (lf 720658410730946582) (lf 958517) (lf 958517))) (node (node (lf 8117288054694580748428) (lf 1053934678895296536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55531042086981) (lf 9150611975841031946284) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579551) (lf 9150593984532266614870) (lf 140202699579551) (lf 140202699579551)) (node (lf 3187075) (lf 972888576092618814) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 1117024657037197336) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854107422429315212) (lf 128655075131446) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133265261609034) (lf 720658412006014998) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5435957257) (lf 3482023) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 8634040082585348653084) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632900) (lf 8634112156672061128762) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762366017742) (lf 7305577262904345001996) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13745439023113) (lf 1080963973643681803) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638710399019) (lf 8412526040109193527340) (lf 34638710399019) (lf 34638710399019)) (node (lf 14966939803) (lf 8634085144969901506636) (lf 14966939803) (lf 14966939803)) (node (lf 8121147497) (lf 720660606935629850) (lf 8121147497) (lf 8121147497))) (node (node (lf 10805829787) (lf 1144013269854748696) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172895966150788) (lf 102266661453876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890961569) (lf 9150621011627589025888) (lf 123709890961569) (lf 123709890961569)) (lf 3244301))) (node (node (node (lf 11342520453) (lf 3342673) (lf 11342520453) (lf 11342520453)) (node (lf 3288670217) (lf 7822230220953321111580) (lf 3288670217) (lf 3288670217)) (node (lf 16040730831) (lf 9371900852629469298742) (lf 16040730831) (lf 16040730831)) (node (lf 7315742797) (lf 96765278486576) (lf 7315742797) (lf 7315742797))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 6715389554328785485864) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775721043) (lf 139651667968076) (lf 52232775721043) (lf 52232775721043)) (node (lf 141303419363537) (lf 7305631306099873546252) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269787) (lf 17046683659) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 112161729380396) (lf 4094009373) (lf 4094009373)) (node (lf 1810637) (lf 9150666036628746534988) (lf 1810637) (lf 1810637)) (node (lf 761917) (lf 936836688792502304) (lf 761917) (lf 761917))) (node (node (lf 88521290514576) (lf 1053944574500093976) (lf 88521290514576) (lf 88521290514576)) (node (lf 127008023109831) (lf 131953475846196) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789603) (lf 9372063007504822370404) (lf 15369789603) (lf 15369789603)) (lf 3277083)))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1106053) (lf 1106053)) (node (lf 15369412771) (lf 963886874261880856) (lf 15369412771) (lf 15369412771)) (node (lf 12175328513094792527882) (lf 8412724202890844700724) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61029808365639) (lf 720652914045222924) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 918820095555379332) (lf 3490145) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167055019) (lf 8855274910680699322396) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174948557) (lf 125356808634426) (lf 16174948557) (lf 16174948557)) (node (lf 62129856929895) (lf 675614717875765256) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136283283) (lf 196619) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716799950764785684) (lf 123156577386536) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 999917878962077846) (lf 136354475212896) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 811091) (lf 7969714097152671875092) (lf 811091) (lf 811091))) (node (node (lf 85837127663781805736280084) (lf 1008892084880637976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13356277955) (lf 8412670155297269645356) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 8855473099850629562452) (lf 15101321375) (lf 15101321375)) (node (lf 140754603065566) (lf 96764003074096) (lf 140754603065566) (lf 140754603065566)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682631073924) (lf 1080987063388209176) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 51132727140421) (lf 9372026952319524274228) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642343) (lf 1103469879568367636) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1302663) (lf 3457387) (lf 1302663) (lf 1302663)) (node (lf 103915728511147) (lf 8486421093999130017820) (lf 103915728511147) (lf 103915728511147)) (node (lf 1761491) (lf 9371900854828492554298) (lf 1761491) (lf 1761491)) (node (lf 132507192090799) (lf 7674728314962298044424) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517546404981246148614) (lf 12080701492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691421721) (lf 9150593959243499175976) (lf 3691421721) (lf 3691421721)) (node (lf 15101272279) (lf 139654620758136) (lf 15101272279) (lf 15101272279)) (node (lf 2007221) (lf 747680008495218710) (lf 2007221) (lf 2007221))) (node (node (lf 8117414157133615890572) (lf 11543085080) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111747289283) (lf 8855491092258906521644) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690051153) (lf 9150611998930776129622) (lf 53332690051153) (lf 53332690051153)) (node (lf 3449251) (lf 999913472794427454) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 7822176177757792567324) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465223) (lf 7822338321638029361206) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176132714901618730) (lf 1103496267982045206) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 9731940489) (lf 3473779) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 8634085118581622439964) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400518164) (lf 9150639005135377612858) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9372026984762097385646) (lf 8191020978444014092300) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 48930482233367) (lf 14227767307) (lf 48930482233367) (lf 48930482233367)) (node (lf 94905178124558541550665754) (lf 9150395803058917769260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122060556288154) (lf 8486529206778466173004) (lf 122060556288154) (lf 122060556288154)) (node (lf 17181909236) (lf 882790193923866650) (lf 17181909236) (lf 17181909236))) (node (node (lf 14966579355) (lf 963870381587218456) (lf 14966579355) (lf 14966579355)) (node (lf 12027664488512300269574) (lf 8486340042399976734772) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8302034753247350751392) (lf 9371999954911015813216) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3260687))) (node (node (node (lf 221195) (lf 3473749) (lf 221195) (lf 221195)) (node (lf 11879653543) (lf 8633886960198017777692) (lf 11879653543) (lf 11879653543)) (node (lf 14966972615) (lf 8412724203990356328502) (lf 14966972615) (lf 14966972615)) (node (lf 7584194605) (lf 130849736343614) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (node (lf 97318390276241) (lf 9150359772062875484200) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641372183) (lf 126458065109076) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153054011731837136) (lf 909804095509348364) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10404224882845061103626) (lf 1008922873824018516) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12685058221) (lf 125355869110316) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 8634040113371674230868) (lf 15101304989) (lf 15101304989)) (node (lf 2105565) (lf 1071944679626883104) (lf 2105565) (lf 2105565))) (node (node (lf 123156108132496) (lf 14227767320) (lf 123156108132496) (lf 123156108132496)) (node (lf 13356277897) (lf 8265060178308352278580) (lf 13356277897) (lf 13356277897)) (node (lf 15772442819) (lf 9372026979807314968678) (lf 15772442819) (lf 15772442819)) (lf 3490077)))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 12148088965) (lf 1053958868151468056) (lf 12148088965) (lf 12148088965)) (node (lf 129206375243971) (lf 8634103146174271488052) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143526599) (lf 1103478675124649996) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 3424613) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 116558702215196) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 132505178579089) (lf 136351925076026) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856897071) (lf 7969714090555602108424) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283269) (lf 10469212171) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309043) (lf 131952670539816) (lf 4228309043) (lf 4228309043)) (node (lf 66526426882133) (lf 131956697071716) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007267) (lf 81370840285204) (lf 2007267) (lf 2007267))) (node (node (lf 88521223397517) (lf 1080949679992307736) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 9371900847131911159852) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862863) (lf 9150639019429028773972) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114710238) (lf 972885277557686334) (lf 17114710238) (lf 17114710238)))) (node (node (node (lf 1122437) (lf 3162431) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 1080989262411497496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947084) (lf 8633913996089433210934) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454227497) (lf 134700107022356) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1695903) (lf 3260783) (lf 1695903) (lf 1695903)) (node (lf 11879686285) (lf 9371864809538799108124) (lf 11879686285) (lf 11879686285)) (node (lf 1728659) (lf 8412724206189379584058) (lf 1728659) (lf 1728659)) (node (lf 140203907735759) (lf 5534689831825006821388) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 118209782145171) (lf 1008905281637974068) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120623129) (lf 8855473075661373751336) (lf 8120623129) (lf 8120623129)) (node (lf 16711950553) (lf 8634031101774372962380) (lf 16711950553) (lf 16711950553)) (node (lf 8121147447) (lf 972859988790198294) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228128799) (lf 1080958476085461016) (lf 4228128799) (lf 4228128799)) (node (lf 15369609413) (lf 9372026947921477763116) (lf 15369609413) (lf 15369609413)) (node (lf 53332287299617) (lf 9150666042126304673878) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178761) (lf 118754235842622) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 94568469331996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 9150503894947532996662) (lf 6375989323) (lf 6375989323)) (node (lf 1071986469458690250) (lf 87969185120288) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10805715081) (lf 3408249) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 8855464061865049227292) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 9372062984415078187066) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856913489) (lf 675616914080448524) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143619751945) (lf 15301927012) (lf 18143619751945) (lf 18143619751945)) (node (lf 103366643761306) (lf 8633895976193365557292) (lf 103366643761306) (lf 103366643761306)) (node (lf 6510321749) (lf 9371972922318135263308) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 1071941381091999770) (lf 1040507) (lf 1040507))) (node (node (lf 53328528793629) (lf 1053942375476805656) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217821735768159698950) (lf 9371783757939645825076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9445746396616225063072) (lf 8855473108646722584676) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3162391))) (node (node (node (lf 42334217805837) (lf 3408215) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768366002312) (lf 6863008536317934354460) (lf 96768366002312) (lf 96768366002312)) (node (lf 1712209) (lf 8634103147273783115830) (lf 1712209) (lf 1712209)) (node (lf 16175177963) (lf 5682227753418909384712) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 797232803100295312) (lf 6863008542915004121128) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748119) (lf 139652204838996) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153054011731607728) (lf 1071933684510605324) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10537361555) (lf 1026943869403299936) (lf 10537361555) (lf 10537361555)) (node (lf 69823216705591) (lf 136350985551916) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 8412724220483030745172) (lf 1826911) (lf 1826911)) (node (lf 1941725) (lf 891803990382592038) (lf 1941725) (lf 1941725))) (node (node (lf 3422904355) (lf 15435874328) (lf 3422904355) (lf 3422904355)) (node (lf 14564335813) (lf 8855355988668131672116) (lf 14564335813) (lf 14564335813)) (node (lf 107598678076773038304280644) (lf 9372063010803357253738) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277089))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 954875276826345496) (lf 15235080355) (lf 15235080355)) (node (lf 114362498449544) (lf 8486457135990288580660) (lf 114362498449544) (lf 114362498449544)) (node (lf 15369789637) (lf 1103473177297993736) (lf 15369789637) (lf 15369789637))) (node (node (lf 112710479126669) (lf 3244383) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 8412535038512355262492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716473473078755344) (lf 8855491097756464660534) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175177933) (lf 7969624018563054534664) (lf 16175177933) (lf 16175177933))) (node (node (lf 46731190542357) (lf 125353386082315) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961228892078224) (lf 102265856147496) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976631447) (lf 131955757547606) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007735) (lf 693635710636474388) (lf 1007735) (lf 1007735))) (node (node (lf 837756402579759250) (lf 1053968765702455398) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11732696719070564040734) (lf 8486421102795223040044) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12913153249393488019486) (lf 9371954912317672259668) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 69826438225983) (lf 7969786166841337839658) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597603) (lf 3424565) (lf 1597603) (lf 1597603)) (node (lf 15369347205) (lf 1026938369496236056) (lf 15369347205) (lf 15369347205)) (node (lf 1053955576194228418) (lf 8855473082258443518004) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 130857387704486) (lf 1103490769752735756) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 647199) (lf 3424615) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 128653330300956) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966672) (lf 9371864826031473524794) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 110620845065368920025317422) (lf 7674638242969750470664) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957683957892) (lf 1116978478555529244) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 8855355982071061905448) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 136354877866086) (lf 66526963769429) (lf 66526963769429)) (node (lf 991349) (lf 8191048005539336503318) (lf 991349) (lf 991349))) (node (node (lf 103914654638221) (lf 954855485616750616) (lf 103914654638221) (lf 103914654638221)) (node (lf 8338874188302428700867) (lf 9150593961442522431532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587343) (lf 8412724221582542372950) (lf 17114587343) (lf 17114587343)) (node (lf 17249018081) (lf 108858631045182) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 100616656707747) (lf 1144040757645852696) (lf 100616656707747) (lf 100616656707747)) (node (lf 8117504253868195217548) (lf 123157516910646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 1103503964429336596) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 3408241) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 8855392004271011168284) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076869) (lf 8855464078357723643962) (lf 51133264076869) (lf 51133264076869)) (node (lf 140203773485263) (lf 6493920523659648335884) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 963870386419851398) (lf 1144013270459334708) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1405152774043533336) (lf 98967589650476) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 14832722075) (lf 8486466156383682871372) (lf 14832722075) (lf 14832722075)) (node (lf 7986798647) (lf 7674728322658879438870) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112407) (lf 963869282075574296) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 8412535051706494795828) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025179345) (lf 9371972933313251541088) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326217) (lf 1071964470836527172) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061028098481635332) (lf 3211601) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2751782921) (lf 6862999529118679597084) (lf 2751782921) (lf 2751782921)) (node (lf 14027448523) (lf 8634031089679745056822) (lf 14027448523) (lf 14027448523)) (node (lf 1941613) (lf 1071944680097038368) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 3187075) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672361) (lf 9371999917527620468764) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 126457528238156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992432) (lf 7305604284502109274124) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 48930482233353) (lf 16107233392) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094124061) (lf 8633913990591875072044) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 8855491109851092566092) (lf 6241755165) (lf 6241755165)) (node (lf 958557) (lf 8781442900588476366880) (lf 958557) (lf 958557))) (node (node (lf 10625756950164884619280) (lf 954865381221548056) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503843527) (lf 125356405981236) (lf 15503843527) (lf 15503843527)) (node (lf 15504023779) (lf 9371999957110039068772) (lf 15504023779) (lf 15504023779)) (lf 3326231)))) (node (node (node (node (lf 286739) (lf 3244331) (lf 286739) (lf 286739)) (node (lf 15369314467) (lf 1080976068271767576) (lf 15369314467) (lf 15369314467)) (node (lf 1663051) (lf 9371900851529957670964) (lf 1663051) (lf 1663051)) (node (lf 61029942616103) (lf 74775045931016) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552835717) (lf 3375457) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431523) (lf 8264979100320919928860) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101206735) (lf 116560715481146) (lf 15101206735) (lf 15101206735)) (node (lf 15906480301) (lf 5903633718300100444168) (lf 15906480301) (lf 15906480301))) (node (node (lf 83417800140907063963435012) (lf 100064618266648) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 112161460944936) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 126458870415456) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007715) (lf 6272613642368306118676) (lf 1007715) (lf 1007715))) (node (node (lf 15944730714125) (lf 774704900767711256) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 9371864818334892130348) (lf 5033730115) (lf 5033730115)) (node (lf 15101321431) (lf 9150611997831264501844) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544365527102) (lf 882798992432857130) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409359877) (lf 3227961) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284316078212) (lf 1144031961552699416) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 44535388921869) (lf 9150639001836842729524) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243941) (lf 1103512759985618956) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302673) (lf 3359083) (lf 1302673) (lf 1302673)) (node (lf 11068532865973856059404) (lf 7822338307344378200092) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1745107) (lf 8634031091878768312378) (lf 1745107) (lf 1745107)) (node (lf 132507192090855) (lf 74773770518536) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 47832447000599) (lf 1080956277062172679) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282282134) (lf 9150539916047970631720) (lf 12282282134) (lf 12282282134)) (node (lf 12691900407449987498008) (lf 139653681234026) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2040053) (lf 747680005676646422) (lf 2040053) (lf 2040053))) (node (node (lf 8117414157133615939732) (lf 1080956277062172696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13758931139) (lf 8634112148975479734316) (lf 13758931139) (lf 13758931139)) (node (lf 9371954918370892693662) (lf 8486529212276024311894) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3252619) (lf 111057654333502) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 3260743) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 1144050653250650136) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854109071898083468) (lf 131953610063926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288176133265261609002) (lf 82471224328214) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288604689) (lf 3359091) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 9371909845535072895004) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 9150620990736868098106) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017710) (lf 7453151215494289850380) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1677910037) (lf 12482723847) (lf 1677910037) (lf 1677910037)) (node (lf 34638576115755) (lf 8486313016404165951532) (lf 34638576115755) (lf 34638576115755)) (node (lf 14161633435) (lf 8855446073854818779212) (lf 14161633435) (lf 14161633435)) (node (lf 8121032793) (lf 7305631313796454940698) (lf 8121032793) (lf 8121032793))) (node (node (lf 10805829783) (lf 12214255640) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 7822257255745224917044) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 9371981940512506298464) (lf 123709622460577) (lf 123709622460577)) (lf 3162383))) (node (node (node (lf 11342585993) (lf 3375445) (lf 11342585993) (lf 11342585993)) (node (lf 7046832169) (lf 8264952078723155656732) (lf 7046832169) (lf 7046832169)) (node (lf 13893198023) (lf 8486466144289054965814) (lf 13893198023) (lf 13893198023)) (node (lf 7315742765) (lf 1071953476190060592) (lf 7315742765) (lf 7315742765))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526761) (lf 94569274638376) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775721031) (lf 117661971955796) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507191877809) (lf 7969714092754625363980) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85231410240267290920763402) (lf 954875280248963148) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107381) (lf 116559775957036) (lf 12685107381) (lf 12685107381)) (node (lf 1810589) (lf 9372062994310682837068) (lf 1810589) (lf 1810589)) (node (lf 14020074998952721350716) (lf 972865486348337184) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1008894837821505680) (lf 1116994970222805016) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8486466157489704943750) (lf 136351522422836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772475619) (lf 8855491124144743727206) (lf 15772475619) (lf 15772475619)) (lf 3375389)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 12148121769) (lf 1008922871206674456) (lf 12148121769) (lf 12148121769)) (node (lf 13893214411) (lf 8486511179185817124916) (lf 13893214411) (lf 13893214411)) (node (lf 61029808136231) (lf 1103469879031496716) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828891648401540) (lf 3514795) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129205167022243) (lf 9150422815860589019164) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027432081) (lf 126456320278586) (lf 14027432081) (lf 14027432081)) (node (lf 69826572574827) (lf 5903651732698609958920) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516339626117) (lf 810733703893778460) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058197) (lf 125355600674856) (lf 12685058197) (lf 12685058197)) (node (lf 999917328870719638) (lf 139653010145376) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 811059) (lf 720657311219318804) (lf 811059) (lf 811059))) (node (node (lf 85837127663780156267462668) (lf 1026906483658555416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624713411) (lf 8486457131592242069548) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 9150621005030519259220) (lf 123710025162959) (lf 123710025162959)) (node (lf 17181958382) (lf 972874283515314224) (lf 17181958382) (lf 17181958382)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 1117015860944044056) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 9372062981116543303732) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243881) (lf 720657312494387220) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1433735) (lf 3506539) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 8633995046589074866204) (lf 12684992683) (lf 12684992683)) (node (lf 14430134467) (lf 8265105217603160948794) (lf 14430134467) (lf 14430134467)) (node (lf 140203907735783) (lf 7674755336560062316552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517546408279848181766) (lf 12080021515) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120623157) (lf 8486529186987256873000) (lf 8120623157) (lf 8120623157)) (node (lf 16711885015) (lf 8265096220299510841420) (lf 16711885015) (lf 16711885015)) (node (lf 8523817079) (lf 792716001950433302) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 954857684640038936) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 9150638997438796218412) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 9150621006130030886998) (lf 53332690018385) (lf 53332690018385)) (node (lf 3482023) (lf 114356189265982) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 6715398561535624495238) (lf 8264898035527627112476) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6376005711) (lf 8265060179407863906358) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962059) (lf 1103473178908606496) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715085) (lf 3506547) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 8855446047466539712540) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 9371999934020294885434) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372022478413690945710) (lf 666609717644263436) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1677910025) (lf 15033171975) (lf 1677910025) (lf 1677910025)) (node (lf 94905178115550791936065562) (lf 100067101294636) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 120960373571738) (lf 8634103159368411021388) (lf 120960373571738) (lf 120960373571738)) (node (lf 140754200461528) (lf 972862187813453850) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 14966579351) (lf 1008906378532012056) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 8633913994989921583156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746397716005191840) (lf 9150666047623862812768) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3293455))) (node (node (node (lf 352267) (lf 3490133) (lf 352267) (lf 352267)) (node (lf 11342766217) (lf 8855247889082935050268) (lf 11342766217) (lf 11342766217)) (node (lf 16040714439) (lf 8634085132875273601078) (lf 16040714439) (lf 16040714439)) (node (lf 7315693645) (lf 1103503968992739416) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833321) (lf 98967321215016) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151174) (lf 128657088397396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153054011731837104) (lf 936825693676224524) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 102815008792731) (lf 1026937272333533268) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058205) (lf 126455380754476) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 8855401042256591503444) (lf 14832804045) (lf 14832804045)) (node (lf 2105533) (lf 972865487422292000) (lf 2105533) (lf 2105533))) (node (node (lf 123156108116112) (lf 14362001432) (lf 123156108116112) (lf 123156108116112)) (node (lf 14564335815) (lf 8412634130898297126964) (lf 14564335815) (lf 14564335815)) (node (lf 15772442787) (lf 9372063008604333998182) (lf 15772442787) (lf 15772442787)) (lf 3522845)))) (node (node (node (node (lf 1335431) (lf 3260721) (lf 1335431) (lf 1335431)) (node (lf 15369412777) (lf 1080980466318344216) (lf 15369412777) (lf 15369412777)) (node (lf 15772262603) (lf 8855464075059188760628) (lf 15772262603) (lf 15772262603)) (node (lf 131407143526567) (lf 792710508485935116) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 3457381) (lf 647185) (lf 647185)) (node (lf 1053944578930204834) (lf 117658213859356) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16175079633) (lf 139650460008506) (lf 16175079633) (lf 16175079633)) (node (lf 69826438324327) (lf 720650714149552136) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 810733704834072708) (lf 954848891969896476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405335) (lf 136350717116456) (lf 3691405335) (lf 3691405335)) (node (lf 48934106603545) (lf 136354743648356) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007251) (lf 1071938082557116436) (lf 2007251) (lf 2007251))) (node (node (lf 86322065875085) (lf 1116978477548142616) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 8634040091381441675308) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862815) (lf 9371999948313946046548) (lf 140202833862815) (lf 140202833862815)) (node (lf 17249067257) (lf 107759119401022) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 13221568645) (lf 3244351) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 1117018059967332376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939107644646129676) (lf 9371783759039157452854) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500738601) (lf 1103489670777962516) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486540) (lf 8265096193911231774748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 8855446063959214129210) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 5682263784414951669772) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782210711) (lf 1026919680147488820) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557105689) (lf 9150620980841263448104) (lf 3557105689) (lf 3557105689)) (node (lf 1117015867454570708) (lf 8855392030659290234956) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8523800679) (lf 999881586957074454) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375612447) (lf 1116987273641295896) (lf 6375612447) (lf 6375612447)) (node (lf 13758931077) (lf 9372062976718496792620) (lf 13758931077) (lf 13758931077)) (node (lf 12986944728738600517712) (lf 9372062999808240975958) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211529) (lf 1071975465952673854) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3391821) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 7822194192156302082076) (lf 1384489) (lf 1384489)) (node (lf 7449731147) (lf 7896161326730020814902) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458690218) (lf 1103496268653133856) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456905) (lf 3424633) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 9150620974244193681436) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 116561923440716) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913457) (lf 7231799293808627335180) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214797333) (lf 15301640203) (lf 2214797333) (lf 2214797333)) (node (lf 12550750362) (lf 8855256905078282829868) (lf 12550750362) (lf 12550750362)) (node (lf 6510321741) (lf 8634112166567665778764) (lf 6510321741) (lf 6510321741)) (node (lf 1007723) (lf 6494001599448057430048) (lf 1007723) (lf 1007723))) (node (node (lf 53328528777241) (lf 1080963973643681816) (lf 53328528777241) (lf 53328528777241)) (node (lf 13893165251) (lf 112162266251316) (lf 13893165251) (lf 13893165251)) (node (lf 1859683) (lf 9150621013826612281444) (lf 1859683) (lf 1859683)) (lf 3211543))) (node (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 100066027552796) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 8855464076158700388406) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726117) (lf 5903588682303826657288) (lf 15906726117) (lf 15906726117))) (node (node (lf 945840594210685075) (lf 3441023) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1080961229026328744) (lf 100066832859176) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122610110881991) (lf 123159664394326) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153054011597390000) (lf 972854492306014220) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 12550643867) (lf 1053965467167572064) (lf 12550643867) (lf 12550643867)) (node (lf 69823216705583) (lf 139649520484396) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 8486511196778003169364) (lf 69825498701911) (lf 69825498701911)) (node (lf 1941693) (lf 972868784883220518) (lf 1941693) (lf 1941693))) (node (node (lf 1368227) (lf 15704342552) (lf 1368227) (lf 1368227)) (node (lf 14027366537) (lf 9371864822732938641460) (lf 14027366537) (lf 14027366537)) (node (lf 13134604257418583777378) (lf 9372063014101892137072) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3293473))))))
set_option maxRecDepth 524288 in
private def p39190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ae3ea80aaa22710bc6aa511181ce443e23480c0a21b039c3e4c46b0181020e3e48082a20f11dc06047e1893e17723e9c0df01811f3e02780ab009e1f3c3e988e711b21ef43f08061220e04c2885c6e10905442624f86fea20f097c18d8256a20b21243de47b1809e01e43d89082a207036c04950b3a166079a880c39121b941be83780aaa1ff0b2c82648e99096215e4748856a1fb0b5c06050fb86420912838c04f01561f3c47387bd00ca001486842f985f203022c6c7870b19213605590710265018e05587cf0fa6239c46c87bd109a018c00383d4a1f3016c16c80c0a13b126437f406980d242740f350f1838601d487850f78086026287ac0e30bb943ce1938808a1e303c41939098a1df125c06050d98196116c86c508388a6013c84150ed809e0f5a875c0ab0f9e239c4328482a1d3127406050e785be0a82872c3f70a21438e027800700c51f663ec80aaa1c3011404950df809e054409950dd8c96105286dc5bb0fb5436613887af809e1eba85ac1512169435e3e780aaa1ab013c03450d381561f3c47387bd00c9434611a823ea19f055c40448d191de234438d50cd86a20e0a823d04700d1432e0a880c904c60b1440450c9809e018a863c04f0062018a862c5bb0909416605780bb0f0e1aac36c83049013013c83d888d101208f4007800520b141ee02787c50fca41ea837d06f0485430e3c38386908322fc420505f85b61b5a7fcc05903ae14040a14853908a214a3e4c7c901551f463e880aa82df0d44055905f02dd1f6e05584851ff21f3a087c2db0de900be017804f0192062c03187db021d430684e81e4a17b013c06290bca17f02bc17e50bd80fe018c3e087cca17703c409848cb80b6232a142c077050942e616c82fca16f23f441bc8ef106d42d602780c90376079409890b3a0ea1fea842c0d9057a4212858c20505ba0a824cdc99b020a0424562499b943a042c4cd50af8ede237447788eca0f302bc05a9078a15b0fa428b47b98f7221da465c2d91195237e47088de8faf1f5c05550ab9102225c481487191de21c2854c24b06551e363a0857f0f19429e186837d06a941a606b906891f323ec47c90388fb71f6c47487be80e3037403850a588da03023d9c0d50f65428e0579044901b239c40650a183f6185c122509f91b2201284ec7fb0f8323643e0509b82a2079284cc051015641c409c483591f620d23e5c8e90f95425e40d82ec9fdb1c6c3b78fed119d4256848878ca1271c9c81c90918ede3fb447c508f9faa2262829c71b20a62262842c043012541be8378804a0d7014c84247c98f9e239c3e44801808a025a3d9c03901251ec642980ab0f661f623d6c80110121eb43d887bd10a241aa846c7d301551ebe05587cf0fa61eb43d787bd109a41ae8358064a11702ac1eb87d321132364426508790122234428508583f608fa841c39107ad42061c884f507b941fe0ab9066a0fb0144065826d02ae02ac3e787d30f5a1ebc3de87e120f701840018130a0f300ec038507788ce0302836d06d015541d646c87e0a0e7033c82550718fc241be46c87d2a0db1f54805813090431ec4410506b800e0f5a834c1a320891f7647387dca0cf0184823c0ab208e1ef23f6c8bf0fd9415682a8800a0cb0704098506391ce2002830c05700e11fae47487ea9093239c424505f8fd623a43e8505d83ca02ac82387f8a0b703cc0a047e38fc622fc40350598262018482bc7dd20ab239c3de505391f6233a828c7b11011413e47e88b191de22c211ac80901561ec43eb422d845a006411a504d83f608f2825c2e9209302ac40d904791ce1f3a822c0410125232e0ff82568f6f1edc4654fd78e6e1e2c3ddcfd70ea11ed647c88ff0f761ed446288a70dce098430d50438a3a2dc2820c47d088940fe3d086b70f2d40f639983bb0aee13823dcc7b911c940ee2b081df0b8140e639b9004904b23bc41243198e6a0c6281bc72f0f4a1d4a81ad003005140ce2e0872b0956224c43984cea063010c117502f8e861e32816c87111de2242802c75d0f19209e3b79005104d40ae23e86f491a7234c38d47f38fe621ce47088728eab1cbc3aa502981c60bf243dc8fb10f5409e8118722a04b23844135023804600942fc502184120b7c14d501f8e92148c09784f8a03b0b7414d501b8d0215b420f8444a0331d743c486e511f223ec46250178b7e237c4708892a02b1e7c3aa45058a16141407f501380ae037c13d80709aab3554809862f0c76358a809cd6d0c6235826aacd5b1ab218d46aa50119002239c40d500f86e20d7241ec8e7107907be05980bd03dd4036427900b917e1f8a05cc0b9005140263948605200f1dbc44e900591c223c2801c2030e45400637a86ff05b611e40604fff8ae6112a3adc0f3024107de2b9844e83e307dc05781f08a7b14f43ad47578e5e1d5a7fec0e306053fee4248ff991ce21927fbc2db0da9143e1f8850e9feb08a410a80289fe71a3c38f8ff18af60de43c14fef8af61e0a7f6c8fb11d53fae10282989fd3237444dc8ef11353f9e1558fe58ede205c46688f29fc71c7c3478fe18ae61e0a7efc1d306593f7638f811706313f6e07b80fd035d3f6624784a101813f5e46d8fd591f623e27e9cfd31b0614746d54fd38a42149c6bb4fd186da2dea7e7c4b1096600a27e6c20505ba09727e5cb130a422c523a8c7270ea1) (ReplayFast.packedGroup 6 0xbc417c51d986e21e0a8ebc6bf018147560f581e90181474e0858196a3a314e42e951cf87e213828e6c2930cbd472e475830b106a0d5a857d0af0ea147261498358a38f0c2c1ab51c584020a6a8dfc07900e646fa8e1c7512383237c45951bf88fe10f28dec46b094a03028ddc5e30ca546e608d84e2a36f11cc36851b580a621448449051211a002c11f51b380f2117c44b51b1802e08aa8d7c56d0aad3d6630d88a911a90e261a883889e4f3c9c0e091ae9e4f3c9c79281c91eb13c9e0e381c303963c9a8d7c1c503863cfa8d6c7cb109540361eb910500c91f260e880e50f9103be02884f501de403409c51ab858e0e0a8d4c031019609c403251a78bde19728d2c2c70fae210c1c151a38aea06d28d0c03107ae467e88290c88b4316848cec4b50aa1466e0e980f9030d4666347844ca32f1b7430686a68bb70c8c09845d58bb61dd42ea51958e46400c01485eb0465464e0e383270261464625a85690b1e15428c7c0f5039a066c0c3518d8e9e19128c5c18701fa15428bfc7a322fd203e16581fb06a20c9c4075189839e07d28c3c4f10271205e2fb8816a30b187439151838bf21c8a8c0c5790f0545fe29a85990ba545f607181eca2f70e841cf8722a2f3214c1ea416f80ee0b340b751778ae6111282ad055047d42ee19390bb0fc608f2843d087047d203e4078286a2eb1af43ca517388ea0fba413c827062945c63d185990f3145be0eb8140a2db1a04331516b802e41828b4c5e90c11446e19090fe8de7016488d46f18de61bc43c151678d0e1e0a8b2c5770f05458e29984ad2079458635980c0a2bf08fc8aec01307ad456e18d8242a2b319f43315155912e1f643de885322a9455e801822ea2ab019400383d4a2a713d409c515182220834014514f872a0fba8a6c4eb2297182c1f750d9a00608ca407d0d9101d45263099147871a0f5a8a2c46907dd0d1e4188346a287125437f41a7834e024a8a0c6810f0544fe8038602a27b008c18c8232a2771f0486a512588aa225a888c39b07321c8a880c0dd00764182878c8f321db22542df50df869218d481750dd8b9607d286cd09f21fd435e0a89064a1a3090c843d08707ad432e3a78348a18b20444208382a17b1f0403247cf80b61f3a82cc46520b101a60278068810701cc04150a780a64342837c05320dd42563ae9094a14301e486c47b188b61ec23d6c0550f59424e0299124a103115c862502f858e0bb27ebc07921b93f4603c91008b1b11942c648fb85a243c247bc055214103be22e9080805f03bc01748f58eba424a477c073217923b602e911091cf06ec86f48e18376432a46cc45521d9234e3b090a6919f1d747eb48cd8eba40ba29ec72f0a790196027806480c3013c0304067809e019a32ac75f0ca919463af86508ca71d7c329464f8ebe193a326c75f0c99180639486008c071ca4301423d80a608f2042c073010905c603a817082eb01d40ba43d980aa0f621ebc05507ad01fe039807e882701e420943d580aa0f521eec05507b90f6e02a83da82e701d40b9424180a60902122c053048908fe029823e8487014c121413980a204e2099c051026504d60288134826f014409b413180a204c2208c079082102060398080862b1cb418a44d18e56134226ac72b09a9134e39584d2899f1cac267428780ee0a1a20ac07908291e263ae878886a71d841a943578ec20d5a1aac76106a9133639584cc8f171d743c547918eba1e423c7c75d0f1d230e7e88aa88c0b1ca430245fd8e5217f22ffc7290bfd1d4e39787529183238446948a791c2229a43fc8e110fd2276470889c917723bc476485f91de217a40ac8ef10291fc647787f0905f2364417489791ce435a42ac8e71175211e47388549077211c41d482d908e20b240cc84710311fde42387f6912b225c44a4881912e220243bc89710ed218e44b88628feb225c3fa48b5919a22d2454c8cd115121864668860913f233444f48bf91f6233a457c8fb115d228e47d88a2908b21144614883908a220a436c84510d9223644688c0915b22344564833911a20ca444c8bf111120c645f88308ffb22fc3fe476f91ee1dba479c8f50edd23b6476876e91d723ac3b748f191e61dba46bc8f10edd1c6e46b871a91ab235438d48cf919e1c6a860c0c9009e430289cc35103860b341c150ff80a643fa832c0f100a2419289bc0d5007241823c6c75d0f1901c602b8070a02b1cbc80a425780b6095a12ec05b04b9096e02d825a84b3016c12c44e38e66138a0a0c0590281051e02c8146829301640a4414580b205120a1c05902851826398860889d31ccc27444e58e661392270c73309c1139e39984e69fbb0ddc7ee47598e5e1d627e6c05b1f9944d63d18782a18343040305133839e416e02c905a80d316f403448178bea00a20d6c8cd102d06ae0d6878103551d4e29b8752a2630b1c174c0cf05d144be190904ca25b1a3c22250bb8386014c19390ba87df01741f750cd84c64332895d075107d44a62d790cf896a155a421c88d1085433606590cea09b0b4402981c3219a20148265127864a2022892c2d103860d448268389100b201446c883e90bb211442e5013807a404a891c49508891fa647387e8a24300941e6511f81ea00a288ecc9d179a0d0c4f2511b839e030288cc0270799445e0ff822ea22b0fa428950fb85be1b5a3eac05321f5)) (q (ReplayFast.packedGroup 6 0x13d4099534f8ada112a9a6c57923fd4d2e304872109cd4d2619388e0a68f1a6430c47b98f721d429a2c1fb214d41ae165906a9d6f1a243c14e859d6e10cc742534382fe0d6a9a0c8dd10e2135299fc5e30cd617fa99ec7210a2524a639a8928a677215c4014f4f8bc217f2776c2d121e53b9e0dd8ebc831f3b9c7a7818f1dd93b9e0c8818b1dcd4ce63ee8130a66f1cdc3c45251883e197274bc68f0122113a73fc391082139f673e8e7f031e3a5a73ec191031639f205ac0b5015a07d492853358d0e19f4213500d8026001480653338d0a1822998c6790c09494602c805724a146b68d68080a65712ac26651a1871a4682747c15b1d1d4946780925102be3a260a98e88a4a3016478080571d173a3c0a78e8a9e0305940b081571e01407e12287e302713fbe1bc925092574cac80f492986ee3fba485c92b1252242c199890c92530cd419c89289257243c495833f12654cbe02d8059065d4cb62f38628a65721ec44753298212492a993c279264b418400c8256a1c71f0c42790e307a946ae0de91aaa64709841765321858a429a893c157224d1eb63d6823ea63f0a8414d931d86e20d6a98dc2d3047d42f685e8868a2eb1e848ba53198d8617bc312505d837a417298bc26f05d907060e080f10271067606b819d01254c5625b9313874a1c8a988c0ad072e012401446fd8596091237cc6f90ee61bf2987c1c702714c362b684170b4149c629a85d324e23f62985c4730cae473e1d284268b3316643d185310ba612b48e7850ca613475497c530791e222d43265305881e19324cbd305260e265c0848ac0a60f04140858a18a60b272453881071809245e98289170212247a982c107020a24e2981c05901811fce03e836d0fe54c0639c8750a5ff12b439151458812451420652fd8a7640f297dc5e30bf94be62ba85d8a5ef19348278788a5eb1cdc3a844c58e2a131430152438aba490a979c41f08994bc62f38608a5df218c45052278ce21a5c2f192270c994bb634b92750bc62264457864ca5d71a542f2864ca5d30de43478091057d4b9e1d983c500511fce0cc87f309a5448600b9120808b011404c52e589523fb2971c89d11914b860168082a0ab415403252df90de21ec27c52dd8aca041c9614f478aba1cac186837d25313b8e2f087291fd93b7e7a38ee308563b7a7a3c42f08663d1a7c0cf3f064a3e0296dc47f21e14b6617182b0a5af49a42e052d5a43a492a969c37d24a51c6e38d92d190ee1332967c6850f054b362bd844aa5970b8c1564829913e20a2964c5710a6247fa963c76f0fee065a962c5e30bfd4b0e255851f099d21e64168878a58312bc2ab52bf805a018295ec8f10f6e1b9295dc66f05060d5c3278839916a20e295cc8f1113e17f295bc8b50c9d4ad614192b3a3b6193a954d0910f154a663b0836525313bae3b092989dcb3bac7724f4d9e36063c77c4eeba5523c440c78eea9dcb3b947a652b19eae3dbc0c68ef8a55f1ee426752ada3ca235a955d21d09993c1e393875111ba226c45d870f0bfd3b9678381911dc94aa60c5818d1d914a9e0c78eeea54b0b741028258a547431c950d05702614a7e16c81ff04ea096294ec7090e2a13da94dc75d0cde1a7c45d88fd25114a66337828311d620d41a952978ee208261048722a52b22442e052938b9216ba7b4c61707b53d567b4818d1ea94a46213928f8ada48e2946c2d103964232945c5b70b153bd621584371de94a2639f878aa50f038c942c1d101814a0e16b82b32503080414c527b804a49847e781209ef749ec75582671ef549fe06e927d807a418293dc26f04c209b475252798ce2493247cc8f911b549de1f08028a4e3016493851e9896a47a28dcc5750a6212b48dc52758bc6180a939c6e70f6e238a8cfd19f07a9056676981591d7949c602e8514a4df039406b8ed0a4db011c092526b8c460972934c89511e5499e06684531099499607680f11d7d2136028884ca4c7012c01452618be21c8a92fc4630c1a0f5a92ec6e105d9496e0e980f9029149661bb8318a4af193c92ac27f06b10c1e06c809685ff0c1c05882fea4a70a0c34b8f8ca4a315ec04881b49fef11e47fb524f8ade1e0a819c76d0a3640ca798c3231e6149362f085fea49712ac28d84cea493186c923c8a31131490e2559242a48b225448152438a361e34267887311fd490631f8750a47f15c43c1523d8ae2138291dc7a50ea948e625a8552825303d40c341238252005c09152378d2e1e2a91ac3a9099948ce27092318e421822917c4af207948b645a91f6a45712bc27052298cfa1e0a913c5fd244b227445952238f4a1e0a910c6850dfd487e06d8096a43b21dc479521b8ad612bc2715219883e464290bc577242b0eec273521390e2226c2fe8715099947f61d491fca3ef19a48fb5211895e139a907c56d012205fc0d9520d8cde194647588af0ca1482e1e09209895a1392903c0e30ba6074480052058f521e0a3f0c7a90fc1480e43984cca40323c445a8652a3ff12b42714813915e204a8fec493203547ee29c84e0a3f30a4c80751f78d2e19428fac5e90cb947ce2b6841f0aa147c62b791e8a3df1fd447951ed90e215fc44885bea3d70ea427051e982fe154a8f3c77f0eee1bd28f2c873099d478e1de844ea3c30ea42fe51df8232139a8eec5ed0bd600a28edc8af11d50be6257855085e3) (q (ReplayFast.packedGroup 6 0xb74014812901d6299c086810902162b7447780850f9a41d460c8e0303e630da701c3f30802382c70693511c0930667348e712326395256ece211c5238ac70e8e132782386a533ce471c8638f47088e491c7638c422b80c703961b8402890ea8f371e0c3cc840f0546299c16b86ff0f3630146048c0f25da302a533d19b0542007c01182050182049c19881b7039a246448b80330106064453d8a6714ca0df473885bb1ce5020e72f8e631cb6392c72b80c708ae014416880828f371e6413f840f0dfe4f0c3cd414d8572153c2b68417083609fc1518371030a0a3c3c18799029a25fc014849712f70efc227494b8cd219ac56e49199c8e390c2dd8e34922f38a471585bb1c2d0536398872f081e10a400a805900b6017409383310a2e053423e8441122e252c02e805b00ae0134397897b006a042c4938337123100d67238e3d1c7e38e47208e03039600d41688461018a020a4bdc05b00b238847088e131c36042c1938918922f24e449f93bd128e304c4a0893b0bc6194c2bf90ed116d053602e805b00b2015c026872f0852113c1d48c19029a380448b8e070216252e4bd83371295381e02d805900ae23bc48c8e091c0e0c9c7024e019c8e390c71e8e391c06115c06381cb05a24b820a6ce211c0238447138e291c56384c70d81cb029a033423080ed09ea0b444264c198e621cbc49c893f277a304c4a0893b0bc6194c2558c15a40622ca5e8c6690cd6370a537cbd1182a29bc73093cf18314f7633591ca92ff0a2c0c180c092fb25f44bf893d124225d4335875f258d32c63348cb0a7b731a419b8da0978b29b45e78c09180e303c5e283670e7e1a7c1be88d3216e1e2a9ecccf727931d7c9e48cf2a7af4f4c65ad3d519612a361b1836b151932c63af872d11d6472c4578cb523ee32c261bcc370b6e16f473153d58cd219ac6c653d38e5a366c6578d8b0ce24f2a9e8cc0514da2f3c6048e61279f1ca433585e306ce48029e6c75f279319ac9e44a7d952e0cdc53e4a958ebe472c4758a95153222bc8fb53cb86c6472a9e4c5e32401472e3b091caa78f0d8c1b58a8aa58f1cac1b5810b258d4f1634c857f0f7526064c086690cd6260a4c0c9810ce226229e1c2df0da54efe53b91f714f530be5348bf1179a2fb41b393be97a7194c38b85e306ae2f4a3cdc7830df61e6c3978c1f185d4f0602980d303960c9c22b906c94e32f4c1b38a709cef2fac3358be69cc31d843af8bd69827149c28d8c12985f30bc616cc1f17de2f9c616863b17d930de73085bb1ced30be395852714f230ba328c75f0ca130ce5eb836714e929e653c836717b530c63ae875f186130be61b8c33185e1d749dfd1db23ed30b65f78beb17ce2fc497a85e32382194a60fcc2d183a19a460f4c2d8ce219ac61653bd927e19ac4a047f38aca1fca8a8c21d22a105be0e1816e80d30334034513d81e644f29aec47326b949263179248a68f1cfc9a350e3819a438a991c2c726454bb633592eca24f099c8935317858e4c5a95dc36525754976069925ca51b014c946528b88ae4a2a077c1c901dd0e261668388a32f118c8cb50bb85a242ea866c2c521991ec606687b09eaf19ac7ab53298aba4ca2993c2d9264d4eee0e28174a5e715b497952ff8e664bfa8c3c1c9230d3da62318f68a527074494945db838e176a8dfc673237d483e1b9920ea2131ea488451438d0e450a840c0d1210140be067902e9fa3117c7eb48f788b63f422c6c1cb0b19057616788f6805f057401748ef805a23ba8fdc57123f54eb62b793aca74315ac9d0535f88a64d7a74bc57b1d2d4ee60e78142a4eb19ac93a52eb8cd24baa93cc62f24f149ae170926aa497157492551e98ade47a229ec7a70a79471e1b191c6a3eb19fc8fa50218cb240827f5c2dd1fd54ea69d493b3012d4ede21384af276b0e5c27353b38032006c9d8c29b017e109a9d7c6170f594eb60bf8554a75705fc1ae51c780ea01dc8e353a9816202cc14d8027084d4e9e23c93a585be03029d1c47f0b7d4e860bf9366a73f0424961539d895e4bf29cdc53309c14e6629c84af24794e5e1b78358a72b18cc33c924ca727008c00b823080c7018c000800d233d069e06b81a6a72307fc12d538f912e00341ea538d8ce217f29c5c1511dd94e2682b90c8a70f0dbc1ad48cb84ea232a9c2c38d07b1403623982df0cb61b423d6d00d0f591bf60fd86fca70712d42d1850ca703168c91c537f86c6270a9bec7a30f314a9e6478367153932ee1b38a9e959f2b3c1b38cba998718ec31a8cc29eaf0eb493a4f519ea23d5c33986711aad3d5e7a88de30cee359a7a8c6690cda19ac6ac4f4d9e9a3d5a0c5c18b254e3d429bdc57109c54de63a2873b0e8237da9bbc0e701c617526afc67124f217fc2f18d5ea6eb036415e8302a6e7179c31253718216490a9b7cd97075a358a971d2e30dcd4db62de8484a6d700ec3ad5369840208ba9b3c4af0aa54d960ea8128a6c71c8c88893618be600a23ddc7370f761e229afc38f085610429aec65b25214076102901ca6b70b44190906ea6b31a042fa841d0cb94d5e17e868906093ade07181ed03ea0bf4182857506f21ea475b46cf83fe0972366c6cd017e1b3a924c5e124f21a649245355858e034c3edc6e30fb54d4e28f85230a4a361298dc6770bf949a630b931a9dd349a42e2418b8322062c77453518392) (ReplayFast.packedGroup 6 0x106c24c85d9121a248e0568089124200a2486c18303d9230602d871d00ba18b439889810e5a260c49189891316261c08586991c9100d62b6841704fe103c01a8e610f320c743e6c70517d51c96393872b18191c165f0872b12ed153e34c9288863f07340f6431d8f9a12642ec81cd030e008c00e82a121fa0b7c37d40358a9e15b420b841b04fe103c1b88185051e1e0c3cc8035021b25fc014849b011225ea01acc310e621cbc392805900b6017449f8941128a4ef449c89470662145c2f18737126624ec32984ab1166230418f831d1ca100ce0b6840f006600d4486919b21622f940868d15066e0ca4623410d8e0a1e7c3d2810c921b106c48689591c95248624e897a921b09fc2078be51a2205360a6804d86d62a8201ac033057215b401a8a9500990436396827f1a2204345398d12821b1d7c6608e35197d01360b6856d04fe103c5378705021a01320a6cd0d0e5a4f32026c27f02da29bc382814d00991c161b1836b151d053622783a911de07cc85887cd04fe10a41519143056a0bdc3c19061029a266c4cb866b0bc6194c4598357913a49d2086c495009b34445e8872d279a472c65e4035806615b413f840f06e21e0c3928731006a300c6be8abf15ba360201ac033082e10a4151810d088238c4398816d002a013402b805b00ba24f4490897d03e6042c01a410d851e061401982b90ada106c21482a3089e04341df8028829b384471c80531c010436398816d002a013402b805b127a24844be81f302163802019c2b90a9e05b420b841b04fe103c019814d0882242c8cd90b1121a04341ab8a8d092a4bc460c900d07de1c143ce8a711962368c6ca8d771b4215fc34f8fd31f923e1430987ba94e3366c6ce8d9f1b2635d431a852127891c16546816d0f3e33e46588cf686af29b46048bcf06ce29c460592f10cd2301c2f292eb14f222e4382883b06ad29c63d086090bce0cc45e2410d921a242c858814d0882153c13f840f14e21254978900d021a1e743d54a738cd2472a086c72b23361e7c9e386090bbe30641988a7314f219a4554810b021929e63af9200821b313c6838d33021a326a539cd05154e042c64c8d2f021a3132538c90d121642c48cd814d088205b413f840f1cc21254978900d17d629c43ce8bc917ae29e42938bd306ce29ec53993bf0e6e2f2a5e9cbdd1c862f525e5c63523852f263958bc90cd223c445a91f725d630aa5e4cc3517b2309c34f85e50caa22e441d88d306522f2a538c72b0f3e25de5f68669185d2436485814d0a9e103c0b6827f092a25dc858919b02da09fc4868a71278e1d7c39590b1233605b413f93cd1296042c5e48bd30cd2472c46b88f1199221cc45a85271c4e133a5e9cde9066e0ca463f4bc984fe1e7c71d4a7194e20d8c1b58a9294e31cac5384acf8eba22ec46e92f494e305b4533ca671a552436395847d1cc2307c4868bc917a629e42938bd714e2178c31d8653116622c446f88c70ea24bd4372873b0d2630643ce8ace97af29dc1b38bd897a71dbc478883b116a2f4a5e4c79f185d2436730872b17ae30cc3b7883b06ae0c341948bc8816b02d44864e4b851e0614492c2270051242e492814d082e125c485897e9c8718d48fb8e41a3824c02485c05b00b2086c194890a924b053420b827f081e249448f8e309c7f48942ff4e3ba79a1d7c6908d1d1c6b47dc33491da930b0dac5534925829a105c13f840f092e24944bf49838ebe4f344788985245a260a492c72b124938c624b897e92ef4f443968a8d27a64f549e691cb195905364bb84170ada113c20d83bd029938a646e87509c4f1c54329414d8a9e05324a5c94b23962a42571ca9315b602145714e1383be27ea616c1df13fd05368588771252e30b415082d705be384c3ce87ab029a0fcc3ac4e1d979a0d9c5344e1b8e562fac70bd3cd17cd384e10082a11c1b0b7c37c4e0b8c76489a704c33706860d044d149778ada113c20d827f030a0a3c4bb856d089e0ef4395828f030a15b4227841b04fe103c1df8029124b24643cd492392464f344924e0797c20dac54e4e05980a3024701c729279925de20783bd077e00a448fc93912f2247c4bb872d15bb0dac9e64919926a0dac48d479b92ba4f344b1414d8f3e1e949e1862a806705343e688ef006624642b684950f3242c48cd816d04fe103c9538add17c20cc43cd4919829a1f344778919006530de19b8c4898270b7c37b49198a9e15b424a879915ba246454ac731056d24668cd8c1902da09fc2078c13278e2a549e3872b123234aa616c2092305304e6098c2c9833439428b4add8e5e0ade15b8782952b1cac533875f0cd22a548e588f30216324443b924a94cf346c0428c98923334749ee8c9a922f0fdc31548ef8032005c15080bb030d1f3605880af0542008c0c34033857215b422783bd00651e6e9ed8cb11b3a0cdc63341f381ea049a086c37d248500ce20b82b90ada113c0a6841b08520adc01941038a422852042c6712395020e3348d1c80670ea48cd816d04fe103c15187830e5e1e643cd8085151a4f5c37f82d70542007c01182050182049c19881b7039a245c48c8033010606445648337150502168cd82a3021a0b5c150801f004608140608127039a245c48c80330212042c08188ef010a1f3483a8c191c0630da086c79923360a8c37f820127860a8405b80bb0582)))) (q (q (ReplayFast.packedGroup 6 0x15bc0bf855306ba1c7c25e83a3051e476421387a9016602f405c808b03ea06c2483c4730dad020e10980828fdf1d7c2f1866b0887401c2ff4033806602161b8835881070bc4014808f057d01ce3af85e30cd64c1a019c0830066021449b8955278e247403a807323a61fbc41a91c712a1021622180852639110e1b8856d08861cc43c182b91215110e98e81850ada105c20d828f006601cc13f840f1212110c48591d91c5638843cc8907005225fc49093c31c5e1e1c4b6490b92164c72484d31d030a15b420d828f006609fc20789070052023c4bd4907920e242448c8e029c730d0c4fc4e35822600a2718d2eb23822f2a713c72714f238762ef86089c2f49142df4e138052047c9da4e0b9c262a8a4c2c4e109c60e5c88f4945930a2faa49fc5770792477a477d18f0bad007e2bb8944802b12bc2bb8553002a105c20d88ef02fa05e400f857707763a5c273849702320304144893e91df15dc2578553002a23bc4a2ce0b01ea485200ac41b095e05fc0c28e01002a382a3cdc9450f35382e2bb83bb1c152516393872d1289382e08f84e69c03061414784af0aee00a41e48d95808e139a6bac75f0e56235c53c902515b9334e1b18c9a9987009400d812499830d8c64f4cbf803608c265ac34313e932c619b8c42990f0d0c5024c3586862802619c34313fd30be1de8e96985712dc0144c1f8cd646ea60cc24f0c55304e9e38e1c97bb134c5ecc87711412f5e1d283970c112f4e16b8c1297a311cc37a4aa995522fba5e7c10b154d2f2e31a930097931c842864bc5877a4bc2571c6990c6a233a56ec71706292aa61b58aaa951b29e454688d6952b11cc3694a8f8a3214742868c10951b1c548f24a7d8e5a4f345514a73a3de0662538c87709a529be2f0862f0ce24ae2533d21d09a5262e2f28a7893131cfc34c87889307260c6cd49878a6e14324c1c6991b2526061b58aac92fb0b4489349778d2e1a7c6e5496b8d2e1a7c6ca4967821604244d049638d2e1a7c61349478052250e25c8722928303cc197493b897204f428b4939821604244c84933892a113a486ce0727b119563358d0c863b1cbc91142b79c0e381215ac7a90bb104363d08798806700cc041c31d083615b404882b50caa05f40b6810d04fe103c10082a1127e0b7c11382190e5a24cc15b836327964f3404142b78f3a24343b58c9f19362c1c15b8c9492673264396836314cd247e1f49382921b1cb49e6890d1266331a3d3ccc319351c1629384d4863b106c2b68091056a0c7432ac3790366154c25e8201008e24fa18ec10d056a106c0be893b17d609fc2078201127e089c10c8c1f17e22fb457b8be7056f47dc2f1863d1c7d007e00f80b705410ad62b6841b02fe0a3c907855301ee0ad400a8124856b011c014410d821a022404883790ada06cc0d8855301ee3fcc3d481250032248415080bb03e9043620d808902fa080449f804b092a3a5a044c17f263900ce0198089021907ce34a8d98821b15b42a984bd263a106c13f840f254e07cc67b8947021907ce20d827f081e251c9e8408980664c742b68553097a1c7c25492390836103c0f982b701120ad44a3831c8c93179434f8654863b09fc9e3891e856b106c4a393c70e5609fc20782b50f521e949e693c70ebe1cac68f8d01154634346908c950e76042c2bf830b249621bc43b8fd5117e23cc3248788856b15b43c182b5228502263af827f081e1c1420d89391c3a1ea413f840f063a089c1008088856f4c742b68553097a1c7c20d827f081e1e9c15b8947278e1cac9e680830ca21a4c3ce42b78f420ada3d3d31d1c3a103c20d856d0aa64c7425e827f128e0c763958e1683e700cc98e856d0aa612f4254923917d624ec4a190b103e6106c4a087a704020c724a5c87711ca4bd24a3c227040224fa0f9c7a903e5250e38f8938928342c40f9493f854202dc01441f3993234445538d051a5e07cc28d857f02161d041be84cf189a21bc198887b127b04ac27c493b91821e7249cc56d056d230616f820105411f3634b88ce863b258c0148985044e1cb46978d051a56346c69686710a3a18ec56741f3954e34149b88d2e824f0cdc53f410d8e5a4f2205ac8b512021e2a044c127016a00a201ac495077a101a019c27f081e05b401980350f521e8c3d380852336022439693c7021a07cc33489332396327a0f9d19b216234c419b8329189d04368588d2d066e0ca462640899862103c13f87cc810b00d43d387a30f5215b420b841b081e0214086836b12322ab45538aa9155625fc24d80891c96113c55183a91c150436042828f030a105c01a87a30f5215b420d840f021a1cb413f896b12c624cc4b34085851e061401a87a70f461ea42b684170836021448c810c810b0a3c0c2856d082e106c13f840f021a25044a2894712861c9c4994035806a230447781f30ada103c13f816d233642c420b831d0f324f0c04282b692671d7471a491f8e5a38ea042c3310e5e02141b1836b14f90216398872d010a4f344a5890d1266042c65a490d8e5a37ac5398cca810b1cc43968ae3121a247c499810b1b16021465749339c8e38f43c38e48923f334c6438d9b06fa042c71e490d8e5a379c66b80851bf5230601a856d082e106c13f840f06e21e0c3cc890d2786230414781850ada0432460c731002a246448f81f3118124362b6828f030a) (q (ReplayFast.packedGroup 6 0x1c7455f8cf704fe103c6798e0306d22dba55fc03312ea4ecc9d48bd314d91c760a6803312ea248c13f8abf0e5a0dac38e872d203a09fc4aa840f18512afe207803304fe25d4491814d157d1c765cc8d9f1a7a261c38e4c298ebe0dac7018d39172a24749068d890d2618aa55fcb4b06da38124c3c9870cf219dc5c44987975219ec6ab49218cde19b45c2465196a20db44a9414d8e5600cc4ba89232752407413f8955081e2afc0a6892119d634b45f7866d0ca124860a680330e5625d449193b32752407413f8955081e30a44c38b791a5e33a45538d1b06d219ec3ae856f06e605fc0d983ad11e624840808bd0930f1cac71086518ca20d841b48b6d16ea261c52e4651a79a29e432885df0bca1a4c3168d18985329a45e9c56f06e605fc09281b2930f0eb460f856f02fe06cc4598553020221cc25484d2829b00cc55f8975124609fc207814d19d634b44c38d1e957f1e945468427004e2f4c14d4a8d8f4a25e20c9c76f00fa1fdc0cc414d806625d4491827f081e064c395897f06d605345bc8d2f19d219ec38ec75d00fa3f94157414d82160dac0c4872b081e1d7c9e68e21029a2dd4672856900fa1c74614892092ff2d1c5f58be706da4f32490c5190e56103c2a992390746248421387a91c5d254e3958952832706242d8852703260dac5468c1492eb008c01293b092a72d4460e8bfb0cf60eb403e88f310c610fa491d3b317ae109c10080b8806700cc0424909924633c2019c03301122afc48489238ac22a72484cabf121200cc2ad837114fa106c1478923082e25d43d48fe30aa6254c4bf4975882e25d44bf931c957f00cc2b2855d1212156c1b88a7d08360a3c491841701122a843d48fe30aa6246c4bf4ab1956234dc557855f157d34de2b085671a6d2ac62b1855d0aca2ac204ac0430129242648480331c9738f47234e499592159c6a04e4799be159c54e4e439a7a159c5624e3d8ac6159454d4cb199f632c45f045478a8e0d7271dc631260138be23385d29c57143454f4e27849e18a2710c66d0cd6339270dc50d17c5381e336866b17ed36a61a08343134935d634f8be8985305b49634c2391e2306e44f8f56982b0d0c4fd4033806602125fccfe925e92f4643b84d492df1cec68549259eae4bbc21f491997ee2fe4415c69f00e519261d285f880670434019428b97820cec57b403385160a3c0198909105619244928cf7051e2464415827f12de00945e7c42712f3119c5e8492580660a3c145882b0c9209fc484877514fa30444b78979124925be703840f179e1cb4207896f123a33d24b7c96f12492f3e3928bf3123a301a415c7a512320acc41546498c9234b41458649179e2faa492d2e70c120e944924bcf8682086c58d4649851600cc5e786489233304401282b31232109a5e7c27f1212103c5e7866d182a305e5558343132130561b5810b1ae92f3e5e78cea9823179c3048227072e02e42134bcf84360d045874acd97ae109a324c40f0066255413f828b0e622a3c5e78acd121219248ec8547263919263988a8f051e09fc3ba8a7d0c912f3e0198bde951f1ea42b491d89233119c23986fa8c9324645f88bef17ca149c3248a8f17d1192620786491166237c980863904362bda566c66d0e562474328869326e61d7c39588f310ee29e438a8c29182e149c91a8e26951f179c973860894fb12f40c2855294cf146428e890d1599262e2338426921b12d4286482b8dfe1bdc23390fa8517043414542b7905620b443b876f0e22134a145c27f00662424207828b0e5a2434145827f00662424207898b056e12d4145827f00662554484840f14ce29f4546ce0319d20eb433b8bcf0e5a135443b88f30eba34ba533c2b7096a0a2c13f803312aa24242078a6714fb1464286471d8ebe1c72533cce51a361cb43af866d14f223cc38a8877099e042c53e42b785161cb413f80331212103c486828b04fe00cc484840f056e262e4a2836b15462a6c4c3cc1f0f3722cc44e8f56856f0a2c019890906e2103c15b831d0ad222dc3cd491d8cda262a3cdc72d04fe1e6c701891d021634146978ce91a221d7433b92d4923b2b345738ab709561d7460d479b9a361cb43af8d0119ca2a8c686866d02164b5238ec66d15190ade145872d04fe00cc484840f056e380c38e879b1bfa2b946b48dbb0eba042c1d686770956299a3cdc51912421ea42b4849f0ba51c76701872d1a0a2a9c6978ce90956042c3ae86772559151690e84d4856f0a2c13f80331212103c15b87a90ad24c742a285190bae174c07284670f3625fa2a2cd1b0ebe1cb46808ce5154612ac336810b25590ade68d872d04fe1d7c53e810b1a023434672924b0cda4872145c27f006625544848371081e0adc145831d0a8a261c70d894517ce307c45988730e3a22de28c90368e3b2f7c5f183ad26550a2e2078033121209fc15b828b12aa2fbc45b87a90ad2476438f871d263a060c938891d128a2f7c5f38be3075a307c255851d182924763958c31123a30746088bfb151e12ac60dc3ad0cee4aaa48ec72b123a4f343288c230d261a7c3128c1a916f103c019890904fe2fbc15b81938e562f7c5f38be514d22fac73b83ad183e149c9e688b3116e21cc43184d5032610fa4b6c57f25ad25561ce846f084d2486293851d1b524f346d3491d8cda380c5fb490b880a00fc205490986e2) (ReplayFast.packedGroup 6 0xef422786090e42010c8ca443b8cf21ea424c840f0bc610ea723c0bb03d9381e39592aa970f1cac5c388f29267113c171881380f60ac238fc9330e3e1c74553471f9c0e24cc0a6856d0066391c3d4871f1546395c3d48499081e178c3358a5d0877204c44c88af08761932723ce0712660534019871d1c8e395472bc36914b939562b6872b081e395452e8e571cb715745504e578cd61d7c478889f092a204a72ac72b081e1ddc550855d1ca349549e64e478e3a2a8a703c9330e3a29a238fc37302fe1c7a409c5e30cd649d41d4844f0dea1bfc03d869305c6193440982b092ff036437c4933829a00cc4bf89331866381c3aa8d2c9c0f1e946964bff867e26d25c3c877273d24ce019814d12fe0dac2b2872b081e381c4998e470eaa347a499d3cd04fe24cc1b5872b0aca2ffa499c75f06d61cac2b2866b11ae22742b68b8702da4b1c93a807b075224ca723c7a51a3d381e019814d12fe1d7c085836b0aca1cac60a866b11ae40944398e0692ff25fc5f54e4385be0d6271ec4990ba5381624c86f49b230bec17980c0981b0fa4286497f92fe30345f34d759aea2fc2606c565081e248c6064d37a03a0caa606c72b17ff01cc3498bd3892a1bd24bfc5650e56103c3bb925512fd2f3e21f92ef0c050ade03e82b6829b04340a6471388fa10ee34986f4829b10ec0a687130a8e391a546cbd7179d1c4e2a38e3c887705342a3843b153a10ec67b843b12aa00cc207875f0e262f5c213846708e64dcc5e98cfd151a1cb41b58bff0cde23c445a8c2319e92ffe3af8b81172e19b44164a8d8ebe2d2c5ff8c070e4a0db44164713887600cc20789550e2630343968d910e5a0dac20789210ebe23c445a8c231c0a23cc431876f103233cc0398693151a01f421e8d3705612a364aa8d3b1a82189454691ce9c0b25542078b9517362e5c03987a50d26390a606c9210ebe2d2c5f98c05181a0db403e872900e61e94479869310c640ac21e471392421c4c5b78a678ebe1c9c1b588f310c61dbc40c8cdf00fa10f423e8cf300e60ac43498a6696b30cdc5ac4d918ebe24841b588f310c61dbc40c8d43173a364403e80731b1310f415886931a6f11f4533c2e30df11c4e39389210ebe2d2c5f98c0f180a0db403e807311e61a4c34f8863180e10fc21e83a908fa1be4315840705b209e406f82fc887705342a3843b0e262a9a45bc3ad14ce2b9439588f311ae21dc44e86030e2a22dc2664a678eba1cac47988d710ee2274301871514ce1332389c033029a151c21d8a6912aa1c4c5eb842708e64dcc3af872b081e29741b4866f11e222d45568bfb98462a92389c033029a151c21d8a690a8e1c4c4bcc75f06d22a6c21c8aa28e27151c52e44398cda10e22a3c373275510ee0a680330876151c3898bd7084e34bc3ae8b7912f22e1c674816d12eb19ec03e92c68e2700cc21d854712aa103c4ba898702160dac3958955081e254c5fd807d056e379c6f2875d0f4a23cc4318877087e10f41d4847d0ea610146d885190956133a15bc72b075a0adc21f831510c21c4c4784bfb9ad21cbc5468427173f0e8c9894953930e1cac5c48ba917720eb43ae88f310ee13542698519095212ac4a94975930e0dac395897519d201f4697875d11e6218c21f83ad1a352d463c0923892eb261c085836b0e562e245d48bb9075a1d74479887709aa134c28c851d0952254e2868b9e8a8f1cac2078c3117f62d4433d836d1a6e254a21dc14d12aa00cc4ba843b17ae151c2134b8f8ebe2e346b78d630cde20b647888b51845151e233847326e60dac3af872b0a8e19bc47888b5105a01f4963816d0dea2e1e3bb835c905b103c6768c2319cd151e1b5875f0e56103c5bf8b6d0cda23c445a8c2308e64dcc5bb443b92ea05340198d890a8e2e1c395875f06d62484479887710c61dbc3fb810b081e2e3c416807d08764b1c21e819902da11f40ed85530bb212a41d184cf084e16f45468dc4905b1cac3af892111e222d447988770ede20b44aa840f1c0a308c7288073062a1a4c38c86f5099e119c28c84270eae0e943128d629ca31d546ad4e058eaa35ba5c7c7770f4a0d740b692c700fa33aa5c3c36b1c0a1cac490840f170e10ec3aa8bac88771cac21d4b878ebe248447888b512aa103c5c28b8f00e6308c3498b871c87189437a83a5131538163d28b7c9b13151c4908d8906d6042c395875f0ede20b447988771c0e218c3fb840f1c0a339403e92c7087a06640b6847d03b6154c91c85d90952133c717c51d0a4e369a703c72b0fde0c5438c874f099d38163bb835888770eb421d4d898e561d7c1b5892111ae22745b68f5716e92486335892092eb00cc4ba8bff0ebe1cac5a3836d1a6f1dbc479881910c60db42078bdf00fa10fc21e83a908fa18249858c29a5b21be2611c5e50d3e19325ffc66f0cda2d222a3c7810a8d10ee3af88f300e6218c349902b08752f4e3d286f4957f039c17e4975806625d2557c49f0de924663958b4917fe0db448c80730d2618924bace0717ce2f7c45c892386da2d1a45cc75f08731cac611414d8066103c13f89751246053455f8bd30e3a2b143b4876d14be2abc5608c1f116622e444e881924ea10e41574bd38ed21db40c485671a6e390c5c08d39183e22e440c82ab05c6442238fc5530e3e1e0a55fc14d1c7a1c761b99342829b00cc4ba8923029a))) (q (ReplayFast.packedGroup 6 0x2f1e342875f0e66103c47988eb0fea218c4578bc723b21e845f88c2317d230461098c10887719b45ef4015806612bc2b58553030629f49d0843b002a007c60cc0211739005601993a1095e15ac2a9801f00664e8421d8aab006612bc2b593a114fa30642f1866b002a10ec2078ceb16fa01f45e783a909ce2e5c08f4c199a3e10ee01984af0ad6154c0c18a7d274210ec00f84af0ad63026010895c887700cc257856b0aa64e8400f843a97a319ac3378a6090c319ac430443b80664e8400a843b14ca1c9c257856b0ebe24845e888d7113a2a8c93a8c0923d52f4600a843b081e00cc3af84af0ad6154c0b693a114ca248453e8bd11812138490d8049023d3026257856b0aa6060c53e810d0e4e235c46f85191c7614cc0a18c870e6e490419b8343139e27f44d28c07849e0cba5e8c72719ca2dd421fc8f300fa1fd4431843e887710ec01993a114d110ee00a8033274212bc2b585530876007e34383bb003e12542738041089d10ee21d89230e4e05b43af840f11e61fd44318bc797be2f1c5a3402197a2109c01380210036384a5e8c0b308ce07b415a4bc780fa10fe21f819717870ea408084e6809b15845554015809a00cc00a8084809b1a24019856b0e6647643d08a8f14fa4e842078bc30e5a01345ce8d351a3e2aac1b580730d3e049c6934b9d973a2aec2af8ad8973b159c2b08d50824f12bc39992610e46109c2f98b97017101365e180330e661a2454793a1009a257401993a1186e2f440934981978e157c2b08ab2809b1ccc3448a8f274201344aec91b19c6159c550491b8abe158454d404d881e4e84344856b0e6647643d0895513021cb45478a7d095e257448d8959009a01cc34f8b9d1a1d246e9d0856b14fa1a24207873323b21e844aa898112ba12bc603891b181229d45ce8aa4981314642908e2a980f4e842b58a7d12ba2f461b8840f06d64954701495d9c421cb439984af0ebe103c4ae8aa306d623ac4578c23173a34624c0c72d19da26045568d210ace01cc34987ef0c6218fc6948c1916412f1e6a4856715a12f0e5f780330e661a24547856b23b21e845f8895514fa12bc207893517ce2f945e18a75173a2fa25e1c5190a42386a5ced2610e4617cc0148b978ad612bc0258d9496b31a145eb4b4d8e5e1c8a573d01725e929d63358c230c623902536cc23209e254a535c6791175299e96888a09247248c5344a6586d6395a389c7890e2616fa4e4c67916f125e633b83ad1c0d254e34f873f0f1124ce1d692129233093c195490786d21fba45bc3111fd921863378b749057041c4e6479b821e241a15bc5731c7900ce01987730ef21a1c21c82b719ee1c7415b8a9d10561e6c1b5875f0e5a00cc15b86850ee6199c20788b7123221843438cde92331a243b98755173522de3aa8d8e90571e6c15b803306d61d7c39686870d0a1a24333840f116e20ac66f88618ace01f44788073035a21846c4482b8cce1a243428687116e0dac396840f173a2e042b3807310561a4c4998b58916f103c69c8b950ace299a3cdc0330d121a1c38e82b7169630c45f98a6d181e0db42b3807d0d0a30143948c090d0e2fcc4aa8667081e23c403988610d261a7c21f843d180e0ea423e86f90c5624cc20380df264d0ade0198687056e1dcc3bc84388ca31d7c5a64439a2ea1e54213930b07461c8a15bc0330d0e255434286890cce103c38e8439056e2b9c56d8a7514c62adc3ae83690ac622da15bc6870d0a1a243be87730cce1594395879b0ca2042c1b58919056e35ac3ae88f111e6235c44f8877204a0c5438b87190bfe133c28c874f0eae35a215bc36b0216159415b491986d6042c2b289528ca3159461886508f3715943958d571bce30745d4807d0eba042c1b592c711e223cc0b688610fea21dc91c843d033236c423e81db24960ad46e0443980661a14343871d139224642b1843912f21e6a4e4c91908721e6c019877f0cce01f42b183690ebe1cac47892c7035a05b41ae827f055d2466019871d12321a1c54d491988721e6c01986870d0a1dfc2078ce50aca0da43958e508f371c743cd8918924b2f44450491980661a2452e479b924a00cc48c879b0871249601986890d0e2db248cc0330d121a145ba479b8cce0dac2b188b888731d7c01986850ee6199c2078e61123227245328563075a10e43cd8c1f05522492532c68717bd27264e487551841272619e89c8923339843af80330d0e1c743428b9712322f0c5e38a650ac629aa48cce610ebe00cc38e8e631232158c5348a6b86da10e248cc68712aa1a14344840f14d6159448c930b1265398e3428be69cc300cc3448b469cab15fc3c44b978066103c34386850ee6199c5ef8be717e22fa41d685e3184622cc44e931b0c621d545f74b4d8ac610e2499c68712aa1a24312862b074a095412784270166119c17e86f88e3f15745424033821a00ca21dc66b0cde2d320a6cbc1067a270a019c71f00661c7454e4033829a15b453e80331caa1c7c0a6856d006624cc5f0836b16de33cc21d8cf690572e544158b96926700cc0a6871f19fa39841b589330ac233c2499cb6f19ee15b4207872d0eba19bc478889f0ede2064337872d092a33cc03992750d260ea449986f89cc32f8438fc033029a1c7c2b68a7d1ca9043e08786fe9cbf417c37f4e558ada1c741de8495089e1ecc01a805d0e62) (q (ReplayFast.packedGroup 6 0x14cc8ff52c5841a087401452c1849e17c41f1862897a71a1c5e952b787d21012955c687089d4a5e1d689251ead49c625b9260976f19e43358bb6a4cf312492bc33d13f5490619e89f88fdf18ec152c6790e521fbc15288c711364b1291ac63f243948b613f86930c9d488e17d84a30df148763a88fe925892896295851d1449485643f84f8a2cf1e848b3520d8bbe180a6ecd2e32589373e19c8b1492ef25dc6e78dd8a40715f484a52018d2e18f43c4908f258947de02391169c7f11fc77442a58bc61b9c1528e3f23d5043608686690cde19ac5d551ef8e86425205ac0b523d7178c32751e586d22dd28efc55d19e5476e3af900725f547668e38404a3a723c42f192b6a1df1224877510780ba441a87dc57b21f6111a8e7c4d317b24bea4c3c57902fe4b02483c729120d248649089869433318c50c812f1ae5472e37f9013080d471e8bd83eea3871ca43f751bb835e06c40208124a32b12ac96f47498e9213e28c7c0b30b5d447e334866f16f543ee0cf8318a1db12dc7fa50e586762d5a857c34513e541a619d89ce925724ac2df505f85ce2c42827c27f272d41062079040a06f14ac4fc414b82961702389c89111fa1c4a815c4b70e45405e4398fe29fe7103c1d484449fc73f4c26748c5918a1b927e9c10106311c4e3a0857f0e253f262bf89889a9f158c6a74dcf8d2a373a7dac5370eb13e161de844497e7157c2ae8bf29ee31a5c3a187889db722ec47e87889cef1d743af8dfc9ce711c42134e718abe337a734c8e31152186a731c6bd09221bd2730c3e908152e66730867b0cda2e62730cd3d0cde2e0272bc70b1c0d394639885e70e452f0e5e18bee98cb1cf439c8c648a1f44cc2874e4188d6105c2224e3d88e216ba382c55d0e09321639b873d0e72321271dc5e50d2a193a715c6290c4a09343694e218ee6182270dc3e30c55384e1b9835a984f190431c8c269c031a5c3dd4dfb9bf63ed42de8f709bf716e42db8f6c9b6301e49334d959b2a0cd419f8afe9b2b273c19989a49b131cf439d8c449acf148429689f681af06bc0d980d703e935965478c51066a280a69bcc47066a27e2643c7730f2d30de1ac90210e4530c62af92da985b0e5c2134c298d2e4cda5dec4ad0af24e6a3fac7f50cde19a45de4c21895a4e6a093c1270cda19bc3348b8a983f179434f9256928b251433786691775307660e866d0cde2e3260ecbb70cf635a25afc66f0cd22d7a60cc57f0a42385c99b4c118a761d625fdc6990c6a1b925e2cd15066e311a5dcc3c108752ed63458bc497531a2c1e38608971315fc29087ba96b3400c115407b80f60ab221ec47f00fa10f2546c7b3080d29f6695867516f125166fc8675176d1fd66fd8675177110e62bf903a824f049c6b3867b17690d060ef92d6824f19cc33a8b88821b043433a8671175104366f18679176900ce39c882c8043050428b4015806615ac00a87a9095e154c0c18a7d274200843438499056a07b407186fe802b00cc399856b021a1e9456687f508724e8400a840f151a2fac39689450ad612bc2a9816d130e0d040938aa68feb04349ce8032824f15843968d2f0eba23cc3fa8127020a27fa093c561185a0652086c01517d604340934acd8d124762546c6851519049e00a8033274225145fd8acd1a5a25542b584af14fa4e8468881270a3214842868d04824f2a9c688872d0ac2346c6748d2f0cee2b3c31881271a450d066ea8d4d15aa2e943ae8340959b0f04566895516b2109c239840720261be2566c68508ce2b3256dcadb0cf2298a041c369010500560198bd7002930260978eda97af1e9429d8756978f34dc1ac4bc386d22df25c7c5f30e450f262bb808d0792113a547c3370686273a4accfe90ea1249e349862b04f21be2416c727215d10fe20387b3089d0d062b3843e8107235c00fd025113a0c545e18602802b00cc257856b0aa6060c53e93a1002a007c0418c1917de20b455586850e6647643d08c110e5a103c1b5834119d520b639689550d0a103c5eb8a8d14ca109c3d0847326e62e3c1a0c66d105a349a041c01f17de00cc257856b0aa6105c20d801f002a29f41a0896901050d061a0840f078e4e84532872d08762df4693866f021a20b63af882d1a690d06257856b2742154c20b841b0d0a29f43998341151e020c4ac8561124d0d06257856b078e139c34293a1178e01360268d14803f00cc1a0801f006612bc2b58553030629f49d08c0881071a140c183711c02020a5fdc01f00650d060198341003f12bc2b593a1003e154a5e3c499056a41a40fb443b8d0a4bc21a0c727002a1a1401993a10ebe103c4aa8341087629a45e38bd7151a299421387a111d611cc55688af26e62fea5e3c033274212bc2b58a7d0aa6060c0108aa1087625543428733081e476460887a1154a2ab4536857f153e14cc286443b8cda2a6a1a0c0330ad629f44aa80150d0a103c21d8bc706822f5c54684270f42119c239937306d61c9c3af88f1035a23ac4578c871846339c5bb807d18510d061b586850ad61ccc20791d918221e843af872711d622bc6438c230682086c58c4bc78cda0d0c4f949858e6e1ce46b2443b806612bc2b593a114fa154c0c180210e4e0054342816d0e66103c21d893517ca2f1c1b089230f061e845f88c1117d229b42bf8be30a6613841e58359051e2612608c6851821) (ReplayFast.packedGroup 6 0x5c43f5888489db15dc22744118bde189a1c9cfcf09c10d3e11b832a85cb10942a84285a8c6153a11cc367117507f62f286970e6e1d7c393833b0f6a39a491b8c29039607f437388c7119222c445392eb0c9e186430d82cd09de08e4142828307060b9441f4285859a072c1a788bb069a0a121a7c4ef08ba16cc2c3888705cb4224a3e41fd8e6e1a5c2f287b5246e30a40e58e6906761d7c39382e705ca098430d88a5114e22c446492eb0c9e2fec22e85b703fa3d6427683930b0e2214445884310ae0e0c208834d085a22ea0fec34f03fa0a1686282849cd3179434b873724e61d441308e68a097034c22b904aa91b178c44f85fea917012ca0953f18b464fc28e9c72923a552263b081df06ce3ba2a43c05906b603e40145485839a061a885c0d32215434e02790d2a90709dca40c1ff04ad51fe16e80c0a8fb116c1c883d4a2a707248a9547b8bd2197a9b3c56b26cd51e64898335129151de0658064a8eb1f0c86454738bde473211dc23b0c354e8e2af93a2a8e312ac27b546f89f2054c2e0546d87824cca799c32306423ccaa35d007263522fe3b0830b117d4abe9578750a8d31e843cb54678cd6519644d924ca39321c4995437186e24722a31c8fd113649e28e6c6832399518623e8406a8bf188c9f65435846208bca19c3750631492639f9248a4bb0b2492e438983860e22866c3252199508e2b79422a78f19f4a1952ed8f424bb29d4c091278d4e6e335939aa3d715bc9d451238cd647aa532c5772245248e5328922a5f719ac97d52f38d024bca8dfc55f237d4c5e2b494349c1315bc704527b86de0c6266bc75d19ad48ae2b5922aa34b03cc9dc45998ae216628cfc02724f5416616a9058a0db01448364449837a4692223c4490efa111a871c2c70fae208498b48e782a2438c80588e70022000c8cf545d807a40d2535c72914d5516e2df924520093fb63d185691fd9516639d85250ea1515e304820f25cd51561ba8782a8a7039485251d78d7a475aa28c4170aa1513e16d92869fdb164c2ec4e5f9cbe1bd270ec8d710e6133c7038311075238747f648f991f24bd2a26c0b101661b4aa25c0bb017a1b4a99ec13d2679512609e832ea88f09dc197544587da1ae4312544385e61aec37c52c785e61ad437c4d65810e112a06ac0d5012d0ee62f583b90c112f165e28be48b4315bc2d0414da58e35940a6544184ea0ca29d0c737274116869e285570b420754060417b82f600a2936c1b5036203d4936412580920492a1fd40500514de625b83a69b734de46dc53d7a81a4f5aa1ec57f21e150ee834943995fe50de19e89a4a0d30d1483442ab85060aaaa1ac58f2471335e3b0875f19ad50ce357865ea86319ec3378ce8a85f1a4c2be878e9aa31ddc0da4d419aa236142af8d409aa315742b18d50a7c74fcc37c4d53a7c6361c2b18d52a85b1ddc37b542b96de15745b95429a19e1554a13c46b0b5d50962be92389ce31574738542386ee04440be81b29c1305f47045421896a1c8aa0cc0bf2831507e16b82db0cbd507616b8298a837074c0a150bf817642faa0cc0b305f9505e100829ea82b074c07c8140a363008c8d85413872e00a2a08c1330012225a076c0ed026543b639887230e62250c87653dba00a23349ed47258e5a1c929d0d37927414fee1bb93faa81f0ddc99e83190a1a075c0888140a81b36a44e1834515ed38f671e8556a7fb4ff45df540b8bd21a148fa866304024fe2a04c41b088950162b784bd02fa5014a03ce730aad50162b793c50aa6109c0be80b89c2705e42a9417b82f6384aa01c365193d4fee9fd8ff4a7df4fbc57f5401865e4ffe07d8722a7fb37f41418cdca7f7044418c53f98cc61ad414c53f7822200a29fac4fd0e454fce05880b30dad4fc625a93c4a7df0df458353ed85c209629f5c7890e7e349a9f4cc9d06fa31429f3cc4d0d3e312a6bacd7517d54f9666a869f199d4f8e2ae855f1a854eae9d893aaa7c315e47e780290226138a902c57524094f7e04892cca7bb281469a834317e14f6e39f8c82a7b332143a8406380aa018a9ebcbef163e0cfc50153d598a22c7c19c8a02a7a7323c1be8c42a7a305e42ab4f7b827e145a750cf7b04e609bc1348ea0a79f03dc39153078e6e4c1a9e6c0b3017a07d28f1c57b23c54f2e0e885aea7930cfc50253c78af646629e2c56f0aa14f060fa81aaa77f15bc18e53bd83ae0ca2704c4bd0aa536e639c8db88517382414553b1a76214749d8852b13ed4ed667b851d1a094ece23a840aa087149450f4b91a0862e4429289b6a76333bc29289f497432e6c5d0851f137d4eae67d8d090a3e280a8b7c51322de14324b7d2f512de1d42547ca8f02994ea60bf8556a7431cfc6db539b8bc619329c1c3e90a6a10229b8c75d0ebe367a9b0c535256d49ce34b927325e94c9e29a87e0a6271a443c151e98b1e47a2855c74121561e22983c7410e8631c2977d0910a9d05de1b9817706b54bb635f87969b4f49e4693449b8c5e1a54152448b8936122c0604a31946214946d34a278a42289a818c201206138be60a8be6944f14b45134d739c5e14846b940838e52020a971c72325c317c49b051238d0e0eec89142498be6092431452db971e00a296cc34513f14b565128d710a4a285a968c52b135542ae85584f88fdf1a5c3f752c79aca2fba90ec66b243948d63359234a3ff))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6476a90a71d823b249a48ebd03ae187282ac00100164152853c60b03a211d402e86231d863b5c1628265214e1f240608ed101ba39ecaa495431d9d552603c845320e118761f4861d2a8f4ffc0a150cda19a3af2853ced70c463b0c13282c50c160b7c36586c51d8a01dc0fd906b214e202c43681d108ea0fa42d785b10b963b443718453090e3b3c2148954aa8b071c75e850b2835550e30e95419c2254fe2a48722a32f153475f50f39d7a0564879510b9dae39ce739826f24b939ce30682c90dc2034c22a881d1036208c844885510da497c1ed91970d56442c242838b072215fc32384291d9e39cc76a553b9d8e0b24370825f01a63b5ca9d953d90a21f1492f800700c954ee41082ecaa7309a476b46fb8f4203048eb917508d61beaa9bc7a106de1e5c3588bc6932b264c4ca8527133d54d6036840caa670c64a98c047024133066608bf0aa5f27cc5ef834319d554a6a94909b168d3bae1b2830d1dd554b6686852719e5426ea94836517993cae624837d192913ee27d872296972d5c5b1837d16fd25d684d8b4a923726d44f989c313f226444fa891b12e93a3e7478e9d02ae3caa747c16b1d1d4fa69f48d34a1374fa49e98527188e0df46494b4b99fa345c2938d3494bf032484d488b99f62aac0858bee910f221c4454a5b9056288a4d9c13f0a21263e4c789b314be042452d49b3820a041c5a5498f936e263c08589b29c2715bc709552b8f4216b2a94c36906c62d8aa93c57b08894dfe9bf89e49e43549c79084331da1549e21b842b1d9d54961a88286a17b033485e8482aa47054409b551f88ee547aa90c7310e6a07fc118551fa8be188c01383eeaa3b4dbc6ef541f837613cc09b536d88aa4db22cec59d22e93e0621584830c96219c42b8412890710ac2414f3385a609ac8384a7b8f86019a208c6af0821259e7998f809057259c4158a7a9e03269458a81df14a13a2e33e941f0d6a1bda744cf011d123a2aa8dc5650ace34eaa87c5e70d6e543c312551987e21822a86d50d04f9545e1de95009c7f157c71f45c588fe171270ec4ab1c392cf6255851d099d062e0c58b3caa2b14e43f05231878248c48fd55138aea44d2a88c3c118412f4e3d08bd2aa1f1e8421d868507e21bd2a86c217060501ce39480729fe31a3c7f8550b8cfa1b5a59dc5392079063e0c78b3aaa131ddc3aa55078ad2155aa82d08907ad540e25a8558aa031a2c304431d8d120c72a7fc75f0cda159c45d54fd804a12ec8d794b3a9661542a7dc95925f52b66564855d15b153e62b0855d158153de227844b0752103c91354f5805206141ad54f386da158445d54f18efa1bd2a77c3ad25f553b62dd81bf03cd389e29a858f0ba51de61f48e268ee31dc43bc86fe948718c452154eb85ee450a829d0530bf94ae62f092b8a3b719ac8ed45ab8b5645d2a74cd7f0a5a286a519c5270a5628caa73c5270a5628d2a72c2e104f91afe35f86f6a40f0bcc125827c8ef71dec3b88779240d538ea2786f4a40f127c88492070fc1538625186fea093034c824508fa46e423c99f54df8d0653762f7865ea3031ccc1bc9180a9b74f3c01454d9a35e4d969b2855085570d941555213a42638a2807c28f201d535e0208098a9ab15dc1e384e0a89f11e4a2754d3883e4eb22d6c5ad0f31534634286f4a99f07541ad4c2596ee348c1418c9697ab14e41e64b4f969e2f541418c2487271ccc2b5878281ab15e41c9403980720352a66c043243d532e96485710a62532602484e0a98f0df41868352938b1cac39689c4a78f17bc9e354c581ea03dc2a954c38af2139a80cc62f0d321cfc80c5177893245daa5dc3212975530639a8722a97f0a1452754bd9b6e291428f8d96a9770b4412154b988360e9a9d7c6132939434630982d121a13c4e12490c500513c366948c9706fa312a785c463275d3c2636686d108f21e62782c57709d137762e980e50bad2d16395856511752cfe31d91da96772cec7664b3996723b0a59eced31e16063478a4b3b9e2606347844b399e0a06347864b37966e52e459d8b450c5e2cfa59bcddd167a2ce431a8b36967b18c431d8b3c9bbb18e431f86411bb92d6601e8b58a97352e46f486371bbd52e6319863d1be552de13890d49d27054c0b281691d2508261048298a6f714e49bd4c2d88ce30b2a5ac40f0aa10d561868354a96707540c354b183ae051a744c15f1d1152be410902e9d13076c7808e88a0930b24824925c901f3b2475e8ebf1d86203c76254ad837642cc09842c385860bb2a55c3ff08021772115c03d046208ac3468608a31303748c454a986662f92a53c20505ba095aa52c0f320f20502a41d483007a528e0589060835f035c0e781aea83703e4a0d54a181ba07d2a4fc46f073a0fbaa4ed1b507ae526e0068013214d52662bf949793ee077c54f54959a2e28140ef8aaca8f719fca3d46ad88ca1ab29afc6e526be4e6aa49c41f235d52462b485930aa5523e0798144a233012c88c82328907114c24152738ac24b5a8e8c571093e1ea48e850c58be20fac314494b895614744a584ce9eb318ec3388e698e523c1c3848707088530a608d9258974f505428b4ba18e721a7c3c44b918e42154c2ab83a51ce51e562d18794914f046c90d4887910e26ec29389b691172e6c5d38529137d221e296852b172522165c88ba08f6b1cd493045b38b0e) (ReplayFast.packedGroup 6 0x95ca2f860b06363b3409bc1370fce214c4735597839e05a476055959da605640b381cf1d81564e0b28ec1039e4a8e0ab8ebca1bf118c22c87d11d99416682c8ec691cf13d41ed483386463b22166ced700c739ec1398ec9064620cc76c8e7b01923b241668ecd00c6435476a87bd03aa1f7486b8ebe906739ec06492a31d7e0754ac482731d920c8c7648ed50f0e03240db907b10860e1a166d58d063639ec06481ff1d9206dc311945f253e097c763907b13fa208441990de80c703240db80af017613d4230806311ce0b5416382cd1da23b647638ec50dde09d41598300a5473b24ac492a31d9a118cac552a381e23b24ac4958b08b24a8c76855918dbe0bb2951c1b71cf6563418d92a32b1f0fc4765558d9d920c8c4e7558b81e201d40db832320d9562616a8ec8a9db11dc1f754bb9d920b1c16a8ec71db2039c23690f8a64711c476a50d181be09e493e50938be21892843c0e30de522ae066816529d9211636e8ed68c8b09e48858ec687a33b5476b85bb2aad0bae1918ebc8483100c76941c1908a01c60388ed303820fec76641c180e23b4c8438ed508023b2c1e8927f04be3b0c76b80dd00ae184c1c6846107ae2144844905110d241ac76282df03823af40e786f328a611cc7688ecf20263b1c06986e309050706761927f04be3b5c30980711da61004765838d210e3b5423083d710a24144427900b064a0904007915280e30f4493f825f1d863b5c06e80570c8a3b2c0388ed108da0bac766838d03823b1416f8ec90f921bcc76a8ebd08c20c9c86841c19d863b5c1758ecd0c260f440388ed10c8a3b2c93f825f01ba015c0e080bb20d6202c429938509de437476a480f864e43fc405885309e64e12175c071230d070676181fb059609fc23694530f921bcc0e0407187a249fc12f8ec31dae037402b80711d9a11dc1758ec5059607ec45580c10de607440e0c1cd1d7a3b547648ebf101e13c419381c12126191c30587850dad22ae1e8927f04be3b0c76b82db1d923b1c06986e306424c8c80890fe8c8b10047698ed707fe0fd476880711d990f4676b8ec31db2183c93f825f2b120f44769874f0c8a22ac83194bb1d910f4676b840307f63b441e88eccab133b5c93f86df2b0f09ec763518787f23b42422c03d01ba09dc83047d187ee3b42175c47701ba015c16f8ec901821bcc16881b703a2073475e8ed5064e49943e887e5108620848288201108a3b1c1308243070e0e0c305878506961b5414c86d905460baa422c27b056640a23e8d1870d570fec76946a785ba3b1403b82d91d8e0b8476c80510582034c22c86e10fb21f4442287eb0d4e1aac32587871d9e3b542a68ebf24ca56161a88174ab07071c0288327203e423484c909f001e091280fc0090016407a0e0c2450fc60702ac0c1bd1d9155fe0a881411d7955f63068ed6aaf73b4c3ac816b0e9e26c2ab9ced70dc60b8c23e81db01d201bc1fd8ed30b7a05a41379572a1b7115c86d557981863b4493780e107ee3b0473d8ed31dae059ca5b5577a24e3b0aabac26f1dad55ce4d789ab2ae31ea437f877d0fc155be32382a0aadb004400981330fc608faab5c84f10a2402c8288133001e08faa08c86910ca41d4a0847d380ae1f4a1c2c78506360d2c1c28ec8aad30d2cab3c189030d55960de82c7112d441613983d7220a435282ec1bd00ee0b34055905d1082062489c83831d7e0d2c0c3556380ee0b3484650a7813e029c22a845308ae11647668ecf1daa3b64a4f944f214e3b1aab0c2731dad498e8889262aabf016c70880612abb00ac0ff803100524444765555582d65552843c05701ba10040e88ecb07f6100c7668ed1071a115476b901307a23b1c23c80c105820b7c1708ec51d8607ec3098265210d55567fc8ed2a97b075c0a153558c263b5a441c4591db1190e06f90608a8307fc13b82588a5f033403243d5858e3b221e8ced91ce65562038c071079e146423e840480e3037402b845500aa00fc1ea800d00260e4476785412aaa11cc038861307a23b0c17086f301823af40db81d11daa3b242db93551d8e55743f3874f02b6220c297407181ba015c22a83db09d613cc2778ebd1daa073c038941b2606513c12f8ebf05c23b1c76481c31d86034c9904541807e0f541c88ecf0a3211541e78ed91ce61834763874f0c860f6c27584f309de3af476a81cf00e2050c2a0875904f203ec271862b2979190e36e860d01ba2144456918d04be41821eac3d51db2183492f86dd10a222b48c6874f04be09a43218ec30bf6556e0ff943487ab037422a955507ae0f5430984f309de3b0c75e8ed505c2073c23c9302aaab037402b8455109e2144844900b20a221a4aad955d1d8e5554aab555d81ba015c16d944f01821bcc76a8ec9039a3af4932832322a5556e844886908aa11e476a85b72aae55668098ec6aaaf034c3718484aaab16dc76a81d101820b0416f82e11d8a3b0c0fd861304ca08faaa9c26d05855546139806690b30e4447b88592112497aaa7c391071e3b341fa8ecaa68b01dc9a252699dae1b7caa6861708c6100c769874f0c8a22ac424906324d155361328ed6a4bb0984aa6881d24b9553630b84632112427c934c3d7002649a2616c4411859552e2a68ece9e67183c82a8f32aa873b040dc81bf232e3b5230eced10c160b1482a8e1120e2115422c84571d9a)) (q (ReplayFast.packedGroup 6 0xb6c3e9424185b642920e6c0c902ce43220dbc80b20c6214c3de83d7000e019a09bc2790c5501c622c807080c7003c16082c900c501c60dd8051019a16f436e94110909018e3e98ec6801f04dc76880cd00c63b0c00784571daa01c473d8a7b048102868638eca80e3073476686ab00c63b0c09b8ed1001e115c76a8ec903ae3af419381d11d82075493280cd0b7a0554a56400f9d9204dc76880cd05960b3473d80a100e23b040e68ecd00c63b0c02981b705a202ac3fe800f1d7a075c76a85bb03ce0fecacb8ed2801f018c7618053026e3b4406680a1036e0b44846909f039a3b341938245001e0fec83681d382aa3b4a050c1371da203340e68ecd00c63b0c03a80a11d7e074c0ea8ebd1d923b54ac184f10d550b360388ec1026e3b4406680631d860b3403a800100123afc0e98ebd1d9205449c49192859b04dc76880cd0596018c76181b71dae09ac9ae907080e304dc76880cd00c63b0c0db8071039e39ec75e897d1d91033606680d105990b2e30581cd1d9a04dc76880631d8602f405d8f331cf6070476083f507f63b5c7658ed30c1e16f476c8387039a3b340318ec300a606dc165949f09d6419405588890b4a161c76a42cb826e3b440318ec300a606dc05d8ecf1e420e3c240886710ca215c44b841305960b143238ec51d8e0804159829a9e673ccc832c063201b4d747614f338c16018c7618f332b2a3b5c13593250002419a799c1cd1d9a018c76181b7017a02ec1f98ed71d9609ac79980311db2434c1c3c07700f23b14767949f201a196ca9586d6839b04dc76880631d8611540e68ebd039e3b2476082d101a20e1c73d93550f5a29ee1358ed691f7099c3d64387826e3b4422a81cd1d7a074c75f8075036e018c7618053039e3b040688ec905a202ac444908d2112075c76a80bd0176436c36c8a7b1da613bc94583db1ed21e1430586d51db1073609b8ed108aa018c7618053036e0e1c76981cd1d82034447d84f51daa07547648ebf24ca0b441938075211a41b484481511cf629ee2008ed722923b2a47dcec9026e3b440e68ec108aa03440318ec305a24d54ac141cd826e3b4422a80631d8601c40e681d11cf63afc76a8ec9019a13d447d4387826e3b4422a80631d8613cc1c38ec100e2073473d8ebf1d92033447d4387826e3b440db80d10b7a0554859815500c63b0c4ab941e826f04dc73d95591dae04dc73d81c11d82018c76181b704ca0b14067840307f20ffc7698ecd1d96184c1c6949d070e11844058ed510a6075c1ec84f31d7904de76b80631d8609ac09b80c91d82073c0e68ebd1d7e3b24193959320ca42ec805800514f504de09b80631d8609ac0db91a11d9a184ca4e935d85a23b228d0d59323423b3c03c8137264b018c761826b04823b5486a87c125234a3476451a180c63b0c1358137036e0fdc1f88ecb00623ccc76c906705963b1432d9290a0cf56540318ec300a606dc83380751d7e074c8d04f3384d60b4c7995291840202ec150829b03064c7209bc0631d8609ac9488ed9013e090476a84611d9a04dc3de90d507ee5652120c0631d8606dc0eb81d11d7a09047645291813e02a40318ec3036e119486f8ed503ae46868798ec8870f02a40318ec30c2611841218ed503ae441209bd0630fd202a40318ec3026e182c835823f04863b140fc800f070e441675e8957864e3b221c3c1b70176074c0eb8ebf1daa1174767865b05420d2c0ba4137901a027c0318ec3036e3b2409b8ed503ae074475e8241a7163b0209bc09f0152018c76181b7017a15f422e8ecf073a527c1fb90f303a63afc948935d0c8e3b140fd952480c7018c09b8ec10382073c9518e7a826f018c09b81b703b60e1c73d827902a63b5c7638ebd019e074c0eb8ec91d7e3b5403a82411da2115c2dd86e321c625944ab82b50f52160e3be86fe8483018c1c38e7b02d209021c3c16500c704dc2c180630197033c06582cd9d82070473d4063826e018c40e87c12649018e03191a1059a3b340ff926b1dae49f476c42cd859a39ec1c387c1009e018c0db80bb1d920b1c3678ed70c164e1476a8461211a00348825325870e09dc73d527d859256421c3ced7026e0e1c2c1c2751d8d0e1e06594b680c704dc1668e7b04ea3b1c76b80cb00c61ef4a5b4063859a04dc76b93851daa39ec13a8ec70196013c18d81b7107a1f748328ec91d820b1c03183871d7a04fc4fb89150b065592832c1cf039a3af48328ebe859b09dc09bc0af026e49f473d4137826e073c76081652342269209bc137264a3af209bcebd1cf6564c1668136a8bf402c3e190d4a0b3115c86941379d823b240e88ed5039a3afc8d080bb28be096412b81370c160c6c76c906508ca0b543f2958b111a032c82c545f9d823b240e68ebf23420814762835f06a22c1a166ce7b02a20b32992d325025704ac1965325815e02ec99251a184be22ac057927c935309bc76348ab9dae09cc73d41378176096476b945f1d9a095c18d860b036e02bc4d4927d1cf64e1476a846111563af427a8136915711840e78ec10192468486a8ecb0f860ff43fe88ab1da14e160eb81d11d7a018c76049a9a8be3b3405d82591dae3b4c12b831b0c1602bc4d48ed503ae074475e8ec100c613cca0f90610fce00fc42993851d9526a6a2f8ecd0176095c23084ef2b3226a409f8ebcab3313c40db80bb04b2) (q (ReplayFast.packedGroup 6 0x13c07c8ebf01563b2416e8ec50196078405f80b100ea40340758025001e09341e983ef211a05bc28187c103123b4c86a816703da3b02356c6a31cf609b402780f91d7e032c0f08075201a118c3eb8821019649f476b46a381f23afc05585891d863b2416e8ec506a20d7caba8277160d1626aa681e101f23afc03a85891daa119432c80cb26b63b222c4c58908b2437c23183d31da23b4c766860b07e20fe47658e7b1dae1b7c8d487c5115a46322c4c0530196078407c8ebf00ea40343eb88211d92162473d81c11d8240bc2c6c6df1dad16260f080f91d7e01d480680ab017e00942c48ecd0c2e4d6a2c4c50b07de182c83841e181f23afc0e18ec8815702ac764417187123b5a055c0ab0fda05c407c8ebf01f6008c70881e1038603acac24389801e09941358ec70fa639ea0f0cec51e424c7a067c50b29d902ae0b881b901f23afc0e180cf1d86014c03a80fb201a00740078e110f8602ac22880c103c23b541c4845508a63b34767850b230a527a1c4c0fb02e21f0c07c8ebf038601d480680cf1d86014c0dc80ab003a003c22880c103c23b5440f880700463844768910d01c23b1c73d826305da1b64abc8ecd08b63b3c1c4860b20d63b1432d931e87131b440f7c6570e45078622b84611da23b3407395791d8d06e600e800f01860334060846d1da105c607c8ebf0386033c761900d01d60074011800f1db206e406180cd01823b44234846b08ce3b3476a8ecf0c2e1e1c0b888bd10b61ab447b8647263e3b120b8c0cd1da211ac76a809f0fda22240b88589031216c40f081ef1d8106e676c80f91d7e070c0678ec300a601d4806838907a61f5c055908d20a2222484481b909d61564766861707ba004c3ea455989d6142c2c68ed4837303e475f8075201a070c0678ec300a60f4c3eb888d20a2156476a81b90cb3183c76b41b98f0e033c76180f9201a008c3568647263e3b1437e831b037115660678ec300a603e475f8075201a070c1e9908d21121f5c828802522e63b3430b8321048b457412243d381f21194231845f1daa3b347678505293d06e607c8ebf019e3b0c8068023263e3b1419081b887133b6407c8ebf0386033c761805300ea03ec80680eb0046384439185ef263e3b140fd835107a60a1c3258ecf0ab20e240554559804a0074007845108b2109c8778ed087a703ac40883898fda05d20dcc1c300a601d413f83510dfa0d7c61e8807213e210484686a30711033e07c8ebf00ea03ec8068e11019e0c6c3918ec9038606e4766805507a6093c83285ef1db242cc85884631d8a0d442ac87d7108644e2322ceb71d8115668588ec5002e007400780c3019a03048308ed108ce39ec76795610c962c221e9c0f901f6007400783d3018603340608ed108ce11ac2ac43d3804609640dc8ecd00aa03e475f80cf1d92070c07d8e110e460c6c03a900d0c8a3b641e98ed108aa1f5c42181c3201a008c89c83831d8a0d2c32c90e687a703e475f80cf06363b240dc8ecd004609643228ed904be01540e1813d00ea403400e800f28a611b476080c101c239ec0b289fd13ee0f4c823464584be01540e18075201a0074011800f08c61f5c4218821082a3b4432280c124de039c7608ec705d246ac151913906960a6476246459da2070c806846b21863b5220ac46304be191473d957d0f5d06e607c80cf01f63844391813d004a1884a4f83ef08ea1562067c0fb0046384412e80cf1d9a04de3108722819f384407d802304ba419476c860b04ae03e475f900d2342033c73d81b9026e071476a846b1da2232ca9d41b988c603ac01180cd1da2119c2358ecf1daa3b5c1c883d710b2212c76287eb10ae4eec20a834b2add04de7089065019e39ec76c846304be182c03a87ae819f3b642318055079e097c03a81c1026e3b047638ed70372033c3eb9287904249f28d0ce1101f6008c12e90651db2095c00e800f0182468473d864501c23b428d0c01d001e03040618e1101f6008c12e90651db2118c12b825f0c1603e475f8075201a1ebc00e800f018207140dc8ed51d8249bc943953aa2933b4493780e701c23b047638e7b02a252da806d5891db240347089149097a41928a4d00d253e419a860c0250c46195c4a194eca17712f407f50b381f23cca83dc6d105f60962833c3d51d8d419630f87229e674c7480e835e9e431964391497d88b2118c76888ed1d990e1676080c31d8e05440dd831b001e09b483d8843070a25f4a2f813092fb05440dd80eb00064994ab390c08023071c02880cd0f7a21240048011112e0b441638ec31d8e434473d929f0c16188c46c8ecc91f7071c02880cd02a2219c47d87bd0f8221243ee9523026213ac0048011108a3b64a8f8ecd08aa2364ab1860b254a3b1247dc0cd2191219e0e38051019a0004003800302621f9c83a929f10a6182c46c8ecd0c463b64422c45905aa42323fec26328ed161e766957d1d9a0e3422a83d7211221a44229080890f3b2c766838d08aa0154066800f08e2121c76c85871d82518402b80df21f243f47618ec51d92185c0de95052ac5161e7668455019a003c0e080e31cf643e4761861705a623ea243c47108fa003c16d84858fa6101a240c5bd070e3b5422b8413aaae3b5a1c3c5bd019a3b5c3719557090e11642148ed926165502166c0cd08fa3b3c790845309010b2e23b800f0593) (ReplayFast.packedGroup 6 0x2ac75e900d00a2423484f9089003a3b0c03882451d9904b600e8ec300e23b340558ebd00a2403430b82eb211a422484f824481fb03bc76a81331d7e078407e8ec70162007476180ab1d7a01448068017211a427c0968ed905be3b1487f825f04c6418473d412d80e23b3480686172a9a090a07ec01d1d8601c476680ab1d7a014480682db05ae3b64762861700ee08d437e401d81de3b5400e82dd1d8a0b8476c8077201a0b6476380cb01563af40288ec9038e1f6442e80eb82663afc0388ecd0a9a23dc767401d81de3b540998ebf01fa02ac75e900d01d6008c7088139025a007476c9065059a097418d81d321310076096801d01de3b5409c80711d9a02ac75e80eb00460f7473d816f0c160f6c427885320161f1c0dc82570636055c09a41b981563af412f815721a905be1ee8e7b00e23b340118259253e54ea096c01d01de3b5409c81331d7e01c476680ab1d7a4034011816f025a06e476c83dd1cf6153476780790f6210543058258837302ac0998ebf01fa008c7089065037105be00e80ef1daa04e40998ebf01fa02ac75e900d01d6008c708816f1cf6070476081bb07ba3b6483282cd04ba0c6c83643dd80e23b3476b90d11ce63b1a0b7c0711d9a02ac75e801d01de3b5409c900d01d6008c17581d302dd0bae0778ed502663afc0f0c0792a9505be028906d0fb21f3c18d8853000e097430588d8803b03bc76a813902663afc0558ebd00a2403400e800f1da21f242358ec1018206ec2a68ecf00f2225c3de91491dad04e600e800f01860334060846b1da103be09c8ec300e23b3400e800f1d9205bc0f080c3019a032c7688ec704820b6476c957d01dd078676480711d9a03ac0558ebd02de454c3f3885320ea04e476181c909ea014480680232132558c0068ec507ba0b7430581b9865a097209cc13903c23b1c0388ecd03723b6430b82eb01563af40e484f5201a03ac077901f21310bae0388ecd01563af407582d71d8a3b24193850522a506e60f08ec701563af40e480711d9a13d480680eb05b606e4166895721310b360998ebf004601dc03c8ec5059a3b3a0f0c0ab1d7a07240388ecd09ea403407580cb03c239ec0e08ec109023b64175815310990bae011807700f23b1476782eb0cb6439a240c0cb01563af40e480711d9a13d480686172a9a0572175c0711d9a02ac75e80eb06963b241939153225646aa0f0c0cb03c10b3632d8185054107860558ebd201a0724893415da36a526c1ee40ef80e23b340558ebd01d6007400780c3019a0304768846b08ce3b540778ece826705b405590ba80e3384403881331d8612f409b413981564412099c0ab1d7a0c9409c40a181563af400782cc80e302ac75e80eb004a05741f784eb00e23b441fb83f91cf605640f080a7013e04cc82b80a083c301c4768815d027202ac75e800f03c23b1c166c0e71d9243e41938ec283c301c476883f91cf602ac75e80cb03a60baa038c0ab1d7a01c40e9c1c71d9101c6012815d07de162476a84ff015601c473d8159019a13ac75e900d01d60bac6d881e11d9d01c6012815d07de162476a84ff1da613ac0558ebd201a03ac0e083f503a63b0476b8ecb037616f403881331db21f9c165886d1d8e12041664589819a00940ae83ef097202ac75e857d0392115c1758e7b07f61442175c02502ba0fbc27580ab1d7a4034075858902660bac426458981564a8a0aec139063602ac75e8023017e09741928ec2827302ac75e8051201a03ac09c845108ea11bc23484771daa3b3c7688ed9039201e406687d9213221b42788ed307e63b2c76b86dd090504e6055858920161f0c3568e7b0d463b0c09c8ec70a9205641f9815d1d95152606594b71dad02861fb83f10141078605584571daa15342a480fe8273008c0078e1102720b6487c88ed12fa078476846a38d5a39ec2c4900b0f861f94828900d047a1a8c763809f02711ab62c487e710da07041fc83f507f63b047688ecb1da616f416684811d8e04e416588828d47403453d8004814305640504005800a019211ec2630ffa0016002823c8b133b240558ebd201a03ac012801d038e4c3c09884eb07de182c0e98e7b02b205441f983f71d823b2c7688ed7214e00c4066813907a63b1c76186e304e2188c86986f91262093c4a643d384d6415483741d383820fec0e98ec0827302ac75e8051201a03ac01283d305b60b6416b8ed91d863b2476281c700ee04e484680cd1da20fdc76b860f0dfa41441fc87e51cf605648c945058fc61bf21e9c0ab1d7a4034075801d001e03043e980c301c639ec7608151037604c483682eba0160004a3a41e188a63b647678623218241ea0b7c0ab05d504e683a909f0272453437e415da3523b5a055c0ab02ba3b6416d8ec705c23b0c1308ec905be3b1488d80ab02ba3b6407c8ebf1d920b7c762835103c203ac1e9880282bb02ac0b78ec705ae0b647648ec51d861624401815d0c160c8437e415d8b12200c055816f1d8e0b647618ec905ae3b142828ecd06420572282c0ab02de3b1c16c8ec301f23afc76482d71d8a0d441af8693017e00941f785050f3a3b5476b87870c1e33422c4c0f91d7e02ac0b78ec71d920b5c762835103c203ac1e9c7eb02e905be05580bf01f600940118e110b123b0c3568ecd02de04dc1f7813d04b505be3568ecd0b123b0c3518e7b04da)))) (q (q (ReplayFast.packedGroup 6 0xa2166c057001e037c87e8ec51d920c84835880310ae413475f854d1d9e117caa78fd68017561c0058ed107f20b320f2c1e5030d0b360058ed101c2032c12f81c11d82015c0078ecd059a0ba476c846d01820b8416f8ec31d8a3b2403b81fb037a4c8422d84611d9e3b542a6912f1d7d0ba6766800b1da209dc9348ec2859b038476b8057001e184c3068ec31db20b84852400b801609dc761400b9dae1b8c12f81c11d82007400782c500163af40e480a31d9a0b24411886d21023b5428581428593032c17640a3858a1154309955710d2422484f915e80170b14065825f1dae070476081bb00163b3422a93ae80170b2412f86ab0016070476081bb058a014c76b86e30196436c76a80a308a63b3c1c381559d9252bc43540a3858a014c3ed400b83823b040dd82c500a6032c76b80790146002c767839d08de0fec76981552aae21a4a08909f09d6452c11f42c983823b042dd8ed5059201e403a91971d9d0b260e08ec10b7a3b4c0dd82c500a63b5c37180cb04be0fec1768ecd224a206a161c0cb03cd073623982c883930704760801d0b7616f40e6416f88aa451a04ec1c11d82115423c83d0800b3b3476182c5019a114492e8ed908e611e47678ed5000a4d54a4e4005803a003c0df81c91d823af40e0809d1cf651f4428885320a21f1c0b78004848b3b1c23e84770df207fc2378ecf00f211d476a84771db21b8c228825904be08d44b29048846b072c76441d3a53e074c769847500b6013c0078ec7046a0fbc2858ebd02b215243e08245018209ae0db8ed6848b033416e82e11d923b1476c81c700ee211211ac0cd004e0e2c1ca839d1d963b3c229823504be4a949f68ec51db21b847c04235872a3b2c018839d1d9e42f43718ed683a70fcc27f8ecb293e00c47678ed7253e3b1c13886e3217901a60b2958101920c6c027801d001e074c76382d920ba25f411a8ed91da25584034845508a6115c7698ecd1d9e3b5431184ff293d08d6073800f08a243e20e9c27f02ca0b8c0f0825f03a507961a591aa83c33b147638ec9046a3b1c76481652b020c6c065801d001e074c12789e513fa0d4475f8187031207943fd87ff105e20840f0834884873b1c123824b04da05940658ec9058e08d414c82a305d2090689d881c846b059418d80cb003a0d2c8d5883f0f82557a0f0c0cb058618d476b41d39d8e09b44d241cd9da606e67fc8ed4836f3b1c13881b70f8620c4058816b0d9e0c6c86541b781864a7c763816b296d05d613182c50196007400787c1213e435411e815902df0c6c0a0413988fa098c065861c826b3af40e390f2826705ac86a409fa19a39ea04ec01d001e026e27581428007032c76380cd1da2003c02f80fd11da3b3404f809d1d7a4a8c00184f51daa443402d82731d86184c19281b70485000e9518ebd01963b1c0668ed1001e017c07e88ed1d9a027c04d809d00063b54886846b00b63b0c1c486132ada55ac1eb4003a5463af40658ec7019a3b44007805f01fa23b4766809f000603bc473805b0c263b0a001c84f10a6402c3e393510006554207ece7b01963b1c0668ed1013e007400782db05b20b5c76c8ec31d8a183c135906b1016214c07e8ecd24be3da40db838d09d63b2c0a183fd02b103f673d80cb1d8e0b64761826b05b63b6430782d71d8a41ac40388891d9203f4096c01d001e15640a140fd9d7a032c76382d91d8609ac16d8ed90c1e0b5c762906b20c61ef4403900b1d92055c2ed800300cd03be00780c3019a3b440658ec704823b6447680c11d9a119c92f83911d9d02ae02e800f01563b64038827c815702ac76783f11d96003c07788ed04f903be76b8ec30c1e0e3c12f80ef1d8a0b5c13e40efa0d6200c42b8fd081573b0c12f8e7b07e23b2c01883f71da63b5c00e800f01563b6430780eb016203bc76382d71d8a3b24835880720c622243de81cd00ca019c760809b013e056486e814303ea3b5427585b10f0e162a077ced704be39ec06591a9250e1f12075c3f11d9600c476b846900ba11f400780c111da030c9378ec700ca3b0436f87c5104240bc76440ab873a017412f8ed707e23b2c73d800f1c2201c476391a90f7a418c05590ef12aa4c2c32d8ec520d6182ca1094ec815739ec76b83f11d96003c02e80711d8e46a43de90630f82032c12f82df1d923b1403b906b21fe182c1938ebd019e3b549468e7b013e0fc4765803104be01943e1883100ba003c2328ed900e209f40078ed700ba097c1fb8ed305c2188c367945306363b040b490ca8143014476a84611d9a0fdc7608e7b02a23b4c2dc89aa80e3039c12040519cf6027c05380a900e2003c02882db221901c602d957680a33b0473d8ec700a2054404f80a708a2003c06080711d863b24055831b070a02842d885c7295a079c76980030ff61f040e640a186363b0473d8051014e11440078e110b5e028427584b524ca3afca9187df0fca1fac421882102ea44e41a58ec504120a8c1369130815739ec0a8958c814311442a68ecf08b63b3431184a30da901c604f80a70152449a028c2e11d864d24764401d80e23b340998ebf003a118422d954b1da9007600e8ec301de3b540388ecd00a2033406581391da23b1c05f80a105b60b5c76c8ec50c2e1bf499d80ea80a302ac75e81d31d9201c476680ab1d7a0074761832701fa04b476c82cd26aa) (q (ReplayFast.packedGroup 6 0x7400781ff019e442c76680ef1daa074c30583e904aa052475e81c70d4d03be0028e7b009e00740e59059112e00ac43281f8819f001473d826d000503360e98ed48193027400180051cf609b41708ed90b1a0b041708ed905ba3b1476480cd0196001473d80c9019e206caa940cf80ee032c0028e7b009e20344238855112e1aa40e581c307023b5475f82870a9a004c7e88ece81930b8476c82dd1d8a001473d80cb08c63b341f880c91dad03360028e7b0196191c3258ecf185a3b2c01880650f8a20842c6955281933b2c8d487c51042554a04ec003000a39ec04e8ecd04da032204ec09d1da2016c007910e81930274768805b1dae000c06580051cf6003c060846d1db24a1ca9e409d80b6000c06582e3000a39ec027800f1dae1b8c0608451013a09147668e731db211e42398ed51d9e08d403c90e31d91027676b809d07ce3b3204ec60b08a2001473d80030dc6003c7398ed908f211cc76a8ecf210642244349557210216c40fa8ec080073b1c0018ed680c755fc76040038006182c04e8003001e183c3098ed91d9a0b6c88340038006016c02c832f0006016c0028e7b1d86016475e8157064a243a001c0051cf609cc0318ed9000a39ec00780cd01923b0c31582d3000643f40608ec501fa41ac764880720c622243de90d5025a3af40ac81c7064e437c1e940c9819a003c87c845107ce3b340678ed108ce11aca5d8ecf1daa232c0028e7b00f20b640078e11049e08d43d780c90c89033e0028e7b003a38440ff92631d9605bc01888530f8e14ba066c09d00c63b640028e7b001e0b4c00190fd01823b1407e906b1d92201c83188890f7a033476684630f5903360028e7b21aa0194018812d1d960fcc0ac400385a6001473d800f017e114400187ad1d9a23b423a846f1da23b5476782352a91000e0028e7b003a003c00180ef10a241448ad814080c7003c16d80630181027694f8ec280c7003c0388ed1000a39ec2398ecf08ee3b3484188530f8e422403c84791daa114406692911d86018cab0806480c7001473d801d1c225572006cecb001707fc9314005801e015c0318ed9001600340028ec705b60b2435c80c0800b0034005860b019e3b340318ed91dae015c00e800f000a3b4423683ff01823b2c17082df071a3b0c7628ec9080609948358ed31016203c4298ebd01360f62002c00d0016182c0678ecd00c63b6476b8057001e1154371800505c20304239809d1d9e21a41c89504801b3b5c06f8ec704de3b5c06f8ec701c23b4437180cf1d9a11540e08ec1001a3af40e481552aad003600580e11da2037c76380c30c16033c7668ed703823b041ea81bb08aa01540e68849112e00341eb41cd8dc6425a005c0cf1d9a3b5c0e08ec103f63b0c309800b016202cc06180df01c20e247638ed101460b1422a81c91dce5272005c0cf1d9a3b5c0fd8ec30c26018c76c81c11d82015c007800b000a3b1c03882db039a3b440608ecf08aa11e41c88ed507ae3fec84040059d86033c0318ed91dae015c00782650596030423680051da10b2e76b8265019e3b3430980631db2070476082df1d8a3b248359011205d002e0678ecd1dae07ec761861300161b641648ec704ca2c62164c0631db2002c16d830483f7018c76c82e10a81033e0318ed905963b1c06780e11da20704ab98ec083f300a41ca839d05923b2a067c0631db20b2c76384771dae07047608057001e030416082e105be3b0c7628ec904ca07ec067860b047e427c40e902f0dc6461a067c1c11d82018c76c8ec9037a0b7c762807705963b1c76b82e11d86099402982c101960fe476886e3205e207440d909f112e43fc2298457064e3b3c76a8ebd073a033a031c00b1dae015c00e80630c16183c3068ec31d9a4a9476283f91da2033422c86dd007a07fc014838b072a0e747658f811d9d018e0318ed103f23b342318ed700160ffc765838d07ae214482882cd1d86038402b800f24d23b1c1678ec504d241aa167d0fd05ae0acc2488300859b0b344b081f91d9a118c00580631da20ffc765838d07ae214c02a81c11d824a9476282cf2b021f64065929f1d8d0b360fc869300ae0074315803d03fe424c014406380c63b4c0fc8ecd1dae39cc76386dd019a070476084011d9605bc2c390891daa21a424382c880c70b344b081f91d9a3b5c36e80cd08c601540e08ec126da21a4436908907ae0f6c1c884ef1d9e3b54aa1847100c61f62166c1f91d9a3b5c7398ec701be1b7406684630d260704760800f0c5643e41668ecb08023b4c9b6886921120f5c1ed839109de4c8c76742cd83f23b34349862b1dae003c7398ec701be43e436e80cd03823b040b7858721123b5443484710593120c76741f983f20f9c0fc8ed708d23b4436e81c11d8211d476a85bb0592372c1fd85d485931a4c0fc84691da2070476084751daa16ec68782b50f5253c20fcced703f226a40fc800f01be43e4a9c8ec283f3003c0fc8ec305923b1c06f90f8859307047608ec9037a0fe476884591dae1b7c171869300163b4437c8931125e41220fcced700c6070476082c91daa06fc76482cd1d8e032c36f81f9205d0b361648ed503823b040df846500c6015c00780df21fa3b149a280cd230d0b260e08ec12b023b5c03182cd1d8e032c36f82c903f3014c02b801d103a206c84f91b3047e3b3c0fc839d007a) (ReplayFast.packedGroup 6 0x34000402b8002029c0038ebd0006030c0028e7b01ce3b4400ec01d2aed002600080a7000e3af400180c3016602c40028e7b06360024761802b01c63b040a88171101100ae000831b00123b0c01584571daa11f40078ecd014e001c75e8003018602b40028e7b1d8e03a413190a7101213fc0ac402b800e3af400180051cf63b4493780e71d822384763401d801e3b340028e7b08ae116476a8ed90c46074a004c00f1d9a000c0028e7b001a002413a824f003a3b049378457019900760028e7b04860782009c003018649f2004c0030162003c7668ed7001a07fc00380051cf609640048ec70c463b6422c86df21be3b440ac84a3135d003e0038ebd0006001422a846308c23b449378ed900a23b52006c1ff000602c40028e7b04be09640048ec704e23b5a004c0030162003c073897d1da23b6422a86231d9900060038ebd0006030c0028e7b1d92071c0008ec701c63b040a880091d8629ec776400980023b1c00688ca800300340028e7b0002098c02c81ff1d85000600180c3000a39ec02780071d7a3b240e38001211a427c44b87bd00123b0c193823c801300340038ebd1d92071c0028e7b009e000c0618001112e1ef40048ecb002600ac0ff8003016202b40028e7b003a0974305802928260e547678ecd21423b5a009c0071d7a3b240e380051cf6013c00180c3000241fa004c0051cf600c40094001801a3b240038ebd000602b40028e7b003a01dc03c800100123b14767820129163b2c02c80130f7a1f740ab85da80b3000c05880051cf6097c13182571d85004e00180c3000a39ec00e800f019201849378062801b3b240068ec300260164765801d00ee3b1410280791d9e000c056948a80b3004c00480010636001c75e81c70006030c0028e7b00b23b1c0718ec102a24a848644059802601d475f80090636001c75e81c70006001473d801d001e01649378ec102a204c485a87e50312210c0f240598636001c75e80051cf601643ee8157026101660028e7b0f7a09b406440138636001c75e81c70006030c0028e7b009e225c84687f920ea004c0038ebd038e000c06180051cf6013c00e800f1da249bc0738ec11d8e435c2248ebf2ad2297a009c0071d7a071c0028e7b0636004c83e8ec68027000c0028e7b000e3af418d80e3253e3b0412788fa801b001c11b8328800f001c1958012800f0174009831b001a20f4001800701c63b0407380051c224a7cac08ec900b20d2c1c182d51db2188c832806989fa102a02cc0051cf6000c00380e31d82004c764806925063b12009c00f003a0502006c003000e039c76880e31d8201740068ed30a023b542dd87f90186001473d81652b02079a006c003000a39ec00380131d861ef40718ec1018602b400e8e1102ce431c00640138f7a001473d82670006001c0718ec10186001473d816521a9001e02e80071d9a142c76a85031da6001473d8ec7013a3b0c0ba87fb10d2004c76884570b6e104a009c05d000e3b342858ed50a063b4c76380051cf6000c0728ec102ce06fc2dc82c2800f3b1c04e8ec3058a001473d826300ba13ac00387bd1092418c9aa823f00260f62003c01d001e05040028e7b1d8e0274761826300ba13ac00180c30636001c76a850100b1001e16280051cf6098c0018461013e06fc760926f0a5e08f400391791015027e00180c3019d0276763805d09d6000c06180051cf6013c00e8ec9058e09b404f8ecd013a1ef4aaf955502ca3b547608461046a49bc8aa80010a5d027604f8ecd000a39ec763801d04da3b24163805d09d6000c061804f10923b5c04e81b71da63fe476a8461046a4e3a04ec00f003a050402e84eb000a39ec305824f013a06e4abd409f800a39ec02e80031c22140c2848ed3026e09aa04ec46110920f6a04dc5210a4e33ba001c0ef0005017600e800f028501660998ed2800703f4762809f00b23b3402e8003013a3b0c16280051cf6098c065804f001e026c84680791d9e11bc06082df1db204b43059054825b0274761865912c103f604f8003013a3b0c16280051cf6032c0278077211a026e0028e7b00060274761826301363b443e080c91d96016476683f302e90326018852e8137027c02c8ecd00ba000c04e8ec3058a001473d80cb009e003c23480c91dae030416f8ec500ee03bc84687c1013503be02c8ecd1d92072c0e18ed52a8a3afa064ced900b23b34001809d1d86001473d826301960fdc0ba8ed7103a49f204fc003013a3b0c16280051cf6098c065809f019204d476440c980b23b340648ed508ae1f42064c0591d9a13fc3e880051cf6029c02c8ecd0006027476184531d9e04e4a4f409f80b23b3402e80051cf6000c04e8ec304c60074007814102860c6c2858ed508ae119422e8ed11db23b3c76b907705be3b1487f90630f7a026e8d4958e80b3007400780c9014e027c04d805881930274761935500060b140028e7b04c6032c3d64059813e0164077845b01923b3a077c003013a3b0c16280051cf6098c06580cfa6aa0572064c0c91da2003c83b8003013a3b0c16280051cf6098c0658f0b1db23b5c16f86131d8a41ac405906310a61ef41ec80070ff9027e001809d1d86001404f40c98006027476182c5000a39ec13180cb08aa4d543d6409d813a0b8476c800301923b44370845905ba3b1403b8ec90582016c06580051cf6))) (q (ReplayFast.packedGroup 6 0x1872408c6c1234d203e01485f725fd20363bb877f0dfd166e2cd89b2820b20ac52d8acb020a303a405cc5306762c82404c6c5234d200e4018a8a900f082c10c802890072ab41be8a7e8fff031495f47fd895a48f23fdcddd03da175a3fcc52d13c91fce71c8be48fdb1b8c36e8f668fd71cac3968be0830f409c0c347e79212159472d47e59bae14a46d0447583e2195423a866b0fca27ea23ac12317d611d44cd8f148fcb048c4cb8f1503be2a8a3f1cc1714d11f7e3ed86710f591f6e58e8bed067e28023ebd19b06591f563bb87ce8cab195468847d38b1e0ada3e8c4b50b464e048cd85108f9f168c3cc47c99a3a19ac69547c58f8a28f43358a488f8f023c08f47c58ce219a451d47c1941619c450747b588ea34423d8d30b0aa10b1e26a8879058d1ebe2f494208f5b2f9c4fd833f162d1e76280919b24711e167958d208e372f9c60a8d1e8dfb52cc2ab43d98e7a1cdc63943d58ad60f521a0c67707b1099639f83408147099405146d18e82395235fc41b29f90aae33782aa8d6b19c480c46ad83a243722a4c0230a911aae34591e28d5314e4917445b88b639fa096c7a102591a9e15c90308d470a8c84d400d81ce003232dc68722ed196602d947e8c8f14cc90546458f0a4e82286c74b0a190be62b582f88c3b19fc8b44617895a532a041c6790105176e02b945c8b8b4cdc9f545bd8e561c6a2d0c4b50b4116e681c93da8b6f19f49fc40b58cd602d22c6d335277d162e33592008b1319dc45c443d8ac210f22c3c677179d15663938ace8a93005ca0245458ac64a5a297c0172279143e2b694088a1b1cdc6dc450b8ada3902282c7a11cc513fe2d4879889fb197433184772749121e023903489071ae41f39372890315cc34584931f090ade3d482b688eb27fc0ef8aa688d7157c1d68527242511a62af85c488cf178402c862f17b203aa232c57f28b511863449180834315ec2ab81a1269d0ee634583c707724ccc39085ed298624fc71a445f8dee1bd446583f10c55117634294e088b31cc496744578e7218c433c882c88a7169c8ba445189461126206914f08151056254893d06590c761bc831c826f19cc09b4413a8c626221f5c72b25590f762b9913487b711e436943d98ac624ca066c72b01990f5e08392ae87ab48ac61682f885970b2c91e43d382da4c5a099c73302650f461d684ab020e1fca1c8c4af172e455a1c7c31702450e367e68358871717fc41482c687130e246f9869f1bf10e2634b86991be10e1e6fb8dff0d2a37f21c2c56d0d16106c1db844c869709dca4143498cd627221a0c5e50d3e186a193c41f0eea1dcc33186610e421e4c2a843018b521e72176c5a108460304175c5a51c250ac61b6807d0ace3f9415842a18bde17cc15042e9893e14fa16ec3bd2665010620f94d9097a0484024804125e50b566bd852b145d0b4e331865d05be1b52167d4e30dfd0b362bb84e08597174c28785d68593144c079916e858f0c2c1b18314858b15841a042c38352113a160c5a3096a47ca143c5b7131109c633c889b104a2b742ff426d809e1c84a49426b8e5a1574294810904d61cb42ae8109104d09ae38c92ac80b3146c02c4263902e4562122c3450c7e0cec4ec424389421772120c501296108fe0828109153908f606585f92046006408f4239895e107ca6c84e6846f1444286813d24ed08d652e836515150816395854483f73ad42178eb283f33b7c7a240c7818e00b48d6908283cf0064011812083cb02c472341e1822e044497041d3886e10cc7d541cd8ec208e20e4c6972245071e02380430365070e14180748383235c38785fc83770eb48e741b981ee30aa0dbc64f10720d4a0bac7b525b505c69b290ce82df1ea491441678b2a384a0aec68124a105660138299053e0b7c9ac41558c1a13da0a8c527105905262fb804e8273008c00b822e826f11fc37241358d0e1ea47f041338f5248fa098c66b23a504b6358879681f303e419641038f420bcc35f40fda8ae08848ee40ef8d6a4582075c3ad263503a61968223027a00a2071c70b0e0e159495640cf8be20fac31240cd8aca041c95640cb804a006c08f40c98192041c0848a7681932b1c0828c0a814f4d4c053852b0a5a35c2061ca3329d102ae2389284814f4d4c0538dac8153124c0fb40a7a6a614a46bc40a5814a28dc510851b145902960528a25142d029629381028143385470c8a72813f016c005409d9d263a3a03cc3a929f501de39a945480eb19a471d406387763c12030c283061a0df41b2835280bb147402cc4ab075a158c266405187fe404c37f404f883e45b2018cad90aca15846c2402b8eea1dcc00ec44522061132009c68f27bd00464e78a0506fa2792007c7751aa1003616d86ef0605002634780078ada113a002c6cd0daa11cc33140038d02469a000c0071d7a20cc00090671d92000c0738ed1001e3b0c00680071d7a001473d80091d82054400080a9014a030c16a88671db201843de80112671003e9ae8000801b001445540098002000c07190668003001c75e80030186001473d8001014e0034004801d24dd00360158ec7000a39ec131800d1d85002600080050056000c0748ec1001e3b340038ebd016239ec00480ab094203ac0508ed88013001c75e80051cf605440158ec7001200040078ecd0006030c0ff926b1dae3b641208012801b) (q (ReplayFast.packedGroup 6 0x331275ec0f303153ae668e8641162e347431a8eb79232346275ac09f080d3acea7c856515a13aae25b8db89d4f2374458904f03913a7e10e8e9586b649ec749c0f502413a3e20e802a9d0b0ea408094c287af14ac1eb4e838d0e4272165c4ad0ae20b2a3fec5310ff90b2e964853105953a061b68a6a8a23163c2884e7f8f5212642b985dc9cf70d945354e73884a1972731c0910af606c272dc687125102d614180b486ab0df47ea8835119a15f41aa816d26cd395614181c88d8b1eac49446c38d861b14060446f8d864c6423791a6814301f40504e4d8d621bd2724cf090f2d391e44c88af224513fe3d184ff0b261fea720c319043a08343c08acf09c523be2b887a3095e486ca48859311dd38ee4e58bc6986f30dc3cb4e398bbe22aa17ad3b70df90bbe17782f5018138d60e78146886f02cc05e81ec83f707e40ab81fb1d0a10ac21b8e829c533aec0ab8f4a9c231b1c70841afa83606ba70cd415035d385612380289c23374460b80c101b6468a279c07d1ddd015e02b84f29be7015c9d348ab80ae22aa2a0c0570a81029e02b80a6901f015c407448780ae121a415c0571055201e02b880689fb015c27e42ed80ae0bb2167c057059d0ee602b83b89b23015c6c8426380ae098a055c057015503a602b80e88373015c0dc4dd180ae4c226e5c05725c136e602b92e283c3015c0f0423780ae08da0bac05702e903be02b80ee9b67015c9314db180ae522a038c05700e11bee02b86fa9b5b015ca7a4d8580ae477206ac05701a935ee02b8f128ef7015c3bd4d7980ae475a6b8c057289d03f602b80fc9ab7015ca1f45a180ae16826a8c0572825334602b93fa98e7015c8764c6b80ae4f82245c0570915317e02b90ee987b015c9b14c2d80ae4b9a615c057233d0bc602b82f0982f015c8ea4bcf80ae46f259ec05722a12c2602b900095bb015c7fa40c180ae030256cc0571fb100a602b8028959f015c7e749338e6a24ca55dc5f520552abe1ad8a7ba8360cb253bc293064d29ce255851d202d29be39a83772451299e8c5855494bf18ec3b683ad14b61c243858a67271902de2b183ad016e1c243858a672635296e1a08e28949314ac0664a3b8ce25232519c69300e520463608c871021249602b94930306107c33e901b093a249407782950cc128b623c912885cb015c2a082e500512896391881780ae205a507c057258927562b691409397015c10692c50bea22aa4e4c12f1c990e8e3418782851f0a3c2bd809102f60e641d1919882f7015c0bd49b38d0e07da166c3b5059926be02b811727ed26ae3d48aae9353094c313499d81e6050a0fdc1fb1d01266e74a81651e5925f60ab81531d3d25a63838711255d259625583ea92b3256430249618d0e214a27cc4ab09f1251e08d94c2926b15a40b7492d8ad64842489c097035511ae1d4922a860b1e8c3cb40b78cee11aa056c565128d016e33b85e128d5015e182892d122602dc056805b00ae5432496d32f28f224d2182c913016e02b402d8057125a0c1475040778d1201da4a4c32306423cd2489c913265e2522489c961067a244a425c84b1f05258691d896892af19a434a86e4929b057439091f2928f1474995493f8bc218bc2fe493d895e485a499c36f026924c62b89514925f1ca453742098cba198c16f8208924b1234874490f8d160f1c2bb934a92130f0429d87570ee61dd491948fb8aca041c59e48f79f863ebc3258f8a91d348949cd48e78e761cdc68548e18c7a2c7a46cc7290e56363a1ecc73b07b122f6344910886971d2c31d834a915b14e42b884e889e73f3c27340a7a056251a052c0a7014913c627984f509e23e8a279cfa509e63eea231cc451a120cec589405580aa118c84548ab8e46150625e84bb005108c66248d1f06762c5a115ca5114fe0cec555400b915a00f413b906101621504005952103fe015c11588bd01e622ac9388028845700f411885e7045507e676f81f91dc210dc7a448bdaab60c643bf92f091731a3c054485795fe2c1c1be8b2086973474698863f1639002e1a5827703fe00f400594a304b1002e12a800b04ee00f40ff94350766215a005c277007a548402b88ad01e6002a456c32d069522ae07990790285225e2ee81d10ba5223640482d29113127c20248838efe1dcc3338359245a1e5a43cca0106862fb2436c75d0ec23372435cdc31b6615fc6f5486990d23aac3708eb890d31b7436f8ea690cf055c0a78e8c90cb3c0c0b08e9090b725dc6e848598a3a410a42bc05b0052096425e8e5090ab1ddc8f386f701ce42e2429c73322c921465e591c100e9213e00a82f8909b3f1c7c7864b1f89212e1928f409093015c01d94da908f06042d29238807f00fc1e64511896a1442422ce490aca158c55d4843975a2eec5df8285176521062fa84250cc920fe064899d0216272a41ec83d107e278428e89d4907f147c2958c70907b274c62f852518d520e625784bd024120ce6fb8dff0c5e37b2418cda50a52376a417c5690b2215521c4c3af0a1d0e1e1c4838688b7116c474947c88971ea42b984990dfe112c06c8826905712c425992c49053158c1d6892501d5209e22590e1088920964128d5b0cf62eb2412c6790cee2e32411c6790cee2db2410c88f0b7d207e2c9937c8007107c00147c789661f1a11cc3bb0471207639491da8dd311fc374481b877a) (ReplayFast.packedGroup 6 0x2ddc55282350cf20b127c2c9fd0a5a1c9c2999163095a339c33b855f06862fa410b8c2916ee07c4552807d03be3deea448eef08fa11bc04c450f8c6200540618d290a1e1d743188f0b002a1c9c4fe8c971a0633d41a1855d09562fa410b8b770cf20d944b6815f2559143e3ae86311e1600541a589fd192e33d42ae8f7b154a0d0c5f4821724b22ddc0808b3d0cf20d9410283a9075a339c24a86870a1d3dee2ae875d0c623c2c00a872703be0d0c083836717d2085c5bb867925ae1dbc102857d0fee0eb40ca8ce702da4a3a7b4c5690f053d9e34482f10dfd3c2e00a8f0b1a3218e458b4235846a0d9c1b68b629e6b009c00d822e9e1718c431f8b189ddb159c69c4bcf93561df424f85350ba6225c2cb8bce998b1d846624471a6ce11c45684edf8ac635f2175c4b505d50ff627183fd09cd2b46257856b14af1bf407a855693531e0415a498b815e463a32cc67d0d5e1bd21f8c3fd2435005600a83f107ed187e3b4860313010fc678980150be617c4766834b07e20cac30f91e706310fc600a83f107ef1ccc257872287e30fc430f832a87e33c4c00a865904a60fc41fb83fd0c4a1c842f88ecd0ef71dec27343f186960054789865904a624641f88625122f17c479a890b9d9a1dee3c0831887e3196412a833104a60f8c1f886211d9a190c2748223217e3c1232cc6270c561c842f985f11d9a19623b8ca570c7e2b42237c3c308de103232cc91707e21392321c7330a032b3c391403b8786103401d84e888df00ec27243318922128c060408ba39223f2035c46f0df1005648c834b0e960cc400a806b09221ae41f38edf0c4a190c29f8501065901ae198874b011614fc32c825304aa24641a587710c864f5c39a806a8ee3196412a80150696128c06081d70659022e48c808b0ef65032045c771002a022c19647718cb209541a584a3018204fc1964659802a0cc41a58659207e4ef42d7465986960fa431586290d76169406084a3065e022e1f4813d0a02242c6e54015866224641a5874b002a14fc04584910d720f9c76f86430c49022e198874b002a14fc1a5891901163c4c39a832b04aa094c321806b80d6547c48588aa80d70d2c48c91e70df218941f1806b0e6a088c01493cf063101ae17e822f0e6a006400b806b1b661032321c6210c3e102c48586430df1022e48c834b09463c4c39a87710bde4f1c35784110cb226a404588ab04463faa3b8cf130696128c24a83310e96005429f89191dda0cac12a825301823c2ca8f87710e6a0cb4455941b0e46006c7ee898b2a661e042aa4f0b8c4a25541f1873506961c8c129825512323f7c19680fb0052155411182fd1e093bb6789834b09461254198874b002a14fc48c85f30be20cac310861f0ee2372c1118f15063226bca9948558efe50b23b8c0172242418420440d7935e035a045c67d239a060c42a835a802b0d2c198891907d224ec00a8771017e02cc24894450d723b7c9e691e70df217cc2f88bc91e16372ca0c93570dea03a43ba879d011649b275ad137080d1dc6195834b1e261dc430f877b8e6a50823b8c73507d2094c12a893b019e189401487211ef60304251806b1d6911be3b89064802b0fa43bd8491288a1ae4237847b0df217cc2f8801501d250623bdc3e91276503439a836f24e23bb412980290ef641947ee95329ddb0fa449d862b0c521aec3908dcb1ef60304251806b1dd91dee12a83e90c4a1c842f78f7b0182128c8f386f905e22f1a198c34b0ef63d9c789873506620cac30f85951ed1160e33c8eca86633c4c39a834b1ece1aec35c849f0f523744198861f0b060ad43c08f848b070d2c48c877b1ece3c4c2c183311f1e1ea435c86bb093e374439a86af0b9a419403b90291d0612ec25e8427290a15527c7c61f0f521ae435d849f1ba21cd41b78f8586323e069e795329857006c6154331869624643bd8f671e261ea435c86bb093e374419882b50f02250618c89412a650cc61989087277222f409c46f38662506c9c345838d761ae424f85830baa3e04379951f06613e0624f85830816242c8304f678696127c48c89ab23ce1a247898f6723ee0c627b4d54706593d9e1a589ab093e24643bd91e70df21a2485f8f13065e050c07983189e93506c1974f45964218fc690477b893e0fa429a840b080a1dec4858e7f007e44847554f358e4217c476684e29e671a1c2254bcf8f522f3c06090f50df13b3608e8ecc9e57021c0604f21865629ec7994f158efe2152789c91928193c2e39086210a2d38163d486871c093c264d792589bbb532427145838f524ddc25285831bb939fe3d4868709320adc1678e7e9e0b1df43ba86f69ddb012c2034ee785ee22f216ac2d50a3a14945114ee18aea305c3f04edf8d720f9c3154ed9881e0be25cbc4af172d11be33e846e9daf18c46924ebf849e431475f832e9dab445c1954eb98b2203021a5ceb90c6218ec1a58d249da719e44b64e7ba93e101a1a5c919069536ae3b08e7a86970d2c75c4a359da636ac2928a349da714b42908a2a9da30fa4960877904924cf4014806d00961022486c58f12193b3e33d82b09d9b04540144ecb89560332764c17d21752e5e3998b9721b13b1e2af855d1a7138fe3398e3e8d4b1a94875408584fe0212762cdcb11553b0e3ae92a89bcf1d743af8de69d83346c91b8d209d7f04f45074cc58ebe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36146d993328a170d14528449d9b0a03cc18c832b27da3c52246cadd0bd631ca219c13d06590e0628585ae8207127424680c0802b040c40f80148697408c9e741978b3e1e620cace050d0e19b42254015832a00541c08196802b065400a8197185218c4162c9fd06862fa20cbc19502063c2c00a834b0ae21ea424f89310a72225c21b8d91093e24c488486f903ca542a0cac34b02061ea478580151dce06540cb8575058a1e6c21947d78d6603bc2ca8dd088671d2c3938d211a3233cc5ba93ab19ca34043ae85630cf612ac717925906ee29bc0808a731a364ab44598c1f08651e6e1a58103032e065471785c58d0e1ea44944197832a0d2c0818f0b1dce00540cb85c50e9634846798aa316ea4eac4fd8ce51a021d741b6867b1d9517163438155083e112a0cbc1950696040c7858ee70a6a39fc0cb43d3a64e35c42e941978e4e34846798aa316ea27ec672875d0aca041c1b6867b00fa1dbc3fb83d3032d06562e2834b002a040c0ca82c50aea18c43d48cf513fa339c6818343075a01745f4887514de227c93a8d228b8b0d2c08186870f5200540ca863113fa0d0c4948be8858b15d424f87a91c4d0b0e2558978855f158c55a41958c620d2c0818f0b1dce00546948cf5154a2ddc3ae867906da0654681851d1d9627f20cac0150c620d2c0818f0b1dce2ddc1b686790aca14d473f89fd19ce14ac08383ad040905563d48e050d0e12643cd844a8207040c6868015020618c46874103858a0d2c0aa812d002a040c614871d055e38bc3d084610c62065469187a108c215e43938be916ee325c681836306161cec2e2855f19ce12bc24a86870776258416184e68b8b178c3af92e501050abe3d08461185215e439984ad0a66377486c423980161022081c239058a0d2c0aa812d0f423c2c00a8d1919e6346c39c85270aba1d7c2f285c502061c746808c9509560abc1b1836517ce085c5ba42af8e4e23ac1f588bf020249645f3410386963c2c0aa87a1025a346c2e2855d0a4e005468c82c5020633944fd82af06862f9c10b86fb8e3a1b665ba843386ca3252157c75f0e4e1dbc7178819042e1c7492c8b75192a04041418205055e10cc48e4239858a0d2c0aa812d1e160054318823919ea348c681855d0db2339c02c8c1b10e91b66691875f0f422f4c34394eb0d2624a438e8b77184a1a8c09845898aba157c69d423986963c2c16281550b560054318812d020654ac6c88cf51a46339c2ae858904722fa410b871d0d4b2ddc1b28c9684731e841b48b770d123d9c9768238887f527c21f466d8d264c12162c2c50d4a05541a58f0b025a30545f382172a6e1b6437d42c58d4a34343528aa30696055409686a529f21e847858cf31a36149c3af82c51a0212ac2e2810b17ce085ca9b8235019a27ea085c36b02160faa2e2c66d10c253ac67242c58d4a0d2c0aa812d1e160054a9585ab1b220b144fd83430b8a2f9a081c68702061e84a9585ab1b22030424e86fe8d4b00543188d0f0d4a0552382c52d0a4228a237dc56b07ee1f5c5c846d98f4212545e986870aee0eec8a1844f0d7a24b48518d908d4b18c41a587a11e16005439389fd154a14b40ef834317d2085ca9b8b77046a325c33c876124e615f43cc45c58e6a143e0f19532858b1dfc40681030473128c37d41e3a046250a0cac6790cd62eba0aac2c51a1a0b1469081e302aa0b14785838113f614b40f88aa30ac2077c11c8d010afe40ec7178891042e49ec3f8938716ea04040b6836d032908e6551853322c6339460a8be7042e2dd410e807d01323bba0f1c155058a3c2c4fd8c9503c6340411c8381982a30a45f342398a5a32543ae8f0b0e4e2a8c2b083670686077c5f3896d042e21845ba8d1b0cf615ac11c8ce483c7078c2bc91ff023638ba0f1d16319ca157c29984ad13f614b439381f115460d0c0ef8be7042e2dd433d807d1ef505561628d0d058a348416287051ae6143c3ae8f0b002a0d2c36c874b0e4e27ec4af895b19e634041a1855d0afe12ac5f3821702aa2dd464a836511f62a8c1bb9259202e040444988ff11ae490c2e085bf0b8a19ec1c0837f03c61a9247dc8fb205a40ea0aac4ab0afe157439c927b06de0404539924b11fe21bc368887b02a91c1638282c51e1630545f3836f043a08345a8871d2a652d460128dac8e0b0b14a9682c51a1a143c1628d211e161c9c4fd8c9519e60d0c2ae8be70e0a496408b8111042e2dd41b287350eba50844e585df1a36218434f92b48e0b325410b8b7506ca33cc2ae89fb0eba2a8c0ef84b50e0a15f496b88610cf6346c6728925865a466ca494705865a04f48cd8b512a65143e16280151a310b1600a86311a5218c400a82c51a1d13ce1d88c6a858b1d743188f0b002a1c9c4fe852d058a33d42798d030afe0d0c5f4821718522ddc552867903be0db493944f3802a18c44fe852d1e1614cc8b18ce706862fa410b8c29043a2ddc0f88aa50132077c27942c5802a18c44fe852d058a15742878d030afe0d0c5f4836f14e6224c81d93431549143e3188f0b002a0d2c1a18be90e6a49ec10b821d041a04045bb81b9014e19e42ef850f0e0a2f64301450f87520eb467384950d0e15b422289250c910b1631880151a1e18c400a850f058a34a27c2c67929e50b163ae86311e16005439389fd192e14b47c28d030afe0d0c5f482171852) (ReplayFast.packedGroup 6 0x1a3c4294c1b989e0cf45004c158afa213a5ecc33d15fd2ec60038a8e975f07542d74b7796ea346c0308c9496b30db45ba4b51820e00025a1c7310d160f7259ccb7b06ca326a085c56502152ae62b2856315712cae10a843b0bce1cc439184b91b65133638884cc96470db45774afba7de1e2a38fc5650e3d29be3d48e82931b372c313428b800e0a2a1f6c6b907da18aa0d5cbe50abe2f7a00ac1ff04b1001e0d58007043e00523d8c7610ebe2d9a2eac593060a15a42a091b70aa110de21b85d481bf1c842c987b10609001e537800701be263257cc13b065916760598302894b1e8c0cb92ed0b3a12940604ab585b609f21dbc3b72a0129be0d58015093b093c2f3873128024b0432141ab893a06aa3cdd3cf02411af61b18b068357001c0d544858a3210220dac0fb065901a602180470369001e0348007090a0052281c9a50c7227f2242d50f0e6251a435e91c725da1e843cc832d0a06075c9818331090a1172281c7310c0e1c8c19680fb0797027c1954069802a01a43cd83cb0a06087c4c6479b802a1fc41e5c503002a29bc3cd83cb12c310cc246418f92c2063a1e5cc27079529ce3b0875f193129be00a874b0bce31cc9eb4a55827a03f2284c0c30c6a243a281ca5500d2037e1a189fd0c6a2802034c007002a1e84a9585ab25da0304198845d01be140c1e2832d0e6204f46c287230a1201a2281c40d080e140c1964a55802a179c3bc8da8894b364425292209453168c8ce49c78782271a270cacf09c1271e8fd84b1134f12cc321495f8abe424436842dd8782003a003c01505ba087c4af80070c6a269c5f44007802a0b7410f800717da257e1a1895f134e18d44fe454d8442083c2f4854c934f246416e499991fe14d44aa85118d1603f409e851092ab46444aa890c931b2fb431a8be892c319a433a8bae8b1316246a585631afd257e0038c349237246c6c1855f1a7d246e2ae8d4e921f539c6c1852d143d23fe398861d1236083c6d947f18bce1de2321c221041e00a22eccc230afa52d216ec007093a06ae0d582dc893b0054a068229042a12722a6c731115513f6591856714a913962b18a5287972be431a8afa87730c643c0805685bb0b7458e42fdaa02243c13bc32d01e6050c05d827685bb18d458c42bf8ebe2d0a0d5c6410c7234920c7cdef0cde2ec207fc0b1017e129a04dc5e70796190a003c01501360894003809b1dce503204dc015000e1a1404d910904ea0caa06cccb517c1026e00a8685000e1cc4a06809b06ee481204dc0150d0a026c00389ab22121ea424f810f05fa4fcc2f480df217e503463984fd0a3218741d994ed05ba1a4c91885690a1a18741d486850f52043c94f82fd01be036481485d908b215f41b7838f281615343f8818f035603fc2b2951b0ace0ee20d5cd290c722c8207fc78911fa21c407f8e7d02c209cc4d240ff967213541348613165902b629a8e60815704ec1974007802a1a1407f820f01fa005c00383c1159e02ac08994c281570054003868501fe0f0407e8bb9004a0cb409e80ad01560caa056c007002a1a1407f80fd002e083c56783c1065a087c15f84e50276100c9038330815709d400586f929da101a007c56b1841001e00a80ff043602b400a80ff11fe1a1407e8025002e1d2c003895f0a7e02aca0d80f3027625840078039231206aa4b0c4a3243e4f02055c74b12be23fc07f80150d0a083c07e8025015a005c4c6817b01550b1e07786f881571a1407e80250a7e2584a05949f1d92502c052853f0d0a083c07e80251e1204040559447081502ae1d484a307fe481c70480ab013a44744e189f513f21574163400f8892102c05993cd29da003a4c6c0150d0a03fc07e80250e96001c2a480ac92371cc42f48942801f534404b800e83171a144ad40ad81fe005410d874f002a03fc10f874b12be23fc00a868501fe03f4003874b0a7e005c04c81f1004a02b447d87e2815b248c091874b0a7e07c455893dd0fc654bc3ae818b02da25841d4891b17c202b433d8b46815b1c9c46b8873040a02b408389c692370d0c48d4961a88e45124afc0150d0a03fc4adc43301f9247666f867b16dd23fe00a868501fe03f42f6c017041e127639885e7115503fe00a809b01fe51b42f6940d0452089424e44fd8892102c059842309f90b5e95293ed0cbd03fe00a940d0d0a08a410a866d004a334407f429b85360b5c70640ffa81a005411282290e96001c04c809b03e21e6c29f8685042a19b407f87f1065a23eea0d8ebc8fe3142c4c6863913311e6e00a8685281a08a410a84330cd9127624e832c8cdb30b46c286088bb700942a443b98c722c8a07fc0c30c720ee407f852d134d0ee629392d084ef17b412c832a81ff35fc31c8b2a8137005439885e70d0a4bc41e2940d042a22aa01acca90a4232aa004c09b25a9001e34283bd176a125430e80090436088407e80070bb6549c01a840d080a09dca24949e806b0ef424a8bb50c3a0024110821b000e176c1dc80350659001e342800680130b742f685eb0e420ef430e8495176a1a140048add0452089400391370bb610341dc89af006a05f407f45db812642149f1400985ba1c841de84950e620cb42ed8035081a44dc0048b58806b00d429f45db921e0ee415f403585ba17ac3908731027a140c2ed8034857f03cc023811e812b025415f459f8e62)) (q (ReplayFast.packedGroup 6 0x1d3c145800700c223d401d871d04610a2e33682450f0e00ec24a87370e3a0184003874b04623124405828b0a7e1c641d783e308091c661068f0885170a2c349878b11fa226c4588718901731dc2ae8c668f0f00ec003871d00c208c4623855d27a519b600380610e9619b23a6cd5316961e1440587870e9a23d6623855f0aba315235bcd170aba33f2336ccb10aba2f12010c2eb096a3824010406180c219b435b83048cdb00ec03085750f52001c33687310d0a1e0c3b8c377151d1d363a690388cdb001c01d8061176209142e2866d093e510c3d48a790e3e37442be877109ca0cf4465c9e506ca26d23b8ccd712421c9c46b88730ee223d46b947718f0a004419e8c4518820174621471f8d720f9c38f466d8a6a19b2122c007048a50e2030d03f00c119b61f482491e1201ee01284b722dd018601d806100f619b4342843b01fa0ecc2a4474d96ee0ab43b88b4a85170fa4124828a8cdb00ec38e80070cda08c4272466d80761c74003874f0cda00ec38e8cd700f6248439388f310ee23ac41a8fd50e9a2ec40308007041a3c242f883e30c4a1a4c3c58b4b0f0a202e9e98771188a1b44623477186fa33a402e8c908cdb00ec38e80070cda1d3e1188c528cdb00ec5d883e900c2092414586930e4e01ec490871d19ae23c444f88eb1faa1d34003878b0f0a00ec38e800727a608c46208f5718990a2e1bb80cf0cd9018681f803b0e3a0a2c1bb806108760ecc6684061800e30ec030471f8df2232c315407b80762ed481f807a8e330fa438c83a924e91c6624a86872a4e101c2078927273519b64d7831880f71c74003823100f6139661c836516ad08c619e89f913fe28144f289b51e8e27d203dc71d19ae1254003872716b623c40d6807a84570ebc1f1840680f72d6c3438c49187231345ab82830262380c349840f0df24b34171807a80c30184405833b160e2c4458d8b151e8e2bba030ccd7000e1c9c5828aed15fa32a45ad929906ca235c38c874f202d00ee5d8873500c2156c11584e50462127c3d485391262486c01d889703da01bc61e423180c22ec42ad84e50462257231fca850ac2159c62b44fd89fa2b2c2b18abc89fb15942b38d4289cb0184003848388c60cf44c8856513e9118e53f856518850ac638f8c610ac22a0a115c0610ab62ec41158bb9046234ec4c0863f056215842af8a528563260431f87710ace2c92118c7350d0e12541dd844f0f66101c257892d023a024c8c2897e84570184003822b176a0ac2115c061000e1d2c11582310aca18fc588445f8aca158c55942b189fa0cec27240619762018410f950f000e1d2c115880b05622c8c1b690e48563018421d83c517621a1410a866d05620dbc1ad80f524f50ac6533872700c22ee45da843b07521d3c5d8821f000e1d2c59584630eba120c47e822b2a1e0f6422f86930f162bec13782b094cf01845458bb0890721c445d932b17310ac63ae872727de2d2c19d94310562310222fc007176201845958483176a10ec1d984272a1e1a144d5845f0b5e1dd45334a8b843e001c3a58b2b08c610ec1e28685042a19b45dc80bb217e095c8848a8b0d262b6c18c880d08fa0ffc60c8ea116292b6e3a580f320f214fc0f88ea1013a2692545c6850bce18aca8c86f880c340fc0304195867a29fa030cbd1176231f40ca8adb17a22ec40038727154e297453f8aad0ebe23ac41a806114f22a2a0cacbd1176231f45e88bb114f20652156cd4b16dd065666b82ad093e001c3938195067a281419e8727069223ac41a8da8832b0d2447881ad11d622bc61c8c49189a2d5c2f18283032a4acc620869300fa4b2c37c4c7d94f208d22a5c3e906b65054289854b0a290ab65e88bb114f208d41564a7986de49ec430835b01ea1aec1268e1b141d0ab666b82ad0e9e001c393834911d620d44578a79067a27fc4da8c7d140929e61a48c39188e31246268b570bc60a0c32786930df211f4a4489ce855b2f445d882f310c208d40038bb117a20bcc4308cd705c61c9c1a48d4f11d623c441a81ad14f235cc156833d1b5327fc4da8c7d80c22792156c34918920ab45ab4a798e4e335c1a488f1035a1e145a58011067a0ab661c8c4d0bc60a0c53c82ad081e01f45328c4096b731f45ad866b16b931f6337867918f9353e00382f310c2335c3a787270692353c6b98da9067a27d44fc89ff136a3d1c4f24da99872310c4e78c4d16ae4a6438c80cc9ae7327c6298b7f1dd634ba6a7c727000e0bcc4308cd7069223c40d682e31696004419e8c39055631326a5cc8f00c233da674cc8d00c233a2430c36f238a0d621a4c34910c2346a61dcc3b1e8934ee39a849f0a7224c42b8921b0076440461ec115081a136c61e4bd1976234ec5e84c3b800e30ec9f74d3ba4f6011c9b4939697a340fc5e88f44999b0c6409c9530987718fc3c24bd197a22c1c57e4bd1800e1d2c39382310c7e4fbc5e8830d16364a645774bd18c7e001c57f4b0786762c1a56dcbd115b52bf60038afd0c7e30ea542ca810abe2a1265ad00724e913f627e8c550ace2a0a27ec5650ac62a02272c4fd0aca1392655d4f91d6635f2576c00716b618fc5764ca9800e318c31f8b00960b001c63e863f160931ce3b0875f199931ae39d873d18dd2d4603e8b50985b0cf44fe42cb8b1e0b2a06fc56901bd309e2be8ed8922f4bfc2f98916984b) (q (ReplayFast.packedGroup 6 0x237446d883710e23f5460c874c8d774f4c67e463f8ab612d431f42318e96035c247823106de152c38e803b181a40fc1a48a488a9714642a580a4846308c481f8ac484631d2ca968887207e19e4118448f81ae123c430927b0d76093408e81151319123e247855b18522cfa48bc3491501123e06b8a79091e035c81f803b0e4e335c5628519144e2b0c47889d3113e313423592fa891f035c48b903f091e2b161a4803b13a6156462949178a32245a561c519245e248206bc91901ae306a543cc790aba31a24f6cd130aba33e241ecd810ac22b123e6cc4d1d4e31223b8cdd50aba367a31fc3770e6a1c8c2f881e11c323b24507448fa5fe17c42f9877087af318c2ae8c74853b14642ee80a481af24641eb871d053a18fc01d874b01ae123c41e89ed16962d743e68b6093db00ec62683d90e9620f43a888dd1162314c61c8e551891123e247874f867a27fa247c3d900764ec43a888db1faa2a243a740d7853a0f5c1f4848f15ae156c3a587ab06ee0fa4124873505d61e0c3488bf501ae05f4507448f853a335c31f810d00761c9c45d823113a6231c29a8c4d091e124c4f6429d87ae1c7414e46cb8732101a14ec3d70c7e2b0c543881f053a306447a429d8e9614fc01d80a5053a3e44365855d24811b2e5b78cf70506323a14ed01d053e0a742f986ca950f043401d881f0e96029429f8e79150d2b0e2b78ac2974f2e9c4fa4a898e7a4872524c7271176237497a882d0e161cf44f18c6d14922a221ebc63f179e0f5a561c3e9096a2b0a5e7c36f1d3d247e29a854a87af18fc24183d68e9f1e1476043d787ae335c3a7863f021a00ec3a5891f0926274c62689ed07b220f441649ed80761c9c9b083a923b631224e9c72719ae23ac41a833d13a325fc502491f8e4e04341eb8cd71176231c3a7863f00761d2c4e885192756123e1f4848f2706101423e86e50d262c8a247c3e9007e44842478bcf22dd0f5e3a7863f021a00ec3a583d7123e124c2b9917f1b124eac41643d780761d8438387110ebe2a4c65783d713d9247e01d874b13a245c49d5474f8c7e04343f3891f04631c9c66b88bb11ba00ec11889d325ea1d3a540cd891059247e31f810d00761c9c53988bb11ba2a045438f590a32247a543c727117623743a580a51b121d42540d52d150e1d424e8c72711ae227445d88dd0ea21c24385873d150e310c07592ad13a2041c5404a878e7a1c2c63189d914922a1a31fcc290c7e1cd493d820d043a045461dcacf1b7130360f8875f0f6a399231fc63f17cf2f6441591fa97b308345d8c3c307623b345cccacf26f51ec63b0875f0f6238b4549807d194518fe48c803b14e618fc086828b1b1220b42ad8b3f92ba0eec49686bf13bb0454507463f92320434106851908d614645cc863f0516289a31fc727176218fc59f8c770a5a27725d8c727067a257459f89fe973340f403184b11d992d961b18c9695231c74a944a61a3ca2f9a518c5351819268e4d18a9106da2d924d1c36506ce2982320ccd317d900ee5d88007007619045cc8a3117b2268a518c21f000e00ec31d8b991891289e5138a3095b715e456d4c198e322fd62f883e3075e12eca5c4b9980762e6431d925697e718d431d8d18974f149c81b4b999762087c01d8641286d18c66f586311be92c961d7871895af163c0104307857a0c1a21bced71a390f562c7919107aa10dc213403b8076001c627833d00762802145c4ad0a660a2c1f4878105920c62521ca4314792b4e19e8c4e945733cc2b28aa28d971b2c313485990b235dc2958a2a807f4484056853507d22c9401f49d78afa0be24e9c9d70a4e14b44e94ac38b462e9c91c45038a0615742b28ad28a0735fc2b08ac2855f140ca8d82ae956f2b5c5628563156d2b5e2b285671a792ae655c8b98857f1d7415f4ac795ae2b1c2b08d8295af15742b28ad697a32fa41b58aa4979f1c847154b999a7e159c56346d388da1b4a5bbd1630aee0eec532844f293e3ad25adc4a30b592d66766831883b307c40ec4b2b8786011c274424587d235ea01dc03b17622cac1128244965700ec10b8bb0964b0e648b74b2387f2002c31541838306533c2aa4b078306155a115c49504552c16367827c95fb087c547445d85f611722d6c7a10b5a35e4a344a8ba3be343222fc45f15152bee385873d0e72319462d897918f52bb639c8c6a93af275c2958c6095b7046c8ff405d80ba340a565c0c30c6254b2560c687092a0e2255ecec71dbe3522559c6311e192a3667a852b13f92a2e7768ac08a07546c561403b8a0600ec10f8bb0807700ec5414a8596b22a8a541c007150618c49334a83800e30b46254a67a7e6488a21fc687092a458c2bb83bb087e2992529d49f1519140e01d85028ee33b3493d4503800e1dc431c8bd90a05249e5918a508ee32c6419d8c4a80c304a418c403b807601846148bb08a930d94649428b87d214cc25682c923fd018681f803b000e0a2c398868500c21dc49024061851610ec1d9803b176a018400388f50a922b7419b866d97e6300c2b18bf48517018401d800705162ec42e2866d0e3f249c502466d848a2ec453c803b051609145d885c5093e510c003803b00c2156c33683d90f52127c38f8dd10afa249c008900511fa20dc4bfcda9139d249e19e87879886158c620466d8f524c9c5e786b9182d0a2e01d80070e3a) (ReplayFast.packedGroup 6 0x247e57d882c907b20f42ae856515a920fe41f85630aba3532483d24d1a45214646e88df1136070241ad3150ada28a23a7c56d0f0515265248527059511ae34680fc88b329e44164451905a114466f855f19e1114639388bb02a2158c67144278ac62e0a1eac28319210cde0598450859715245b9403b895e501c9b34033884e00ec4e7803b006614ac62182cb006614b4292803b0a32311462387fd22c60ec41ea42cb806614ac292803b0a323114621891f151d00ee165833d066e1d3c01989b513ea2e9c4c8898d0cde159401d874b00664eac547845922e2274a01dc2cb067a264419b89f50aca1d3c4c6803b238627ea165c33d066e1d3c019803b0e9626d49d58ba70cde45c45028a8f05960ddc01f8a8d043e27ec99f8899106a22bc60f897e866f0cdc547821f05950cde19e874f007627ec1a4846b10a21ff42cc83a9140a4bec44c833b066e20d445789a5138625fc01f836f183e27f2428c74f067a00cc28c8a8f114e28644c888510ace48bc4f948518076470a235c74f067a26d40198519007627e429089f722c627cc2af89071386229c4c6846b10391f362b08565142d1d3e5478217059500ce3a789cf0e9e00cc1a28afe8e9f00cc165471f8bce4bfa231cd3908fe35f222cc36f24f60d6c1148e92847f24e411f89f488af04640898d8488973a5c6a8801285970ceca1b40338e9e313457e871f0e9e1164019894708962a3c01f875f189e0b2c4288c4b0f462f2c3e68c5288971c7c22c8033128e115c225874f00762a3c01f872714fe24cc6208c4b29fe2374980444b8d0a083c3d484990ae608842258a6f1c0a0edc08782fb08e600a442380c088af1d3c4a380330f5211643af871f151e00fc165cb57189224cc62584570596118a019c4590e9e00ec4a38a8f007e1d7c5ab8c4714fe24cc625866f0ac200ca22cc74f0e3e2a3c01f8a1f08b2251c8f4885196ae313c62588511871116650f8575151e0ddc3d484590e9e1c7c5478a1f0f5246e4621803f18961ce4624803b14b6396c6204a1f951e087c3a789470e3a139450f8a8f007e1d7c5ab8c471886312c624855d08ad287e5478adb0e3d1d3e544874e907f34f42af8d8086970d2c09040c9907e032450f4ad796de33e467a81c3191d2a2657e8a88959b26d41a18b469513495c01d8a8890a30a0c4284ac58f52299c29a849f264e2b0e44b81ec95371e8472d49a996da0d946464947842e2a3a3e7c7a10f9d10b6975842d12ad244e0a3925b291e02bc0e789129197051ca58948f039e26a418c471f91962bb401d875111ba1c7c547821f189a226c99f8c488e3f232c576803b0ea22374547833d13fe1c7c10f92568d4320ac4a3423b8bca1a8411d44618f421182549c19513212a067058d0c94f32a4449148bf8e5a22fa05bc527016d09c61b4827083fb19a40fe493f8ce224fa531c75f17d51afe2b686be8d5b039435641978f46065a1dbc5eb076d236639388d88e0319c49af45b38ebe4aca0e0c729038101062b68040837719dc0dd40e38e02038a0a8c55d02a105d639a8174838b07142d946398e42503a0d0c77f03410bb625a82ec87231ccc1c841318ebe04c2063c42f018d05c625a817083fb18e40fe443d8cf610f2465c03f151d19563da866b1c161952379ca7f03be311a2a5c7a9159911c6238836d06ca2a4a238cb6706ce298a01fc03f0e9611c410b86f3119614642a58235123e221c52483650a4e324a48fc11b2699152e28c803f06c23afc48f874b0a95247e75f84ad06b6505488a48cb842e00fc3b683610076232c38e8813185229e2465c21708e200fc75f89b28de7085c238803f0de6247c8dc871d149214ac465491f842e11c401f8361046a3afc48f46f3842e11c401f876d06c200ec3798235102646e453cca49043e1b6499f921d11421c2c43b8fe294932dbc1b28c8e8de711c475f803f08e20d8448f4471807e00ec10b86f308e1286648b852513191bce10b871d007e1bcc4d9c933067a26364c8836d136924ce53f836d16ad245e5b8836d153d205665d8c908e9b344467b924b1a0911c6409891908e21d3410f86d890272de41b28c988f0f2dbc1b68a9c8de7093c379474d9b12487238fc89b267d1ae654d836d16d918fe5bc836d154d11c63a5847118524eaa238c47106ce32ec292899088e327942928c90884f27fc19e8c4c82532b4421380bd025211c2247c9f90aba27d215bd0e70c550ab6888823180920f3201fc217043e246401f40dd8f0a19e45a540d7976247ea01fc0d7046203741568933207e00fc15b43d99432158c62c8d45025e282a15bc92107b2123c15b871d1c95123e01d875d0ebe4dc46f382d514b635aa01fc23101ae037401f42ad81ba035c11887a9007600fc81f82ad09323814741944327621a4c35c82e3091e18fc3dd857d1ba2120a31fc03b09324ec41ec875111ba20543b4874d16fe0ea440989b2855b335c49082b707b200ec9d8875111ba20dc38f82ad0f0d0ade01d93b115010ab615685630c7d00fe3d483e90a6a127c202840b007e01bc3438573056e225c58440dd81ae08c42b887a90e6a30a429c849f1262225c0f680dd244612bc8c2840a8e9b00ec1ec8d2129f634ba31fcce916d9123e66b803b122d08c624782310c7e1c74241463f8462123c06b803b0e961f9c31f80a50a7e40fc1ec87511f7a)))) (q (q (ReplayFast.packedGroup 6 0x276e1158217043e0ac428485ef043a1cd4421c79b0631142601980311a950ac610b8235043e08ac46c821d041a07c44ed827b00160ac44218513156632b437886f3110e142466dcc67006231ac41892ef0fc91bce19286f31edd2ace9f486bb0a56336a421c1f10a3214fc20183fb1566336c65686f1063206e428b8a8124ce1b8c6f44517846a35340188843106629ac47e85b90afa145a6a6c63b086d336e11a880316961e149f4838d0d7619e42b28c0d820e038a559c5190f6608d40f8941526d62aca158c00b042e08d410f822b181a144c25c80a5064a0ac4632cc4f18a231867ac8c48981b002c13d8217046a087c11588d903e21cd429f840307f618ac3148513181a1a4c39085df215a00cc66b8d4f128a318c2be803127d223ac22186e31faa1e3ca4a49db843e085c0f8822b18ca318464489db12fa0e3469d4c89817632f45824c658a260272630c21d041a07c4115853f187f1cd42898d3b18323562559cab317573b940ca4ab38f0a4fa43f38d5c93d71ca45408e5893d327ac4f889e92486279a4e4c1f10eba1d84a4a8d0b139230fa4efcd0b1d9633f247ccc451d9610e463047959a0e1e543ae876119b51e567658cf88f0718ec60d46f183e21d74a4a8e5c89bf23e450240e392d2038a115c20d043a08ac06bcacf01ad08ae11589de89bb3e2c7ca82a71df50e363c28ab327d10d566568b4b0f0a3c3433c829b8bc2110a115c783043a085c1068735045649ec567811506aa100c512829b06b10d56115927b09ba137c10e820d159e3b343c182170e6a319420386f104fa0e345b0824d074e1094430422b8632085c299853b0a321e0c10f820d09b2137c26e822b0f66100c13d92ab0df21a4c08a82351d9a1bf43ca840f0066335c49093e9173a0d52115c533291e137426f84d9022a14ec3c18217041a3b345d5822b087d2eae10e821f042e1cd463284070de209f47f58bab245219f43768b7e975707c40198d4d27d234ea3c1c78313bf083418c8ecd076248aa3c1c31909ba137c26c853b0f5614cc10f8217041a1cd44ef87831d9a2eac8a08861017602fc2d7841b05f12eae3488c650bea278e21283a693bf0c6426e84d9022a14ec10e821f042e083439a8ecd17561eac3c18cc70d210d564ef872900e623ac6fe8cd506aa32224efc1f1150237146f68db51cb225b24edc52f028127664ef89db13b20a144f14d5d9eb2306a325cfad1f12192c7df4a3d9b3a4a6465947c18f8219cc33b8a3c9ab300cc9f44d5782d63cf40ab8eac82d7056c0b58e909aab0ed45074d519d5a05947b74d4f83e22a0462b87850dc63dca6a6c033173a352e4f789e1061a35260198011137e27bc51f8a4b0e524a626a1cceb1dea3d547794d3f9ed6054c79c4d3d9e76054c7b64d3b9a7605940a98e909a773ca40ab8e9a9a473d8c72c8e5d1eda3dac7b092d70145110e39484429a0b4ac44c84ce9804a048418c4cd9947e495c4ec4853876a3a3c42945b78cfa16dc32e4cd3864a273a663c0250ad6109437e4cbd817602bc1814cbba82a0d6a0cac195155532be0f880111ee652545008a81050a27f2370cf631eea1b847b646e39ec61b8c7b64cad9e82054c7b94ca98c0a49341d68d608f2b109456843d197760f4452641ef8e6a168c3ca854103de540a651c73515762d62650cdbf1bb6369428d8c7e95b322ec47e923715b2374c2bf8dba97571afc0144471975611c264cc6991b9118d68e190091abe49341d68d928c6318c431a863b1bc1322e361862a800b0a6400243d19ada36845748de907a236f256cd30721292ae66df8d6f1bda36941e88aea83f725f40fd8d5489fb117c55c82af050a13f21f3c0c115b20f9c2054c7f9bfa35bc6d285451bd9111e1d78c5f080a527c1ef8f2b088d31f620e916c8ccb17d43324c7b880209f263cc06f04f931de71e855298eb0f8c88882390c5131b603786c3164531ae5228d970a5237323f2c7e5149931a61d68da0975732ac90e883c8b431dd43b987b308061004227442185d610842d04b8b875e317c2034b85971619d4339867117092e2e5c58bab0cf635625c5c6770cf22e2a633c6750cf237a2632c3a10e45318e5dd8df919b2375c6458da11e8e37fa62dc2111e1131666508c591aae2e147a38d5c98af2eac62b8dc2974731d465e8dc117464b4c6e34c5798fe37ac6c68de31e8e331a238c4711059188639a879b0a26188262acdcb0c5930f68998318983317bc5e54c0d8bde13ec3144bf58cfa1bfa5e5c9431d5600a25d8cebb02ca38a48d28f769347179c13b447188e248744d14ba79eee054c7a54421884203025cad36916fd0016002865e85bf0b7c14c4b7f902e197a4cdc04720061c8c24385eb045d0c964cd832506423cf24cdcf311efd25f64be899a96f3009400d812096cf1cd445547ff9d761ffc77f48e991d24cfa5b0c5f10be62d625aec2830b652cfe656828317291d6e1418b9a8a270c64023875a89730fa42898319097254c2310c621065d2bf62bf869921552bee6c982851b3d2bde31785e11051255629a895495ab127c3d487e1112e45f2547d22f12a92a2644d88b125f63fcc9cd403b895e00ec1cb8556943f1ce439d8d02943328a49c08a17883605f401440e381c620b24e9cce3075a33c24bfc73b0a4220b24a3cba70a5a14ac67846bd8d7a2bda49cc55d188d) (q (ReplayFast.packedGroup 6 0x388c54c8ca700fa2daa16fc68122da0b7c32e45cd80fa2baa2d0cf471bc9160e6649299175912e651e8b9a8457331c507406184563a7c03041d991862a1435c8a5f0f0d01860ec853d042e01821a4c78319b1018610f834900c207641158735097227bc51089e1133e0c342b289351a9112e60ec80610e6a24d40194349843e08ac0ec8061093e1ea425c83d10b0600cc9f483491aae01bc13d91092ae21df45614349806639dc11a83490a322aac67d8ecb1a11160e11581d900c212e41e8849f0f521cd40b7867d0cb22fd44d5827b0d6611242e68583071a25f225cc22b03b2018429a8513097216840198ac527d21df46ab827b2211168629a821d093e1ea439a8ce917ea04d41e6827b081901860ec822b043e01842d087958c62120c5108565133d18c611a8a03275616965008f5919b1168600885350a2612e40f2c1e504bb293452294bf147d07964ec8c1b19b230b41428a0480c3087c11580610b4a079412e8033032a0fd62b28cfa84bb087c1e881d90b6208ac2d08d570f6609ec0058483108a124c12e83f527561bba2d0c55b043e0f440ec822b0e6a1e5442291410b4218c23cac22b09050796115821f00c2169446c823503ca00cc4a28e77117623f49d5852f9cee14bc4189307246e36ec5728ecb1b39079610f806107a208ac2d2823503ca355c00593ab064a1f0462841e584560764030821f0b4a1e5446c82350a3207943e0800b07f621b445d88fd0a5e20cc349862b1062153c6db8adf1d96365a418cdbd1b423b2c574452f9b7e36947658aea87a314bc0a241e5846a087c030822b03b2083410e85a50f2a14643e0886d11b21cd42c181db03ca30f42e885cf0b9217347fe914107a220c44198ab9177d20ce98392a8906321a40b0815705ca531478147c1867a318460d4795843e16c439a8b85092615cc8a085130c621ecc13d800b0b4209741fa86ef110a319c33a88588ddf3ef47c98f7f1f66028c7d146318b0617446ab45a5846a200c5a5878527d219e49d5847b0eca15949e989de88f73d643ca40618456087c10e820d03b214d428984b9156601841f6c0330d9a0e1c7df815b1e85018698b85690b1e018442382e487cb18c441942b1949627bc52689bf24a6293a12ec4930d0207da0ecc22b043a3a5418c821f03b2085c1588fb5043a083411581211d26097414f923b00220fbc08680f7002204044f486f1131a1d643aa85190eea0fb4563883d298a31dc2be944b07ca52544d0927314710f9692983e487db0044378898d0ede20ec4e8425d843a08ac09081d90562087c10b87351a9648ec00883ef195e27641f6847b00221bc44c688bb11fa09742be88cd1409097612e94c487db01043e041d983b20fb41158319043e137e10e8121204608345b3447b99562b1c317850287df07c44f541d9843a08ac74a831907da0ac4115923b043a048407b8e93043e085c10687591f6a076463b825d8eea1d520ecc519291e2de411a81f1017602f465e8c8903b209741f784030afa01045588b8508f632b4691949515021ca484a87410e861cfc637447b90061e1478689c90bc2110c317879487db0ac47da821d04561d643aa923b07da0c64749835b042e087c3ba821d0e6a0484749879b01ee31dca47810119ae08d408687750a3207c40ec857d1722168469d880316961e144ef87291006335c3f38e8111e61e5444888fd10ee23e47b8874c87db1cd42f78842856308741158e9505610f964db89bb248626e2179c36d15550b1e1d68cfa85630ac410f822b043a085c0f8823507da20c40088cd90a12144c377857d05e601bc13d800b07ca0b1c66980a5128e145451b83f91bf50b1e20182c687cb169423d80a519a50bce1158217043e0ac411a83ed1062004466c86ef0afa087428481f107ca137c03082f3014a0cdc0498d0485e7018410e821f05e51bbe46c8331110e19e44a3803113c247bc52744df87ca08ac10b821f043a20c428982b10a1219f400883ed041a07c405d80af017a0a64582809308f6112405286ef1a0a06045bf447b86323a4c63643e58456085c10f821d1062144c284801107da0ac428c853f0b4a0184198857d05e70c6417981208663280c54184de85e70bcc13e8b0505c23c1491c42f385e60bec6c8833101de0f9423d8407083244822d2c5a503b23a4c18c45a58b4a14fa418c3ed042e08d4158821f0456236410e81f115661bc42c1806f04f6002c2898cad187e1bcc0528887159600c4635883106324a6c39f812101ea31b46a186f90d2603bc9448de514d623f26a1c3f9092a1454412920298db16940ec4c3f856207c41158217043e0fb4559820d043a160c13d851300de14fc20186f9063204840dc80f5187e03bc81194c0987f2de40f88ab3080634f437c8401195a1ecc39a80bb017a1b5c4248bf50cae16845418d430329160e2898d3a87db0ac410f8217041a08ac1f68509278e0a647f5928301764b1c636827c87db085c11a821f03e208ac1f6851309720274052800b0de60c946218a7f16ae31143c289c90b050fb6158822b0a7e0fa461f806f0016100c31483ed2886144c39090ad0b4a030261fc22b043a08340f88c3e856308741158e950561243e29580c32a5a14b448782851b0d352e2f7879a93b7077c68a42b1843e0ac466c89db148732bc5218a450c5e2932521c63b1485) (ReplayFast.packedGroup 6 0x39c222803324764fa2222c67d0bea39ca215c3a7199d10a66ab864b14950e9e5d98df11bee37347a38c82873f36746cb869f1b4907ce9f28cdc81ff204c34f9403177d039e07383af001a039c03083a701fe0e7c9ac803307c23ed40f943a780c200341d380e687bf178430c92470bfd0e9e9ac803327d23ed41cfc57b083612ec8d7855102f2509c87d4341a79a4a4a12ec1270aba216c4bb8c990ee107ce9ac83871f5210a4275841b08b63ec20e9cd9d0eb632ca093c1f312d6260a07fc00d07c6424a073c217004e039c1ca83a1043e10ac1f08061001a08241ef825d068230a41cf829f024e315c5d18cf318b211fc22280ff07f200e47cd81d31ded049e07383a1072a087c013842b07c20184006820907be09741a08c29053e21a47a88033073e0e9c09384450eb103fe2068c8901fe23b4582444587f632242d793c4874f0a7c66b8c2904123f0c47b83a7107e23c444f89850c6a32a21a0c0611852082400686bb13be160c10b8f0d18521e1466b829f088a18bc48d8340888b1aec3c28cd7088a0d022c1c51f0021111641f855d13a621321a0cfd3068110ae1f180e6874f2ce440986950d49097600d8025004e1974332877d0d060a6405d85af05c9039e07387352221049e6a08f5118c6131431786a51085039e0308c2904ba003410f9093088a1d640308a37042e003484980e704f6002c012825d1852087c2228fb5028a0c640808127004e0a7c66b85190df6160c434859d074e177c3aa87750806155c2a8819b0afa10ac62b8ba31862316469c442b824e335c2d0842b1aa6246c14285888857049c66b88bb11e2348c47e889f0c0610ac31c860f0c1a3df231cc12719ae33d41d689651a8d10ae7d88fb91e861e3c21581531425168647b883f0885039e20380ff01ce2c122cec027003615022c1ccd70f0a3c341a08d53123623d41909248894f02c4582444580660e1c9f488d91a82009c7d082172a3a0a7c63185831f1a0a149fe43a5874a189212ec01b004a009c00685f5084a197433287730efa1a0c14c80bb017e0b942d787530036003401285f5084a197434186651fd6009c14c80bb00c202c404b8c5509760e9c1d480ff283a47d46148c7b04fa52842538975128e1f9412e81690dc10d065c287850d763c344ef85e112ca0d043178b388683259441489a8854f2a0c64293d9105a237436c8a49068226a2006c0610e3200341cf806104120f841534209873a1c62006c061001a0824222868712521bb45929526898b33246f68c81175a363c2d08dc4840b23c41028e07113e1312236c769176e0d5a222c0610e32018400682090b3a18e43aa8773075e1b342bd84450e3211b42f88e2a8c732c949d486138e3217d40acc15918f916761048061001a15ec39a87ab22821b342ce8061164a00322cec0610e32009c00d85f10a820e9a1edc1531edd0826030800d08361c62006c00d24760822153c56f278a155c23c8bae8413003410f8a3d00c230a41ed804b079a009c1cc839b042e0824366859d08021d5c3b984e48413085c39a87550c521dcc1708209054d0f6e18c820d043a04441ed87550ee6085c25cc4b90c521b34272c2d3017e001225ccfeb05c2002c33184918da6101a1edcdcb07b510be05880b30da90f6e40b86cc854f0f6c9e2400d842e018400688a7147a124425c806d0072184c1ff820d043e09ec89083cd07321c2c019829f27d213942178f931df20a9c7c44613897201840068491147a229c106800b0c26029431c93790e31184e10f88a70e321bac385803327d23e8c7ce8fbd1efe184ca8e470b8bea16da375c5f10c5112e6030800d09221cd4375840a8923018400688a7147a12e4036803909220ea41ff821f001644841e68399094e13968b780a4894f2e1427284a71f5a3ecc7de91131df1129e1c684a689cb018445390c512260c9447a84e518c90c0e16d8302885f2d2c7d68fb31df210bc5b644918922101225cc0610e6a10248888718894f1e149f486051fd24f62248c46d094d00360308719042e00321f5ceaf02ca3dca006c519147a1a4c0308c290a7e12dc0068401074e087c2fa88d9063200cc66b8c1d02024fa46a08c7f0df64aa4385870d07d612e2006c061185214fc25b8a3d150a297c006839b298100361d384070bea124400694e50dad2a1651e806114be1b342fa8c290a7e4de4200859d8b3a0b8455a459d8daa16745824a6b88f23fdc36a82e118f5297e00d802500c21cd46148eab0a7d16962d28a02947b018438c8a378e6a2e7a37dc6fb13d729244098545135121a6394886893bf277c68546eb8dd61bb492744a7894e01bc20449e996721b6431d8a0293c31e143c193e893bf31141be8c9083e7368c0f98d9e93b31d7476d49d1852a31f24e4c735139526ee315800d04f9039e073830293734d043a8435780664fa42c142c391ae0d5c16149a18cfa1abc4d5498595f6366a47cc8030aca1aea2a7cd211a3a153c68c484399ae00cc394838727d2235c475889d1faa210c9448dfd1b4a0f94a778d6e89831ca446b889d2012110c92687090e2e4dbc41684c119e9230e786838d0bc2110c3ae8761193d130626083ad11863b8c67348c3930a4dbc3a38c5c90d31cac7358b3f1b15211e9838ad8908700cc69342c39b3a35a41618dba8b0733246408de5061a160a35cc75d0ec2))) (q (ReplayFast.packedGroup 6 0x83460c80b5054e0e7c318848310890e7e9d581959e36053c0ca8f3d282a3d32153c00b0bde0fec3144241801a1e0401c831703f2087c1ba837706de4e0c0abc7810eee0d8405a815b2962051c0ab81cf0bad056e13e879482af1e04a0a8145048203fe07d8552816b4eac1cf4039801a087c1b7837506ee1e041b080ff007200cc366810d070e4fa473a8141184207e41b7803327d20dd41bb8115028a07c47a18f75292a054c98380b4828300cc9f48cd70062055c45d842b11fa4a241ab403981fe003410f836f06ea0ddc3c0832503f20a9c0a087b303e607c400583d1233600e41ec816902b63ca201cc1f100710f460f88ee507a206546824141854e00343c080ff064a07e410f836f06ea0ddc1b08355028207c405283a6828300341b78377043e03fc15381f1028202741ecca4319b1050600683750f0203fc19281f906de087c153836106ee0d540f883a7282a0504390949321ee3b941e8c19513290e9e6a881e4828300341b783750efe03fc1068735000a02ec4a18140854f00343c0832503f20a9c29f43558f0a037447c88c2854f1464006877f043e1e0407f832503f20dbc1ba837706c207c40f986f1074a1ecc03683fb0806113c5c28ab1054e347c10681e50f3a150428b8354874b00341b7837706ea07cc3c081e50f3a09f2153cab10de20a9a0f9cab3002103fe006821f06ea0ddc1b7878106c21cd419280ff0066335c08693e903f2318c46c8031117623f41ab884707d207cc95b8409049201b45e58b23069350bc5e441f3801a0ddc3c0832506de0dd407f81f90efe087c019803118c623649f48cd7021a0d841ab88470a1207c41f488f1113e131439a820d043a2f2c1a481f30bbe1ecc20184430c06113c3718ceb13b60eb45644357806634d21a4c03327d20fa420381f10a12440c13e94151dca2aaa07fc325001a087c1b7837506ee1e0439a835709d2083410e8c19074a1ecc0f880a501fe051447d8348874b1cd4006837506de0c941ab820d043a30643c084e9043e0ddc1b0840d220607c4052839f1df235447b78f1b032306444c8439f90061e1406e88f927d211ec0084357801a0c943c08735041a087402b8c190a7d0d265498aaa864b0c5c0064307823a1382181c5df08850a7ea0a8baa849b5054120936683f320ac27340c78bde2024940866280d733241418bac80c3335c65a835680731bcc66940218bf213ea006c0612686003439a80c7026a0c64063821d042e01ac01c8021001a14f410f8061185223642ba873502de00cc9f4849f12420f4410681010222093413d86f90d261c6405c91111112146463f9307173e12ec45593c50bbe15f43c888fd113633ac0fc829f07b20d5a14fc2c70c05093624f80b9080e44445ea840a817345ec05c91c680d701ac18c41c584fa280a035c0c7001a127ca2180610aea0874106806b033607142c885c91dc107162a0855280d7127ca21821d041a15d415a85410b2216546c880c100d631e20abcd9d149236946cb929b1735031e030871d018d03c65d3815b02d23cb2063c0610e32009c12680f1042e0a7c019800d0a7a4fa406386cd070e3c7c0128303056205140a78f4281e30184126800d004e031c1818217006614f49f483870d9a523c7a185b103120a7c15883ed02ae054c20183fb1eea3ee47d4819b0b9211547ae8fc101e213d40e24303849a00cc006853d27d2031c3668387004e14d410b8fbf053e0ac41f68169187a3dd213ec86710c9055e7a181571d610936030831903a7044410e89c880730c1c04b8039094d039e1fd83f90bb9031e03080c70e32085c0738861049a390c70d40e780c2031c067c0cf0e31031e030871907c6003429e8061018e00cc9f48217282e0c6408d8021043e0f4407381d30c560ac40058d5683a707cca26944b03a6093400583e683a74fa40e993ab0b621bbc79e83250b9613c463840e7842e018406381f30042003429e821f07a200cc9f494170be21cd4073827c85530d9464e40b5949627bc51f8a4f016a26fa13ec57504fa093415482b11a7607a42e88b8b26250aa683286d30d9507ce13a862b289a0c0a063c3e30be2031c073c00b0c51031e39a80c70be231d2063c061042e003406381e903d6173c64586c3080e3fac1cb8664818f003429e802100c20c6408d85190be2087c10b83d10e6a031c7f5827518fa21047f585190d2641941cc8407299a039c50180110692137446789c0818f17c4305818904fa18ac4dd928305b6101c63e9375072e039c00880c713d216941a48a210ac628420e9d3ab01ff074c00880ff1405074e5d381d307b63cf20e9d3e90f0a18ec56940ff86923ef2063ceaf1f5e3e9c7db80c71df5039e4be89e11a75008600680612322163c38c839d00410036030871d0019033e0bf856f097610942ab400d80c21c6410b80e7043e48ec030800d01ce1114013829f0b06033c66b80331852488c43484c508da0e941d48395075e20046a081d303e60e7c1d385e101fe44fa0e9ccd71f863e3477e8fa927fa074c215861125520aa45be43a580c200340738445006630a42c18027053e033c560886908da131466b8d41074a07cc1cf83a70bc203fc478889f19d60eb430143a599ae3e847c6936f27fa074c39f83ad13524aa2067c0331852009406783e3074a18ac00580a5028a14fc2144583801a) (q (ReplayFast.packedGroup 6 0x14cc3e8429f8a7223ba145cc930aba323a03dc07b05961b6452480b7135109ee34083dc840b0034096820484db04b40064205819e0812124c21d041a1a841d8817a84830dbc08e8ecd0d02214a102c9b3041a090460d8249067a311c1028c4884930dbc4fc89fb1eb214844a38ca313ed090610e927b06de1cd42ad87e712ba450420f81151aaa00aa102c52d1eb107ce0f986750cf234720f9cb7b0ce22dd20f6cc9f06ce2ab20f2c57b083e359417641c584fe05b413641bf92a6519c47e41958f52127c29c857103d906461798b7c82cb205c1fb415b9406276c55541578d0e12541dd84ec82831d745018d1f15562df468a8d0913b60db476940ffa61a107c16940ed9b2e159456f40eb9a5a126c5be40dd875a2f7407540c78ac625e205ad0b1056d02b604883af117102661df953480f72ce431d86d880cf0ec4766406198ce2eec3388bac807315dc8a0402f85522df2006c039001a0dd41bb87810eee1dfc030821f005e12548a191e705f6209c239841f1cbd01160228e8d02ca3c42022c16102be3a6a017c045005e44840178735041a36ca022c06100722f5c0068781064a1dfc1bb80b500f607c401783b106ea011439a882b0e46138c1fe820d0bf214648f3865700ce275c198407b805e0ea4030800d06ea0ddc1b78361043e01ea01bc7351b6500be01c800d0eee1e041bb8141247602b401c821f064a0184006837506ee0dbc3c0877f06c243dc017803715aa442201bc35503e200dc5418a0303e2019e14f81ce806f3ef478e8efb1ee6058c0c8402f801a0ddc1b7837506c201841928039043e02b43bf87770f02097c01789ab093e14d48e5949f29da11dc01383a10b6e397a017c30f005e0fec20191ca805f14fc27583550a3200bc54181f1006e34ec50140378f3a14fa017c1f11f3e3c747b98eaf07d600dc017806706623d6c3de81bf23361f740768f4080f703740634061864a00e4030849f001a0ddc3c0877f22122b5429a88cb0eee1d541b789a100664fa413d81c480c301ec00687770eaa00e41ba837706de0d8404c83a901fe00cc66b8031043e236428484c508da01846e98d9d0a52081204cc00d06ee07c43bb875500f600e41b783750f020d8410f88d9064a03fc0198cd70a1211b49f484c50062073c46b9415113a087404c8141892a450c84292aa813300cc04c8ceb1dca2b947ab8ac881ff0dbc35793c72506215203dc00d0eee1d5401c836f06ea0ddc3c0877f06c22ee4145807b0066335c9f480b507de02b423683b107762e7469a88330d261bd409483f0816b442429c8ad4815b00343c0832503f101ee2f786af278e3fac3134039807200341b783770f021ddc03d853d032a02b407f80330d9a02d207fc0ff015a00343bb878106ee00e403d81950a7a0dd41b7877f06c2087c18b820d043a0d5412081412242124c2e992192962056a0a0cdb1102e139207fc039078601ec0068317041a2e62056c00d0eee1e041bb803900f6065429e837506de1cd40a0815700660c5c106821f01fe02b46d984932241055e03d8141001a1ddc3c083770072065429e837506de1cd410f8317041a087460c8156832b01bc20083ff03d905065ec803880f700343bb8755001a0dbc1ba837706c201ec124819500661b344a2838727d239d40a04195849201ec006836f06ea0ddc1b0821f03e60a9c15881e50de207c416481950f663542164c8d9110e243c66d42b1854e087c124807b007210041d2853e854f00341b783770492087c1a48038849300341b0836f06ee0dd401c83a900f60eec1e08b85018e07c43c083250492073c006837706de336403d8a42849347fc0a3882b017632f427186cf18f5031e1c693e9002225743c28851067a4f642968c4680f7087c153800d06ee031c019803106de0dd4631894500720ea415886f103e21e041b0873511b2131428488d71a6a227442383e904920b240e7879d00f6283c90689428593012409081b9059203cc2008d3a818f003401c82a706de0dd43bf821f043a031c1cb841f07990d260248b7900820f32158c37506ee0dbc1b088030d7623e49f4801112ea041c26a887510e6087c44f878501ba1e0c0e042a7807200341b7837506ee0d841dd83c105162e14153803319ae4fa45ce83ef1a6a211c69842a78e6a17bc4158722807300343bb87550071073e0e7815f02a63c0a0e7cf11029e3ca205ad3e9070e0dd47588317282e3c7c0b082b0807302d401c800d0efe087c1b7837506ee1e043bb8361062e07e41aa81cf0f6601bc0548b850d7213f41a481ed07f20a9c1cf8630854f236427e88bb11fa0d5c28a857d0b720f941534357a82a4c5a1a4c8d911e2227c1aa85190a6a07943e08d1f1b4e20c20e7c00d06c20dbc1bb8375043e02d43c0831703f20d5401c82410692056c9d58147039e0e9a1a4c00d0eee1e041b7837706ea087c01c80b5062e07e41b08355048232242c787fa854f236427e88bb11fa13042a742418a6a056c644814683db225c0f685dc816b00e4006877f043e0dbc1ba83770f020d8439a80b50066335c08693e9064a07e446c820d043a09043d9800b0152211450188bb11fa0d5c153839f0a3214ba153c53507d22f2c1a4862a81ff4fa43c0815b282a0514a5880fe816b00e4006877f043e0dbc1ba83770f020d8439a831703f209043d9806d0152) (ReplayFast.packedGroup 6 0x30c14d952c84571c2439c84431a3105c6086821d041a00d43a5873502e24964088832b055a082605c800b05d2101a0b8c041021a001c87b87b1006a1d2c10480a502e1082610e8735093e0d2c195831904ea20320b8c23512422ac423887090e761ce42218dae819f50843248170812f2ac44164041841a025c020927b019e30a412040cf812e010410e927b06de033c077d5331d2603dca494041812e00d402080ab985210fa020c097006a04340558613008102ae24a821d041a0c6440691e705f609d40ac80ab01dd07be7a4835a826704541154097821a0cac10e820d03de00d433e8097159e08241b7927b02662d6408a85f525fe19f42b583d905ca109458386b30b5d082604b80351fd609d410e820d159e082418c878107fa2032104c11504c5025e0058275021a087410680350cfa001c3a58735061e08241b7927b012e029c1988816812f0c6c12f91090a7e029419b809717621ffc1a387c284131cd410e810d041a082405385f50866283a104c035041a08741e6800b04ea1d2c104831910aa20341f582e985d21022104c67d221214fc8a284090e1608245bc43ed8a82278a1f5d4ed293e1c2a1e6d121079a36c438543e784ea1bda13cd14304f211220acc81702b200a2131c029084a098a1ecc8171ce600a20f7c12d0069043601a826d0065015e212870a806b00d448c803507b2015c39a81ef041a087428085f907360e84086832a860f045408e87350052444418341ef80ae00d41ec8519041a087439a81ef159e009408a890b09c50f961a7924887bb110c2f08a8c87b71e1c28e891687b31cd401a80572762083410e80a70e4214644a3858f046d0e9628387fa8473205c053410d8a3208e202bc0351232015c01a810d071b42a4430410d821a015c0e9d27b043a04544e44057841a04346148735074e0434257821d041a074c01a8c29000e331c76689250ad6015c1d4921b095e331c5c28bd50a660e3428689591301074e08680350e6a0e941b7927b03a627721d2c10d18521cd41d2820d074f15ac25783f7074e0f463248a56874f0fdc49690231b650e960f983a4873b0e742ff43a5843a00d40868c29000e15ac15383f7103e05942ef811503f20ea449e838d0c3e0e7644f88e3143e1d421c6c1f1046a0e345408e6505e7287c41641ef902e1c8c1958247159d043601a891903de1c7408641d3978e0d6c55d8a7a821b07bc0868035000e07bc179839d03a60e9497a93011bc10e9646e88b11a3a32545ba8d190386346a0e9c1d303dd0e7600381d3073a1ce439b8d28873b1d4490e88dd1136241a0e9c1d324b10436086861317090e361c687090e0e1ce43528442871b1d4478388dd11360e32179c03503de083492c811702221cd44e4839f143e04341ce82f2873f508432493f0873b001c1cb832b0496175454543978ea2237444d8e390bfd0bce00382f311ba4c043a88d190d4a31cc384844285e7226c179838d96721b6493c86a483df00d448c81f303dd0b2620f820d05be1c8449241ef859207ba198c0f506b507be0f7803506620e3439c87371b321594570438d83de00d4003875111ba22c4198838d072e0adc2b28aa4872f00d400381ef06621d441b68a2a871b00d400381ef06621d4451588dd11360e34157841f041a17fc2ef82de871b00d4003875106db519446e4331846a001c19885590e7234a20f7c03512320b240f981ee85930dbc1ad81852a6507be0f7855b05921f542d18319298a54ca164ca1f03de00d4003875111ba226c164435792ae410471842c98592207c65542c9903e0b22192c5e10c350b26926850283df1cd419282c928421f542d185f7063254cc10e8e93298a1dd40f742c9859200d21aac47905a50d2639c921c867b0dbc39a8e3a8663001c3a888dd0e4e156445d87611e0e332a192c235006a001c39382f311ba4c043a88c730e12235c44e85ff1a310bce0038727113622ec38785ff19890b2611a80070e4e0b2498087510e121c1c39d88d71b5e22742ff42c9846a001c39388dd11761d8438382c8856f2b5c67b420588fa2a220e6c20d115507062ba85931c121c64013801b05c900d601a807b903e003201ac033040a070401a8613170a01ec0e68947056d0b2e9268cf4856f0adc165891f11ea162439e930105db114446e41cd801a1b042f781cd0e3218b41ce8810806b00cc102800d006a0aa636085ef0c4e07362f786c11fd6321c32f4035806608140e0800d055200d40e68009001a0b0401941cd83e608d415b87e7039900d611a80330ec61d8438387650f4e0b0401a82c99e0e325201ac0350a3a149c65b42a98066081411a81c1001a2e141548ab1059214641658a83123d0b2e3b087070f4e323c6468a5b19290b262d187d10eea1e62154c235170a2bb4558872705521d8445d88dd00121d4415bcbf3086d0aa664b8c9b191e32446468c9508ce324a0e6c82d0e721cf462541c1806608142b581c1083e07341dd81f8839b12bc2b5811b14ad07066148033040a00341538033040a08d40e681c10a3228d4513922b075225741548761125e1c1468742a98ff2324a0e6c5ef07ed07060198205046a2e14257856b0e4e2bb460d8a9315061d4446e88df1136217c4ae82a9039a07041d481f914ae103c6498c8d087a2d8a158c57109fd0aa639388dd11761d8464a42a78ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x84035800d001e087c61492590aea015c06787a9093e1f842e991a500f2002c1944079a766112202bc00f0e6a0104035800d043e30a492c820d0222045c03c80e700ad03ae005832a81cf299c2ba8231073236c420081670aa2481c75c4079801e496408080211852087c03c406b842e4054010821f103e03ac6a0802f008201ac3e780e681d7039c56d800e81cf087c40f8021008202840178c1d001e347c3948c291a820294136405784120caa020c00f0e6a010492c81170222083411c4041801e008439a804101ce03ac10b821f24b2045c088820d102e1c6402b810102ca1d541568b9f01721dcc25c865c82cb2e144368d41005e098a075c00f06ee1cd407587a10cfa493a075c21f01ce010401090150455039e020800f06ee008439a857502de03ac0068217043e496408081170222083438c88170a7a15040b382e5084a26742c8950705a6067c0cd877302ca0fb4073857d038214642e381fb04810596a55857d02ca07062ee809d08fa293c5228a3f0d6a29320b2ca6b06563fac42040eb8382003a020cc29001f01041b7927b043a0d6c74980eb0e6a083410f816503c636cc00741658082087439a820d01d6029c1b782ae81d7010410b816501d60e3400641958a760c1a0b2c16524761cd4020836f126a087c0108217104a065493d416580820874106854106de05945a682af8bea36b20e9c77518ed059615781d302c90abe0e98041043e49ec010853d019d074e0e9804081d703ac5e7804082cb008410f822a81d70104106836f0e6a15ac5ac901501d64c5451440eb97ce010493d8217043a045419e836f042e008487b8cbb02c9033e0808078808303ac006821704ea033c15794d70202008410f8825065a466c98b804084eb00343aa87590eee14ec099c5130659033e0108217019e087c4128569032a09d2067c2750e6a033c106821f043a04ca067c0eb042e087c13a80cf11b200844228825020221b411a8735062e098c0b78d35014a050213ac0eb0692008410b82748693008400683190f0212bc72084e726f610041d881f1141e0b1c1a3ce8914050b1e8cd813b18ed04ce2a083d11155033e257813280db1cd40f3806d019d0abe39a9421096a0c643c0820d043e0abc0f186490df90abe006821d0e6a10cc4e5426391b223c444f8d1f04c6547493c82ae84971ca489f4005848e092c00240eb842e03ac3e7821f202a0b1c010834729ae04045c28040868f03ac19bc7d506310b1e8b880ea80b336dc6cb8d6300b23732161cdb51b1e492c6e242af98d235b2131c8f311e221dc44f86030e2a17842698d9680d72364050892111d623c4457889f00d6098ca8e92791bf235b47ab8da080d737946f48ddf00d601d2136c2c3058e33aa035c06b1bc908ae6988d1f1a4e33ac6848d1508ce33ea075d01501d6207c1368021045509e60948b9f15a109b6075821700421cd4106821f21ee0e9c13c422b842e30740cac10129ae01020b2c22b1405043619694bd0f3101be086806f032903c60788a0281d740540758165043e0abc3d086b10cfa0c5c13683e712810abe08082ae81d7405407540df81be22aa075c021042e43dc0b280ea84eb43dc075416584ea045408e816484eb087c257856b06321dfc3bb83fd1c9a1cd425787230bbe24b490d8cc7043a100480a802117aa2e740f883a90ad6085c5018e892336155c13a840f0ec232945b48cc9152e01f42c342af804201e213cd01501d509d610b821f06321e0411a802103f234c41d48d1f125e349a075c0eb1405098e30192750bc237c2120ca4d142229145108af7147d08ae0f88b7d155631446758d0902b601f4604410d832a14e419b407980f234c2075cb7d155633ac5a88cfa808307c45ce81910081030e1d491fa815718bc69340a18ec21d7c66a40999a62347c0758d26808301045be40799a3e4eac6938ceb15ee33ea020caab19d6056c050403f8cf619d46b64021842e008201ac5a91c25008610f8035004200fc81f800d049e1042010c10d004201041c64021806a030c0558079006a030c39a802124b2044450780938d0e12541d793152a4d008603c803501860104010406d8e6a1e04287402184561a1c39a849514ce0084049873504e9008624a8019077e01b404c8021080d024e049844f075e1cd40f18a0e84571cd40f187d52a6501e601a80c301564ec401a80c30d0e010403c87a9221226ac17d822b12520552115c1971af101e60618035092a1a1c020810d000e1d2c29f80991cf2287c1158a67048207c403c86551eed090692c8111141e0ebc202949f2a4d01e611a809300f20bca115c4950d0e1e842828279065501e62ad883d195601e495541718bf222aa061c10d0e6a01041958247018630a41d340c38082043439a820d043a098c0b8824124b2040411580c305d21522061c735021a0104106821d04c605c41209259020208ac28c803501861c641f091111111030e115851919ae248400380c32a5a49341ee94211ab622646a9883f07422f247ea857d174108ae66b8921000e0abc11589eb0db10abe00382af05d350843249190855f248455e8d530e6e0e5a120c10d02e201041318cd7043a248400380350e6a08d41208ac504eb1e041a58318848309d4558824084eb08ac55b845f06920aba115c22b105900861f0802084c705c43e780348483) (ReplayFast.packedGroup 6 0x2540bb8223043e0dd40f181210c42168c49d41e384a61cd40f1417781f60254058821f02ee00348fb41e3a4e23b320bbc7350bce1c7c114879a816308ac1ba803f128203ec04a822b04221cd49388ecd286608aa04ac0fb007e0034106809503fe4fb43cb877712c205dc05880e996f203a2058c00d041a07fc9f687970eee0c6204ac00d041a4a9407d92ff095a081c0fc825901620b643cb87730eea1ddc0f191630129078e07d92ff040e00340f19117023a47fa0f1c0fb25fe17ac76681e284634bfc2fb8ecc8457087c07d803f001a1cd418b832f027a144c256899a843f0cdc07d41e38c8e03ee01f80fb06de2aba07dc0fb007e078c18b8132843b096405d899d06590836195803e83c71cd407d820d185601ac0f1420d81f600fc006832b065a005405d899c83c71cd401f80fb03c630ac766820984a60caa0f1c20901f6047408a873503c640f410641e3823a12c426d81e2841303ec08e81150e6a13641048b8f1875082607d84d90412047410bc00d0e6a455a106ca2504f1082601f873501f61364391800d04ed073631e8ae8821b4bb408641c1a28a00f40e6410d802a0caa07dc1c1007e0c64196877701f604320fdc68522110706a19803f0382003409c83190eee04320fcc00d0e6a41949f641c18e6a1c8c0e085eb1ca2181c11481e3a28a0736006873520c202cc07091d88383207c29f83c10ef506b60d686371ada01f45dd41ad9ac601f45d9418594b22ca403e8af482ef00346664171a8764f52049c0931a610566723933e82ab0a540604141a63a150c3cc40f9a006460a067c3770e6a0844111856f0d06033c92740ed8d921b1c06040cf85ca1e4c1ec40a78abe15745c040a1965e363c31e8da0807300e46f24099807a3a8201fc00d27aa41a401f409385ce2df203dc8e11a61019e9158067243501e6141813080db00349c8405b875a016a035c37504222d6202cd49f0809015e10a859e801f003c579867b164d0126880824320c1010609c8b94807f0034a1c40399be218cc5a0402f8c6e2b7a00ec03f171a19cc5dd400f8cea19cc578400d801e1cd400e800d03c2045c0e6400d803a00bc006836f0071007693d800c80371cd41818722801b003c00d87550f3e003200dc00f0036003648c800c803701040078735003a1c64013801b0be222aa00ec2170039008604e8a02803b003c81f80210092016467d872b00622df46988675003a015c05088f1035a34b410f8d1f0bc6327414185b323861b7c15540599852012402c802f822a0474017405983e2008490d892d049a10041a340578552003a024c07b00832464007402f801e1cd41068c3a803b2aac1b38c9c801f00743ac801d0a6e0074007802f24b2045c106853d0e3240543aa8773014d00be00e8275202a0072015c48b1ffd007600e802b06de087410b835b01f20cf2015c00f003a0dbc39a800d00561e84343874e8057087c015800d001e0b04007873503c620d4507402b803a1c7410b802b003a0dbc017803996f20d6c0c28a0e80570084015821f00d60102015c01d00561cd4007836f001a09ec124853f02ee08740178111167a205c4e88446805f49ec00e402b8e6a003c00e836f001a00ac93d8b7903ce15b420f89d5064e060c14a8dad18be012480d402b8e6a003c00e836f00720eec03c8a770e6a0dbc01c811d083e00aa00ec00f0e6a0074017820d00ae024c784405780da01640068057043e085c0108cfb019e02642ae8dd71b8a376c1f28dcc819f01b410f820d005e1cd41744059801e0074017857b041a087450c402f801e0074010802f042e496410f8117022208340ac80590d0e171438c80a78af6150420d91af278a4f440cf9427259901666988b7d1a3e34d46938c9d1a5a49e41419225039100be10b802100da003c00e8a9b00ae029c67d8101005e207c69880a516fa016405cc55d1a29029e92c801c80db007400782170c25015e614801d801e1cd410b80a700ae05c410f820d043a007426f831880af029c0368057042e00840078171043e055405288d90062050469a40a7842e029c036c0b9019e03b40b8821f00d903b602b802102e20e1c10b80b9019e087c10e88d90132156c69a8645128a08d467d81211072531452b857d081e2764076856514da2b92067c0b9001e083418b86bf16b102e60b882170042087c05c80cf013105c602b800d042e0b2400740b9801e0eec03c4057801e015c39a821f041a087405c401d83c6007205cc12d017105965cf844c81cf1ac45e940a7887e003a02bc21700ad00763c0877f014e00a40ac864907360072067c3f5155502e635f817080f315dc0fc4057801e1cd410f8079041a015a03cc021043e018411a881f00f202945558a031a12327467d87611d9501e6007820d0d7e3b3449e406b8d52003a02cc0a10cea1cac47588af12ca36dc65c81c31b75015e16086bf096a460a020c04d0131003e020871d001d010602087590e6a003c1bb806b001a085c10f92591852045c088820d008214dc195800b0eaa1dd415680b9080e487c196941b234a06c2020c04100d6003410b800f24b2040410f8c290042015c4aa816514ce1c64854842080af003c0358c29043e23640208021042e00bc1069259022e04044908cd700ae350465088bb11e623ac2a088fd10ee22bc2b782c300b234b42ec895280af)) (q (ReplayFast.packedGroup 6 0x11c080874b007e001c16c86770ace016474991f901d21d2c05281ed012d01660098375042250cc0238b59159e17d4a6040138e964f5c02c8063002614d47684013858a018c3a593d7000e3b9c43c8671016e0364154868f0ae6124c40f93dd069614ac15887e30122004ca7b823885631d74338836a85530b1405b80630e964f5c773839b00b102de031874b27ae3b9c43c80590b320e9a031c0590e964f5c031824f25820cbc09e880680c71fcc003874b058a018c06c80b70a4e54bc98088e311520f7439c874b27ae001c17b84950df21a4c0dfc34f0649018e16287f300b21d2c9eb8533072e1d2c02c91632a5e157c33b8533095a1ce42f093d704be0a8c00387e30416086492682371142227c44d857d10c6225447188c70ea214b403188790d120bdc0ee93dd0eba06fc221823906e2304a0eec7a116b61bfa031c55f08fe46fc37481370b861a6c34e81dd122241ca02ccf13058a178402c874b27ae001c77388790ce2018c9d8839c80c701643a593d71dce21e433882c50bc2001c154806307390aa602c85390e960e5c9eb406380b214e43a593d71dce21e433885e1000e1f8c031952f0ace493444d82b127ba1d7415482e7088501663a593d712321fcc162800707b24c0446e889b0bc21d2c9eb83e10a7e036405b952f073e53ac24a877500b20ea430043e1858a0f643a593d707c20f9ca758a650f42103c9ee8a7502aa08e21f3c2c5000e0f642f0874b2a5e19dc1ce43e1858a0f76003930111ba226c93c887887b3359c3f9405980b244b21e8c53507d22432056c0ad1e110f369d583be85ab1d2c01f82d48793125422543c78e6e0b644a383bfa43a296c67b40678a66019a1dac11108950b2e3a580a5021a4bd446e889b0e6e0b6433b8a5b05950b367e58345059a27e2074c21101d250ca1d9c14f09f107b69538815129607b2115c76d0ed21d9411540bd817602f436b42b98bf619c43e442778aee09dc1da841d057211321cdc00d0e960e6c43c82c522e20e9e1f293dc87370034003874b07350e862b18cf0873f21e416293b10ce217841ce42a9914a23f4154422b801208aa1b5c9c30bc215941b5844281c708fc1b580e287370364a9780b70fe50e5e10c820b01a90e36123832a81ab13cc06a428d95f203020f4d1fb115a12cc25881191c2a0caa031c539001a0eec81e80630f8e22e20bdc3730d020f240bd8681076a1074a9341b19cf6549a009c00d1d2e004c20c812503d20a32092c09106f215ec7f78125036102362bd808d12f50a3660b82ef051a4ba21c0c681083e16442ca8fff010e0304446872106db205c0be949286ab0d5432e4347807e1b120c1c373068e1c840c14367a752107462d42e58ade38241724205840a23f21a4c4af06910d2e1b692f48693169ca2840ff8d0203fa092c0f5024901c6a258071152a004a1a3c41f23d5060e2bd841f02ba534c0bf818314590a5e0138cbe82f70a5c0bd433d84c2492219bc519245d0c06265827085f315f45364155a45e14e417c40db883e1a0480d92f308fa036c3728693129a0c0433085a702a90ca649186930d3251cc5e84297852e0d62193d01b25e6125c822408f811e0efc97942f9883e1a04257916307760be4a4981d507010c164b989710fb10c0e1718ece85fb12b4a6085f504610bb658b834513f50b9e5f1836b153d0b668578b0e859b14844fb40ed832e03b43cb42c98a16264202ec75d0cee1c9c46b889d00ba2dbc588939519e901763ae86770e4e235c439805b00b908c611892c882833084164877502810b2639984ad18421dd43c08c36858717bc39142af8bde1de2156d39917c10a1e47e88c7050e2fea0ccc89d2499058e0b4816303310aa64c484ef268d0a9e2958558852b178444d91e084f714c4547403b8ad600ea11dc747047509e63b2896884831ea412042778bea31f213ac4b1059909b625f847484c70f1c17e42598e52414a126c51f1d95085e10b90d884931d0423241bb8ac606ea121c49f0cb1090624f85691c4d08e66198bea84570bb43a8421f8b22108c17c421d854e168c42741778e4e05dc46e87510e0e395a0bbc87102ed0836390845729850826065892c840f075c9b341fd981e302c6008fc9180507e61e283b302f504a60948b530cf62ff20f1c6730cea2e0a094c6730cea2d22065c0cb025107063b08b0c82ef133445d41658f523da208dc34513fe27f40fe8a00821b1d2c01f800d16421d2c01f83451409037e2918438819f1abc2f7877710aa3a2c55f8658812b2c4419d8c42807f033c01f809503c6044408b82090161033e04a8735019e078c08880df042226bc6d98b9f2751037e0f18095022e059401f800d1da9033e01f800d021a00fc04a816503c61cd406f8211019e26bc25d839f065a00d44ce40df8e6a059404a81e302360ab408b81c102ca033c04a83770e6a544c34882230422037a0b2c03f012a078c0888215001a1234090c21d0655033e01f809502ee003439a81e30222045c067857b0d023b54108809118b636cc0b240cf812a078c08b811b022200fc0bb81210e6a0ab406781c1801a3cd410b84b50a7e07020f1d259012905de39a8229042a05d62f488aa82430ddc00687352a261a0c33f8121022e3b52090c1970f46164c18286c91c21024e0498b1e81f70844058c54102e90256058803f01f6) (q (ReplayFast.packedGroup 6 0x3bc4fa85650886177ca1040efa59204540f4405d802626d433c810d0e6e001c3a582ad00ba4eac07742ad801a1cd42fd8571055a14645958ed4855b269439b800725ea48d446e89ff11360ab425782c2855b26d44d2939513f907b6011810d0eba0034009800703da0ab416482cb11ba4bd41698947136a27e44c684ad0cf2158400d42d3868a14b458a42cb8e520b2c1a28aef1f0a2c52165c729136a3e144fc42ad83da008c0068735002617ec154d2591e6a09e64d78233840650820f6c023021a1d740068013000e1ca416692f511ba239444a81c9059207b433c94f325b22c520f6cb7116e6037c4da41c98046003400985fb023f4964031c0471da9008e3a58013000e17ec0f681c900c609e40118acd023e207c17393dc823f19e406c874b0fc6248c2fd952f223243dc03e83ad1c4a4022011c6172592047c011823284f31d2c3f185670aca038ea97916301b1018e3a581c90fc6004c49181ed000e2b3433c8063055203649d580e313862f8c083827904990aa6156851905510ab60098acd0cf20b4a031c74b03921f8c0f68013000e159c2b2952f01b2207c19b88e7095e018c56642a98ae21d2c9eb80130bf62cac1c6823284e3001c3a58559103e4f72031c0c300c507260f68013000e1d2c3948acd0cf209c406c82a9039214ac40f89c327ba0da43ae88d708864024812871709920c520e4c2a90392004c566867903da001c54882d4855309c406c81c903da001c3a585632a5e48648c8858f096a08e4207881f27ba0aa428c84c70fa6489c43c42a994ea28c41624271839207b4964811303d3185c399827b23224c5440741c980262b34003874b039207a49d5827083d307240f6874b27ae07a40098acd000e09c616589c317c6516446e8dab0e3a2f320e4c1ed04e2207c06c874b0ac654bc9d58013159a001c9ee88e712de2374154871d11621d2c9d58013159a19e40038bcd055a08e403185e305060ea432981c9081e196c43c42ad91361d2c0098acd0cf24f5c003841f055a0b148fe8f4e855b17bc1c682de855319e4180895884e307b43a593d704e207a628c81e907860e3406a427183da207c3a582712a5e1aa40f642718e3a001c0098acd12de237425782711162239c33c8bcd055208e403185e3050610c432942a9800e004c566896f11ba12bc13881ed11361ccc25f8679055a0ea47a782a884e3226c1388e8526610b9e90c824104721fbc43c42d58e9615648b893dc85530b0c16241ed8026001c3a587f303da0aa449187e30ac22b3433c82d501b2251c0718c0d13850b5600987f30bf61ccc25682d50a32085c1e1804724110b560098acd0cf21d2c3f1856105a7248c16942a98fe6004c15480d9128e15745488013159a19e4169c0071cd10b2e33c83691cd10aa6165801303da29e415442cb83da1fcc3a5855f0563458ca9742a98af2001c5de91ff07520ec41e18113103a203c11c41ed8fe6004c003874b07b207b449187e30ac20aa20f6c3d90fe6004c00382372a5207b406c855d05532b3433c8e68846f0dcc55741ed802617ec5cb41d98752406a077c74b007e003400980070ea2237444d81ed01de001c3a888dd1136004c0ec856514ba48d499891fd154d0766003875111ba226c00680130bf62dbc9ca9235266233d467b83a90bde07620f6cb11124e2944590875d1689076697986a7009d03be90e86051cd20ea41b0863f064e0c6205bc681083e406c24482d30e42524c8f981d5284d02b667b855d1a21018e3a888dd11364cc202ec00d1c96208c05b8063015a0f6c16a91c30eba110c2f093b5134201746734063801a392c411872900c60f6c16a875d20122164077851d075a3382077ca9d16de337c82f8ece815b1cd490e8e6906c224d431f40638bf60764734405992c62faa009c0590026018c0f680ef042202b407440ef802604340f6806300b20dd41089433008e1cd424983b5046e04d40774237aa6603dc28980470e6a001c197800b0e4618842ef840708160ea428c8bf90c0103be009800d0592043439b8063000e4ec490e80ef02361ee467b8b3125ba26b2077c01303da018c1ba9433008e03ba0f6c013001a0b6402c82112866011c0f681b90a6a08dc2cd859705520bc445e42a980260844a1980470372043439b806300b2003439a800707a203a40888a25077e046c54683e5163907b6009800d05b2004c086873700c60844a19800d0e6a001c3a581ed079a011c13bc5ef115507b633b87372762296c1ce85e114360d1459640b78e9600fc473406380b2004c1089433008e035a02cc013001a016434782d90d061df40868375042250cc023873503da2d6456780630a320c1a02cc013042250cc3a58059016e30a408881ed068e011c1e441ed802604340068007078d02de02c8013021a1cdc00380b703da03a40f8874b014a14fc90e87b51eed07b63a5803f06ea0844a19800d0e6a2d646158c250f5612545bb40b780b2004c086800d000e0b641e38013001a01640868375042250cc023873516b22b3c03180670599018e33b8737000e4bd490e88dd11364984483405980260844a1980470e96016461481111e12018c4948347012f112c376935880c7004c00387352866011c40b902b0422003405882ca80b3004c1ba8059026608441ba827716b10166009800d0592043439b875d2866) (ReplayFast.packedGroup 6 0x8f41b98bc6803f00342cc93dd0026349c34f85e3095a15c47738b7d003e01e2061c6172592093c169824480df00d406f8061806a00ec3fe83a9001a16649ee80131a62246469380ab0e7e1a6449f8899114606fa01dc733006a032c01d87a3032e3c841b88797065a506caa3902106bd00ee0658013006a15c439989191a4e00ec2a58b7d01be34b400693dd0cf20034427857d14da103c4c3806e8077003448c80131a120184696803b01a90186009800d27ba1d7401a80610185032e00980350076246414f8d091a4e036c0068d2d01aa4f7434f8c9d00f2032a06fc67d01bb1ea424f8931059e474206dcc9d0ec215c439984af043e030c33e816f2212003417b8d9102ce0dea061c4af1a4e34c4061892e81ab19ac9ee87410e5234c434b8073184e2762065cee716f9007e3b482830c9e22cc5f7830b003d00ee0068035095e00ec59d952e807712bc01a800d0075018600684af02aa54bc01dc38d0ae2159c3f185391bba035201ac0131232349c01a803b01be02e42f0872901960cb409f80611a5a1d7c33580ef11d61e842d585ad115e364425188830dfd0186009800d19f6349c2f085fb06e204b40308d310156036c388871d0582222c06e952e81b733ec39488bb125e016c46383a901b654ba065c00d0172349c39493dd0eba1cfc0658d2d0cd61a7c475807313b222bc207857d183e1e048ce40cb801a33ec05c8d270196039c00693dd0eba33ec2f0824b07520eb4a9784952035032e69393dd0eba032a06fcf210a7e0294009800d1a1233ec05c85fb01be08dc1b8812d0246222c0308e4512c9037e3a285e10026003439493dd01be039e33c837116f9037e3ae80de818f1ca433881c88077004c00680e71a5a031c01d8c9d0ec200d467d80b9123203bc3d0952b0b5636448a186512a5d03be335872911e234c40558a3a81cf031c01d8013001a327401a80b9123204b43b08cfb1a4e1ca4055805b058254ba063c013193a1d8401a80b91232349c05280c71a5a19ac009800d19f634243a285e10e52037e1538bee818f004c48c8035007602946848c9d19f602e4255800d1a4e1d842f080c72a5e039c69880ab0ce2110a01dc013001a32743b0803519f6345401d8d2d0cd6280c1358bee8077004c48c80350076003464e8cfb0172037c33e80ef092a4b1c25a81e5124903be009800d123200d405c8cfb193a349c3b085e12a5e19dc1d6824a81bf349c9ee876101971ca469880ab0ce2020e49782ad00b60ea423e901b2a5d00ee0068d2727ba1cfc64e876119f602e42f08d150e5217ec68480a50a7e15fc25580c72a5e00ec698849501060ea420283cf293e51c443e81d90d0e549c13688ba81071d840f6830b17dd00ee394867105e100d60068119007600d438e812d043a3c8201ac00d006a0ac4009800d123200ec01a82f51a4e4f743ae81190e5219dc4758fd5010634b460a8952806b00349ee803b0232004c48c8d271a2a00d4684857f019654bc532840f01be34b43358a6c81bf12541b8817b087d032e3ae800d00261ca433b88bb11220a6c06f8a028077046439985fb007612b4065952b0b5636442998b5b03ba11bc3448216819700ec009800d1232349c08c80350e5221b49ee91632a5e19dc4758fd5115e032c6968953184e308a065c03b010714cc256856b245637741d88433101d00ee08c80131232020c6938035007629940738bd3081e28cc696403b9232020c08c85fb025a1ccc00684af02060824065803b01de06040c34103801a11845cb40838026003448c8d27023200d49ee8645010619ac33b8d2d02aa54ba041c00d27ba004c68a8d090afe21b42f0872911ae22ec4ec887f0d261a7c5f78d2d0cfa280c64e8523061643c420a871308fa1dd437c808305ee2df201ac013001a345425785610fc6157ca97855b0e6624f4089813d25da459c1a48035071a040c0d480c103424c44955413d801a004c68a855f2a5e24f425785610fc6156c3b493dd14ca055c0aa840f033e34b417c85528233004c00689191a4e34543948d310ce202ac173811905ea458ca97847f055a4f740a0832b07620f0c1968247027a00a2173c013001a246469886710e663454394811905ea0b9c9ee8f2106e20cb4a0d835b06be1ddc3cc879703ae4084aa342f59a2a158414dc71d0fc504660098919015634c43388119193a349c3b0829a85e334549ee82e79a12072469341198026003468a85fb0abe1584a9787e3077624f408c8113071a00a420d93a9172d02ae0558d3085bf178c3388bef0716327216accfb170e342205cc0b919f50b4e0798c0683d307a4450425986160962165c2cb16aa0d945ed42cb86d20d8c5b442c38eba50f2045c08b0da10ab63ae8699257907263a2869903910a9e25588b712c907b625587450b7907a643b84d083ab178439485fd257222843888a70839315fc4ec415d9ade0eb46d240a7814e109c5c940238ad6008a077c56b095e114c17a405da3e605740279493131607546f94023895e31da009c013000e008c006810d03920b2402e834515de249c33c80ef1622159415340ef804607b407780130046003402e834515de19e40e48927059207b408687370eba1d2c01f800716261494416856705b212bc0aa8b1b018653ea02ec023001a072416481ed021a1d7439a8013000e26d44c6867900ba)))) (q (q (ReplayFast.packedGroup 6 0x844a19804700aa156c397801f0a8222ac3f38c5b03c22e7c88881210aa24ea4514857d123616242098d52820b03bc05e8211286601542ad819481df03bc00f80aa81df03bc3ac4103867e27ca077c0550aba007c29d8b1117c20cfc2474087810e2942068c67101a1015600f8055017a50cc1ba821118223ed409080ef0266405491d94330e5e078462d872306560e641f182550016124484940ff83e2144c197800b12f903be10882230e5e09da02acc11017a007c2fd923b01561f7c02a8be101de405406d40ef8e521d647da851917c612ac3a0857f1386037c073c0e702be054c96f924a81cf12ac2e090331126053c90a40df8eba25b40af896481a318f434c819911920cf4373405581ce0cfc4fa9015067e007c91d87db0c7a02ac2fd87df01b61d7406f860b0eb23ed428c89f709561d042bf810b0b16021c4ff80550526151a02ac57f0e821d7448a872926fe2794475900912da0a9c4ec909521e20dfc43d83ab037a034402a929c81cf007c91d85fb0fbe2c443aa879f01b61d747da8b13134a2e1c35e83711e41037e19f83e513f9036e59093c917e103564fe833f17d1031e588855d162902f660880bd003e031a065c139002b0cac00a832d0176050a063c5fb023e030ea848ccc817b007c2fd822c816f2ffc5a340ab962a2f9419f89f8810f264419f8a6880e71d740e0405383ce048200fc013001a007c029923b1552021c38e8c9c80a7004c0068053003e2f0c0438c9d06e234b448c8013001a021c64e8d3106c2349c055869500e5021e1b18bee80a714f40294073a4aa0562029c01f00e6014c0438fb51e41021e80a800d19821904151825f12321b340438beb017a01643178fc302b20d345e6408786c62d944a8894f010e324a029c07306e24054006801f00e60a8c32080b717ca2464006801f0c8201cc15180b7017a330412f924900a624dc04340bd801a2fa205bc01f202a0d8c4a789511926097c64f808712322d92043c76b0c5e493434c82852492226444d82d11faa231c4c486e50dce16048254073803e003453c406f8ade4ba404893a9040206cc10c8a1680b7107c2b68a7b0aa900d620782f8805700ac1b6805c80570db407f401f803e3ed400f9015003e14f400f923b00561cbc006872900b601cc3ac87550a321dcc3ba8777006a246415c80790eba23cc43b808700de021667f8cf1170e2f92037c2b90e521d7445d88fd11e20214037408781062faa042c6970da2340c3178a3a810733dc084874c80f333f45f88d2f1a161d7c5c34035871a00342fd87690fce01e4366808304ba345c6898d0f0bc218bc39f8be519fe33c42558563021200d46718f230752330c2fc8f2110920a2c0d888bf08fa2312041c55d0abe33f467c8cf5024e18bc6778cf719be15fc7e482050d6901e6603941b001a06bc16991a5237501ce608801e80df1ca46998d071a4a1d042bf82b91a561a7c4ec4023a836081c011405b803e48ec015800d0bf61f143ac853b0a32280402d872913ea27fc50289f713861d7c2f18741054d01865178a47139a288c3a282a680b727e43e6855d0abe288c50a8a1d1326281c2bf86970e82178c3c492f711fa103c44d88b124ea0ea49d4871d136e39544f3403b8d2e2762015c01f202a007c7da801f0a7a00aa01ac1e9127d00ae015801f2476003448c87590a3200d402d85e100c219c431780730eba1cfc01d806f17ca33fc67184ab049a2a840c180b719260ea412c406f8c5e1d7401d86710aba031c03780b719c101ce28c80610c5e19c468b855d00de342c23380b719d901be39483a908024ae40ea81611c1d0186699873f1a2615746838bed095615fc994886f10e221ec448946e80b71ca46948d0f0eba1574692867111ae21cc681939f17d100d64fe8a01006a27e4317875d007619c4394855d055a0724497847d03b2282201ac62f0ce2178425f8729139a28e4517855d0e8a119c1538a130ec227c405b8183075204140ea402b803e14f400f923b12321d6429d8cf519e233f40158cf9018e33ba015ccfd0ed2157c67c8cef19be18bc7e480b7052a23f200fc035005645c40158013003e33ec01a8241001a4f740098d3100b634b434b89190156464420788e880b7004c006875d055e349c055803b243254ba01dc7290ac6016a015c035103e004c00689190076007c01a80611dce299c5be8cfb1a12349c9ee8d2d093e1a7c3a2802b0ad219ac394813100e62764141840f0afa32749d682b5063e1552015c569093e1ea42b185652a5e1f8c3438e05011a043c72f80bd08e61644417802b033a0ad2030c013006a003400f8cfb00762464030806f0ad219f49ee875d0f5234242558729093e3b9c4d5910916fa1acc33c8d9111ae225c38e88730a32222c267406f801a32749ee875d1a12349c3a285e109561ca47738b7d0cf223ac45f8bee80c319f43d4800d0ac61594a9787e30932107c96680871356043c3eb403b803e246401d80131a4e34c469686950bc202ac3388cfb0e52018403782a50b6602145be406f801a159414d4061802600346968cfb14062fbc08482de807700d440f8013001a24640558d271a6219c400f8cfb006a1ca49ee875d010600342b185652a5e1f8c3408493011a0e041c682e4803f00d400680130bf61ccc2b8803b259201bc69680610186007c64e92ff0a96) (q (ReplayFast.packedGroup 6 0x8e48c8fb5002648ec68e8d211a1a07cc5308c1100322a2c68081c91a3100163978031000a1d543b992f100921d543b992f10bce1cbc127932d28020e5432140059f6a00146898d170eba00c44918c110fce008c04289f8804719d433481e310362e92002c0050fb6013c33a8fb50045013e05b8aee8047001404385610fb6036c01889231212008ca4b87eb03be07244fe4023806200143ed89090246021c2b080db0eba0bfc49181f10eb2146402686cd00463ba44b687ed1e2e08fc5f1404d8e5e1874024d1b1079500167da80050eaa1ddc55740059f6a0012011c6cd0e56049c733400580621d543b9820f124607c439780490046048c07e8017009a013c02a85e9000a0caa02ad11f0f69013e78b88ab0bd21b340c787f51e321b6c34f8d2a809b263c33a80c880931d6428c87550ee6083c3ba872f182203f400b87e7009205d466b404980925254a4b94990fd61d044798881065a10541634049824607c4024872b0e061cb44e28e3319ea33f46008c0b029e2bf2024d2d70afa12f453d85528047008c196403180263434018801312321eb2018c1f312463ed40098a8103e2304409189971c6e004c4cb8cab024600643ac85191e2e00c477492d70afa21ac02d86dd00871b3478c40418ac22a8a018c019157a22ec96b8ee9112221ac2348463141635145c38bf6803f1cbc26b872280331cac3968c0480270064082801f0bf6004c00dd2590222045c07d811e8027004c00d80670209006e082801304460064195825301ae00c2009c0550026041400d80310e6a007c2fd819100f633343bf8d2d19f604e4195809f222e010c054865119d500e64d8803914b100de6158ecc80370064082832b04a6006c92c8111022e02c200dc019020a1cd42f7832b04a600c400d803728660dd47c040378bf6004c00f8055020a00c400c87350bde0cac129801b0e4612a401f872916fa064466686790efe1ddc1b7824310da3fac69880930cbe1a4c3118139001636cc242804f108a22ec46386e70226028431e80cd1361006e39a85ef0e462b3c259811d006e22b200cc031020a1cd42fd804d003630a41bb9259022e040400c804104220ba2020c10500aa00fc39a801f002617ec0208b1f023234b467d85fb042e04d425481bb19d50066082801b24b2045c08880310aea0ddc00f804d00aa00fc39a80130bf605bc5128817096e06e458f8c5b03fe0bfc00c832f1d421dcc9fa80488037007c0828031009a1cd42fd801b00c603a466687770f023cd407c832d0e421cd409f93f50749010659b804080c700c400d827b0099006e0828031009a018c120801a80c70bf4074401b8026007c02a81050062013469886710bf600fc03181090322024c17f8e6d1e6a04e411895330efe00643908203102e006c01b804325e62112031cb370cfa14d488480dd15aa03a43c08ccc809b17ec00f80cb0209010604982ff026100e6599824d165d006617f8019045e0b5c04c4019803207fc0208ea1085e4182018c105009a00c41118735042200e4a1981b900c604446dc406380c60414018806786ea04ca01cc105006208441119433009a06e4080806b00aa00fc39a801f002617ec03180e9022228940338119007226c459a8b2f0a52151459484950769019e2758d2d267e2264457866b140633ec68a8d351a4e14a439f869f1846151422d83de80c70414018821100ce0136026810500620dd410882232866015439a801f00260cac00580d10a7e029458f806304e609bc75482bd1d0e02744d781e118e902760f885131d263a7404e8e99031a267a031c05500260414018943306ea084402680d10a7e088c03181110161018e0f8851301e1013600f810501de00c60828735003e17ec79a804d006209e492c403180d6018c009801f00aa2df433c8105007e1ca42fd8191024201ec0188ccd06de0e3c067886d282e1dbc40c80ff03e226c47808a59165e2c2c5a0810705063c3a090cb1f023318cc69340ff84de32741558d2c80c7041439a801f0bf60134154804d00aa041401f801f002617ec0c88063006233341b7886d16fa19e425a801a80f7007c031c5fb07210136082801f0bf6047c02a8105007e004c394819116fa19e4031886d0099018e082801f0bf6018c93d404d9406345469a8d0902b60134291896c80d7041402a803f0e6a007c00985fb0f5601ac03d9259008e34c407f8c5b023249c459b41198e6a4964088804718b612dc5128c29007e49c436683871fe244447e3936f07ca057207fc5fb046608ba03dc055003e004c03d806b00aa0414009811906ea084403380fe8233007c009805505fe024c09040d196c20fda035c06b00aa007c08c406b820a015400f80130bf601ac6149259022214fc052804701a2084405880ca81a3024c17f8f9680d70344082813d06ea50cc02a8735002630ac03580ff81fe280a068c10500aa00fc00f801301a104c6366813081a334d46988b1f01a2349a09ec055003e004c04982ff003e17ec082832b222e011c93d8feb020a49ec02a803f00260cb48cd80230a7e029464e8f871ea60d447c94131870e3e62090c1f102b63d9208cc01300f5044e0e68a588213015400f8013163d041602a801f27ad039e2ae84ab0e8215fc07340558a7a0152065c0cb01df50cc1088120817b2f8419f89f480ab48ec08280ef017a) (ReplayFast.packedGroup 6 0x38bc02a87f1058a001443c801711fe255200bc0310e964f74003804d25ea236c7ea88e311522374458800500aa2b349eb825f06362b8c4c481cb002e486411c405580622b343a580552a5e19ec9ee8007000a004c717806100024f5c4e380d90ac62a442ac40558062004c717800500aa1ea424c806b176a527c24040558062004c717868b000a018400085750e964f7439b93d7000e21e448c83bd0c3a0b1405082388003001401880131c5e2b343a580552a5e19ec9ee8923000e1f8c2b3855900fa1d74393876f0fee058c87b93d71386271c091823f000101863a593d7138e4ec202ac0310e96004c71793d7000a1a2c02a88790f5212640308a6f1e66381408782fb08e6030409d944080ab013401880131c5e00143a587e312462b349ee87370eba4f5c0038675105a15944e380d8809b00c40098e2f0e964f5c0028519009a01549d84031806201d4002408396262f8c19f89f680f32c3c0818bde80eb14f49eb405981aa2c62027cbbb15d23b3c6b64031806200144cc804e80ab14d42884031809e016434280050f52015429e80fd2212127c22e89ab006201d497c8b0903ae510203acd711c1101ae34283bd239500c6004803080b3013c398806b00b2001429e8bee80b30014027853d1a12015467d8d270e8a2df469886750e4a2f0c02c87a300ba54bc2b180310aea08dc64e876100f203b433f84a103d60a7470e4031aa5e2df43f18123111600c202ec4930d1600245a186ab011a069c7f64059800a013c29e8d2716fa34c433a805519f62f0c9ee875d00b254bc2b182d514050166240868b0012103c20f80fd1a5a0be47044055809e271c002404f800a004c29e8d1e80132ed4004403180fa43dc00040098926120434583bd14a607da002c009000a4f5a004c04f00121fca00bc26500ea017440290fe8013005c00487a125da021404c4009802e013c003800500120264018849d11fe016453c8a730e4e21e4162805504721ce445d869502a2231c09b80e28063002405480988013026424e8005009e02640038a1f006215842ae855f0106002411583bd0d16156c00389ed19ea15340508cf68063013c00b8099143e001c393803101620274004875111ba153402c8a7914e622ea04ec0b1143e0f041ec861d14c61162018c099009e001c00b8a1f006200242a6805500b229e4539882c8063001c1e080a50c3a01645394017813200c4342895b000a4f7402780990062027434280fd0bda001c00b809f0c3a2f8c6ba8b88802f013c04c8031013a1a1407e85ed004a005c107800717c614842bf8b8915ce1a4c6ba847d28f64b1c37c91e70532521ca20409d800a4f740278343013200c4342800701fa17b404e848f000e0274004896f11ba236c43d87370eba0d0c39382c513ea27dc4a584ab0afe2e2418884f70c2a234204ec34307820b144fb861d17121a7c11c40318062026400280a9013a4f72054c04f0ab61574a8880d8813b013c39b875d00620264003849d11fe015453c815105ba33e404e8cf4806300149ee804f013200c424e8007015102c609483bd0c3a0152054c879058a1a645c48be2806300149ee804f013212740548343186a00c44fb40a98eba013c00380a5868630d456689f706d219d44bf409d8e4e0272050c75111c61edc1ab409f877a0f04336406ba582179c03540318a42001c2bf87bb0abe380434c8a410062283204ec55911760a1a04cc04f00f7004c717404f809e001468a405d838601d41408382809f01ec027818b00b901ee0028bef009e01ec97687a100ba0216342845d01fa1414146407b809e001402e8bc30d0a1cb468493dd16fa1d743a0857f00f610ec30e8d271a5a19bc34f8a6d13b2257c20780b914ca54ba03dcd090e5a0ef41e0952f014a33ec05c867b1c39013e027800517dd013e03d80050e5a016c47f87f1009e016400282cb128a34c45be8d271a5a327434a85e5050616cc2ad95110171013e002807b00b6013c47f89450e5a2f0c9ee8d3116fa349c6968085193a0bd447888b5183e0cb43bf8a54810b179439f869906d219d4396830b03860a0c95d88b50b6605b4480855b284a1e2203dc00517de2464002805d17861cb46988b7d1a4e01ec03c85610abe02e4041c7e32a5e018e1e0806280f70e34398861d0bd20f1445540798cea34b479086950bca2d7464e406b980e4ffc3214063841a2ea2030c20f04420edc014405d800a016e0098d1e80b32f1c85487771c91013e39887af1ced013613a89a729a901262bf802280630edc2f4805d097a190a011c5bf248a2622002d0150e5e004c01187ad0eaa1dcc002804925e1001600980230f5a3ed43aa804d14f21ddc3ba87590a32242491d87db009e19d405580050e5e00c400a4035817a2c42011cfb52476001401187550ee603f419687770eea06bc09d899c806300c42ae8cf519fa33dc0be8e090bb612f401a91ae80ab447c53e40318e3a335c02a81db1fb61c8c2ef803117e21cb403c806080631c7466b805500b600c402c80630e561c0c4e28c0102a642aa031cbeb13b216cc39f8b4e80b7335c396805b140233e406f8d0680b71cb447888b511e621dc02d82b70106037c34b85b307aa2dc202dc9fd039227da02ac05b00aa2fc202dc75d00b600c496b85c10e56223c67a8fd503f9016e3ae80558e5a4b5c018c57d1c11))) (q (ReplayFast.packedGroup 6 0xfa027c93918850126580855d1605010604894230e5e08446d98c5b08364ea201fce710742338a015c049123600ac024883f008216242f2800111ea00343368309202a354c3f385db04ba1da42358abd007e18bc2be804f113e22a445a87b7127e4d1c11d864d0e02255c373842d08aa116c42e85b501a61614182404f8e861f9c3b287671202235491b84a923e201361be828a8093156c80a804100561f9c1bc872f00421a3c04880490712082c40385f902fa4f3c0d940498fce02442ad800d06f21224024817905d6398c0d993cb1986014a024c48918be0bbc9748289009201841d7804e809300841bc872f275201bc20d8649279e201a020d01500561f9c024804d216201442f985f1054202d405f805301760102029ce09100d0146313862908ee4f0a026c0890fcd01263f3855b00560124704872f04160864762404984161cbc02485f1009a013e0be8806809b1c841bc8b911cc6155c97481d1082e0bba020c3e90b5d00ae00087e706f21cbc2ad868304360e8c3cf802b0bde0104026953f0cc501361488049843222aa020c0410fcd00ae00687e70056010610c820b05c900ae34187e70afa00fc20f83550e42023c015403f8eca1da43b38abd123623d43368d530b121d0c18485e10c5e1ad44c488fd113623447a784c3086a337a01cc03905b601c201cc8c125d100de39787a5006e00e43f3855b063900e63f380a70d0e493a01bc7e706f250aa01ac7430eda0df43c588fd106e531c0e288d2805f2f842ae8be4804300847f783791cc603d40488385009900861db804d0e6212f470486ad1d2e181c391401f8cf6064a00ec57f1c2e1b4200cc7290031006e4a4884a802b003400a401784d209cc751400b8016005600081708017076c809803d0016418405780e1002a40547da853d0656262c0098d3d002e0fec0a98d3f1e6e3cfc79785bb0145005601e9061015e076c00a80178002054c0b4815f1e7a416c78d4015801632b419585370027051c0a280af22d5003e000814c8013146c2bf855d09561b4485588fd120621c444a814b2585001657f812f16250006000800912c20012004c005000200340098fb5003d001e80a803e800b000400380050656179c39a8253045222aa003c001000e0014006801a800f004c00080070012019c00680c3003d002600280010656094c39a8036800f004c000800d006a007a002c001001a001492c811100290016000800d000a0894020803f001204041148039002e1c9c003850d001e015c08a89a305b20b2408693330eba0ea400e82cd110a0c0c0fd401d9c9626e4029400f8002010400b8005044a00e40048317003a003401f810d001e01740f7401d8082000401f80170a1a001c00282250072002418b8229042a003406b82d90592043416687ab0ace0e4c333867f0236012200bc001000a08a40048041001a005c3428057022a03dc07980f513464ccc18b803f001a1cd40b2853f0042014483c81d2802f00040028225007243dc020803f001a0bfc04980170cfe1b341c38e77026239bc778804f030a06b40174017800200141128041007243dc00483170452085402a8845001a089404982ff007e00740c88e9316fa005c67d8ceb06ba1cac13f8fe70eba173470f4055807e035c3d5839280a7392c3c3891d0ab233f2024c927057e20b201cc005001200041de868b001a268c304402183e20082007c75d27560b6411a8053001e19cc33d83451379002602480010012001200bcb7d10da024c6758cfb0e563b3c555400f846a01cc00780530071002618c8781044a005c2f4832d283600245c84053800e0b24179856705b1012600080050082012429f800d002a005c012860701d6451200bc00d002a1cd400b4049845208541e083b8808300140008041001a24240294041800200d6a848318800b0014000401f85da347a002c00d01950006000800500e9000600293d71f6a0004020868d000a4f5c05580830092179c97887590752405428c80db003e00d41f9855d00b5012600280ab27ae48ec3ed8083008201540008059202a1d6406d85190afe3f244818895274601e41318035185e157423e804880ab001402a923b27ad0156000804104260152030c56d088250a202ed2a506b1015600080410d1a00149eb80ab010e158402a92f1075240543ac80db0a32026c01a8fb507e6020c02dd3730d26022a02ac00501561f6c9eb804100b23ed44848083006a4054255851b01b615fc34c812b2155013610982270051010600280130f590016000821b00f6000410d80131a3e3ed4000821b00f6001410d8000800b001491d805a80631cbc02040058002086c002853d00261c6a00bc1b50e450016000821b00261c6c018800100261d5460887591a1a34743cf8a8b0a32001400b81db08fa11fc6728023824a3a5a00bc0130e96343468080171a3a34842bf80231d6d01063cf8ff08063000410d80131c5e34346808a810082005c00290150e35005e28c85230eb228fa002c0131a023484686857f1a3a17044478fd51f923ada000c005000245c40188acd000a00040098e2f0e964f5c25288790cea001c03089c71232017406c952f0ac6005c11b86a302ee0bcc1d4861d14e5005e4918270800300c400280131c5e00042ba8055002e1ea434291090a6a127c1e989aa802f00c43a593d70026) (q (ReplayFast.packedGroup 6 0x27ca003c00b0afe2082000c00f2476003c3ac80010a76006a000c00f000a001c4e1800113f600940239015140a00443ac8519062600bc7da800d007100460079015004e00bc0028a05002219c44e1872d0eb2146416180128023157c010803513e500060078005008e001c4e1872d0012000480a801f004e00bc5028743002227f4015801d002a157c010856113e6018c4c8401d8cea0072015c0050012001c4e18369003b086c4da4015801e0724009cfb50071004600787590eaa179c3b9860900221a4c1f986248023003c10d89b50cea00144e183690bce1d543b98609202a281439680111d860f040104011801e00144e1821b0bce1d543b98609041e4054502872d00223ed448481f9007200842bf804a801b492c255886f001721ec7ea857f0039001e00180058002003c7da8005002a00ac00689a5291e004a002c015001a269400a800d000a00ac0068007001649fc7944007801e00ac7298e4f001a009c01e8015000e355c13e816b1a763a440ed81f1279a06241bb81a50336068c9498f251dba3c9c01680c500ca154c2aa87bd0f7e12ec2c687e90f9601240b9808100fe0d9471f402b8002001c006802b001e4e1c93d80f5007e14ec0bf9530802701340098e350089013613e927f039d012e4c689d8803b00743c640299c12154c25d8028803f007c0174049801a2c72023c0031401010e3aa800e807327dc00a8039000500f600a8b14806b00cc917402b802a215a00ec3230e91006e00d800313e9006e00680151621005e80a800e802b005400b800e802b005412f80012901005e0008015006a006c036825f294e005c9cb8041004a0ce417082510096281400887430632011c00e87590bce4dcc3aa83f31c41007612f89fb045e18f484794df13fd006e01a83750eee1dfc12f8001002a529c00b93970082009419d801b04b6095c17094dd0eaa34c469a93e9193a2df49298d2c803707fc00a4017804a0ce400e800713850056012801506420984134801720263e5200ac01b00be005200dc025067200744e1800700563a94012833904be000400d94a524f600447c1401b8056006c012402b802a003c0128339003a270c137803d202a009412f8001004e00ac830927f202602bc05980e11ebe3ed42d78f79028e16ec4b3401584be3a8400a80170082009419c825f05fe0acc15d800106b20042020d23b001d00d600e80031385007612f8042802b001c004c0150007003c91d8025066a003c5f6801d202a2fc400486930d2e1a645f5800317d100260178025066a003c80a8bf11f6a2f8c2bf812f00820074855800909524bf45f0401d804a0cd4007801d1f6a2f8a00ec025066a003c00e901517e100760178523004a0cd45f68bdf0ce611fc2d881ab0eba15fc00e803504924e8c0248beb06fa22443818bcd11761c741944029a01e00a2025ca010672313a024c5231255010e0008d948083146401fc759001d00e60068b12802f005c75782671f0500d634b801c806714ec007403188fe00be01380011a6e00ac0138be48057009c4fc800d004a009c6e74025804e0004623801f005e00d4007923b001e1d64012802b0a461ca40188001189e19c401c853b1885009600790150065007e018802b0002003c80a801f006600941db806319a2310c5e08529006e31142bf8741273e01044388153252900ce0008c52804b00cc00f8001004a1cac3968c4318522f02019c00118810096007803100560004012815302d200fc01980011782003c2bf8741008224246214041a32a4e7a01fc001005600940b4801f006208946148b57188619ec01b8c450073039c06f40379f6a003a012c025006b003c00080339f6a3112012c00f006200ac00085230afe1d042e08891112621c443f890918860ecc961401f801e2424012800f202a00c401580011882310c53f8c530e56041c0ef875d003e08945e0821b1b29007e53f8933003e2d5a012c033076e003c80a80310002310c629872b006a2f04112893316ae545c2ef85e70bd21d5462693e7004a1e945af85b3050630e201ac00f202a00040158a7f03be00cc6218107004e07c418781232a2e000462985e70bd248ec9f38042806724240074031801e009c010855f00024e74620402f80023122015c001139d009e29e800e802b0004013400f802a003a013cd951385009693d836f06622b72010c0210056009c18d8033247602e2010c7e700561c74013831b00660a2c4f680b9202a009c18687e7004200ac38e86b7015a0134012402b8fce00fc340802b025a00c4013802f066a123a018c9290f3e0d1a015c7e70e3a009c01f828b0d6e107c340876d06fa00d4349894d0cc215f413f88cd216e531a013c001009d009614186970ed21db41a981b710761c244829236804300fc012802101710096012855d00420004658800d01290096010942b0d1e1f9c2ad8001017200cc5e2836700960d1c03b8c5b004e009404b4021a85600dc39787e70ab60de4015803f00420104018817f241e0d7414b9393038e0a3c2434031806e01042ad87e7007e1a3c010802b06f20a5c9c980310052071c046806902f203940fa403180561f9c01f802100620144100820303fe4ba40a482e30072189c12e832b0ed20f5c5438049101618f46ec4051808200ac02894a9018d01462ae80c706662f82020c7e70082) (ReplayFast.packedGroup 3 0x4e0024003800f0436000401f80330042005c0028a790082000c0068047005e271400e81c9140900060208005176a002c0004007800a000c0088005007e00cc00c8027004200dc01780430eea1dcc02080170a32270c003847d00261d7401c801b140227ec3a0857f095619c40858991011a00549bf8369136a008c1a0817f005100563ae803b1c0e07644ff4013802e2812003c03f006600dc00b8a05007e14640128039003612ac0034011804e00fc0198021006e00bc00b80410a32001400580030036281401c89fb13e60eb48f6932a80130014004400f806e00e2006c00313f9002e00180470062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39190 : (runProg 6 (evenMask 217) (s39190,get4 s39190 0) p39190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h82 h89 h95 h96 h100 h109 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s39190 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u100 Z1859 100),Z5373,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2584 u18 18),Z5954,(R Z2584 u18 18),(R Z2584 u18 18)⟩⟩,⟨⟨Z269,Z3722,Z269,Z269⟩,⟨Z1027,Z4955,Z1027,Z1027⟩,⟨(R Z2052 u36 36),Z5497,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2806 126),Z6723,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z440,Z3884,Z440,Z440⟩,⟨Z1231,Z5092,Z1231,Z1231⟩,⟨Z2222,(R (R Z5619 u32 32) u96 96),Z2222,Z2222⟩,⟨(R u57 Z2933 57),Z7038,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u109 Z638 109),Z4678,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1569,Z5258,Z1569,Z1569⟩,⟨Z2411,Z5770,Z2411,Z2411⟩,⟨(R u126 Z3209 126),(R Z7602 u95 95),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z906 82),(R Z4866 u76 76),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u109 Z1908 109),Z5406,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2655,(R Z6066 u95 95),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z309 7),Z3782,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1075 u69 69),(R (R Z4984 u32 32) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u100 Z2074 100),Z5536,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2838,Z6807,Z2838,Z2838⟩⟩,⟨⟨(R Z488 u76 76),Z4094,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1346 28),(R (R Z5126 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2248,(R (R Z5642 u32 32) u96 96),Z2248,Z2248⟩,⟨(R u121 Z2961 121),Z7158,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z686,(R Z4750 u76 76),Z686,Z686⟩,⟨(R u65 Z1701 65),Z5283,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u109 Z2438 109),Z5786,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨(R u126 Z3292 126),(R Z7775 u95 95),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3610,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R Z4894 u76 76),Z941,Z941⟩,⟨Z1951,(R (R Z5432 u32 32) u96 96),Z1951,Z1951⟩,⟨Z2684,Z6142,Z2684,Z2684⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3824,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1129,Z5015,Z1129,Z1129⟩,⟨Z2138,Z5571,Z2138,Z2138⟩,⟨Z2862,Z6886,Z2862,Z2862⟩⟩,⟨⟨(R Z540 u76 76),Z4298,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1409 28),Z5188,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u109 Z2323 109),Z5715,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u57 Z3030 57),(R (R Z7263 u95 95) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4783 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1752 100),(R (R Z5314 u32 32) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2477 u64 64),Z5839,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3353,(R Z7795 u95 95),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z162,Z3675,Z162,Z162⟩,⟨(R u28 Z975 28),Z4931,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1995 7),Z5466,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2769 u125 125),Z6334,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z3861,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),Z5050,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,(R (R Z5599 u32 32) u96 96),Z2183,Z2183⟩,⟨Z2888,Z6911,Z2888,Z2888⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4451 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1500,Z5221,Z1500,Z1500⟩,⟨(R u62 Z2364 62),Z5744,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7414 u95 95),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z773,(R Z4811 u76 76),Z773,Z773⟩,⟨(R u100 Z1793 100),(R (R Z5342 u32 32) u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2509 57),Z5856,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4850 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5378,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2607 u116 116),(R Z5994 u95 95),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z289,Z3754,Z289,Z289⟩,⟨Z1050,Z4965,Z1050,Z1050⟩,⟨(R u100 Z2057 100),Z5504,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z2813 126),Z6731,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z456,Z3959,Z456,Z456⟩,⟨(R u57 Z1239 57),Z5111,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,(R (R Z5623 u32 32) u96 96),Z2230,Z2230⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z652,Z4710,Z652,Z652⟩,⟨Z1579,Z5264,Z1579,Z1579⟩,⟨(R Z2425 u45 45),Z5774,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R Z3232 u64 64),(R Z7656 u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u82 Z910 82),(R Z4871 u76 76),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1924,Z5410,Z1924,Z1924⟩,⟨(R (R Z2663 u116 116) u123 123),Z6082,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z316 7),Z3789,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1084,(R (R Z4988 u32 32) u96 96),Z1084,Z1084⟩,⟨Z2083,Z5542,Z2083,Z2083⟩,⟨Z2849,Z6835,Z2849,Z2849⟩⟩,⟨⟨(R Z492 u76 76),Z4126,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1388 u89 89) u92 92) u95 95),Z5146,(R (R (R Z1388 u89 89) u92 92) u95 95),(R (R (R Z1388 u89 89) u92 92) u95 95)⟩,⟨Z2255,(R (R Z5646 u32 32) u96 96),Z2255,Z2255⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7193 u95 95),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z695,(R Z4759 u76 76),Z695,Z695⟩,⟨Z1712,Z5299,Z1712,Z1712⟩,⟨(R u109 Z2443 109),Z5798,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨(R u126 Z3304 126),(R Z7781 u95 95),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z947,(R Z4898 u76 76),Z947,Z947⟩,⟨Z1973,(R (R Z5437 u32 32) u96 96),Z1973,Z1973⟩,⟨Z2720,Z6166,Z2720,Z2720⟩⟩,⟨⟨(R u7 Z339 7),Z3828,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5019,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z5575,Z2151,Z2151⟩,⟨Z2866,(R Z6892 u95 95),Z2866,Z2866⟩⟩,⟨⟨Z545,(R (R Z4318 u32 32) u96 96),Z545,Z545⟩,⟨(R (R u28 Z1419 28) u32 32),Z5197,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u109 Z2332 109),Z5732,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u57 Z3034 57),Z7278,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4793 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z5323,Z1756,Z1756⟩,⟨Z2487,Z5843,Z2487,Z2487⟩,⟨Z3372,Z7831,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3691,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u28 Z979 28),(R (R Z4939 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2010 71),Z5470,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2774 62),Z6430,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z386,Z3868,Z386,Z386⟩,⟨(R Z1203 u32 32),Z5054,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2188,(R (R Z5604 u32 32) u96 96),Z2188,Z2188⟩,⟨(R Z2904 u64 64),Z6928,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4462 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1518 62),Z5233,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5748,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨(R u62 Z3191 62),(R Z7453 u95 95),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z788,(R Z4817 u76 76),Z788,Z788⟩,⟨(R u100 Z1799 100),(R (R Z5347 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2538 121),Z5860,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z895 82),(R Z4857 u76 76),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R Z1893 u45 45),Z5386,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2621,Z6030,Z2621,Z2621⟩⟩,⟨⟨Z293,Z3759,Z293,Z293⟩,⟨Z1056,Z4973,Z1056,Z1056⟩,⟨(R u100 Z2062 100),(R (R Z5512 u32 32) u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2821,(R Z6755 u95 95),Z2821,Z2821⟩⟩,⟨⟨Z472,(R (R (R Z3997 u32 32) u76 76) u96 96),Z472,Z472⟩,⟨(R u28 Z1291 28),(R (R Z5117 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2238 u123 123),(R (R Z5634 u32 32) u96 96),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z2943 57),(R Z7073 u95 95),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z663,(R (R (R Z4738 u32 32) u76 76) u96 96),Z663,Z663⟩,⟨(R u1 Z1672 1),Z5268,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2429 109),Z5778,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3237,(R Z7683 u116 116),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z914 82),(R Z4883 u76 76),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1929,Z5414,Z1929,Z1929⟩,⟨Z2668,Z6102,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z321 71),Z3803,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1102 u18 18),Z5005,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 Z2117 121),Z5548,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2853,(R Z6855 u95 95),Z2853,Z2853⟩⟩,⟨⟨Z514,Z4179,Z514,Z514⟩,⟨(R (R (R Z1393 u89 89) u95 95) u123 123),Z5161,(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R (R Z1393 u89 89) u95 95) u123 123)⟩,⟨Z2269,(R (R Z5650 u32 32) u96 96),Z2269,Z2269⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7223,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z702,(R Z4766 u76 76),Z702,Z702⟩,⟨(R u100 Z1740 100),Z5304,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2454,Z5803,Z2454,Z2454⟩,⟨Z3326,(R Z7786 u95 95),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3649,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z956,(R (R Z4908 u32 32) u96 96),Z956,Z956⟩,⟨Z1977,(R (R Z5441 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2743,(R Z6198 u95 95),Z2743,Z2743⟩⟩,⟨⟨(R u7 Z343 7),Z3835,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z5036,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2160,Z5580,Z2160,Z2160⟩,⟨Z2874,Z6896,Z2874,Z2874⟩⟩,⟨⟨Z551,(R (R Z4371 u32 32) u96 96),Z551,Z551⟩,⟨Z1461,Z5204,Z1461,Z1461⟩,⟨(R (R u109 Z2342 109) u125 125),Z5736,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R Z3092 u64 64),Z7303,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4802 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1779,Z5333,Z1779,Z1779⟩,⟨Z2499,Z5847,Z2499,Z2499⟩,Z3384⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3708,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z989,Z4946,Z989,Z989⟩,⟨(R u71 Z2018 71),Z5479,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2783 62),(R Z6582 u95 95),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,Z5062,Z1212,Z1212⟩,⟨Z2196,(R (R Z5610 u32 32) u96 96),Z2196,Z2196⟩,⟨Z2920,Z6991,Z2920,Z2920⟩⟩,⟨⟨(R Z621 u45 45),Z4525,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u126 Z1535 126),(R (R Z5238 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),Z5754,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3200 126),(R Z7458 u95 95),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4825 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1845 100),(R (R Z5351 u32 32) u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2547 121),Z5864,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z902 82),(R Z4862 u76 76),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1900,Z5399,Z1900,Z1900⟩,⟨Z2634,Z6043,Z2634,Z2634⟩⟩,⟨⟨(R Z298 u69 69),Z3775,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1070 u69 69),Z4978,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2070,(R (R Z5517 u32 32) u96 96),Z2070,Z2070⟩,⟨Z2830,Z6775,Z2830,Z2830⟩⟩,⟨⟨Z484,Z4062,Z484,Z484⟩,⟨(R (R Z1337 u89 89) u92 92),(R (R Z5122 u32 32) u96 96),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z2242,(R (R Z5638 u32 32) u96 96),Z2242,Z2242⟩,⟨(R u57 Z2947 57),Z7081,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z678,(R Z4746 u76 76),Z678,Z678⟩,⟨(R u65 Z1694 65),Z5273,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2433,Z5782,Z2433,Z2433⟩,⟨(R (R (R Z3260 u95 95) u123 123) u125 125),(R Z7732 u116 116),(R (R (R Z3260 u95 95) u123 123) u125 125),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3594,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,(R Z4888 u76 76),Z921,Z921⟩,⟨Z1942,(R (R Z5418 u32 32) u96 96),Z1942,Z1942⟩,⟨Z2675,Z6118,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z329 71),Z3809,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u82 Z1108 82),Z5009,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2125 121),Z5557,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2857,(R Z6876 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z519,Z4274,Z519,Z519⟩,⟨(R u28 Z1402 28),Z5180,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u100 Z2279 100),Z5711,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u57 Z3020 57),(R Z7258 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4775 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,Z5309,Z1746,Z1746⟩,⟨Z2461,Z5810,Z2461,Z2461⟩,⟨Z3337,(R Z7790 u95 95),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z966,Z4919,Z966,Z966⟩,⟨(R u7 Z1987 7),Z5458,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2758,(R Z6313 u95 95),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z363 71),Z3854,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z5040,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,Z5584,Z2166,Z2166⟩,⟨Z2878,Z6900,Z2878,Z2878⟩⟩,⟨⟨Z555,(R (R Z4442 u32 32) u96 96),Z555,Z555⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),Z5212,(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R Z1495 u89 89) u95 95) u125 125)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5740,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u123 123),(R Z7367 u95 95),(R (R (R Z3121 u92 92) u116 116) u123 123),(R (R (R Z3121 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R Z754 u95 95),(R Z4807 u76 76),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1789 u36 36),Z5337,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2504,Z5851,Z2504,Z2504⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3715,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1002,Z4950,Z1002,Z1002⟩,⟨(R u71 Z2023 71),Z5491,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2790 62),(R Z6695 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z424 65),Z3880,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,Z5083,Z1224,Z1224⟩,⟨Z2212,(R (R Z5614 u32 32) u96 96),Z2212,Z2212⟩,⟨(R Z2927 u116 116),(R Z7005 u95 95),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u109 Z629 109),Z4574,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u126 Z1546 126),(R (R Z5243 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),Z5759,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3204 126),Z7583,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z811,(R (R (R Z4831 u32 32) u76 76) u96 96),Z811,Z811⟩,⟨(R u100 Z1851 100),Z5368,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2556,Z5869,Z2556,Z2556⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u100 Z1862 100),Z5375,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2585 u18 18),Z5958,(R Z2585 u18 18),(R Z2585 u18 18)⟩⟩,⟨⟨Z270,Z3732,Z270,Z270⟩,⟨Z1032,Z4956,Z1032,Z1032⟩,⟨(R Z2053 u36 36),Z5501,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2807 126),Z6725,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z450,Z3885,Z450,Z450⟩,⟨(R Z1232 u96 96),Z5095,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2224,(R (R Z5620 u32 32) u96 96),Z2224,Z2224⟩,⟨(R u57 Z2936 57),(R Z7044 u95 95),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u109 Z641 109),Z4682,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1574 u32 32),Z5261,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2418,Z5771,Z2418,Z2418⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z7603 u95 95) u116 116),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z907 82),(R Z4867 u76 76),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u109 Z1911 109),Z5407,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2658,(R Z6067 u95 95),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z310 7),Z3784,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,(R (R Z4985 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u100 Z2075 100),Z5538,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2839,(R Z6809 u95 95),Z2839,Z2839⟩⟩,⟨⟨(R Z489 u76 76),Z4098,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1347 28),Z5138,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2249,(R (R Z5643 u32 32) u96 96),Z2249,Z2249⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R Z7172 u116 116),(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125)⟩⟩,⟨⟨Z689,(R Z4753 u76 76),Z689,Z689⟩,⟨(R u65 Z1703 65),Z5292,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u109 Z2439 109),Z5787,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨(R u126 Z3293 126),(R Z7778 u95 95),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3611,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z942,(R Z4895 u76 76),Z942,Z942⟩,⟨Z1954,(R (R Z5433 u32 32) u96 96),Z1954,Z1954⟩,⟨(R Z2687 u36 36),Z6150,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z334,Z3825,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5016,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2141,Z5572,Z2141,Z2141⟩,⟨Z2863,Z6888,Z2863,Z2863⟩⟩,⟨⟨(R Z541 u76 76),Z4302,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1410 28),Z5189,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u109 Z2325 109),Z5716,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u57 Z3031 57),(R Z7264 u95 95),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1753 100),Z5316,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2478 u64 64),Z5840,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3355,(R (R Z7796 u95 95) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3677,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z976,Z4933,Z976,Z976⟩,⟨(R u7 Z1996 7),Z5467,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2770 u125 125),Z6338,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z3862,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z5051,Z1182,Z1182⟩,⟨Z2185,(R (R Z5601 u32 32) u96 96),Z2185,Z2185⟩,⟨Z2897,Z6912,Z2897,Z2897⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4454 u32 32) u96 96),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1507 62),(R (R Z5222 u32 32) u96 96),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2365 62),Z5745,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 Z3181 62),(R Z7435 u95 95),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z776,(R Z4812 u76 76),Z776,Z776⟩,⟨(R u100 Z1794 100),(R (R Z5343 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2512 57),Z5857,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z891 82),(R Z4853 u76 76),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5379,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2613,Z6002,Z2613,Z2613⟩⟩,⟨⟨Z290,Z3755,Z290,Z290⟩,⟨Z1051,(R (R Z4966 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2058,Z5506,Z2058,Z2058⟩,⟨(R u126 Z2815 126),Z6733,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z459,(R Z3978 u76 76),Z459,Z459⟩,⟨(R u57 Z1242 57),Z5113,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,(R (R Z5624 u32 32) u96 96),Z2233,Z2233⟩,⟨(R u57 Z2940 57),Z7064,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z653,Z4718,Z653,Z653⟩,⟨Z1659,Z5265,Z1659,Z1659⟩,⟨Z2426,Z5775,Z2426,Z2426⟩,⟨(R Z3233 u64 64),(R (R Z7658 u95 95) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨(R u82 Z911 82),(R Z4873 u76 76),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1925,Z5411,Z1925,Z1925⟩,⟨(R (R Z2664 u116 116) u123 123),Z6090,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z317 7),Z3793,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1098 u18 18),(R (R Z4989 u32 32) u96 96),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u57 Z2086 57),Z5544,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2850,(R Z6837 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z493,Z4130,Z493,Z493⟩,⟨(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),Z5150,(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123)⟩,⟨Z2258,(R (R Z5647 u32 32) u96 96),Z2258,Z2258⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7198,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z699,(R Z4761 u76 76),Z699,Z699⟩,⟨Z1720,Z5300,Z1720,Z1720⟩,⟨Z2444,Z5799,Z2444,Z2444⟩,⟨(R Z3315 u96 96),(R Z7782 u95 95),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3644,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z948,(R Z4899 u76 76),Z948,Z948⟩,⟨Z1974,(R (R Z5438 u32 32) u96 96),Z1974,Z1974⟩,⟨Z2735,Z6174,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),Z3829,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5020,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2154,Z5576,Z2154,Z2154⟩,⟨Z2869,Z6893,Z2869,Z2869⟩⟩,⟨⟨Z547,Z4330,Z547,Z547⟩,⟨Z1447,Z5198,Z1447,Z1447⟩,⟨(R u109 Z2334 109),Z5733,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3071,(R Z7288 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z725 7),(R Z4796 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z5324,Z1758,Z1758⟩,⟨Z2489,Z5844,Z2489,Z2489⟩,Z3373⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3694,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z980,Z4941,Z980,Z980⟩,⟨(R u71 Z2012 71),Z5471,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2777 62),(R Z6457 u95 95),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z387,Z3873,Z387,Z387⟩,⟨(R Z1204 u32 32),Z5056,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2189,(R (R Z5606 u32 32) u96 96),Z2189,Z2189⟩,⟨Z2907,(R Z6937 u95 95),Z2907,Z2907⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4466 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1519 62),Z5234,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5749,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨(R u62 Z3192 62),(R Z7454 u95 95),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z799,(R Z4819 u76 76),Z799,Z799⟩,⟨Z1805,(R (R Z5348 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u121 Z2541 121),Z5861,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z897 82),(R Z4858 u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1894,Z5388,Z1894,Z1894⟩,⟨Z2623,Z6034,Z2623,Z2623⟩⟩,⟨⟨(R Z294 u69 69),Z3760,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1058,Z4975,Z1058,Z1058⟩,⟨(R u100 Z2067 100),(R (R Z5514 u32 32) u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2825,Z6760,Z2825,Z2825⟩⟩,⟨⟨Z473,(R (R (R Z3998 u32 32) u76 76) u96 96),Z473,Z473⟩,⟨(R u28 Z1300 28),(R (R Z5118 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2239 u123 123),(R (R Z5635 u32 32) u96 96),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2944 57),Z7075,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z669,(R Z4741 u76 76),Z669,Z669⟩,⟨(R u1 Z1677 1),Z5270,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u109 Z2430 109),Z5779,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3245,(R Z7701 u95 95),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3586,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z915 82),(R Z4884 u76 76),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1931,Z5415,Z1931,Z1931⟩,⟨Z2670,Z6109,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z322 71),Z3805,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u82 Z1103 82),Z5006,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2119 121),Z5549,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2854,Z6857,Z2854,Z2854⟩⟩,⟨⟨Z515,Z4254,Z515,Z515⟩,⟨(R u28 Z1396 28),Z5163,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u100 Z2270 100),(R (R Z5651 u32 32) u96 96),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7224,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z703,(R Z4768 u76 76),Z703,Z703⟩,⟨(R u100 Z1741 100),Z5305,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2455,Z5804,Z2455,Z2455⟩,⟨Z3328,(R Z7787 u95 95),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z4910,Z958,Z958⟩,⟨(R u7 Z1981 7),(R (R Z5442 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2744,(R Z6199 u95 95),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z344 7),Z3837,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z5037,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2161,Z5581,Z2161,Z2161⟩,⟨Z2875,Z6897,Z2875,Z2875⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4430 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1469,Z5205,Z1469,Z1469⟩,⟨(R (R u109 Z2344 109) u125 125),Z5737,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R (R Z3118 u116 116) u123 123),Z7349,(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4803 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1782,Z5334,Z1782,Z1782⟩,⟨Z2501,Z5848,Z2501,Z2501⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3710,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z990 28),Z4947,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2019 71),Z5480,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2786 62),(R Z6590 u95 95),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z415 65),Z3877,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1215,Z5070,Z1215,Z1215⟩,⟨Z2198,(R (R Z5611 u32 32) u96 96),Z2198,Z2198⟩,⟨Z2924,(R Z7001 u95 95),Z2924,Z2924⟩⟩,⟨⟨(R Z623 u45 45),Z4527,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u126 Z1536 126),(R (R Z5240 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2388 126),Z5755,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3201 126),(R (R Z7459 u95 95) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z808 u96 96),(R (R (R Z4827 u32 32) u76 76) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1846 100),Z5363,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2548 121),Z5866,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z903 82),(R Z4863 u76 76),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u109 Z1902 109),Z5403,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2635,Z6050,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z304 7),Z3776,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1072 u69 69),(R (R Z4980 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2071,(R (R Z5518 u32 32) u96 96),Z2071,Z2071⟩,⟨Z2831,(R Z6784 u95 95),Z2831,Z2831⟩⟩,⟨⟨Z485,(R (R Z4070 u32 32) u96 96),Z485,Z485⟩,⟨Z1341,(R (R Z5123 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2243,(R (R Z5639 u32 32) u96 96),Z2243,Z2243⟩,⟨(R u57 Z2948 57),(R Z7141 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z679,(R Z4747 u76 76),Z679,Z679⟩,⟨(R u65 Z1695 65),Z5275,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2434,Z5783,Z2434,Z2434⟩,⟨(R (R Z3261 u95 95) u125 125),(R Z7771 u95 95),(R (R Z3261 u95 95) u125 125),(R (R Z3261 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R Z4890 u76 76),Z935,Z935⟩,⟨Z1945,Z5425,Z1945,Z1945⟩,⟨Z2677,Z6126,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z330 71),Z3818,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u82 Z1113 82),Z5010,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5558,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2858,(R Z6879 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z531,Z4278,Z531,Z531⟩,⟨(R u28 Z1403 28),Z5181,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u100 Z2282 100),Z5712,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u57 Z3021 57),(R Z7260 u95 95),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4777 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1749 100),Z5310,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2463,Z5812,Z2463,Z2463⟩,⟨Z3341,(R Z7791 u95 95),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3666,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z967,Z4921,Z967,Z967⟩,⟨(R u7 Z1990 7),Z5459,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2761,(R Z6314 u95 95),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z364 71),Z3858,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z5043,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z5585,Z2171,Z2171⟩,⟨Z2879,Z6902,Z2879,Z2879⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4445 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),Z5216,(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,⟨Z2348,Z5741,Z2348,Z2348⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7368 u95 95) u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z758,(R Z4808 u76 76),Z758,Z758⟩,⟨(R Z1790 u36 36),Z5338,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2505,Z5852,Z2505,Z2505⟩,Z3413⟩⟩,⟨⟨⟨Z247,Z3716,Z247,Z247⟩,⟨(R u82 Z1008 82),Z4951,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z2024,Z5494,Z2024,Z2024⟩,⟨(R u62 Z2792 62),Z6713,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z428 65),Z3881,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1227,Z5085,Z1227,Z1227⟩,⟨Z2217,(R (R Z5615 u32 32) u96 96),Z2217,Z2217⟩,⟨Z2928,(R (R Z7007 u95 95) u116 116),Z2928,Z2928⟩⟩,⟨⟨Z631,Z4582,Z631,Z631⟩,⟨(R Z1547 u96 96),(R (R Z5244 u32 32) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2394 126),Z5760,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3205 126),(R Z7586 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1853 100),Z5369,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2560,Z5870,Z2560,Z2560⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4837 u32 32) u76 76) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5376,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R Z2586 u18 18),Z5962,(R Z2586 u18 18),(R Z2586 u18 18)⟩⟩,⟨⟨Z272,Z3752,Z272,Z272⟩,⟨Z1044,Z4959,Z1044,Z1044⟩,⟨(R Z2055 u36 36),Z5502,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2809 126),Z6726,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z452,Z3886,Z452,Z452⟩,⟨(R Z1233 u96 96),Z5098,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2226,(R (R Z5621 u32 32) u96 96),Z2226,Z2226⟩,⟨(R u57 Z2937 57),Z7055,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4690,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1576 u32 32),Z5262,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2420,Z5772,Z2420,Z2420⟩,⟨Z3211,Z7631,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z908 82),(R Z4869 u76 76),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u109 Z1914 109),Z5408,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R Z2660 u116 116) u123 123),Z6071,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z314 7),Z3786,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1078,(R (R Z4986 u32 32) u96 96),Z1078,Z1078⟩,⟨Z2076,Z5540,Z2076,Z2076⟩,⟨Z2842,(R Z6816 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R Z490 u76 76),Z4106,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1349 28),Z5141,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2252,(R (R Z5644 u32 32) u96 96),Z2252,Z2252⟩,⟨Z2965,(R Z7179 u95 95),Z2965,Z2965⟩⟩,⟨⟨Z691,(R (R (R Z4755 u32 32) u76 76) u96 96),Z691,Z691⟩,⟨(R u65 Z1704 65),Z5294,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u109 Z2440 109),Z5788,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨(R u126 Z3301 126),(R Z7779 u95 95),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z4896 u76 76),Z943,Z943⟩,⟨Z1971,(R (R Z5434 u32 32) u96 96),Z1971,Z1971⟩,⟨(R Z2691 u36 36),Z6155,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z335 7),Z3826,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5017,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z5573,Z2145,Z2145⟩,⟨Z2864,Z6889,Z2864,Z2864⟩⟩,⟨⟨(R Z543 u76 76),Z4306,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1414 28),Z5190,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2326 109),Z5719,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u57 Z3032 57),Z7266,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4789 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1754 100),Z5317,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2480 u64 64),Z5841,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3357,(R Z7806 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3689,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z977,Z4937,Z977,Z977⟩,⟨(R u7 Z1997 7),Z5468,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2771 u125 125),(R Z6343 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z3863,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1189,Z5052,Z1189,Z1189⟩,⟨Z2186,(R (R Z5602 u32 32) u96 96),Z2186,Z2186⟩,⟨(R Z2899 u64 64),(R Z6923 u95 95),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4457 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1509 62),Z5229,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2367 62),Z5746,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3182 62),(R Z7442 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4813 u32 32) u76 76) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1796 100),(R (R Z5345 u32 32) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2518 57),Z5858,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z892 82),(R Z4854 u76 76),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5380,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2619,Z6018,Z2619,Z2619⟩⟩,⟨⟨Z291,Z3756,Z291,Z291⟩,⟨Z1053,Z4969,Z1053,Z1053⟩,⟨Z2059,(R (R Z5510 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u126 Z2816 126),(R Z6739 u95 95),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z460,(R Z3986 u76 76),Z460,Z460⟩,⟨(R u57 Z1248 57),Z5114,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2236 u123 123),(R (R Z5632 u32 32) u96 96),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2941 57),Z7069,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z654,(R Z4733 u76 76),Z654,Z654⟩,⟨(R u1 Z1663 1),Z5266,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2427 u45 45),Z5776,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨(R Z3234 u64 64),(R Z7659 u95 95),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z912 82),(R Z4874 u76 76),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1926,Z5412,Z1926,Z1926⟩,⟨(R Z2665 u123 123),(R Z6095 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z319 71),Z3799,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1100,(R (R Z4990 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u121 Z2112 121),Z5545,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2851,(R Z6852 u95 95),Z2851,Z2851⟩⟩,⟨⟨Z500,(R (R Z4138 u32 32) u96 96),Z500,Z500⟩,⟨(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),Z5152,(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123)⟩,⟨Z2261,(R (R Z5648 u32 32) u96 96),Z2261,Z2261⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7200 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z700,(R Z4764 u76 76),Z700,Z700⟩,⟨Z1729,Z5301,Z1729,Z1729⟩,⟨Z2446,Z5800,Z2446,Z2446⟩,⟨Z3318,(R Z7783 u95 95),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨Z950,(R Z4901 u76 76),Z950,Z950⟩,⟨Z1975,(R (R Z5439 u32 32) u96 96),Z1975,Z1975⟩,⟨Z2740,Z6175,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z341 7),Z3830,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5025,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2157,Z5577,Z2157,Z2157⟩,⟨Z2872,Z6894,Z2872,Z2872⟩⟩,⟨⟨Z548,Z4359,Z548,Z548⟩,⟨Z1449,Z5202,Z1449,Z1449⟩,⟨(R u109 Z2336 109),Z5734,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u28 Z3080 28),(R Z7298 u95 95),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4798 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1763,(R (R Z5327 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2493,Z5845,Z2493,Z2493⟩,Z3375⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3696,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u28 Z987 28),Z4942,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2013 71),Z5472,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2780 62),(R Z6527 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z389 1),Z3874,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u32 32),Z5058,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2190,(R (R Z5607 u32 32) u96 96),Z2190,Z2190⟩,⟨Z2912,Z6939,Z2912,Z2912⟩⟩,⟨⟨Z599,(R (R Z4467 u32 32) u96 96),Z599,Z599⟩,⟨(R u62 Z1520 62),(R (R Z5236 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5750,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨(R u62 Z3193 62),(R Z7456 u95 95),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4822 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1808,(R (R Z5349 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u121 Z2542 121),Z5862,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z899 82),(R Z4859 u76 76),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R Z1897 u45 45),Z5397,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2625,Z6041,Z2625,Z2625⟩⟩,⟨⟨(R Z295 u69 69),Z3762,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1064,Z4976,Z1064,Z1064⟩,⟨(R u100 Z2068 100),(R (R Z5515 u32 32) u96 96),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2826,(R Z6762 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z476,(R (R (R Z3999 u32 32) u76 76) u96 96),Z476,Z476⟩,⟨(R Z1313 u18 18),(R (R Z5120 u32 32) u96 96),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2240 u123 123),(R (R Z5636 u32 32) u96 96),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z2945 57),Z7078,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z675,(R Z4744 u76 76),Z675,Z675⟩,⟨(R u65 Z1689 65),Z5271,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u109 Z2431 109),Z5780,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R Z7703 u95 95) u116 116),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z916 82),(R Z4886 u76 76),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1935,Z5416,Z1935,Z1935⟩,⟨Z2671,Z6110,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z327 71),Z3806,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1104,Z5007,Z1104,Z1104⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5550,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2855,Z6858,Z2855,Z2855⟩⟩,⟨⟨Z517,(R (R Z4262 u32 32) u96 96),Z517,Z517⟩,⟨(R u28 Z1397 28),Z5176,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u100 Z2273 100),(R (R Z5652 u32 32) u96 96),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7225 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z704,(R (R (R Z4771 u32 32) u76 76) u96 96),Z704,Z704⟩,⟨Z1743,Z5307,Z1743,Z1743⟩,⟨Z2456,Z5805,Z2456,Z2456⟩,⟨Z3333,(R Z7788 u95 95),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,Z4911,Z961,Z961⟩,⟨(R u7 Z1984 7),Z5454,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2745,Z6214,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z361 71),Z3839,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5038,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2162,Z5582,Z2162,Z2162⟩,⟨Z2876,Z6898,Z2876,Z2876⟩⟩,⟨⟨Z553,(R (R Z4431 u32 32) u96 96),Z553,Z553⟩,⟨Z1470,Z5206,Z1470,Z1470⟩,⟨(R (R u109 Z2345 109) u125 125),Z5738,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u123 123),(R Z7362 u95 95),(R (R (R Z3119 u92 92) u116 116) u123 123),(R (R (R Z3119 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4804 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u36 36),Z5335,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2502,Z5849,Z2502,Z2502⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3712,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z997 82),Z4948,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u71 Z2021 71),Z5488,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2787 62),(R Z6597 u95 95),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z418 65),Z3878,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1220,Z5071,Z1220,Z1220⟩,⟨Z2207,(R (R Z5612 u32 32) u96 96),Z2207,Z2207⟩,⟨(R Z2925 u116 116),(R Z7003 u95 95),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R Z625 u45 45),Z4562,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u126 Z1544 126),(R (R Z5241 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2390 126),Z5757,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3202 126),(R Z7460 u95 95),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R (R Z4828 u32 32) u76 76) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1848 100),Z5366,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2550 121),Z5867,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z904 82),(R Z4864 u76 76),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1903,Z5404,Z1903,Z1903⟩,⟨Z2651,Z6058,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),Z3778,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1073 u69 69),(R (R Z4981 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2072,(R (R Z5519 u32 32) u96 96),Z2072,Z2072⟩,⟨Z2832,Z6789,Z2832,Z2832⟩⟩,⟨⟨Z486,(R (R Z4071 u32 32) u96 96),Z486,Z486⟩,⟨(R u28 Z1342 28),(R (R Z5124 u32 32) u96 96),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2245,(R (R Z5640 u32 32) u96 96),Z2245,Z2245⟩,⟨(R u121 Z2951 121),(R (R Z7143 u95 95) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z680,(R Z4748 u76 76),Z680,Z680⟩,⟨(R u65 Z1698 65),Z5276,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2435,Z5784,Z2435,Z2435⟩,⟨(R (R (R Z3263 u95 95) u123 123) u125 125),(R Z7772 u95 95),(R (R (R Z3263 u95 95) u123 123) u125 125),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3606,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z938,(R Z4891 u76 76),Z938,Z938⟩,⟨Z1948,Z5427,Z1948,Z1948⟩,⟨Z2679,(R Z6134 u95 95),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z331 71),Z3822,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u82 Z1114 82),Z5011,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5566,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2859,Z6884,Z2859,Z2859⟩⟩,⟨⟨Z535,Z4286,Z535,Z535⟩,⟨(R u28 Z1404 28),Z5184,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2285 100),Z5713,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u57 Z3022 57),(R Z7261 u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4781 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1750 100),Z5311,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2472,Z5814,Z2472,Z2472⟩,⟨Z3351,(R (R Z7792 u95 95) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R (R Z4924 u32 32) u96 96),Z969,Z969⟩,⟨(R u7 Z1992 7),Z5462,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2766 u125 125),(R Z6315 u95 95),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z3859,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z5044,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,Z5586,Z2175,Z2175⟩,⟨Z2884,(R Z6908 u95 95),Z2884,Z2884⟩⟩,⟨⟨Z557,(R (R Z4446 u32 32) u96 96),Z557,Z557⟩,⟨(R (R Z1498 u89 89) u125 125),Z5218,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u62 Z2360 62),Z5742,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7369 u95 95),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z762,(R Z4809 u76 76),Z762,Z762⟩,⟨Z1791,Z5339,Z1791,Z1791⟩,⟨Z2506,Z5854,Z2506,Z2506⟩,Z3422⟩⟩,⟨⟨⟨Z267,Z3718,Z267,Z267⟩,⟨(R (R Z1021 u92 92) u116 116),Z4952,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2030,Z5495,Z2030,Z2030⟩,⟨(R u126 Z2800 126),Z6715,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z431 65),Z3882,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u96 96),Z5088,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2219,(R (R Z5616 u32 32) u96 96),Z2219,Z2219⟩,⟨(R Z2929 u116 116),(R Z7008 u95 95),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u109 Z632 109),Z4650,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1566,(R (R Z5245 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2401,Z5768,Z2401,Z2401⟩,⟨(R u126 Z3207 126),(R Z7598 u95 95),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4833 u32 32) u76 76) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1855 100),Z5370,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2581,Z5871,Z2581,Z2581⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z4849 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5377,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u82 Z2596 82),Z5978,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨Z288,Z3753,Z288,Z288⟩,⟨Z1049,Z4960,Z1049,Z1049⟩,⟨(R Z2056 u36 36),Z5503,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 Z2812 126),Z6727,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z453,Z3951,Z453,Z453⟩,⟨(R Z1234 u96 96),(R (R Z5102 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2228,(R (R Z5622 u32 32) u96 96),Z2228,Z2228⟩,⟨(R u57 Z2938 57),(R Z7059 u95 95),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z646 u69 69),Z4694,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1578 u32 32),Z5263,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2423 u45 45),Z5773,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3231,Z7639,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z909 82),(R Z4870 u76 76),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1920 u69 69),Z5409,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6074,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z315 7),Z3787,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,(R (R Z4987 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2080,Z5541,Z2080,Z2080⟩,⟨Z2848,Z6834,Z2848,Z2848⟩⟩,⟨⟨Z491,Z4114,Z491,Z491⟩,⟨Z1358,Z5145,Z1358,Z1358⟩,⟨Z2254,(R (R Z5645 u32 32) u96 96),Z2254,Z2254⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7185,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z692,(R Z4758 u76 76),Z692,Z692⟩,⟨Z1706,Z5296,Z1706,Z1706⟩,⟨(R u109 Z2441 109),Z5796,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨(R u126 Z3302 126),(R (R Z7780 u95 95) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3620,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z945,(R Z4897 u76 76),Z945,Z945⟩,⟨Z1972,(R (R Z5436 u32 32) u96 96),Z1972,Z1972⟩,⟨Z2719,Z6158,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z338 7),Z3827,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5018,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2147,Z5574,Z2147,Z2147⟩,⟨Z2865,Z6890,Z2865,Z2865⟩⟩,⟨⟨(R Z544 u76 76),Z4310,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5195 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u109 Z2330 109),Z5720,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u57 Z3033 57),Z7267,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4790 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z5321,Z1755,Z1755⟩,⟨Z2485,Z5842,Z2485,Z2485⟩,⟨Z3359,(R Z7817 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3690,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u28 Z978 28),Z4938,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2007 71),Z5469,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2772,Z6345,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z370 71),Z3866,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1195,Z5053,Z1195,Z1195⟩,⟨Z2187,(R (R Z5603 u32 32) u96 96),Z2187,Z2187⟩,⟨(R Z2900 u64 64),Z6925,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z564,(R (R Z4458 u32 32) u96 96),Z564,Z564⟩,⟨(R u62 Z1510 62),Z5231,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2368 62),Z5747,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u62 Z3189 62),Z7443,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4816 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1797 100),(R (R Z5346 u32 32) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2535 121),Z5859,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z894 82),(R Z4856 u76 76),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1871,Z5381,Z1871,Z1871⟩,⟨Z2620,(R Z6023 u116 116),Z2620,Z2620⟩⟩,⟨⟨Z292,Z3758,Z292,Z292⟩,⟨Z1054,Z4972,Z1054,Z1054⟩,⟨(R u100 Z2061 100),(R (R Z5511 u32 32) u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z2818 126),Z6749,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z461,(R Z3990 u76 76),Z461,Z461⟩,⟨Z1288,(R (R Z5116 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2237,(R (R Z5633 u32 32) u96 96),Z2237,Z2237⟩,⟨(R u57 Z2942 57),Z7070,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z657,(R Z4734 u76 76),Z657,Z657⟩,⟨(R u1 Z1666 1),Z5267,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2428 109),Z5777,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R Z3235 u64 64),(R Z7665 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3583,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z913 82),(R Z4875 u76 76),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1928,Z5413,Z1928,Z1928⟩,⟨Z2667,Z6098,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z320 71),Z3801,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1101 u18 18),Z5002,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5547,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2852,(R (R Z6854 u95 95) u116 116),Z2852,Z2852⟩⟩,⟨⟨Z503,Z4177,Z503,Z503⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z5155,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨(R Z2267 u36 36),(R (R Z5649 u32 32) u96 96),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7218 u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z701,(R Z4765 u76 76),Z701,Z701⟩,⟨(R u100 Z1739 100),Z5303,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2452,Z5802,Z2452,Z2452⟩,⟨Z3322,(R (R Z7785 u95 95) u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3647,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,(R Z4903 u76 76),Z952,Z952⟩,⟨Z1976,(R (R Z5440 u32 32) u96 96),Z1976,Z1976⟩,⟨Z2741,(R Z6197 u95 95),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z342 7),Z3833,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z5028,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,Z5579,Z2159,Z2159⟩,⟨Z2873,Z6895,Z2873,Z2873⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4369 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1458,Z5203,Z1458,Z1458⟩,⟨(R u109 Z2339 109),Z5735,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u28 Z3091 28),Z7300,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,Z5330,Z1765,Z1765⟩,⟨Z2498,Z5846,Z2498,Z2498⟩,Z3382⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3707,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z988 28),Z4945,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2016 71),Z5476,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2781 62),Z6529,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1209,(R (R Z5060 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2194,(R (R Z5608 u32 32) u96 96),Z2194,Z2194⟩,⟨Z2914,Z6942,Z2914,Z2914⟩⟩,⟨⟨Z620,Z4514,Z620,Z620⟩,⟨(R u126 Z1533 126),(R (R Z5237 u32 32) u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5752,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7457 u95 95),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4824 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1817,(R (R Z5350 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u121 Z2544 121),Z5863,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z901 82),(R Z4861 u76 76),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u109 Z1899 109),Z5398,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2632,Z6042,Z2632,Z2632⟩⟩,⟨⟨(R Z296 u69 69),Z3763,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1067,Z4977,Z1067,Z1067⟩,⟨(R u100 Z2069 100),(R (R Z5516 u32 32) u96 96),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2827,Z6764,Z2827,Z2827⟩⟩,⟨⟨Z483,Z4058,Z483,Z483⟩,⟨(R u82 Z1331 82),(R (R Z5121 u32 32) u96 96),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R Z2241 u123 123),(R (R Z5637 u32 32) u96 96),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z2946 57),(R Z7080 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z677,(R Z4745 u76 76),Z677,Z677⟩,⟨(R u65 Z1692 65),Z5272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,Z5781,Z2432,Z2432⟩,⟨(R (R (R Z3259 u95 95) u123 123) u125 125),(R Z7728 u116 116),(R (R (R Z3259 u95 95) u123 123) u125 125),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R Z4887 u76 76),Z917,Z917⟩,⟨Z1937,Z5417,Z1937,Z1937⟩,⟨Z2673,Z6111,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z328 71),Z3808,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u82 Z1107 82),Z5008,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u121 Z2123 121),Z5552,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2856,Z6869,Z2856,Z2856⟩⟩,⟨⟨Z518,(R (R Z4263 u32 32) u96 96),Z518,Z518⟩,⟨(R u28 Z1398 28),Z5178,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2276 100),Z5710,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u57 Z3019 57),(R Z7239 u95 95),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z705,(R Z4774 u76 76),Z705,Z705⟩,⟨Z1744,Z5308,Z1744,Z1744⟩,⟨Z2459,Z5809,Z2459,Z2459⟩,⟨Z3335,(R (R Z7789 u95 95) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z964,Z4914,Z964,Z964⟩,⟨(R u7 Z1986 7),Z5457,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2757,Z6298,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z362 71),Z3840,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z5039,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z5583,Z2164,Z2164⟩,⟨Z2877,(R Z6899 u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4441 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1472,(R (R Z5209 u32 32) u96 96),Z1472,Z1472⟩,⟨(R (R u109 Z2346 109) u125 125),Z5739,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R Z3120 u92 92) u123 123),(R Z7366 u95 95),(R (R Z3120 u92 92) u123 123),(R (R Z3120 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4806 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1788 u36 36),Z5336,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2503,Z5850,Z2503,Z2503⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3713,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z999 82),Z4949,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u71 Z2022 71),Z5490,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2789 62),Z6690,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z422 65),Z3879,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1221,(R (R Z5075 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2210,(R (R Z5613 u32 32) u96 96),Z2210,Z2210⟩,⟨(R Z2926 u116 116),(R Z7004 u95 95),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z628,Z4566,Z628,Z628⟩,⟨(R u126 Z1545 126),(R (R Z5242 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2391 126),Z5758,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3203 126),(R Z7484 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4829 u32 32) u76 76) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1849 100),Z5367,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2551 121),Z5868,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z905 82),(R Z4865 u76 76),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u109 Z1905 109),Z5405,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2652,Z6059,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),Z3780,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1074 u69 69),(R (R Z4982 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u100 Z2073 100),(R (R Z5520 u32 32) u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2836,(R Z6791 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R Z487 u76 76),Z4082,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1344 28),(R (R Z5125 u32 32) u96 96),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2246,(R (R Z5641 u32 32) u96 96),Z2246,Z2246⟩,⟨(R u121 Z2952 121),(R Z7144 u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z683,(R Z4749 u76 76),Z683,Z683⟩,⟨(R u65 Z1700 65),Z5281,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2437,Z5785,Z2437,Z2437⟩,⟨(R u126 Z3291 126),(R (R Z7774 u95 95) u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3609,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,(R Z4892 u76 76),Z940,Z940⟩,⟨Z1949,Z5430,Z1949,Z1949⟩,⟨Z2681,Z6138,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z332 71),Z3823,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1126,Z5014,Z1126,Z1126⟩,⟨Z2136,Z5569,Z2136,Z2136⟩,⟨Z2860,Z6885,Z2860,Z2860⟩⟩,⟨⟨Z538,Z4290,Z538,Z538⟩,⟨(R u28 Z1408 28),Z5185,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R Z2291 u76 76),Z5714,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u57 Z3029 57),(R Z7262 u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4782 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1751 100),Z5312,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2475 u64 64),Z5816,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3352,(R Z7793 u95 95),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z141,Z141⟩,⟨Z970,Z4927,Z970,Z970⟩,⟨(R u7 Z1993 7),Z5464,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2767 u125 125),Z6330,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z3860,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5049,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,(R (R Z5598 u32 32) u96 96),Z2177,Z2177⟩,⟨Z2885,Z6909,Z2885,Z2885⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4447 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),Z5219,(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩,⟨(R u62 Z2362 62),Z5743,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7412,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z771,(R Z4810 u76 76),Z771,Z771⟩,⟨(R u100 Z1792 100),(R (R Z5341 u32 32) u96 96),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2507,Z5855,Z2507,Z2507⟩,Z3424⟩⟩,⟨⟨⟨Z268,Z3719,Z268,Z268⟩,⟨Z1023,(R (R Z4953 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2044,Z5496,Z2044,Z2044⟩,⟨(R u126 Z2803 126),Z6716,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z436 u89 89),Z3883,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1230 u96 96),(R (R Z5089 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2220,(R (R Z5618 u32 32) u96 96),Z2220,Z2220⟩,⟨(R Z2930 u116 116),(R Z7032 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u109 Z635 109),Z4658,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1568,(R (R Z5246 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2407,Z5769,Z2407,Z2407⟩,⟨(R u126 Z3208 126),(R Z7601 u95 95),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z4834 u32 32) u76 76) u96 96),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u100 Z1857 100),Z5372,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2582 u18 18),Z5872,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3473⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39190 ok39190)
