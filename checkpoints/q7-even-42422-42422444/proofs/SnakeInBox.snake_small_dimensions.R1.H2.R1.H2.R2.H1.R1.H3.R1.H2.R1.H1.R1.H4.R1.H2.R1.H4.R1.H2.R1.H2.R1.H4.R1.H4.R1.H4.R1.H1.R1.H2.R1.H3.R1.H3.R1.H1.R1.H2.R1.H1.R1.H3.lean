import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s43817 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277083) (lf 8191327227616722354196) (lf 155653)) (node (lf 6375858207) (lf 8855401009271242670104) (lf 6375858207) (lf 6375858207)) (node (lf 96114251522628260181950494) (lf 9372062976718496792620) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17248821465) (lf 1144039658134208602) (lf 17248821465) (lf 17248821465))) (node (node (lf 106507) (lf 3391851) (lf 8191210143922015158310) (lf 106507)) (node (lf 125906229502117) (lf 9150404801462079504412) (lf 125906229502117) (lf 125906229502117)) (node (lf 1777863) (lf 9150639001836842729524) (lf 1777863) (lf 1777863)) (node (lf 1925227) (lf 1130484879725854732) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 1053941277911760948) (lf 12013723795) (lf 12013723795)) (node (lf 129204227498147) (lf 7527082322370501181480) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101173905) (lf 918836584605384762) (lf 15101173905) (lf 15101173905)) (node (lf 16175177905) (lf 1130507970812559392) (lf 16175177905) (lf 16175177905))) (node (node (lf 18143619751945) (lf 8412471985918548705304) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824083) (lf 9150620980841263448104) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 9150666036628746534988) (lf 119311441764505) (lf 119311441764505)) (node (lf 2105581) (lf 1130525565549002822) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1335443) (lf 3391789) (lf 7231916392896497319958) (lf 1335443)) (node (lf 6509830169) (lf 8634103130781108699160) (lf 6509830169) (lf 6509830169)) (node (lf 4765294659) (lf 8486340042399976734772) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 8634112177562782056544) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552966797) (lf 3408249) (lf 8781505959779352690736) (lf 112711552966797)) (node (lf 88859811120685952352403462) (lf 8855355975473992138780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 8265060179407863906358) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726117) (lf 1103500665357533196) (lf 15906726117) (lf 15906726117))) (node (node (lf 117110136283283) (lf 1053944576446644282) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318390292645) (lf 8264961092519480180776) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 1035930175722438714) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 1130525563267301412) (lf 2056403) (lf 2056403))) (node (node (lf 720660063086346376) (lf 7527082313574408159256) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642841255) (lf 7527091331768779194412) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711884953) (lf 8412724220483030745172) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099734106302) (lf 7969660047360073564168) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 7969714100451206758426) (lf 11074084997)) (node (lf 2885984291) (lf 7822176177757792567324) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512599404548) (lf 8486457135990288580660) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008066820014244) (lf 9150666049822886068324) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1302673) (lf 810731504870522904) (lf 8191327255104513048646) (lf 1302673)) (node (lf 2751782921) (lf 1080949679992815644) (lf 2751782921) (lf 2751782921)) (node (lf 13758980237) (lf 8634040096878999814198) (lf 13758980237) (lf 13758980237)) (node (lf 69826438324327) (lf 1130534358286712852) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7822230220957885309060) (lf 128651921014874) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468971) (lf 9150503887250951602216) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 9371999934020294885434) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 1130512369530224682) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897410068490) (lf 8264961083723387158552) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120623157) (lf 8486421102795223040044) (lf 8120623157) (lf 8120623157)) (node (lf 630813) (lf 9371999948313946046548) (lf 630813) (lf 630813)) (node (lf 3260675) (lf 855758702970912776) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1630343) (lf 3277151) (lf 999887085186564128) (lf 1630343)) (node (lf 55528894308389) (lf 7822230220953321111580) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182341) (lf 1080962874132348980) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 1130493675550572552) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187981) (lf 1116978478555529244) (lf 1187981) (lf 1187981)) (node (lf 792726454291169416) (lf 8855491083462813499420) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1958095) (lf 9371954895824997842998) (lf 1958095) (lf 1958095)) (node (lf 1144046262788374758) (lf 1130493676758532122) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118209782210711) (lf 702645110793535512) (lf 118209782210711) (lf 118209782210711)) (node (lf 131953275011240) (lf 1026913080728829992) (lf 131953275011240) (lf 131953275011240)) (node (lf 9076798002144061472918) (lf 1026932871938129996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 1130534360165761072) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 8855355973274968883224) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414164371814629418) (lf 1026915279752085548) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202699579551) (lf 8486529212276024311894) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162383) (lf 7969786150348663422988) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286731) (lf 3277089) (lf 7010483406417541988374) (lf 286731)) (node (lf 14966595743) (lf 1026904284635807768) (lf 14966595743) (lf 14966595743)) (node (lf 140200551833759) (lf 7896026217641687826484) (lf 140200551833759) (lf 140200551833759)) (node (lf 1153045214564909216) (lf 1144040757645852762) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1155085) (lf 3309935) (lf 8191327237512327004198) (lf 1155085)) (node (lf 8412526040113757855906) (lf 837755298638151708) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613961) (lf 7527109351664846848054) (lf 1613961) (lf 1613961)) (node (lf 1630363545428901930) (lf 1130491476795719692) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7748434236364146507923) (lf 837769590141796359) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 128654404575394) (lf 8264952085320225423400) (lf 128654404575394) (lf 128654404575394)) (node (lf 1974417) (lf 7896161328929044070458) (lf 1974417) (lf 1974417)) (node (lf 974899) (lf 1130514567882424352) (lf 974899) (lf 974899))) (node (node (lf 48930482233353) (lf 9150341748868272947224) (lf 48930482233353) (lf 48930482233353)) (node (lf 99517816152213) (lf 9371999924124690235432) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885015) (lf 8486466160781729382484) (lf 16711885015) (lf 16711885015)) (node (lf 69826438225983) (lf 1130525565817438282) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1089541) (lf 3375413) (lf 7305766419586253045782) (lf 1089541)) (node (lf 123705863954585) (lf 8855473066865280729112) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624713411) (lf 918833286070501428) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 8855491120846208843872) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918828892453732493) (lf 3539321) (lf 999895881279586352) (lf 918828892453732493)) (node (lf 127005875298467) (lf 8265096193911231774748) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 9371864823832450269238) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177933) (lf 1130534357749841932) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516071190661) (lf 1008922873824018516) (lf 99516071190661) (lf 99516071190661)) (node (lf 130304007577741) (lf 8855256902879259574312) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704818709) (lf 8634085135074296856634) (lf 5704818709) (lf 5704818709)) (node (lf 1728691) (lf 1130500274633703462) (lf 1728691) (lf 1728691))) (node (node (lf 972865490711134344) (lf 8264952076524132401176) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 135802505322663) (lf 8633895976193365557292) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107521051) (lf 9150593983432754987092) (lf 6107521051) (lf 6107521051)) (node (lf 17249067257) (lf 8191029983444245594120) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 8191327230915257237530) (lf 13221601413)) (node (lf 12013838499) (lf 8486258964412544385052) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 9371900851529957670964) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 9150666050922397696102) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695903) (lf 83571944144920) (lf 8781623067663315697738) (lf 1695903)) (node (lf 26940786647049) (lf 8486511165991677591580) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906480269) (lf 1008906378532306998) (lf 15906480269) (lf 15906480269)) (node (lf 110621361578709332299202606) (lf 1130494776001740822) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 84023517438318590189256710) (lf 1117015861950873696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 8412670153098246389800) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 7896161338824648720460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 138000118644778) (lf 7986667575) (lf 7986667575))) (node (node (lf 102265185861787) (lf 8855256894083166552088) (lf 102265185861787) (lf 102265185861787)) (node (lf 8120623145) (lf 7896161321232462676012) (lf 8120623145) (lf 8120623145)) (node (lf 69825498701911) (lf 1008923970718351446) (lf 69825498701911) (lf 69825498701911)) (node (lf 3350935) (lf 972852293282758664) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 747687705076613156) (lf 9739988966106397196292)) (node (lf 99517145063587) (lf 8412526031313100505116) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736546106338197510) (lf 8486511179185817124916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 1130500272620437512) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 1053934680841994280) (lf 11879587985) (lf 11879587985)) (node (lf 96768366002312) (lf 6641602578033813061672) (lf 96768366002312) (lf 96768366002312)) (node (lf 14966972615) (lf 9150611981338590085174) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983758) (lf 1130507970409906202) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7896026205551489900678) (lf 8633778871607937433624) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691421747) (lf 1116985074618417192) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 1117004865827717196) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264484952) (lf 1130522266477199422) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 87971467575436) (lf 8265096191712208519192) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911211163) (lf 1144008871808548908) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621381278) (lf 9372026971011221946454) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293455) (lf 855760901994168332) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 7969714098252183502870) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 1143997876692271128) (lf 12819095703) (lf 12819095703)) (node (lf 139650796011678) (lf 8486322028001467220020) (lf 139650796011678) (lf 139650796011678)) (node (lf 7181492323) (lf 1117024657037197402) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000833945388945089052676) (lf 3457393) (lf 792726999885283370) (lf 81000833945388945089052676)) (node (lf 8412526040113757855876) (lf 9150422815860589019164) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663051) (lf 8264979114614571089974) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 1103478675124649996) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46732801155093) (lf 1008906381149601846) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417261) (lf 8855247895680004816936) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 8486457139288823463994) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 1130534359092019232) (lf 2056437) (lf 2056437))) (node (node (lf 84122774184073) (lf 7822194189957278826520) (lf 84122774184073) (lf 84122774184073)) (node (lf 134152566636692) (lf 6715425585324827770924) (lf 134152566636692) (lf 134152566636692)) (node (lf 136904298930389) (lf 9371909876321398472788) (lf 136904298930389) (lf 136904298930389)) (node (lf 1720444884026638398) (lf 1103512765085892696) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 7453376400973216923670) (lf 4630585349)) (node (lf 123705863905425) (lf 9371999915328597213208) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161600707) (lf 8633995059783214399540) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727093284) (lf 9372026976508780085344) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 385041) (lf 3359103) (lf 7969885257028256448574) (lf 385041)) (node (lf 1035927981128999046) (lf 9150539909450900865052) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128656686547147) (lf 8412670160794827784246) (lf 128656686547147) (lf 128656686547147)) (node (lf 15906480301) (lf 1130493676355878932) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670533) (lf 117656804606038) (lf 117108525670533) (lf 117108525670533)) (node (lf 1062944631225090188) (lf 8264979106917989695528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307415701) (lf 9150611983537613340730) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007253) (lf 1130514568285077542) (lf 2007253) (lf 2007253))) (node (node (lf 32437539397651) (lf 8855247886883911794712) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974220161190) (lf 8412553061706957799468) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 745557) (lf 9150611997831264501844) (lf 745557) (lf 745557)) (node (lf 17249018081) (lf 8191075019440519381000) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 7969849211738563002400) (lf 7231862348606289805445)) (node (lf 15235080355) (lf 7527046286976412385308) (lf 15235080355) (lf 15235080355)) (node (lf 15369609413) (lf 8486466143189543338036) (lf 15369609413) (lf 15369609413)) (node (lf 131407143526599) (lf 9372063010803357253738) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731789) (lf 1053925884748972056) (lf 2214731789) (lf 2214731789)) (node (lf 3288670217) (lf 8486529180390187106332) (lf 3288670217) (lf 3288670217)) (node (lf 6375989323) (lf 1080963973643976758) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735783) (lf 1130511268676403222) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 87421443301523) (lf 1144040758250029158) (lf 87421443301523) (lf 87421443301523)) (node (lf 7583703085) (lf 9150539916047970631720) (lf 7583703085) (lf 7583703085)) (node (lf 122610110881943) (lf 8486457149184428113996) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130743) (lf 1130511270421233712) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 7896044216647034552344) (lf 18143888236565) (lf 18143888236565)) (node (lf 991285) (lf 8855392013067104190508) (lf 991285) (lf 991285)) (node (lf 105785658228184424664121374) (lf 1080981565830021206) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227913) (lf 7305586270103599759372) (lf 3227913) (lf 3227913)))) (node (node (node (lf 92919001325701) (lf 3457381) (lf 792723701350400036) (lf 92919001325701)) (node (lf 125906229436579) (lf 9371756723147742019612) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503777987) (lf 9371954894725486215220) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 1130512367248523272) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1543675923) (lf 819754097288069172) (lf 1543675923) (lf 1543675923)) (node (lf 58827026571307) (lf 774711500924616744) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101190349) (lf 9150620988537844842550) (lf 15101190349) (lf 15101190349)) (node (lf 1657386792662138928) (lf 1130522264061280282) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 13745439023113) (lf 6641584554839210524696) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282405043) (lf 8634085125178692206632) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 8634085144969901506636) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905708437720) (lf 1130514570298343492) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214846491) (lf 8855392002071987912728) (lf 2214846491) (lf 2214846491)) (node (lf 1126002723126591642) (lf 8855446056262632734764) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338081) (lf 1053965465221333082) (lf 6510338081) (lf 6510338081)) (node (lf 3162391) (lf 8781623033578455236620) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 7305658333195195957270) (lf 1597573)) (node (lf 1318945) (lf 8855446045267516456984) (lf 1318945) (lf 1318945)) (node (lf 4228259873) (lf 9371765743541136310324) (lf 4228259873) (lf 4228259873)) (node (lf 15369789603) (lf 8634103170363527299168) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552868493) (lf 3424627) (lf 972870984980430890) (lf 112711552868493)) (node (lf 88858040197222780681601030) (lf 8265060165114212745244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829040083011) (lf 9150422830154240180278) (lf 58829040083011) (lf 58829040083011)) (node (lf 9224444023324234301610) (lf 1130511268005314572) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190675) (lf 1144014369970962486) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941055082509) (lf 7527091329569755938856) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 963872580879171642) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 1130507971080994852) (lf 2023651) (lf 2023651))) (node (node (lf 119307280507017) (lf 8855211858086892765208) (lf 119307280507017) (lf 119307280507017)) (node (lf 3691307031) (lf 8264952087519248678956) (lf 3691307031) (lf 3691307031)) (node (lf 136903762026649) (lf 1053958868151517268) (lf 136903762026649) (lf 136903762026649)) (node (lf 141304358756543) (lf 134706147213416) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 8191264178321450680342) (lf 2483200005)) (node (lf 1008894837821472912) (lf 6346436651858344083484) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8338874188302428700867) (lf 7896161325630509187124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260036) (lf 9150621013826612281444) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 385055) (lf 3473791) (lf 8781623061066245931070) (lf 385055)) (node (lf 22542605918217) (lf 1008892084881145884) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996997) (lf 9371900852629469298742) (lf 5167996997) (lf 5167996997)) (node (lf 69826572574827) (lf 1130507970007253012) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822122132367603810436) (lf 1117010364392734806) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228259887) (lf 9371783751342576058408) (lf 4228259887) (lf 4228259887)) (node (lf 1098995421161226388) (lf 9150620990736868098106) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147495) (lf 1130534359494672422) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738707987) (lf 7527091320773662916632) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 7896125292435443646508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794701) (lf 9150621005030519259220) (lf 794701) (lf 794701)) (node (lf 3187075) (lf 747672311913824264) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 3359063) (lf 7969876233336327274528) (lf 581639)) (node (lf 1351717) (lf 8412490002516081475612) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 1008905279020679220) (lf 15369543813) (lf 15369543813)) (node (lf 135805726941351) (lf 1130485978969063432) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 810733703893778460) (lf 3288604689) (lf 3288604689)) (node (lf 97318121824421) (lf 8634112140179386712092) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449862223) (lf 8486511180285328752694) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994831) (lf 1130525562327777302) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 118208171548823) (lf 6346382606463792283672) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 8855401018067335692328) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571270) (lf 9371900864724097204300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 1103500667773452336) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378253) (lf 9371783742546483036184) (lf 1946378253) (lf 1946378253)) (node (lf 991273) (lf 8265105209906579554348) (lf 991273) (lf 991273)) (node (lf 123710025162911) (lf 8486511197877514797142) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195149) (lf 7969732107153134878732) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10268844169) (lf 3424615) (lf 8781623046772594769956) (lf 10268844169)) (node (lf 99517145063557) (lf 8264961085922410414108) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023044291) (lf 9371972909123995729972) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227497) (lf 1130525561388253192) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403094675) (lf 98965106933812) (lf 10403094675) (lf 10403094675)) (node (lf 90068884478223274941366282) (lf 8855211866882985787432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843405) (lf 9371999931821271629878) (lf 1843405) (lf 1843405)) (node (lf 132507192107185) (lf 1130493677161185312) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 48930482233367) (lf 7822176175558769311768) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550856883) (lf 8855464068462118993960) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 9150611993433217990732) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056379) (lf 1103512763743715396) (lf 2056379) (lf 2056379))) (node (node (lf 4228112411) (lf 8265105198911463276568) (lf 4228112411) (lf 4228112411)) (node (lf 8523341883) (lf 9150620983040286703660) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490649) (lf 1035953265466703962) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293463) (lf 7969687075554907602964) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 286725) (lf 3178785) (lf 8781650059574266019860) (lf 286725)) (node (lf 10805829787) (lf 9150548914451132366872) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309471) (lf 6863008549512073887796) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272225) (lf 1053968763756265562) (lf 15101272225) (lf 15101272225))) (node (node (lf 221195) (lf 3441003) (lf 8781505954281794551846) (lf 221195)) (node (lf 125905692565637) (lf 9371765730346996776988) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630345) (lf 9371999930721760002100) (lf 1630345) (lf 1630345)) (node (lf 61030076604459) (lf 1103464381473275916) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161207443) (lf 1080962875676033076) (lf 14161207443) (lf 14161207443)) (node (lf 129205167038635) (lf 7822230227550390878248) (lf 129205167038635) (lf 129205167038635)) (node (lf 16174915729) (lf 8633995063081749282874) (lf 16174915729) (lf 16174915729)) (node (lf 17248952497) (lf 1130511269347491872) (lf 17248952497) (lf 17248952497))) (node (node (lf 2214797333) (lf 8486258962213521129496) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 9371981909726180720680) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 963886874530332756) (lf 15101272279) (lf 15101272279)) (node (lf 2007277) (lf 138001997692998) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1597587) (lf 3440941) (lf 7305703369191469744150) (lf 1597587)) (node (lf 87046200935750735069642768) (lf 8855464059666025971736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 8633913994989921583156) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 8855473106447699329120) (lf 15772442787) (lf 15772442787))) (node (node (lf 774704907479523460) (lf 3424633) (lf 8191327243009885143088) (lf 774704907479523460)) (node (lf 100616656707747) (lf 9150503880653881835548) (lf 100616656707747) (lf 100616656707747)) (node (lf 99740291179273090748661770) (lf 8412634131997808754742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 1130525561656688652) (lf 15906726093) (lf 15906726093))) (node (node (lf 86321931657349) (lf 1053944574500093963) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318390292621) (lf 8412535045109425029160) (lf 97318390292621) (lf 97318390292621)) (node (lf 963886882651390098) (lf 1053944574500356154) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056371) (lf 137999715991588) (lf 2056371) (lf 2056371))) (node (node (lf 7969714099905612644488) (lf 7822230218754297856024) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642841239) (lf 8264961094718503436332) (lf 105015642841239) (lf 105015642841239)) (node (lf 9150593986187843240088) (lf 8486511196778003169364) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 9445881521099733975230) (lf 5903633718300100444168) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 6494019610548032061466) (lf 13221568645)) (node (lf 2886000675) (lf 756690505345335324) (lf 2886000675) (lf 2886000675)) (node (lf 13758931139) (lf 8634031088580233429044) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 9372063007504822370404) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 819738704125280280) (lf 999907975907491910) (lf 1695889)) (node (lf 7046766631) (lf 1116978477548650524) (lf 7046766631) (lf 7046766631)) (node (lf 112713566560397) (lf 8855401025763917086774) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076833871) (lf 1130488178931875862) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1237015) (lf 136348502523994) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 7896161319033439420456) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 9150666026733141884986) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 1130514568553513002) (lf 8523800631) (lf 8523800631))) (node (node (lf 102815008792731) (lf 8412535036313332006936) (lf 102815008792731) (lf 102815008792731)) (node (lf 450601) (lf 8855355984270085161004) (lf 450601) (lf 450601)) (node (lf 1826911) (lf 9150666041026793046100) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 8781505937789120135176) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3318163) (lf 8781650066171335786528) (lf 1122313)) (node (lf 55528894341157) (lf 7896017197248293535772) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 1116991671688183860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071983720075411622) (lf 1130494775062216712) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10805715081) (lf 819747500218302504) (lf 10805715081) (lf 10805715081)) (node (lf 96768366002340) (lf 9150638988642703196188) (lf 96768366002340) (lf 96768366002340)) (node (lf 13893198023) (lf 8486529194683838267446) (lf 13893198023) (lf 13893198023)) (node (lf 1080995317913796814) (lf 1130494776270176282) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 6715326495144419672198) (lf 8264843990133075312664) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 131953275011216) (lf 1035920280117788712) (lf 131953275011216) (lf 131953275011216)) (node (lf 9076798001593970114710) (lf 1035940071327088716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147497) (lf 1130511271360757822) (lf 8121147497) (lf 8121147497))) (node (node (lf 86322065875085) (lf 9150503878454858579992) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814629402) (lf 1053936877918961708) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144037465621446862) (lf 9371972927815693402198) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211535) (lf 792710507210866700) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3293473) (lf 7231844335302459260950) (lf 286739)) (node (lf 10671579287) (lf 1053925882802683928) (lf 10671579287) (lf 10671579287)) (node (lf 105015844192414) (lf 819754094268170292) (lf 105015844192414) (lf 105015844192414)) (node (lf 1859683) (lf 1080992560946430042) (lf 1859683) (lf 1859683))) (node (node (lf 24740152582149) (lf 3375473) (lf 999890383721447462) (lf 24740152582149)) (node (lf 8412490009117514285188) (lf 8264979100320919928860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564237449) (lf 7822257256844736544822) (lf 14564237449) (lf 14564237449)) (node (lf 1630361895557480490) (lf 1130493675819008012) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1220629) (lf 954863185621057590) (lf 1220629) (lf 1220629)) (node (lf 128655344107691) (lf 8412526037910170271784) (lf 128655344107691) (lf 128655344107691)) (node (lf 16175079569) (lf 954865381624414266) (lf 16175079569) (lf 16175079569)) (node (lf 811059) (lf 1130522264463933472) (lf 811059) (lf 811059))) (node (node (lf 5972959257) (lf 9371702677753190219800) (lf 5972959257) (lf 5972959257)) (node (lf 134152566751396) (lf 9150666016837537234984) (lf 134152566751396) (lf 134152566751396)) (node (lf 14564384921) (lf 8634040113371674230868) (lf 14564384921) (lf 14564384921)) (node (lf 1720444884563640414) (lf 138002266128458) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 872488965) (lf 3424565) (lf 7969849206241004863510) (lf 872488965)) (node (lf 88521223381137) (lf 9150620972045170425880) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161584323) (lf 8265060178308352278580) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339076) (lf 9150639026026098540640) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 918828892453707908) (lf 3187075) (lf 8781650074967428808752) (lf 918828892453707908)) (node (lf 819747502366670982) (lf 8412670146501176623132) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 129206509461699) (lf 7896161326730020814902) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177901) (lf 1130485979774369812) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108257235077) (lf 1035944471588290644) (lf 117108257235077) (lf 117108257235077)) (node (lf 130303739076749) (lf 9150404808059149271080) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 9150593969139103825978) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056518695862450) (lf 1130507971215212582) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 972865490711117960) (lf 8412526029114077249560) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135802505322647) (lf 9150404810258172526636) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 9371954912317672259668) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067249) (lf 675614717875765256) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 7969732118148251156512) (lf 11074183301)) (node (lf 15235063971) (lf 8855193845887406506012) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 963869282344288308) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 9372063008604333998182) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 113260302041222) (lf 1008889888475185176) (lf 8781650089261079969866) (lf 113260302041222)) (node (lf 2751766537) (lf 8634085118581622439964) (lf 2751766537) (lf 2751766537)) (node (lf 1062962225558880396) (lf 1026920777310224438) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090855) (lf 1130496975025029142) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84023517546404981246148614) (lf 1144037459715145824) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3288719401) (lf 8486457129393218813992) (lf 3288719401) (lf 3288719401)) (node (lf 103367511405016791359471638) (lf 954875277229064268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114800375) (lf 1130534359763107882) (lf 17114800375) (lf 17114800375))) (node (node (lf 102265051635858) (lf 9150404799263056248856) (lf 102265051635858) (lf 102265051635858)) (node (lf 8120623129) (lf 954857685043019820) (lf 8120623129) (lf 8120623129)) (node (lf 69825364451415) (lf 1026938369496268886) (lf 69825364451415) (lf 69825364451415)) (node (lf 3482023) (lf 8781623031379431981064) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740061023700435124228) (lf 3375461) (lf 7969759141945038684196) (lf 9740061023700435124228)) (node (lf 125905424130211) (lf 8486313007608072929308) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027736550504854511622) (lf 8634085131775761973300) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129454243941) (lf 1130507969201946632) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1319057) (lf 1116985075625295912) (lf 1319057) (lf 1319057)) (node (lf 96768365985928) (lf 7527046293573482151976) (lf 96768365985928) (lf 96768365985928)) (node (lf 16040714439) (lf 9371972910223507357750) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 1130511268944838682) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551422750854) (lf 8855139800492854706200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 1144006672785293352) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603545) (lf 1144026463994593356) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284696) (lf 1130525565012131902) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86321998758028) (lf 8412670144302153367576) (lf 86321998758028) (lf 86321998758028)) (node (lf 1126004372998078634) (lf 8412724198492798189612) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9371954918370892693662) (lf 9372062999808240975958) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326223) (lf 8781505939988143390732) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 8191075027137100775446) (lf 1106053)) (node (lf 14966579351) (lf 8412724187497681911832) (lf 14966579351) (lf 14966579351)) (node (lf 1144019321196298398) (lf 8633895980591412068404) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15504023779) (lf 1144046255204073562) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 8781442906086034505770) (lf 81000834017446539126980612)) (node (lf 1368103) (lf 9371783744745506291740) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 8412553067204515938358) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411765419) (lf 1130500272888872972) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46732801187861) (lf 1035927978913873974) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941055131685) (lf 9150395800859894513704) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 8855392020763685584954) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 1130494776941264932) (lf 2007267) (lf 2007267))) (node (node (lf 119307280507029) (lf 7895981166252251250712) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 123709622493337) (lf 1008922871206723668) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304358953151) (lf 1130534362850115672) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 7969885235038023893014) (lf 1409392645)) (node (lf 725166411895472272) (lf 9150666008041444212760) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15235342531) (lf 8855355988668131672116) (lf 15235342531) (lf 15235342531)) (node (lf 130307497681061) (lf 9372063005305799114848) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 647185) (lf 3383707) (lf 7969903271426765963326) (lf 647185)) (node (lf 1035927981061849222) (lf 9371900838335818137628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128656552321218) (lf 8634031089679745056822) (lf 128656552321218) (lf 128656552321218)) (node (lf 8855504637150434525356) (lf 1130494775867523092) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136348821) (lf 1008923973335646294) (lf 117110136348821) (lf 117110136348821)) (node (lf 1062946280693858444) (lf 8486340035802906968104) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098997070630109380) (lf 9371972912422530613306) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007221) (lf 1130522264866586662) (lf 2007221) (lf 2007221))) (node (node (lf 50029725442067) (lf 9150395792063801491480) (lf 50029725442067) (lf 50029725442067)) (node (lf 1107989974220161174) (lf 8633913990591875072044) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 745549) (lf 9371972926716181774420) (lf 745549) (lf 745549)) (node (lf 17248952545) (lf 720650714149552136) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 73735) (lf 3195211) (lf 8191210140623480274976) (lf 73735)) (node (lf 12013887651) (lf 7822194192156302082076) (lf 12013887651) (lf 12013887651)) (node (lf 13758931077) (lf 8634040095779488186420) (lf 13758931077) (lf 13758931077)) (node (lf 131407143526567) (lf 9372063014101892137072) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473613) (lf 1080947482513244184) (lf 3288473613) (lf 3288473613)) (node (lf 7046832169) (lf 8855464061865049227292) (lf 7046832169) (lf 7046832169)) (node (lf 7449731147) (lf 1116992771199811638) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058063) (lf 1130512368188047382) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 100615582834835) (lf 1117024658043895920) (lf 100615582834835) (lf 100615582834835)) (node (lf 7583703081) (lf 963862685274521640) (lf 7583703081) (lf 7583703081)) (node (lf 135804250415255) (lf 8634031101774372962380) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783975) (lf 1103490772168654896) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236557) (lf 837753099614896152) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120606761) (lf 9150539918246993887276) (lf 8120606761) (lf 8120606761)) (node (lf 105785658223678075989245982) (lf 1117010363385856086) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260681) (lf 8191029985643268849676) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10268778629) (lf 3539301) (lf 8781505953182282924068) (lf 10268778629)) (node (lf 99517413531813) (lf 7527091322972686172188) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430101703) (lf 8486529193584326639668) (lf 14430101703) (lf 14430101703)) (node (lf 62129454243881) (lf 1130514566271811592) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812111379) (lf 918833289090400308) (lf 1812111379) (lf 1812111379)) (node (lf 58827831877675) (lf 8264916056523206393896) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843407) (lf 9371981917422762115126) (lf 1843407) (lf 1843407)) (node (lf 202317723713584) (lf 1130525562596212762) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1677910037) (lf 6715371531134182948888) (lf 1677910037) (lf 1677910037)) (node (lf 12550840499) (lf 8855446054063609479208) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769429) (lf 8855446073854818779212) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754200461528) (lf 1103500669115629636) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 2214846487) (lf 9150539907251877609496) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 1080987063388209242) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211543) (lf 5903633724897170210836) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 7969741119849947774998) (lf 1204359)) (node (lf 2214830105) (lf 9150593950447406153752) (lf 2214830105) (lf 2214830105)) (node (lf 401441) (lf 7822257255745224917044) (lf 401441) (lf 401441)) (node (lf 15772475619) (lf 8855464099248444571744) (lf 15772475619) (lf 15772475619))) (node (node (lf 95118293049477) (lf 3539315) (lf 8781650071668893925418) (lf 95118293049477)) (node (lf 88859811084653856798556166) (lf 8412634117704157593628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 9371783759039157452854) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224435015574619766954) (lf 1130512367516958732) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 117108257235091) (lf 1144014369366392843) (lf 117108257235091) (lf 117108257235091)) (node (lf 1351106279510458404) (lf 7822239234749645635624) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916739) (lf 9371909862027747311674) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 1130511269615927332) (lf 2023635) (lf 2023635))) (node (node (lf 88520954912905) (lf 9150359763266782461976) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638307680295) (lf 8412526040109193527340) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950553) (lf 1080980466318393428) (lf 16711950553) (lf 16711950553)) (node (lf 140204310388927) (lf 138004682096744) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 8191327228716233981974) (lf 4630814725)) (node (lf 1008894837687255184) (lf 6641584557038233780252) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1613893) (lf 954862083089530932) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260004) (lf 9371981942711529554020) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 647199) (lf 3506559) (lf 8781650082664010203198) (lf 647199)) (node (lf 57727112241189) (lf 1026906483659063324) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 963870381855916086) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929871) (lf 1130512368053829652) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7822230220957885309074) (lf 1144031962157006934) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7449485359) (lf 7822338313941447966760) (lf 7449485359) (lf 7449485359)) (node (lf 1098997070629994644) (lf 9371981919621785370682) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8121147479) (lf 1130500274902138922) (lf 8121147479) (lf 8121147479))) (node (node (lf 85231410240267290920763402) (lf 7822239225953552613400) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 450613) (lf 918828888023990316) (lf 450613) (lf 450613)) (node (lf 794653) (lf 9371981933915436531796) (lf 794653) (lf 794653)) (node (lf 3195139) (lf 792708308187611144) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122439) (lf 3424599) (lf 8191327234213792120864) (lf 1122439)) (node (lf 55528088969251) (lf 8855211860285916020764) (lf 55528088969251) (lf 55528088969251)) (node (lf 125908377247941) (lf 1026919677798596660) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 1130488177992351752) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731940489) (lf 819740903148535836) (lf 9731940489) (lf 9731940489)) (node (lf 92919941079177) (lf 8855473069064303984668) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695947) (lf 8634085132875273601078) (lf 1695947) (lf 1695947)) (node (lf 140203773485263) (lf 137998776467478) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118209782161559) (lf 6641530511643681980440) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833297) (lf 9150548923247225389096) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191327264458147414166) (lf 963882476483821644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 1130522265537675312) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 7822338305145354944536) (lf 18143888187405) (lf 18143888187405)) (node (lf 991257) (lf 9150548925446248644652) (lf 991257) (lf 991257)) (node (lf 140202833862863) (lf 8634085150467459645526) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244301) (lf 738667311682322444) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11342585993) (lf 3457383) (lf 792724800862027814) (lf 11342585993)) (node (lf 125906229469349) (lf 8412535038512355262492) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 8855473082258443518004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 134699302060040) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013707411) (lf 1008905281637974068) (lf 12013707411) (lf 12013707411)) (node (lf 90068884532267570048622602) (lf 9150359772062875484200) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1974477) (lf 9150666024534118629430) (lf 1974477) (lf 1974477)) (node (lf 17248952559) (lf 1130494776672829472) (lf 17248952559) (lf 17248952559))) (node (node (lf 1677910025) (lf 7895963151853741735960) (lf 1677910025) (lf 1677910025)) (node (lf 12282388643) (lf 9150611973642008690728) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 8634112166567665778764) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105595) (lf 1130534361507938372) (lf 2105595) (lf 2105595))) (node (node (lf 6375596059) (lf 8412679151501408124952) (lf 6375596059) (lf 6375596059)) (node (lf 4228309039) (lf 9150638997438796218412) (lf 4228309039) (lf 4228309039)) (node (lf 123710025179297) (lf 1053967664244621402) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162395) (lf 7969714097152671875092) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548869) (lf 3211553) (lf 5903651740395191353366) (lf 548869)) (node (lf 10805829783) (lf 9371909843336049639448) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866551) (lf 7527091336166825705524) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345441441) (lf 1080990361923141722) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 352267) (lf 3457387) (lf 7969885243834116915238) (lf 352267)) (node (lf 125906229436549) (lf 7527109337371195686940) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564253833) (lf 9150666023434607001652) (lf 14564253833) (lf 14564253833)) (node (lf 1630363545429098570) (lf 1130485979237498892) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013756563) (lf 1116991672695062580) (lf 12013756563) (lf 12013756563)) (node (lf 129205167022243) (lf 7896017203845363302440) (lf 129205167022243) (lf 129205167022243)) (node (lf 1974497) (lf 9150503897146556252218) (lf 1974497) (lf 1974497)) (node (lf 1153054011731837104) (lf 1103490771094913056) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1677893641) (lf 8633832914803465977880) (lf 1677893641) (lf 1677893641)) (node (lf 3557072917) (lf 8855491090059883266088) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930391) (lf 8265105231896812109908) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754267570412) (lf 1130534361642156102) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 1597603) (lf 3522861) (lf 7453277321781414592534) (lf 1597603)) (node (lf 88521357631641) (lf 9150611964845915668504) (lf 88521357631641) (lf 88521357631641)) (node (lf 5033746499) (lf 7822338320538517733428) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 9150621011627589025888) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918820095555379332) (lf 3449251) (lf 972874283515314224) (lf 918820095555379332)) (node (lf 127004935774371) (lf 9371864809538799108124) (lf 127004935774371) (lf 127004935774371)) (node (lf 99740291233317385855918090) (lf 8633995060882726027318) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726061) (lf 134699570495500) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339658901) (lf 1117004866834595916) (lf 99516339658901) (lf 99516339658901)) (node (lf 95119232770189) (lf 8486322021404397453352) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1116994970223067194) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 1130534359360454692) (lf 1859795) (lf 1859795))) (node (node (lf 972865490711134356) (lf 7896017195049270280216) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 100617327796375) (lf 8412535047308448284716) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087627) (lf 8634085149367948017748) (lf 6376087627) (lf 6376087627)) (node (lf 9445881521099197104318) (lf 7010438362724686807048) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 8191210137324945391642) (lf 10000375941)) (node (lf 11208532131) (lf 8264898035527627112476) (lf 11208532131) (lf 11208532131)) (node (lf 14295802051) (lf 8855392017465150701620) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616135) (lf 9150639029324633423974) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302663) (lf 954846692946640920) (lf 8781650087062056714310) (lf 1302663)) (node (lf 57727112241161) (lf 1144000075715526684) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906480325) (lf 9150548930943806783542) (lf 15906480325) (lf 15906480325)) (node (lf 69826438324303) (lf 1130491477466808342) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 47832447000599) (lf 139647037456474) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 954855486019764264) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 9372026955618059157562) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 1130522265135022122) (lf 7986798679) (lf 7986798679))) (node (node (lf 102814874558611) (lf 8486322012608304431128) (lf 102814874558611) (lf 102814874558611)) (node (lf 450585) (lf 9150503889449974857772) (lf 450585) (lf 450585)) (node (lf 53332690034775) (lf 9372026969911710318676) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293443) (lf 8191246156226359771144) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 1071944679627227168) (lf 22541666230281)) (node (lf 88253503491431971867082756) (lf 810733700873879580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1144013269855060020) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 1130496974085505032) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879456905) (lf 963862688294420520) (lf 11879456905) (lf 11879456905)) (node (lf 792726454291169416) (lf 9371999917527620468764) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972619) (lf 8634103147273783115830) (lf 14966972619) (lf 14966972619)) (node (lf 1144046262788374734) (lf 1130496975293464602) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7895918115861830975622) (lf 8412417942723020161048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131953274978448) (lf 1053934678895706152) (lf 131953274978448) (lf 131953274978448)) (node (lf 1777753) (lf 1053954470105006156) (lf 1777753) (lf 1777753)) (node (lf 8121147481) (lf 1130512370872401982) (lf 8121147481) (lf 8121147481))) (node (node (lf 88521223348365) (lf 7896161310237346398232) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814563866) (lf 1080958476085837868) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926440472734) (lf 9150621006130030886998) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244303) (lf 7969849200743446724620) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 7305631311597431685142) (lf 548883)) (node (lf 12819095707) (lf 1080947480969560088) (lf 12819095707) (lf 12819095707)) (node (lf 139650796044470) (lf 8264961099116549947444) (lf 139650796044470) (lf 139650796044470)) (node (lf 6913040483) (lf 1117021358502264922) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217805837) (lf 3408241) (lf 8781650069469870669862) (lf 42334217805837)) (node (lf 8412526037914533249156) (lf 8633913981795782049820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1777801) (lf 7896044233139708969014) (lf 1777801) (lf 1777801)) (node (lf 131407546245323) (lf 1130494775330652172) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 29139004497941) (lf 963870384875814966) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944578930204834) (lf 8486313014205142695976) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1080987069697327248) (lf 8265096210403906191418) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1666396739890462770) (lf 1130525562998865952) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5972893705) (lf 6641602569237720039448) (lf 5972893705) (lf 5972893705)) (node (lf 134152566751380) (lf 9372026945722454507560) (lf 134152566751380) (lf 134152566751380)) (node (lf 136903762043033) (lf 8855401042256591503444) (lf 136903762043033) (lf 136903762043033)) (node (lf 1720444884563640382) (lf 1130534361910591562) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 8191210135125922136086) (lf 1409359877)) (node (lf 123705863938201) (lf 9371981900930087698456) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235326147) (lf 8412634130898297126964) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339044) (lf 9371999954911015813216) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 139271) (lf 3219847) (lf 1071953475720249392) (lf 139271)) (node (lf 1035920284480454790) (lf 8486457122796149047324) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 113263389532354) (lf 954863182601158710) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906676941) (lf 1130488178797658132) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136316053) (lf 1117009264881107028) (lf 117110136316053) (lf 117110136316053)) (node (lf 1062946280693907620) (lf 9371765736944066543656) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530389) (lf 8486529196882861523002) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040053) (lf 1130511269750145062) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 8486313005409049673752) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 9371765739143089799212) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287405265141786) (lf 8486529211176512684116) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249067233) (lf 7010483398720960593928) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 8191102054232423186464) (lf 13221666949)) (node (lf 11476983971) (lf 9150341751067296202780) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 8265105214304626065460) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 9150666053121420951658) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 1026904286984699928) (lf 1071975465952804952) (lf 1187857)) (node (lf 7046766629) (lf 8855446047466539712540) (lf 7046766629) (lf 7046766629)) (node (lf 1695823) (lf 1035927976699183158) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 1130500273559961622) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84023517546408279848181766) (lf 1117018060974129252) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3288703017) (lf 8634031081983163662376) (lf 3288703017) (lf 3288703017)) (node (lf 119311441748119) (lf 8265096220299510841420) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 1130507971886301232) (lf 16712130791) (lf 16712130791))) (node (node (lf 102265185853586) (lf 9371765728147973521432) (lf 102265185853586) (lf 102265185853586)) (node (lf 434217) (lf 8265096202707324796972) (lf 434217) (lf 434217)) (node (lf 69825364451407) (lf 1035945568885227606) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178761) (lf 7969660049559096819724) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061028098481635332) (lf 3391845) (lf 765702103586127908) (lf 9740061028098481635332)) (node (lf 99517413499043) (lf 8855247889082935050268) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 8855446060660679245876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 1103489669972656136) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1450129) (lf 1144006673389568040) (lf 1450129) (lf 1450129)) (node (lf 1400875) (lf 7822194198753371848744) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 8634112154473037873206) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913457) (lf 1130512368456482842) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253401) (lf 9150287705672744402968) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 8412724196293774934056) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 8412724216084984234060) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200477940) (lf 138001460822078) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 87971467526284) (lf 8486457120597125791768) (lf 87971467526284) (lf 87971467526284)) (node (lf 1126004372998078618) (lf 8486511174787770613804) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144036915261587614) (lf 1026943867054456922) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3178773) (lf 8191327223218675843084) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 720658410730946582) (lf 1204357)) (node (lf 14966841503) (lf 8486511163792654336024) (lf 14966841503) (lf 14966841503)) (node (lf 516145) (lf 8855256909476329340980) (lf 516145) (lf 516145)) (node (lf 15772459235) (lf 1144050653250650202) (lf 15772459235) (lf 15772459235))) (node (node (lf 95118293082253) (lf 3539313) (lf 855777394668585002) (lf 95118293082253)) (node (lf 30239321546787) (lf 7822338307344378200092) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829174317131) (lf 8486340043499488362550) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224444023324234498250) (lf 1103486371706159116) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 83417800140907063963435012) (lf 1053942377423388726) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941055131661) (lf 9371756729744811786280) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933395) (lf 9150539925943575281722) (lf 5704933395) (lf 5704933395)) (node (lf 2007251) (lf 1130496975964553252) (lf 2007251) (lf 2007251))) (node (node (lf 88520954929289) (lf 774702704831594520) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228309031) (lf 7822230229749414133804) (lf 4228309031) (lf 4228309031)) (node (lf 16711885013) (lf 1026937269984641108) (lf 16711885013) (lf 16711885013)) (node (lf 141304358887647) (lf 138003608305758) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483134469) (lf 3277119) (lf 8191246163922941165590) (lf 2483134469)) (node (lf 1008894837821505688) (lf 9372026936926361485336) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14161633475) (lf 9150503893848021368884) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 8634112179761805312100) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385035) (lf 3408255) (lf 8191327250706466537534) (lf 385035)) (node (lf 1384489) (lf 963856088204754972) (lf 1384489) (lf 1384489)) (node (lf 128656686538946) (lf 8855392018564662329398) (lf 128656686538946) (lf 128656686538946)) (node (lf 1957999) (lf 1130496974890811412) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 1035945571099918422) (lf 117110136283269) (lf 117110136283269)) (node (lf 3288719403) (lf 8633913988392851816488) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070630109332) (lf 8634112156672061128762) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023543) (lf 1130525563401519142) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 9371756720948718764056) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986125593821334) (lf 9150422824656682041388) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 745501) (lf 8634112170965712289876) (lf 745501) (lf 745501)) (node (lf 1157564758855909600) (lf 6494001586253917896712) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 188423) (lf 3244363) (lf 855771897110446112) (lf 188423)) (node (lf 15235113123) (lf 7895981168451274506268) (lf 15235113123) (lf 15235113123)) (node (lf 15369674949) (lf 9150548929844295155764) (lf 15369674949) (lf 15369674949)) (node (lf 127008828350631) (lf 1130480481410842632) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 1116976279532273688) (lf 2214731785) (lf 2214731785)) (node (lf 57727649128457) (lf 9150611967044938924060) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 1144014369366687798) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735759) (lf 1130514567211335702) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 118207768879251) (lf 1144050653854679160) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494582086001678942224) (lf 8486466136592473571368) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118211661586583) (lf 8855392030659290234956) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 1130512369932877872) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214830107) (lf 8264979098121896673304) (lf 2214830107) (lf 2214830107)) (node (lf 8120606745) (lf 9371900847131911159852) (lf 8120606745) (lf 8120606745)) (node (lf 123710025162959) (lf 1144031961552732246) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293449) (lf 7969687071156861091852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11342520453) (lf 3359079) (lf 7969903257133114802212) (lf 11342520453)) (node (lf 95119098552453) (lf 7822239228152575868956) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 8855464075059188760628) (lf 15503843527) (lf 15503843527)) (node (lf 66527500754985) (lf 1103500665089097736) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812127763) (lf 954862086109429812) (lf 1812127763) (lf 1812127763)) (node (lf 58827831894059) (lf 8486276985408123666472) (lf 58827831894059) (lf 58827831894059)) (node (lf 1974479) (lf 8855491097756464660534) (lf 1974479) (lf 1974479)) (node (lf 202317723664432) (lf 137999044902938) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 18143619768329) (lf 6862945483724127797272) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 9150593959243499175976) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332377) (lf 9150593979034708475980) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089211) (lf 1130525565414785092) (lf 2089211) (lf 2089211))) (node (node (lf 4228128799) (lf 9371900836136794882072) (lf 4228128799) (lf 4228128799)) (node (lf 4228341815) (lf 9371954890327439704108) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457315872) (lf 1117015860944044122) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227927) (lf 7969669061156398088212) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 8191102048734865047574) (lf 1335431)) (node (lf 53328528777241) (lf 9371954879332323426328) (lf 53328528777241) (lf 53328528777241)) (node (lf 175926021586976) (lf 837768492777685044) (lf 175926021586976) (lf 175926021586976)) (node (lf 15504007363) (lf 9150612004428334268512) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479093893) (lf 3252619) (lf 7969849220534656024624) (lf 112710479093893)) (node (lf 88859811120682653817520134) (lf 8486421093999130017820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979639883) (lf 7822338321638029361206) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444022773874507946) (lf 1103492968776024076) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 99516339626131) (lf 102263641817146) (lf 99516339626131) (lf 99516339626131)) (node (lf 1351104630041640972) (lf 7896026211044618059816) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916691) (lf 1008908577555562554) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 1130512369127571492) (lf 2023603) (lf 2023603))) (node (node (lf 119307280490633) (lf 9371720692151699734552) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307581975) (lf 8633886968994110799916) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272217) (lf 1117009263874228308) (lf 15101272217) (lf 15101272217)) (node (lf 140203773386943) (lf 5534689829625983565832) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 972859989864153110) (lf 9463472261)) (node (lf 1335331) (lf 6715371533333206204444) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 8265096207105371308084) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 9150639028225121796196) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81605370723245044590002182) (lf 3539327) (lf 1071961172301643838) (lf 81605370723245044590002182)) (node (lf 3288670247) (lf 1035913683048022044) (lf 3288670247) (lf 3288670247)) (node (lf 5167947789) (lf 8265105215404137693238) (lf 5167947789) (lf 5167947789)) (node (lf 62129856929839) (lf 1130514567077117972) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7822230218758660702340) (lf 126452897726554) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3154468903) (lf 918826689000734760) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 8855491099955487916090) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 1130507971483648042) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590831888008332066826) (lf 7896026202248525037592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3691421737) (lf 8265060173910305767468) (lf 3691421737) (lf 3691421737)) (node (lf 696397) (lf 8855491114249139077204) (lf 696397) (lf 696397)) (node (lf 3219847) (lf 7969849198544423469064) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 3490135) (lf 972865487422292000) (lf 1237127)) (node (lf 29140078370853) (lf 6715425576528734748700) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 1035926877187555380) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 1103469878763061256) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715085) (lf 954848891969896476) (lf 10805715085) (lf 10805715085)) (node (lf 97318121824393) (lf 9150620974244193681436) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695943) (lf 8855446061760190873654) (lf 1695943) (lf 1695943)) (node (lf 140203773452495) (lf 1130534358420930582) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 100615985488019) (lf 6715317487938654404632) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030800529) (lf 9371909852132142661672) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798002144061571222) (lf 9371909871923351961676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 1130525564072607792) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214830093) (lf 918817892907712536) (lf 2214830093) (lf 2214830093)) (node (lf 8120508441) (lf 9371909854331165917228) (lf 8120508441) (lf 8120508441)) (node (lf 140202833862815) (lf 8855446079352376918102) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260685) (lf 7969759128750899150860) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11342651529) (lf 3309929) (lf 8781442903887011250214) (lf 11342651529)) (node (lf 125905424130181) (lf 8633895967397272535068) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630405) (lf 9150620987438333214772) (lf 1630405) (lf 1630405)) (node (lf 66528037642281) (lf 137997836943368) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161191059) (lf 1026919680147488820) (lf 14161191059) (lf 14161191059)) (node (lf 90068884532267569981440010) (lf 9371720700947792756776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679505) (lf 9372026953419035902006) (lf 1679505) (lf 1679505)) (node (lf 141303419363505) (lf 1130496975696117792) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 48929945346057) (lf 756688306322079768) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282388627) (lf 8634112146776456478760) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 8855473095452583051340) (lf 14564384981) (lf 14564384981)) (node (lf 2056429) (lf 1130514570432561222) (lf 2056429) (lf 2056429))) (node (node (lf 4228112407) (lf 8486466127796380549144) (lf 4228112407) (lf 4228112407)) (node (lf 8523341879) (lf 9371999926323713490988) (lf 8523341879) (lf 8523341879)) (node (lf 17248821471) (lf 1080989262411497562) (lf 17248821471) (lf 17248821471)) (node (lf 3195163) (lf 8781505944386189901844) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 548871) (lf 3244321) (lf 6493947550754970746902) (lf 548871)) (node (lf 12819112095) (lf 1008889885857890328) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866527) (lf 7822239241346715402292) (lf 140200551866527) (lf 140200551866527)) (node (lf 17248821409) (lf 1117019159478976602) (lf 17248821409) (lf 17248821409))) (node (node (lf 614411) (lf 3285391) (lf 8191246172719034187814) (lf 614411)) (node (lf 6641602578041397330052) (lf 7822257242551085383708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1777861) (lf 9372062981116543303732) (lf 1777861) (lf 1777861)) (node (lf 1630363545429098538) (lf 1130488178260787212) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161240211) (lf 1144013270459334708) (lf 14161240211) (lf 14161240211)) (node (lf 102266125508770) (lf 810740297943646248) (lf 102266125508770) (lf 102266125508770)) (node (lf 1843345) (lf 9371864826031473524794) (lf 1843345) (lf 1843345)) (node (lf 974947) (lf 1130512368859136032) (lf 974947) (lf 974947))) (node (node (lf 2214797321) (lf 8855193843688383250456) (lf 2214797321) (lf 2214797321)) (node (lf 1387137825643986964) (lf 9150638995239772962856) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509721) (lf 8412679184486756958292) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089087) (lf 1130522267282505802) (lf 2089087) (lf 2089087)))) (node (node (node (lf 873787397950718084) (lf 3178801) (lf 8191147084731138834454) (lf 873787397950718084)) (node (lf 123705863954589) (lf 8634112137980363456536) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 7896125296833490157620) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 9371981940512506298464) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401540) (lf 3473785) (lf 8781623053369664536624) (lf 918828891648401540)) (node (lf 127005875314855) (lf 954848888949997596) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385788735498) (lf 9150503894947532996662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 137998105378828) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525703317) (lf 963886877550231636) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390243469) (lf 8633895973994342301736) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973385285) (lf 1144016568389943354) (lf 5973385285) (lf 5973385285)) (node (lf 1859763) (lf 1130496976098770982) (lf 1859763) (lf 1859763))) (node (node (lf 972861642219094152) (lf 810731501850624024) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642742935) (lf 8486322023603420708908) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087579) (lf 8855446078252865290324) (lf 6376087579) (lf 6376087579)) (node (lf 9408965512754617893054) (lf 7969669054559328321544) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 855768598575562778) (lf 11074117765)) (node (lf 11476967587) (lf 8412471988117571960860) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 9150539922645040398388) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616103) (lf 9371999958209550696550) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695879) (lf 963853892201398296) (lf 1071965570348154950) (lf 1695879)) (node (lf 3288670245) (lf 8412724189696705167388) (lf 3288670245) (lf 3288670245)) (node (lf 13758931085) (lf 9371909859828724056118) (lf 13758931085) (lf 13758931085)) (node (lf 69826438324271) (lf 1130493676490096662) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 84022336846697872777953286) (lf 1035951068658057312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449600047) (lf 8265096200508301541416) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151174) (lf 9372062984415078187066) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 1130525563669954602) (lf 7986798647) (lf 7986798647))) (node (node (lf 86871888846994) (lf 8633895965198249279512) (lf 86871888846994) (lf 86871888846994)) (node (lf 991287) (lf 9371864818334892130348) (lf 991287) (lf 991287)) (node (lf 69825498701915) (lf 9372062998708729348180) (lf 69825498701915) (lf 69825498701915)) (node (lf 3318163) (lf 8191327221019652587528) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79790579942186610048679940) (lf 3490145) (lf 6494001601647080685604) (lf 79790579942186610048679940)) (node (lf 95119098552483) (lf 8264952078723155656732) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027664488512300269574) (lf 8412724202890844700724) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1108016365720617126) (lf 1103478674856214536) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187977) (lf 1008898684568207400) (lf 1187977) (lf 1187977)) (node (lf 92919873962120) (lf 9150666010240467468316) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040714443) (lf 8855464076158700388406) (lf 16040714443) (lf 16040714443)) (node (lf 1144046262788341966) (lf 1130500273828397082) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7896026202252887867526) (lf 8486204919017992585240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466419) (lf 1080956277062582312) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 1080976068271882316) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121032793) (lf 1130514569895690302) (lf 8121032793) (lf 8121032793))) (node (node (lf 87971467575444) (lf 954846689926742040) (lf 87971467575444) (lf 87971467575444)) (node (lf 1414162721943142426) (lf 1116987273641672748) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1144037465621446814) (lf 9371981935014948159574) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3260687) (lf 8191210129628363997196) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548899) (lf 3162407) (lf 7453205264187376533526) (lf 548899)) (node (lf 14966579355) (lf 1116976278525394968) (lf 14966579355) (lf 14966579355)) (node (lf 139650796044446) (lf 8412535051706494795828) (lf 139650796044446) (lf 139650796044446)) (node (lf 7181475939) (lf 1144042956669141082) (lf 7181475939) (lf 7181475939))) (node (node (lf 80999653353768227677749252) (lf 3441009) (lf 7969786166841337839658) (lf 80999653353768227677749252)) (node (lf 8412526040113556504708) (lf 8855274910680699322396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118760544960648) (lf 837769592289312822) (lf 118760544960648) (lf 118760544960648)) (node (lf 130307900334251) (lf 1130496974353940492) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 46731190542357) (lf 100064618561590) (lf 46731190542357) (lf 46731190542357)) (node (lf 128655344099490) (lf 8633886966795087544360) (lf 128655344099490) (lf 128655344099490)) (node (lf 1728595) (lf 8412670162993851039802) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 137999447556128) (lf 2023669) (lf 2023669))) (node (node (lf 88520954929301) (lf 7527046284777389129752) (lf 88520954929301) (lf 88520954929301)) (node (lf 1098977826827436180) (lf 9372062974519473537064) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272277) (lf 9150548947436481200212) (lf 15101272277) (lf 15101272277)) (node (lf 1720444884563509310) (lf 134704670769240) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 8781505945485701529622) (lf 2483101701)) (node (lf 123705863938193) (lf 9150638986443679940632) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 8486421107193269551156) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 9150666047623862812768) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253969) (lf 3416479) (lf 8781532989073698357310) (lf 253969)) (node (lf 8486322021408760414342) (lf 8855392004271011168284) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053955576194228418) (lf 8265096208204882935862) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906676909) (lf 1130491477332590612) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626117) (lf 1144030862645379156) (lf 99516339626117) (lf 99516339626117)) (node (lf 1062946280693907596) (lf 837761895707918376) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117112149942421) (lf 8634103149472806371386) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007269) (lf 1130512369261789222) (lf 2007269) (lf 2007269))) (node (node (lf 50029859676187) (lf 8633886957998994522136) (lf 50029859676187) (lf 50029859676187)) (node (lf 855784546461073558) (lf 837764094731173932) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794715) (lf 8855464092651374805076) (lf 794715) (lf 794715)) (node (lf 17249018097) (lf 7969714090555602108424) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 7969786161343779700768) (lf 13221798021)) (node (lf 12013854883) (lf 6641602571436743295004) (lf 12013854883) (lf 12013854883)) (node (lf 14295867589) (lf 8412679166894570913844) (lf 14295867589) (lf 14295867589)) (node (lf 108203214782563847118798886) (lf 9372026982006338224234) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140957193) (lf 1035911486239457304) (lf 1071978764487688286) (lf 1140957193)) (node (lf 57727112224777) (lf 9150593952646429409308) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 1053942375477100598) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090831) (lf 1130507970141470742) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517546408279781031942) (lf 1117019160485757030) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62125695672361) (lf 8855392010868080934952) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 8412670172889455689804) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 1103489672657010736) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 7822257240352062128152) (lf 1286173) (lf 1286173)) (node (lf 434201) (lf 8412670155297269645356) (lf 434201) (lf 434201)) (node (lf 69825364418639) (lf 1053959967663145046) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211529) (lf 6493929530858903093260) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098951421958) (lf 3424613) (lf 7969786163542802956324) (lf 9740061028098951421958)) (node (lf 125905692565667) (lf 9150395794262824747036) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430036163) (lf 9150593965840568942644) (lf 14430036163) (lf 14430036163)) (node (lf 57731273498665) (lf 1103490769484300296) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1204243) (lf 918828891043889196) (lf 1204243) (lf 1204243)) (node (lf 32438747504683) (lf 7895981175048344272936) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695949) (lf 8855473083357955145782) (lf 1695949) (lf 1695949)) (node (lf 202317723713640) (lf 1130514567479771162) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 18143619768341) (lf 6346436649659320827928) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840787) (lf 8486511172588747358248) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348761) (lf 8486511192379956658252) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410315284696) (lf 1130534361105285182) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1302559) (lf 8634031073187070640152) (lf 1302559) (lf 1302559)) (node (lf 1126004372998013082) (lf 8634085127377715462188) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 1035951066443415642) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 972854492306014220) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 8191093041535610290198) (lf 1335429)) (node (lf 8191210140627843104918) (lf 8634085116382599184408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516129) (lf 9150404814656219037748) (lf 516129) (lf 516129)) (node (lf 15369789635) (lf 8486529217773582450784) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479126669) (lf 3359091) (lf 8781505956480817807402) (lf 112710479126669)) (node (lf 56628540153895) (lf 918820091930968092) (lf 56628540153895) (lf 56628540153895)) (node (lf 50032947060803) (lf 8633913996089433210934) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224444023324234498218) (lf 1130507969470382092) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 86321931657363) (lf 1116992772206690358) (lf 86321931657363) (lf 86321931657363)) (node (lf 24741897609229) (lf 6863008542915004121128) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 9371900854828492554298) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 1130500274499485732) (lf 2056439) (lf 2056439))) (node (node (lf 119307817394327) (lf 8264916047727113371672) (lf 119307817394327) (lf 119307817394327)) (node (lf 4228309015) (lf 810742496966901804) (lf 4228309015) (lf 4228309015)) (node (lf 14564368537) (lf 1035944469373599828) (lf 14564368537) (lf 14564368537)) (node (lf 141304358887615) (lf 1130534363252768862) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 891795196571336726) (lf 4630618117)) (node (lf 1008894837821505680) (lf 9372062965723380514840) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235375299) (lf 9371864822732938641460) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 8855473108646722584676) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647179) (lf 3441023) (lf 972881980096708670) (lf 647179)) (node (lf 2751782949) (lf 8855401011470265925660) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 9150539923744552026166) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 1130500273425743892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6641530511650192507012) (lf 1035945568885194763) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719399) (lf 9150422822457658785832) (lf 3288719399) (lf 3288719399)) (node (lf 9002984002601856041108) (lf 8855473085556978401338) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523817079) (lf 137999850209318) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738740763) (lf 6863008534118911098904) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974220062870) (lf 7822338316140471222316) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794709) (lf 8855473099850629562452) (lf 794709) (lf 794709)) (node (lf 3162371) (lf 8191102041038283653128) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3260747) (lf 8781505950983259668512) (lf 319495)) (node (lf 8338730055520019054755) (lf 774704903854850076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295801989) (lf 9371909858729212428340) (lf 14295801989) (lf 14295801989)) (node (lf 135805726941383) (lf 1130484879457419272) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473609) (lf 1143997877296545816) (lf 3288473609) (lf 3288473609)) (node (lf 7046766601) (lf 9371972895929856196636) (lf 7046766601) (lf 7046766601)) (node (lf 7449731143) (lf 8412724203990356328502) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 1130522263792844822) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 100615985504407) (lf 6198808653873847435288) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318390276241) (lf 8634040089182418419752) (lf 97318390276241) (lf 97318390276241)) (node (lf 122609976533143) (lf 9150539935839179931724) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783927) (lf 1130514568956166192) (lf 17114783927) (lf 17114783927))) (node (node (lf 15944730714125) (lf 9150422813661565763608) (lf 15944730714125) (lf 15944730714125)) (node (lf 335897) (lf 963864884297777196) (lf 335897) (lf 335897)) (node (lf 140202833862871) (lf 8412724221582542372950) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178765) (lf 7969714092754625363980) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92919001391241) (lf 3408231) (lf 972867686445547556) (lf 92919001391241)) (node (lf 125905692598437) (lf 819740900128636956) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503909063) (lf 9150611980239078457396) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642341) (lf 1130522262853320712) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 963869285364187188) (lf 10134659219) (lf 10134659219)) (node (lf 90067113590792198824411146) (lf 8633850937998068514856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16175079631) (lf 9150639002936354357302) (lf 16175079631) (lf 16175079631)) (node (lf 16175194349) (lf 1130534358689366042) (lf 16175194349) (lf 16175194349))) (node (node (lf 2214797335) (lf 7527028270378879615000) (lf 2214797335) (lf 2214797335)) (node (lf 12148170899) (lf 8486529186987256873000) (lf 12148170899) (lf 12148170899)) (node (lf 66526426865689) (lf 9371954907919625748556) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056427) (lf 134703328591940) (lf 2056427) (lf 2056427))) (node (node (lf 2080595991) (lf 963853889181499416) (lf 2080595991) (lf 2080595991)) (node (lf 4228341807) (lf 9150611975841031946284) (lf 4228341807) (lf 4228341807)) (node (lf 15101321433) (lf 1144037459110920282) (lf 15101321433) (lf 15101321433)) (node (lf 3277079) (lf 8191029990041315360788) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 765694407004733462) (lf 1597575)) (node (lf 6509830173) (lf 8486529178191163850776) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 8264979113515059462196) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 9371972933313251541088) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552835717) (lf 3375481) (lf 855780693203468336) (lf 112711552835717)) (node (lf 88859811120685952419553286) (lf 8633995046589074866204) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979607107) (lf 918834385582129206) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177963) (lf 1130514566540247052) (lf 16175177963) (lf 16175177963))) (node (node (lf 117108525670547) (lf 1053944574500093959) (lf 117108525670547) (lf 117108525670547)) (node (lf 1351106279510409228) (lf 819747497198403624) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134467) (lf 1026922976333479994) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 1130514568150859812) (lf 2056419) (lf 2056419))) (node (node (lf 119307817394313) (lf 6715425574329711493144) (lf 119307817394313) (lf 119307817394313)) (node (lf 65425170161703) (lf 9371756731943835041836) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930329) (lf 1144030862041104468) (lf 136904298930329) (lf 136904298930329)) (node (lf 9445881521099734106334) (lf 5903624711100845686792) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 1071939182069088278) (lf 10000343173)) (node (lf 2617548835) (lf 7527028272577902870556) (lf 2617548835) (lf 2617548835)) (node (lf 11953868503918561476612) (lf 8412670159695316156468) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074083391570215076) (lf 9371999957110039068772) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187975) (lf 756688309341978648) (lf 8781623064364780814404) (lf 1187975)) (node (lf 26940786663433) (lf 1053928081825939484) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980293) (lf 8486466144289054965814) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574823) (lf 1130525562193559572) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230220957683957892) (lf 128649974726663) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 8265060171711282511912) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 9150639005135377612858) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 1130511270018580522) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590957989897477251082) (lf 819738701105381400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3691421721) (lf 8412634126500250615852) (lf 3691421721) (lf 3691421721)) (node (lf 696349) (lf 9150639019429028773972) (lf 696349) (lf 696349)) (node (lf 3252619) (lf 8191210127429340741640) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 3359067) (lf 8781623044573571514400) (lf 1368199)) (node (lf 55528357437477) (lf 7527082315773431414812) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311429) (lf 1053941275965472820) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846534) (lf 1130491476527284232) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11879456909) (lf 1008892087498440732) (lf 11879456909) (lf 11879456909)) (node (lf 97318121808009) (lf 9371981903129110954012) (lf 97318121808009) (lf 97318121808009)) (node (lf 1827023) (lf 9150593966940080570422) (lf 1827023) (lf 1827023)) (node (lf 9372026984762366017742) (lf 1130491477735243802) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 118209782145171) (lf 7822122132363240767512) (lf 118209782145171) (lf 118209782145171)) (node (lf 97318323159184) (lf 1008898681950912552) (lf 97318323159184) (lf 97318323159184)) (node (lf 9076770979996205891734) (lf 1008918473160212556) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372063017957162926262) (lf 138000521297968) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88521223397525) (lf 8265060162915189489688) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 1008900880974168108) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699579599) (lf 9150593984532266614870) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293453) (lf 765688909446594572) (lf 3293453) (lf 3293453)))) (node (node (node (lf 6198790635083801870468) (lf 3359083) (lf 7969849215037097885734) (lf 6198790635083801870468)) (node (lf 99517413499013) (lf 8855256896282189807644) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277897) (lf 9371981916323250487348) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860044840) (lf 1130534357481406472) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10403111059) (lf 1035926879402246196) (lf 10403111059) (lf 10403111059)) (node (lf 102815948431523) (lf 6715425583125804515368) (lf 102815948431523) (lf 102815948431523)) (node (lf 16175079629) (lf 9372062982216054931510) (lf 16175079629) (lf 16175079629)) (node (lf 16175194289) (lf 1130500274231050272) (lf 16175194289) (lf 16175194289))) (node (node (lf 5972893719) (lf 8264898033328603856920) (lf 5972893719) (lf 5972893719)) (node (lf 12550824099) (lf 8855473075661373751336) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043093) (lf 9150639015030982262860) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105589) (lf 1130522267014070342) (lf 2105589) (lf 2105589))) (node (node (lf 6375596055) (lf 8634040080386325397528) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705591) (lf 9150666019036560490540) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321377) (lf 1117018059967332442) (lf 15101321377) (lf 15101321377)) (node (lf 3244315) (lf 8191246162823429537812) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p43817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bd23fdcefd1e763b947a38f4301b20cec04180f5000f13642d580068fe71de43bb82f480771df43bc877714aa1fec8df803b065a0bd6126830e80771de43ba840d14aa0bd43fd8f2506463d2c12091bf07260e9c76e805523663c448c281772386051c3f987bd0f7602148e591cd007600bc7bd84891cfd47363bb8011083e12cc7c68423084a3dec23e8f84a397090404284c709823dec7c6803b084600428e4c64308d9471e3bc8775238b083420751c381de03d48d48ef6a38307bc20751bf8ef21dd48c5821122c146f61c9840ca3570e4c0bb81468ff7462c10387faa2fb45f440747fb8ff63c428c8c1f7028d2b960f091ae8ff70bd452a832723211f0e02d807e85eb3aa452a91b723663c4406880810efa1fec7a583310f86462c0628215042208347cb8edd1dee07a40e982f502da05d40b791bc85eb03d402a9177230a1ddc3ba91ab017a0cf479c82d905560e4c0a387f10fe61ee43de88030ffa088c0de81bb0b8e0bd457251bd9d8239fc025911e8f87462c7548a5523663c4401091a91dee074c3fd8f4b0efa0cc41228f39067a015c01280d1230a02043bb80c9042a084425a8f971dba3e348bb80f50b561f0a3fdcea914aa46dc8d98f1101a2461404083110ef21ddc3ba8321061e3c940108025006a46a477b81d3011e1f5c3dc87fb081e032410a8211096a3e5c76e8f8d01ea16ac0de51b78efa1de43bb91b7065d46ee3bc87752373030420751b78666215e123830e900322ac42347c3837a02f43fe88ad0fc5001e0de87fd10021ef43e187e310ae02f400384a094ab29548d9c2072315295652a82911e96021478891852316030410a8211041a3e5c76e8ef722ee05dc8bd80f52366034406a8ea91cfe00f405384b70982131c7c68f7b0b56108c0de84a1236b20044438856a36703d402a80850ef21ddc3ba91ab017a0bbc1788d410376348c3fd85c70f72200c11151ab81ea01548d5519ba3361fa28d8c4fb014d46be3bc81c8a2e71c8c38b805d00be0ed48b951ad81ea02f48d5c7e10fc61f943dc87bd0f7e200c3fe87f5044606f42e28148a35308348b151a781ee058a8d2c7d100dd468e3fb88871025467e0a38067231b1fc48bec8ab0f9929568c5917d14aa467a8bed18d0eee1c8438b80c1042a084410682071f2e3b7477b80f522fa3e3488e8f850ac615145eb5161a2c210328d0c8b3112d467e3bb87750e421c5c10a8211041a3e5c76e8ef70b563e3488e8f850ac615145ee519d898212c28cdc29923331f1c40a4a558eee1c8438b80c101920854108820d040e3e5c77b8f110b9616ac8bd8f8d223a12c42b18a55098207a28cbc685232b22d4440c8af1101464e40a80bd0f8e1fa28c8c41b1ec1463e3bc918285231de43bb830a85130a2400b8290a31b07bc8c5c77923131dd4207518583de1de40f881f32309461e1218298a30b3b7477b918381fe07328c0c0bd104e45fe45587e0a2fb3bdc788917b22ee020c2d58a57037a07a40f38801008a029c3e184b710ae128421184c71ef545ee0e781d103a63b047549179808a028a8bbc77709aa13448bacf85223a3e328b9c7790eea031420951718eea1c8438b8afd15e225bc2e585c715de2bcc2c3855ca2df017c8b6c245055545ae3bd87170e221db2448c05f048a0ab23e5c7cb112145a639b878d21c343843b451678032009414351658e421c4422a8532a2c71de40e651618e461c5c1da515f8ef21dd4206515d8ef21ddc3ba86e922b7032420751518f561b443d042518e624542127c24f04a21caa8acc72d0b2a1daa8abc7310f0945560ad83b4a2a71cdc3c75151889e14ca8a7c125229b1ccc1b8838c8ee31cb42c48770a2971d4489851498ea245128a3c72d0f5e1daa5cdc3d1173545163968770a28744540135141808e0a2a89fc7430f1d44f6092872d06e60e3289dc22b024e079a89cc7310a3216040938534a26f1cc41b9812d0719226644c870ca26b1cb43a6876c90bf22cc42f513381d20d7a898c72d0ed52166459885887df1de41f683ef06fe0c22415c8a5105544be01080230c4944b612a8308a2571d242b781450a9144a645888b31115449e3978532a24b1ea43b642498492091c1f8512387e244861238308a23f016c07282df00fd15862178560a23b138c21784b48ee71ec43b943f18ef20fc288dc8870fed44661b9838aa22f031c01351158492092c395511389ca12d2119c0e3040a0654119511189da032a7ffc0fd0a453fde8008ff70a863ffa887c74d0ee14436011842b085a04fc1c4872aa21703dc09c423b817e031411b42358476030411a51098b361dca883c72d0ee54416396874b0edd440e3ba87770ef23502880c0e906c543fe08c826d004d158627184ac8ab7158438d855a8c0f181c3c245fd8bfa1e1287ece730b5639e287bc73304f619022f3c42921ed178e2f380c90bc543ee10485ff21f3137c2f450f7897e43d626d84aca1e70a141388026a1e3093418350ef914221b6457886ca1db1ac43c250eb8e521c6c15383b4a1d31ca438d820b041a0eca873c6dd0cbd1c563948715025e0e32872c0fd020e079a871c4f30a0e032a870c89f21bf22cc45850dd820e071a35ec51b0a3a009a35dc6bb0d7a02f286dc3510de943661b683f507c1435e12682b2a1ab0f1c1ec8b210ada2c72869c3c707b22ca2868c3510635) (q (ReplayFast.packedGroup 6 0x5d4033524d8eee3d0c88e8f40a4971ddc25884c1096e00ac04852498486192c150524780ae461c14f864b1e8149167658eb51cca490e0b88146a483035c0698e54a47f0c6418a8f14a47b201c91dc89d0fa148e63bb8e73223a39c2912c057057e489291bc77709a6135c91acf31223a3cba919c055017a473c0a752318eea14f42a285ed1e6920b6459882ca45f0e6467644c18eee447425884c11d3548b606c80d71cbd48ae0f981f71dbd48a62a08dcea44f0c4c74551f1a3fa47c2912c02d00cd488e3bc87750e461c5c10383b508254886798864b1ef9487e45687d8a30346041aa521d8c96191c7c1521b8eee3b8c777864b223a3bb290cc6451e6d485e86f886aa42b18b48d0c70d234221aa909c0e12423011c051520f87a2317a8e6d1cd102146d627491b4a41b1ae4704520b83e2074c05e809124131f8445587d6a40f01240535205807a028a901c7790eee1dd469d86b91a69467601e803f03d5456e26d919c8f93134c26b8f7c8f8f214405e87c90fd51ee640788150f721f1c3e6884f22b51efe05e87e10fca1ee43df87cd1096456e8ad806aa40302f423487e523ff227442551fd8422462a8fdc325061547e602b80591e5d47de26f80caa3eb08f418751f384860a6a8cec777233947c600391618ef21dd48b051ef884a151423651dd8c8e3d7a8dac775236947563258468a387008418751c195ca3bfa8dac5570bd946b63bb84d309ae46ae7ab911d1ea91ef634184250b56129a003c7790eea470401d91ab23ba001c3bc877523c646dc3bc8775081a103c1c983a7042a08343de91ad1d251ef61a08085056a46d418a80d323b2470c26c8055017a1f843f287b90f7e209c3fa83550f7a1bb48ea51eda23a3e028d5c007236e0a4401d8e8f236646aa8eec007236e0a4401d87790eea477474791e3235547ae3fa8146a3cb03bc07a91a91dc946ae79d80d301020cec3bc87751dfa103420783a703de08541068ecb1e8e46ac77251dd8076001c8db805f0ef21dd4042834123ca46cc206840f07260e9c06081ef042a08348da91d909b2034c18a91c300aa0d0404280bd0fca1efc3fa91dd028e1ef407a8ef2a3bb05b40b981771d5e477c8ee47bd80aa1ddc0a3814d001603d42a287bd23d33bb488e8eeea36b3a247428ea31d0e036402a817709b203d48da51e780ce00040a351e58076001c3bc87751d2646b48f1c207081d477e01f807ea35b0d0404287790eea3bfc206840f01a20e9c0f78215041a3b347ae8ee7235705dc26c81d31671001e00387f300761de43ba91bb231607bc10a8211041a081c206839323560b6c8d68ec508363b328d6d1ad09b21fec02a91df1dfe3b9c79d8e6902ee03d41a080d5236947868e780bca3bf1fec19d841b23bb015476f8e5f01ea035c0bd91b5a36a02f28ebc89d0fe946b68ec8f5ca35746b43f9824500be0ab48eb91aaa3b7106c78351d988363c328ebc77b0efa1ddc38f87170e0a197c88e841b1dfa3c3c78486ed0d062e128eacedb02ee3c3a8e9c9870d72262a8e8c77d0ef61c128e7c7f5239b22743f251ad8fe60914023805f056a0ab48d691aaa397106c76f51c388363b128dac7e72236051a8d6c2b50e3e1c5c32f91ad05a20b4c73e51ad8efa1c7c388807f08e2121423f8027034a18e408c828ca3571fec38f87171dfe3b9c79d8ecd1eba0d0402a80f502ee13640a387f50f7e1f9405e80d51cd2120c32f51858a8a373a8bfc2d11cb5456e002846896671a0c76a47fb8106021477240078ef21dd4003840e815b07948bc4007800e1df43f9832d00be00ec38f8717018207bc10a8211041a081c3fd80850682456c05682b5055a2ccc01e807f0146079c08b802708e2197a8adcf171d8e3b8477c8f2101b213647a8817716713d460e781d10146011475840ad80761fcc3fd8341010a081c1068211042a07bc060877d065a1ddc38f8711015a3bfc7738ecd1eba136457a8e69007a029c26084c71eae18fc7a886830b5637ec3148f5e967301548d64af580aa00bc06a817500ce02f452ad17f0f9902b601d87f30ff60904103820d042208540f780c90efa0cb418980ad0ef21dd4206839314a902b63bb80ad01b21ef48ce8f0894ab0d04042877708363b7c7628f0d01ea015426c87bd017a3c243f2911d0f7e3c1c3fa8545029d1fee103820d042208540f787790eea3cec7728ecb1e8e3bf419d808301ea015426c80d9017a1f943df87f523561032003c77d0fe60cb401d8777002e008401291a914aa462c06080c903de085410380a7014612d425b81cf000e08443fd4007804246a4042834115ea001c1638ee71eba3d5c07a84d90b561a0c25291b503791ef61a080850eee134c3418be305f2205c3de87e3017a036476f85ab1e19001e78b8ee11df23c8478f80f501b2001a599c2c7059639a257ac77d0fe60cb43bc877515ea104c1d38ecd058e3b1a57ac021235200943bb80c9042a084425a8af494ab1de43ba8a550546103257acecd1d8e3b0c76a8ed906261a0c2d58be28ff71fec7654a55802e1df43f9832d00761de43ba915f074e0aa452a8b3315ea3b2c8dd80a7096e456c0128777096a00848d487f31dca07dc00b805f0146032c0e78215040e1fea599c0170eee1dd45be8b890d7e2e1407091b095eb1de43ba82f316721b045994a558eee1dd457b8afd0d82) (ReplayFast.packedGroup 6 0x1dbc2cc859f123f32cc2db8cda8fdf1c4439187170ef61ddc1cc83bb078e3cac16c838b252905be38887230e2e1ddc3bc910317660d640b787ef231e0ecc64b83fd1d9e0e641dd8f2b18460b641c5480b8cc219942e7c4eb0dc905be3bc87771a7a440c3ba840d081e032410682110dca00ec8fe86bf054e34d20a5c7750ef2173c8e285cf06220a440b787790eee052c491891f0eea3b944058ee323fa0cf4121821105fa104c40c8393113a20448c3480b8e221c8c38f877d0eee1de416c8ee1071618ec4058c22a3fb3b0c39187170eee1de477183b50732325a2e7c16f0296173c3f751d187fa325a3f7cee922061c4439187170ef61ddc3bc83fd192e0ec416c838b0eda308c1e88d3e8b9f1c4439187170ef61ddc3bc918f0766325c1e3876d1a7d05be0a5816f0fde173a405c2631a5d1fbe1888291231e440c39187170eee1de41d98c9707fa3d349498f3c8b9f05bc1b7d2891dd10bbe1fe918682df47c439187170eea1de4206840f22ba08441da414b8eea1de40a591c50eee05bc3ba87ef19f2052c39187170ef249d438887230e3e1dd43be877724c60b649468ee082df0c440a582911dca0bbc3fd91730fde4a140b78833108222f41b78313062e3b9c74391b301be3b7c8fe8ec3245601540bb880b10c620548c38ee305ba396c06a802f15ea019c26687cd019622ac10a87f11de6173c0a6480ba3663b7c761817700aa48ac06f87230e2e1dd43bc87f9101648fc0a680450146073c2e6822301aa103472d82dd076917363a085c90f1d0dbe188814b05223b9417787fb0fde1dd43bc8ee124e61dd43bc840f1d861c8c38b877703de08541038ef31dbe05dc1b791d1199d0dbe02a85cb0b9a05343fb88870fce204c05e918701aa3b8c16d8e5a82971fbc9428ee9231e3b3c02a831105223cf417792911e56461c40a88630ff21ddc39187170772333c1b7814b22c607bc10782031ed63c042e581770299052e94287ef1dd2463c767805506220a4479e82ef25223cac8c3881510c61fe41b7816f1066210445e80ef01f23ae40b98147029607fc3a0878ea5230c441488f3d231e1c8c38b83b325223d34949c3151d2e106c1f28f00a5231c44391871f0efa1ddc16c8f19071618ec609826319c91fbe94292910fde0e4c949918f07323b3a940cf6709a63dba3f7d18f07264a4c767805506221ddc3bc8f2b252e3c6416d824505b239ac1868f4d24fa05ec79e80d7062a019c74b87cf249e22b475c87ef01e20eec9405297a31e0e4c9498ecf06221c4439187770ef209641c5929722c6080c1858f011e7a05dc18983171e9a3a5c16e924f03423ae41c289aea52f1c8c388825907160e4c94987170ef61ddc07c8eb9070a0f1c94ac76d19014a4e3ba8779041a104a948d2851dd20e4c8af416fa50a05ba945c0f903994a1694283f507f24a2a947c03100d54a2e3ba877719f24a2c77087110e461c7c3ba877d0eee4a361c58c830c76098c71f528b87e61c8c38b83b105b24a2620a8ee6a50b0fd48c783f307f20dba1f2c20315c90dbe39187170eea1ddc1d98cf882df0f8c1f2836f06da0dac177816ea3a30ed48ae82d9000d05be18891d102de471c72d9289250a3a1c18b83151dc20b7c7735289a3663b7c8c581ef04223b0c02a81470fee221c409918708363b8c16e8ee6a50f1de420752858eea1de494292731d854a160b98ead015a05dc76f416f86223ba4735918f1d9e4a0c74b80db240a493c0f08eb91e0205bc8c78ecf01b648140f08f0103e6493c75c8055028e1fc43fb88ab110e1fb44099281230e00e479582db1e314a0e18b83151e320b7c7a651d18ef24744774918f1d9e4a147808203039a2b9407c8e971d72033c0b89282a50b463c76780d502ea4a0a8c7c20b231d4a0e93e80530622019c3e687cf115622b440787ef230e3cac9408e97062e0c5478c82d91e994a063bc924f1d7204540e781c90396030400a80a2a49f1de4927527d8ef200ac0168e971d72493e07c81e30395474602980850eea1de48e3840f019207bc1088215040e3b0c7798edf01aa05d40a387f10fee22ac44387cd0fce02f426a84d1249e3bba740c36d07fe0f8a056c0dd01592bf60ba81711d5e2b947404af9898e029a458c8b31162454a57bc7ef115a1f3a577c3490eea1ddc9328aef007649f457e8af70d72474457c527f9dca1a0c777527d86922bbc00382bd05a63cda93dc0e3032a01fa577c7750ef22bbc20750fda1fa396a5eec7750eee2ff45f48bdd178e151424d8f7ca3b31dd487d4aefa4ca1c5c3ba87770e4203241088215040e1ba48b0865b0ac6476493d8afd15e2172c577527b85a6106c787527985a63e52932c7750ef2103493292778e461c5c3ba877924eb0ed4939c211081d49c638f87170eea1ddc937c6650dd149b627080caa4d70cd419b8f26a4d3000c035526789da17a2932c34924c747c48aec7750ef21034153915ca4c301549328335230249849318e78a4cb0154732926382ea01ba930c4d509a239c49278f7ca4bf00fc929523589aa134491a525d85923c4a92dc0db2409496607c91a8a4af03048bc5255a4aa495c74081d11d0d495e0ed81d31d5949567578edf03ae3a22929c05b01ce01fa915d22b1d8607c4762523f828e03d40788eaca44f48fc9138e8ea4a3036c03f524f8eee44742608ed30056))) (q (ReplayFast.packedGroup 6 0x3bc07c84b500223aac76a849903b6024259ad18f041e3b6494a820d1d9e0d0c1018ec501aa07bc0299299017a1f8445587cd249e3aac016818100ce0ad415c8ec7166a26ba94cc08501023b2c94bd2731d094a563bb84d109aa3b5488e8ed2816b080c10680530eee1de41ce927d1e0203540ba80670f9a1f3c45588ad0fc21fc43ec9293016a0cdc19e8f4d1e7a0a44939830f06223a5c010808f039e072a949c20d04063c040ba80d5041e3dac0f780530eee4a4c75c80f1029215147b2911d1ece021c26880bca52708341018f0101aa083c7b581ef0192014c3bc924f01f23a5c0e58081039e02f426884d524963d9a948cf4d073a3b3259ad18f166a3b1a946c33d048602143ba87770fce204c05e82a10c861b0c37491771f2d475e07a81f7010a0f7c1ce81bb23fa475c3ff52898eee1de478b88571e75498e1239262a50b212c233485180ba084c2a88164906f12d47ab47eb8fd611ac41b8850a4e71ddc3bc83230615482690480bc95ef00b402980d503a201a457b811487cb03540678efb07ca3a32932cf3b07be3d32931c7770ef20c84186481d82e22072727c1791c9d49660258245050d202e38f87170eea1ddc405523f87be06ea91dc053019e023c0349211a4761f6a8fec0f5028d477e1ef82f6a2ff1b4c38f871722fd472e3bc835f0182037c0e4916301f207b28bfc4dd0cbd3ab63be87770ef234be18783308fbf1fa43ef80bd09a213549258f0898a722d4417c8af105d2bf63bc81c922c603e40f68089231e2bf4755881d83023b120a5c14b231e1fbc39187170eea1de48e283b28297052c6298ee722fe34bc40e8ead02960ad492f4d2f98a63b9c40e8ead029634bc0cd917e9a5f314c8e58ee698a7207475687ef02960ad4391871718a6016c01f80e500fe06740c88d2f07652d5e38b877b0eee1c845ab4c5398a6396a8e8c7f7110e213423551c7913a212c23451a98e461c5c1d84d2f9de21c5c3ba877b0eee1de439091b31dbe103c10882151d863bcc2ae86091a5d314e6298ef4a313218c3ef515f9dc2320e06f832706bd314e16b814a903b052c1e6881c935f037c1939210903b042c3918711071a20740a58777135e0f6464049af8eee317c3ba8c830e221c5c3bd876f0b1a167c62985e30b963bca40ec10b0e221c8c4d7838d103926be1e6814a903b052c38887170ef61ddc4d783dd25291f1640e801110c61f12881c7170e42158c0cb85589e1702f452aca5500d13b5e00a803d03da072a0bcc1791d8a062472c417982fa05e472f4e4f9dae3c2c0ba8e769a5f15042f98dda9767030406291de973b109423347ef92461fba5c4c6ff0dc92dc623b8562966b03041018b3506bd2d5e2f985410b8615743048dda966b0c9c0f647ef82961de43ba840d0e221c5c3bd877707b20f0c1eb8cf719f2333c4e3876f0b1a167c66085e30b963daa0a5c7110e461ddc3bc814b0fde2cd410181cd01f22d5c59383bb071a2c3a5abcb5702861c8c38b83b30ef21fbc59a820323112cd63ba877702962e243bc8b3507f21fbc8f18ee8914722944514b578eee052c3f78779166a1dd45c483f923c623a6774918f1d9d1fbe3bb877902962cd43ba8b8907f21ddc3bc814b166a1c4439187ef16ae3b7c8c79259041a46a40e48ec51d5e00540f688e917660e3445a8b0f115e0dac41783e291d31ddc474898524a205c472f4b578fde1ddc0a59103130a34bc3bc8b350e221c8c5d9915f116a22bc4178b5702160e345ce8b0e96af2dc43bb814b16ca1dd45c48e4f231e056c5ab85cb1de6457626f85eca20734bc3f78777029623a40b68183030e393c8c78ead1cb600fc8dd807e9c9f3b0c92c8eaa90bb217443488ba9a5f1ddc0a58d2f02ee2612697c7ef0ef21dd42078b718eee052c5b2877517121dec106821516e23bca5d9c77716ca1dd45c4877b17662e1c8a985c316e3171c2e58b7116ae161c3044bb38eea1ddc5c487110e2e1dec3b7858d0b3e2d5c2e68b708fdf1fbc7804b9d86d60f8a3f7cee9231e1ddc3bc814b166a1dd45c487230e2e1fbc74083b3164d1fbe3bb877517123b3c5b287110e461c5c3bd8833108222f40bb83b3130a2c9c89f83c70b962e1c5ab858d0edd052e0a5816f0fde2ecc6978b9d1c7f38fc7804e47896a3d9a71fc41b1e992e768c787770ef2080c0e68ae5004203e418787110e461c5c3be8777065e0ecc1c68ba907762e7269fc30f1e7934be8c78e3e9a531ddc3bc91031a4634fc6948d2f1a6a171c3368f949c7f1c8c38b8c238766248e3bb8779124647448814bb382de3b9c3f784151dd11fbe0b791c724ca3b9a0b7c14b0eea1de40b791c5029605bc3ba8779081a052c0b787230e2e1dd43bc840f04220ed43bc8775081e085477982111d8607bc8d98edf05b20b748ae87f31dc2396c01d8ee50ff613641a08af482df05bc38887230e3e1c5c3ba877d0eee1fbc7748bb306b2248c1fc8e4f07620b641538ef50c76391c3358e3e97fb0a9c1d84bb38fde3ba40b787750eee0fe45fe492387ea1dd43bb83f919f11fbe8c787230e2e0ecc0b787750eee248c1ac8bfd17520fe43f78ece92471c8c38b83b302de1dd43bb892307f20fd467c49238e461c5c1d987110ef61ddc76787ef1752248c13b876d1eda339467b867719e9248e3bb87110e461c5c3bd838b18260f441e78cf7138e) (q (ReplayFast.packedGroup 6 0x493e8147067e4782178c81d257e02dc3ef820d03de032406280530eee1de417881cb0042008c07784b5028e1fc43fb88ab110e1f343f3884d00ce02f415a833f06820ab47b38f6f0c86196c8f78f64903b080c03180d5245a033c9498efe85e3080c03182f1103a083417892c3039e4afc05b87df035a052c10181ef00a602f43f087e50fce3abc455889d110e48ec40187f5106a0c54179814d1dfe3d3411185c908014b0e19f83351e990bc60e792bf041a07bc06480530eea1ddc17892931d5e02f419f834125832e247b74eaf816e1f7c101820d231e07bc02987230e2e1dd43f087e50fce22ac44e888710061fd40a3814d01e23abc95282230b920ecc66a4eaf9d12493c7575293835a052c10180c90eea1ddc06a8e8922b64a4c78442f1839e06b40a5820303de014c067923b06220bc405e87e111561f3403382b523954afe101820f041a3dac95ec4171e1902de3ef820f041a02dc1cb8f6aa57703243ba8777099e134c7c08f972573196c37452b79f2e0fee3418f88816f02d4101820d03de032402987770ef202dc1f28f2b1df60b3c91a92611e4e0a441878311004200940e584b5039e3cc404383fb115a1f640478e8d24e64ac620c8f2887f71f8c1fd80bca4c302d491a82cf0fbe080c77d8175041a3cac1f281ef00a6021419f8f0aa46b00ac0168e8d249e3aca8cfc03100d10b3e3bb9234816f1f7c10180c90eea1ddc3bc87f3059e02dc26884d909aa45dc92686e90dca196c7be8f07096a13040ba86ff004600ac7aa81cb062a073c91d42cf8fbe080c1068053233e211c45587cd24c200bc9588f0101aa05d403382cf1ed94ad61a38f4aa5630e5c3ef52938d064ab2930c7df041a49841cb8f18a4c308343ef87f32346467c42688870fee212c44e87e5108e22ac3e687d7072606b40a58203041e463c0f780c9018a018c3ba8777048a0aac15982b505b24ac495980870d064a64372865b0dd60e5c78092931e9a03541789260a563032438f87170eea1ddc88e865f25621b92959c3971ecd4ac60648777255f13ec258519f87261f7c1068053233e0e5c8e452ab8192014c3bb8f1f223a12d478e841f2547151423351c9819203143bb8f67223a12d47b28025083e15148e482b2a3cf151468d519f8fe61f7c0d6814b041a467c34191a3872e3cf28cfc3930fbe0834029919f2346479c32191ef2532196c1cb8f64a5330e5c7b751e7819203143ba877705661ba41228f24a347021c3f987df040608340f780c90eea1ddc8f386e9010e1fcc029864323de196c7b28f0723463d028f3cf6f1e223d2c8d1c33f15e9467e0628053056a0aac15882450c8647bc59a8f25059e3e6a59ac65b1e3a0b3c7c147dfa31e083476782030933105c76242958c860ab205ac1ad0296080c107820d231e07bc06480530e461c5c3ba87770ef20a4c1dc80b5052a3b147678ed901aa0d0c94a87df25322cd405e8e850fc21f8c3f2802b115622b444e87d70f7620448cf82b91d8e498c765824309320a840e58643039e1ba40478edd05e61e2464d519f8eee1de48c3829923ea3b2a3efd18f041a0a5476782031d8a106476642958406018c14a87df103b03549168efe8fbf0a5405a918f041a1c8c38b8293077206b40a58203041e07bc06480530fbe0afc15c8f4d1eba3bfc944928d110e4a9495447df816a080c107918f03de0324029877925460d0c35d881d02ea3abc786924f01f23a240e58081039e2eb440a88630fbd2eb63bb8779230e0a648fa8efc8d77014c67e8863102a0a640058003233d0a5605a8203041e07bc02987770ef20a549518343175a1aec786817519fa218c40a9187053247d47a34cfd80a61f543fc91e6975b0a549518343016a080c0f7805301aa033c744924f24e63abc77e817101e2461c8d181468d770a549518343016a07bc06480530eea1ddc35d88870fce204c14c829f0012190c05e86e9123713648bb46bb852a4a8c1a180b5231e0834391871705260ee40d6814b040607bc06480530eea1ddc95592a5255e2cb448d8bad06b21b9467e8f110d6e1aec8e6d1cd053d2eb63ba877919360a445d682f31df94abe10180c90eea1ddc3c492ad97123c42955c295254602d48c7820d0e461c5c14983b925514a8e05a918f041a1c8c38b82930772080c10781ef00a61dd43bc927d1e023dac06a817500ce1f343e887d31156227444387f1100e4a940a3814d19aa03bc2e492a2852b08341628f6d04060ae41628295016a463c10687230e2e0a4c1dc81ad0296083c0f780c900a64a8494688872552080c1078f0f254a3e52954c7750ef233541fc8c8ea54f3c2488e8f06a54b20243fb81ef00a61de40ba8147029a03bc2e292a38396073c11152a19e46498c7a4529f9dfa498c77c429581aa3c3a05ac20d052a0e7405a929d858a3db214ac203041a463c7628ecf052a10649484295a31e083c76c9295041a3b3c1a182031d8a03540d6814b03de032402987750eee1de494c80bd0fc222ac3eb8b351d0a00ac14a881d1d5603e40e581cf0122023c25b831109620a4476a8ecb0d062e2476e4295a31e2cd4742802b041e3b6494a820d1d9e0d0c1018ec501aa07bc0299299017a1f8c45687bb0fc222ac3e687d7035a052c060877900ce0ad414a84990396073c047929b86220d7a24cd18f04063b1406487770046) (ReplayFast.packedGroup 6 0xee49548923100e2dc404191bf042e47ac9168f5d01ae1aec0b88ebf251a326c1ef81b51e8e2a0c187830b03ca091c199528d83de03243bb928d053e205443187e9017a12743628f891f2e4474938528d81921dd43bb9292a45b47ac1ce834303de032402987750eee1de49168c9b251a218c40a829f2527190c36086e91f2d4a3602987f924c305ec8fe522d81060d0c02987770ef20f7c0da8f47061e0c2c939823d06223a8c14c80cf00564626047918910292cb63ba8779165a0fe458b51eb858a3e528dfc083073a0d0c0a181ef0182014c0318209237e393c8fe87f7110e204c40d8bad056a0afc15c8eff253e0d7c12183df23af0c4417b51bf841203d40f780530eea17dc2f1853d029e1fdc4438813175a0b147874b719de6082476f4807873a4aa41f98143016a032438b87750eee1de439085c3042e201c8df878907f2172c77b8c8d16e21ba28dfc0b50eea46fc2a085c51de2180c67051bf8eea170c0a187170e4246fa403c3f3028602d42e1821725521c5c3ba8721100e0fe40da8a83044e33842e291bf998e157467ec4810ac5201e2e181430e2e1dd43bc87211936171c2e58c91191a160c2ae47df816e050c05a80c90e461c5c3ba87770ef21c847718efb244608241dc8f2b1e6a1f442d58f31223a12d47978563004a15141878f2707be32341fe8d1a8fa31dd43bc92a907ea0ff469347b780a60ae40178066853b03d4041834b037502de3ba8779016e0e4c206829d073a1f7c75780b51dd203d404182190286085c0ba80d503de032402987750eee201c03487cd11561edc3f880110292107c29e84b50bc63d9c2f787d0900f0304014802b00623a5c4048f628fa302d4774808301aa07bc02980690f9a1f44455889d0f6e201c0088223084633f47b14eaf8eee1de411e82431a7d33f606081d103a63ae474b80451013131c05247df82ea03540f781cf1012088c403889d0fa21f7a404c219016a1de43ba8393081a0e7477480f50286085c0ba81ef00a617bc2f1853d02921fc445587cd0fbf086405a81e9039e1de43ba8393081a0e747748143042e170c0ba80d500a601a4037802f056a0afc3ef929086971dd43ff87fd113a22b43fa880502920b3e111853d0bde178a14ec7790eea02dc1c9840d072e3caa05bc17501aa050c05a81ef00a602dc14e8ee3010647f43f887f71156221c3eb87cd0fce0b3c05e834b1e261b0e01782cb00cd0d2e06a80c100a60d2c033802900563a344d780a31e520c94935434b816a3b8c04180d501820ad41a58f29135e0d7c746831107ef00ac75742cf81921c8c38f87170eea1ddc91b82cf1e723cd4374821507723cac9548923093a3cc488e8664853b05d406a80b503de3c8c1fb8ee7053a3b849318ee5067a1aec1628ef4853b05d406a80b503de032402987750eee0ae411f86bb19fa0d144318ef7102a0a721fbc1ef1e460fdc0ba80d500a6020c8fe87f10fee22ac44387cd0fce204c3618e93101200ac15c80669e4705d406a82bf066e1aea361c05302ea07bc8fe87f7110e204c3f888ab0f9a035406487750eee1b0c79186bb00ce0d14001802f0fba0a7614e915f8c861ba2791c2b9058a4a82757c1d3011d1f767a592631e491b0e029817503de47f43fb88871036204c3f3808301aa032406087750eee090c19e80bd0d760a8415a864306be1ba418882f905ee4a3436183df042a3dba1fbc17501aa07bc02983f7010647f43f887f71156221c3e687e710261f7415a82bf05720b144048c831e4520260f780c90eea1ddc9448243067a02f415091ad0c860bc63748f60816f086405a81e9016e0fdc0418219016a07a4029817503de0fdc8fe87f111561f343fb888710261f7415c82bf056a1fd444e87ff01ea073c17881bd037616ac3ef92891eba0bb410a92648fbf49cc6418f211e2a08548eb8f188fbb05d406a81ef0192014c3ba87770d76019c19b833d068a000c0179289053a49cc32186e91e950fde0ba80d5016a07bc1fb86bb066e0cf477392731dc90fde05a82b5057e0ae41fb42f1839e05d406a80b503de014c3ba877705e2221c3fb880923fa05341118eef0a7a17bc88e85e31dda151477942f182ea03543e982f107c90fde8af8ee685e3086405a81e922b600bc78f83f7056a0afc17843f782ea03540f786bb068646fc7b343e580a601a2178cc831ead02de10c80b503d2073c0ba80d5028607bc06480530eee3b8c04180f523fa1fc43fb87f51156221c44e87cd0fce1ffc0dd81bd016e3cc425884c3233e3cb205bc08303de1c8c38b85ab1e6a08541dc8f2b12460fdc24e80bc816b032439187170eee1de48c7820d041e080c05a87df016e0bc41dc83e51e563cd477d923524c23c9c148830f0622008401281cb096a073c798808708324aa479492a524e6221c74687dd011d0bc606487750eee1fcc95f8eaf05e2134426c84d522ee1ba4372865b23c34abc7be4eaf810a02040438e8f103b456c7a142f18fe602dc3ef8203041a07bc02982f11e7a3bf406a81751d5e02f43f2881d113a00048f54eaf8fe603243ba8777068e0ce47a58b891e7520763ef82030fe63bf40ba80d5041a3cf495f80b703de030402987790fc21f94455889d0fae1f343fa8067028e0ad4077841903963cec0e7835f1d5e0c4404742f18fbe05ec40e80b70fbe08340f7805305e2)))) (q (q (ReplayFast.packedGroup 6 0x7bc0298083043a1f7c94e919309a21354953529d81ae1bfc77f47df8eee1de411e82430fbd08760419295016e45dc06487750eee075437486430dca07bc029871f0e2e1de406a866508ca447494e823d0016000c121830f249a13442d580bd0fc21f8c3f287e7115622b444e88870f9a1ff4408886100ce07040de829f07fe08742e8529da326134437f84191ead4a560ea82bf058a3d7c944c0c9245b1ddc3ba8b88816f45dc06487750eee07543748643237e081410891eb016e07bc02988e91e023abc7b5808301aa47b494e9192a3db1ddc26884d51ece475688e8f64a2ef03243bb877503aa1b948df821122ee0d0c19b86ff1e9945de06487770eea075437291bf04223cac19c86ff1e5107568df821103aa3cb67968345068e3caa796cf3906863dba0ead22d237e081410891eb016a07bc02987770ef2075479c8ef71e223dbc7cb9177010602f43f088ab0f9a3cb47a5830f048e3c940c387b69e5b02d477b808303de014c8bb80bd0fc622b440b87fd019203043bb83df04860bdc188917b037606fc00085ab1f1a12c425b920b07ef456c75441d5a45a46fc10891eb016a1ddc0ea8f351ed63bcc1fb8f4707be3cb426984d7238f47b47c44f2d87ee3d1c12180b51de6020c0f780c900a61ddc05e87e30fca22b444e881710960bf43418f89223a12d47c0841f23a90fde05a8ef3010607bc06480530eee1de41878025048e12d47908f89057200bc269929483ab48b48df8205042207bc02984d907ee07548e38083017a1f9444e884b1e5a4a2477d92b11e554a2695692a1057e0ae494452ad842208143bb8779047a08fc757830f25124aa620c8efca54313640f78053010602f43f3888710c21f9444e88110fc222ac4138211040a464c14c864b07264aa49508f090b561f42954c64309b207bc06480c50eee1de47b38f651e7a3d342d5830f06160094188847b06aa14f435f85d2a54310643e892978b563d5a8e3d1bf0422081405a91c683ab46fc108820507ee02d40ea91c79dd23b7c20c8ee687ef136491680b503de0324029877707ee052c77192970ff63b9493f80bd0d06447425a87e52436471c7765297816a07bc029927324c63a1c770808100560ae494ac0bd175b1f8445587cd00d50fde26c922d237e081410881ef018a014c3bb8779010602f43f087e50fce22ac44e88870f9a212c408886103aa3cb41fb8efb1e023c2477e929f0f1216ac18782b90f6e174c0108bad02da14f41c9816687ef136491681ef00a6020c05e87e5113a212c0ea8f2d0fce221c43087e111561f343eb91bf040a084405a87770ef24a5494b92a90f124a842d58f43061649cc18883f71d3d4aa604187770ef23cf4185927306220fdc74b52a1a45a46fc10281ef0ba217cc9508f41254b12047a252a1816a1dd4939926303d22b1410e81d30f6e3a2a94bc7751e563cc479387890b5649cc0f48e8d03a62b1294ac4d9245a07bc0298083017a1f9444e884b03aa3cb43f3888710c246fc108871f0e2e119433492951e563cc42f8c7890b5617c42e8529589b207bc0298083017a1f9444e88110fc222ac3eb87770ef2192c925830f061649cc931823d06220a6c15c83f71d15492e3ba8f3d1e861e242d58e089e5b032402987770ef2124425a8025083e0c3c79391d52499075626c922d03de014c04180bd0fca227442587e3115a214c3fe87e111561f5c8df8205042203243bb81d5223a12c425a84b7083e10a48ad92951e5a4a5c74d81d324953cb60418f2d1d1a00c40e98090a52f014c8ea529580a63bec8ea8f0683ab020c26c81ef24464a547b385ab0d06075294ac7750ef21e241ef85a71a4d488e3bb877924463c02946c6831a4548b68df8205042247ac05a87770ef2035406b80cf1dbe3c047868f111dfe3a24939915b1dfa488e78483df0d0616ac69151bfa3d602dc05a81ef00a61ddc3bc8ec31d923b6404191bf252a488c765830f048e3b1c15c922d1dba0d14946919301ae033c94b8ecca51b191c76d522d816e02d476191eb1db203243bb877924463b2c1878ec9048e3b1c15c9295237e020c0f780530eea1ba437286432526464c19b928ca327464c14d5223816e47ac76c92951d9246fc05a8ec3010607bc06480530eea1ddc19e92231dba1ba43728643245a0a6c40a88630fd202f4949c0d7251b1bfc766522d858a3b6a911c0b71d920cf48f58ed9252a02d4761808303de014c3ba8777245a3b542d586831c1e1e2476792231d8a035405e87e3115a1ff442981d5894e00340ea81bca45b46fc06480530eee447425a8ed3083e192c234884f10c62054160829aa38f107c8e351eb816e084c10a8ecf041212628dfc7770ef208f4121830f1d95201e3bb84d309ae4a9a3efc30f1df902de05b8143016a201c54187df1dd2488c76f4a838412085478047df8fbe0b040a180b7100e2a0c3ef87230e2e46fc1dc8f0107323abc07a81ef00a61dd43bb91eb0532205443187f923fa053c0be85451ed23d9488e8f670b5633542e48603199147ae06487750eee0cdc1a292c11e9946fe3ef80b7028603243ba87770ef2488c2068393237e0cdc1a292ad1dfd46fe02980f5028607bc0318bad102a218c3fc91fd029e393c2a284811e0d2a0e7b592231e19201e3ef80b7028602d40f780530e461c5c3ba877d0eee1de41f98343073a) (q (ReplayFast.packedGroup 6 0x214c40b87fd1db608f417e92b707be2a4c962842525413b6e10482052512149496083df1db602d405b87f30ff64ac40f780531d3202f43f188ad0ffa031401380ef038247ac96285ab25431e247c651eba512149496083df03de02d405b87f30ff64ac40298e99017a1f8c45687fd018a3b6c01380ef0376073c40487e5113a1fd44298817258e3e24751842525913b6e9448525258202d405b87f30ff64ac40f780531d3202f43f2889d0fea1f8c4568853102e1ff4232871f0e42006420f843925420f7c54992c71db608141048ed901ea06ec2da81c09db70f7c3bb87791db6084c8f58f889db70f7c3bb87791db647ac76a4edb87be02d405b87f30ff607bc02980bd0fca22743fa87e3115a214c40b87fd01ea06ec0e788091db63a2478492c98d060bec04684a29db707bc0298edaa58f07bc0298f970412084c7888edb1db92a4e1ef84650e2e1de439085c3152608142b192c50f123b747c685450b563462962c7210b861c5c23285630eea1de46938d1b0b56151476a52c1816e1fcc05a92bf829649fc77b4a9387e607bc0608a93039e202495c81d324463c4295cce9f1d5216ac95ac683094d2026060880895270f7c3ba8779037e06ec2d5800b1f1a0bdc3c4831115262be40f452a18e3e119429287210872006405a80b70fe61fec95881ef00a64a2474c80bd0fce221c43087e5113a1fd40608f4b1dca3d0c2e98efd23ce131c05281cf0be30a742f88f46853b02d405b87f31dca07bc029829ca3cf02dc3f98efd016a3b940f780531d1e07a40e9919f1e8e0a761098ecb02ea47f41fa829ca33f1dd43c485ab1589174e0f7820504123b2c7a385450f1216ac2e94e99867e4ad2292d2b1251202d405b87f30ff607bc06480c500a61ddc24884b1096a12fc8ad84b70a4a3d2c79f8347052a02f2292c41f0032008c01292b1251202d405b87f30ff607bc0628053067e02f429282951ef63bac74c878907be00ac8cf920b040a3c0a8cfc5c308ca1c5c3ba87790e42158c8f38ed0852b1f9444e884b0fc222ac3e6841f004a014c018806b08d20ad414a4525816a02dc3f987fb256207bc029833f017a1f9444e884b0fc222ac3e680c50a4a08247ba92a10062190c03582b50559149605a80b70fe61fec95881ef00a60cfc05e87e11156210c3e687d703d2467c7818e89006210fc04880690a4a49540b68138a33f0cfc95880b5016e1fcc3fd8053233e084c7798f7525723a8a8cfc33f256202d405b87f30ff6014c8cf8ed11d0a3b0c95cc0312415467e05a80b70fe61fec95881ef00a60cfc05e87e5113a1fd43f088ab0f9a05d43f5919f1dd54ac69448465016e1fcc05a81ef00a6135c26a87c91dee3d2c01d8f9722b63dbc10482131d520f7c7888edd03a64abe0ba829ca5134a2417852ad8eee2e228e8c17b02910cd65418f6b040e3c32178c0b7016a07bc06480530eea1ddc19a8ee705e23d341038211042a001c77f8ecd1eba1ba47ca817501ea190c7aa84d50a8a47440a442f1816e0cd406487750eee0bc48d68f610dca3e547aa84cf255e3d5a178c0b70fe60cd479d80b51dce0f7c06487770ef20bc47aa911d1eae3e547b091eb8d0647862d48d229f2b1dd43bb92b8906f0cfc1ef800d001e070424f82fc85e302d405b87f30ff60cd479d833f03de014c05e87e5113a212c06487771ebe0bc4234841f084a20da178c0c90eea1ddc321864505e13e0e20b8efe9db705d43f5c0f5072e051a3e3c5450f12346a19ac0b5016e1fcc3fd81ef0192014c3ba877723d61ba437286430cb61bac19a83390f8e081410487eb017a1f9444e884b1f061efc7ca8edb23de15147c5846d083e12d23dfc2d50f7d3e0e05a80b70fe61fec19c81ef00a602f43f188ad0ffa03247768f811e823b4c7c183df01ea0b540e091810b560c542608f7c8fd703243bb87eb1f0213448f047eb81921ddc26a84cf255e3e223e3c335067203243bb877523d61b9405b86e90cb6190c20d80b50fe61fec0f78f0f1e0e0b543df84cf255e3c223dfc0530f7d0cd68f580b701921dd43bb86e90cb6190c20d80b50fe61fec0f7805315061f1c77e8f011e0e3c3419a821109aa3b1405e85450fd51f1e20d8a8323d602dc06487750eee1ba432d8643016a1fcc3fd81ef00a608141038ecf03aa3d947b5854509aa1f1c23544d989a613628f5c053016a02dc20d80070fe6075420a91eaa543032402987771f12447425a8f81083e11a226cc777100e136495052a78f1203d42d581bd0b761742950c4d70412471a94ad11d1f1147ae3f987fb03de2a0c7808ee91ede3cf47b5820523da3b3c05e80f50fc622b43fe885323921a0c2d581bd23d3170425251c983de47b405e87e5113a212c3bb8f67239244741c98f650a8a48ca723c0b70fe63cf405a87fb0192014c3bb802f0482004417c841f0d06391a8dfc17523f91f263e48f85099e3e328bbcf6b04263b3a10ed15b1ecd01be029806e83ab4b0c19c8f3c816f46fc1088205016e3bec79592b101921ddc3ba8b8903a902de0ea91bf040a47ac05b821d1e1a4a2420c8f5c843b45dc06487750eee07543748643237e081405a81ef00a61de494a821d1dbe03543ef91e9061e009411e84b52326021c77751e98ff63b9412191928fbf1ddc26884d523d1087694a917701921dd43bb81d50dd2190c37291bf040a) (ReplayFast.packedGroup 6 0x26bc92b85251e391ef605a80b70fe61fec0f78053017a1f9444e87f51dfa3b2c0ba91a323f90bee0d882f1016a02dc3f987fb03de014c3ba877904b62a0c3de8217251200ec1a080bd0fca22743fa82fb1db246f478642fb85f602dc3f981b104b602d43de8217251200ec1a082f115061fec0f787770b56391c88e8f0916723b52723c1b1016a02dc3f987fb03de3c1c7698b3982ea2ce217dc0b5016e1fcc3fd82f103622a0c0f7805304b61ef410b928900760d0405e87e3115a205c3bb81cf036a391c17d8f809c8f06d40e780b5016e1fcc3fd82f103622a0c0f7805304b61ef410b928900760d0405e87e5113a212c3f188ad102e1ddc2d58e47223a3c2476a81d103a63af474f89af24ae0c447a84e478b5603247838f7d1527074c26047bd816e0bc40d88a830fe6096c05a87fb03de014c108829507be0cfc05e87bd0fc622b43fe88170376000400582f7062202d405b87f30ff607bc02980bd0fc222ac3e682f101823b6c1af4a8381921ddc916891b1f024aec94a47bd839e02dc3f981b104b6084414a833f07be02d43fd81ef00a61ddc05e87e3115a205c94487bd1f023e5c17dcf0d223a07440e98f891d7e3a8c341925706220bea3dec2950eee16ac36384171e0e447491146c78eee45d214ac7771eca3dac88e85ab1ecd096e92685ab1e8d06c605a80b70fe61fec0f7805325124ac40d88ef71dca2a4c1a080bc8363096c94480b70fe61ddc3bc86c703620a5469187bd042a3cf47b791c9109b1a0c7b347bd8d8e06c43bb8779052a348c3ba8d270f7a4a2423280b50e3e1c5c10b803b0d82197c69042958d8e06c43de825b03de014c7238295042a2a0c9578ece852b1b1c3de92b1251202d405b87f30ff607bc029821700760a5405e8341109a3dd607a8eca852b391c3638f7501ea0a52723c6c70f7a4ac494481b31c8e085442691d08d8f1ef412d928908ca02dc3f987170eee1c8410c820704120cd479e8f6f23923b3c2b185451ece1a0c2d58dce836306c43de825b25624a2405a80b70fe61fec0f7805323d64a6c05e91e708ca1c5c3ba87770e42158c10b86c700754a6e3de80b5016e1fcc3fd81ef00a61f843f188ab115a1f343fe81bd000203d4762818700d147ae0d887bd04b64ac494480b5016e1fcc3fd81ef00a606e47ba80bd109a479e10a91d79e7a0d047b7484d816e1fcc05a81ef0192014c3bb821700760d0477e8ecb1e8e15142d584a31e861fdc25a8887083e21342334f7584b607bc3ba87e10fca22ac44e88030fea3dd42e1821515060b3e8bb8175059e128a7bac7e5113a1fd43de825b016a07bc02987750ef2085c7ba8295237b05d4768d1bd23f90a563de92b1016e032406287771db216ac76a84b5052a10a476847bd84b64ac494480b5016e1fcc3fd81ef00a6050c10891771e7a3dbc1a080bd0fc622b442991c90f7a3d9a8e4c0b5016e1fcc3fd92b103de014c12d92891ede3cf41a080bd019203143bb84b5052a10a47b141b184b64a2423280b5016e1fcc3fd80530e2e1ddc39081b50362475c10c8205040e082419a8ecf0ac63cf47b785450682373c34191c8a3af391c10a92891c8e00ec1088465016e1fcc38b87750eee1c842b191d10d8f0d047658f470a8a373c3638dd4a3a3391c10882f1016e073c12d92b1016a1fcc3fd81ef00a602f43f087e5115622743e687f51eea074c36184a30a8a3a8c4d78f2115eb0b2c57a46c380a63a140c389af0d863b1a7bac1ef00a60cd4762854523a1391e0e7825b25624a2417880b5016e1fcc3fd81ef00a63cf47b78f01068207440e980bd1d723a5c3f189af24ae22b478c83110f76205c7234f51816a02dc3f987fb05ee0bec1208f251e421a0c9554f3f85b20ecc8b64a93a5624a2405b80b5019203143bb92c1096a0a542148eea901312dc25845f182e201a22e9c1710291149612091d68947014c0ba814884b702d405b87f30ff64ac40f7805325123a6405e87e7110e21843f2889d0fea149496084a31e963d0c2e98efd23ce17c421287e3115a214c3dd87e11156210c3e692b105e202d405b87f30ff6030402981cf03a226bc75a8f15008a00bc40480a51e7e12dc250844100d606cc12d801089474a2429292c1016a02dc3f987fb256207bc0298e99017a1f8c456881707be2a4c17b831109452a4e94480b5016e1fcc3fd92b103de014c74c80bd0fc222ac3e68465018a08f40018a931db70ad40354a938e3e1c5c32f82ac8947128c944852525820f7c05a80b70fe61fec95881ef00a64a2474c80bd0fc622b43fe87e111561f3417880c106be0ad416c806b000200ac01781bb1df23d44745442180a602f43f2889d10961f8c45688170fc222ac3e68031084211a40358643056a0ab411e929b05ed128e944852525820f7c05a80b70fe61fec95881ef00a63a6405e87e5113a212c3f188ad10a6205c3fe80c1040a08245498edb1eea3b647cb8f89084603d434181bb05f6128c0e78311096e02340548ea29db7014c96287891ef63e3476e842325452a4e10482052512149496083df016a02dc3f987fb256207bc0298e99017a1f8c45687fd0f762a4c014804d009e012476d92c50f123e3476e8f25084a03d412080109db73b6475f8ea301ea075c0dd4a9384120814944852525820f7c05a80b70fe61fec95881ef00a63a6405e87e3115a))) (q (q (ReplayFast.packedGroup 6 0x158c178821d053a1b0c1ef8d231a32349c3e386830f1214941fb8ed88f8f3e5c2a28edc8d871c8438b84650ac61ddc7b58ecf1ede3a5c2a2915b109a373a14ec7210e2e11942b187751e7a3b2c7a38f4b0a8a1e246ea421d85e21c840dc82090e2e08142328563040e06c406780d7016e1fcc17d834b043a0f7c1fb85250b560a747ae43f787ee1b0c3e2d15b1d451b0e3ba87790f8d14967c68f890f124b1214ec0b70fe606c406781b904120bec103821d07be08141a580f505e202c405a87fb084a16ac7cb8ea30d060a7479082d9190508767b58e970b5608721a5c4d922b63a1217dcf471d1e16ac40e42f18e4206e41048717040a11942b182070362035c05b87f301921dd43bb87790dca4a4c17886ff24ca3d742a28d1885e306c406b80c90eee1dd437281b90412033c167c6ff1d263d748ad929685971bfc79d41b98362033c06a80b70fe6018c3bb8efd1d12456c78481b91e221a0c1678f0705960fcc10883351d8a16ac0bd8a0b090206a2165c1b101aa033c744915b1e1202dc3f98efd03723c4434187770ef23c0416583df0846348c7818497098e340a167c1b101aa033c744915b1e1202dc3f98efd03723c4434187170eee1c84232842505960fcc1088215066a3b142b185ab23090b2e0d880d5019e3a248ad8f09016e1fcc77e81b91e221a0c06b8eff016202d43fd80c50e461c5c780922307be3c341098ec501ea0a7479f8ef8853b014c01782410f8a0bf20dcc1b101aa03243ba8777253a1b920d8c0b7016a03243bb81b103723bb488e8f95258106e60d882f1016a02dc3f987fb03de032402981b9053a08141038209059e2a0c05e87e30fce22b444387fd102e214c43082fb1f2a0b2c0de86c31ee90b2e3bb82fb223a0d2c1658af501ea07041ef8f670d0647a2165cedd05963dba1a5cf3d249a3b2c7a392a71e950bee7698f411eca0b2e07a83df03810a760dc81b1016a02dc3f987fb03de032402987750eee1de4165821504260b3c17d85250696447414e86c30ffa22b43f180bd1db64a041ef8d271a463afc3628f108d8706f40df80f507be3b3a14ec0c9016e06c410a82cf016a1fcc3fd81ef00a6391c14e80bc8a4b0bec1658213042a06e40d880b5016e1fcc3fd81ef0192014c3ba87770ef21b0c2928a93223a3b6c94080f507be349c69181c10d8a1ffc788889d02ea1fd494c91fc95273c1c54987c88a4b1b0c17d80c9016e06c41658215059e084c0dc82f1016a1fcc3fd81ef0182014c3bb80bd0fc21f8c45588ad0f9a1ff440b8853106a149488e8af501ea07041ef8f011ece05d48ba92b495eb3b3c76a87bd906e4ad2292cf6507be1492361c2fb019202dc0d882cb042a0b3c10987f31c8e1ef217dc0c9016e06c41658215059e084c3f98f951e820d2c7b283df16690b2e0dc81b1016a02dc3f987fb03de032402987750ef24a2417d82cf042200ec1a08efd1d9647940ba82cb037a1ffc44e87f51da10b2e05b87f305f64a2406481b1059e00ec1a08efd04223b2c0ba82f103de014c3ba8779039e074c74789af1e2a00bc16580670f9a22ac3f88ed085f74a2405b82f103622a0c0dc80b50fe61fec0f780530eee02f43f188ad0ffa214c17d821100761b0c0de800d01ea3b4c765911d256a3b52361c7771ea244741788b33016a02dc3f987fb03de014c05e87e3115a214c3f088ab0f9a06e43618ec51e1205ec8bd92b48d871ddc88e81cf016a02dc3f987fb03de014c05e87e3115a214c3f088ab0f9a06e417881d30d8605d48bd92b51d3e26bc57a8f1ea2f7014c8bac00500d13d460e781b105e202d405b87f30ff607bc7838ed303a63a6c4d78af51e392cce0e780b5016e1fcc3fd81ef1dfa3b2c0e98e8f135e2bd478a42fb8fce221c43087e3115a214c40b87fd0ff607bc3bb82fb037e06f40068b3307be3d947b7911d256a3d9a599c7e7110e218479e8f411dfa3d1c7a587890ba217cc95242fb83de03043bb81cf05f620d45998f651e0244740e881d31ece3ae474b8683008a129425b80a496671dd43bb877907be14946938d23223a1e241fd48359e223dbc8bd83df0622070400582f685f73cf477e8f471e961e2410f85d0837306c417880b5016e1fcc3fd81ef0192014c3bb81b9040a081c1048295059e096c54183df017a1f8c3f388ad110e1ff441a928905f6447426c85b501ea06ea26cced90b563b52200cf970b561b1a17dc7f304b60f7c7c28f811da61e241cb8400837306c405b81ef01921ddc17d8215042616d416781b916660d2c88e8f9525020f7c76d8ebf09b13b6e76e84d31da93afe02992ae8697084c10a81b1016a02dc3f987fb03de014c7838ed31d7e03d40ba834a96671fcc7a08f951c8d0b3e167833f06823d947ca8f6e859f1fcc79e8f411f2a3a620dcc5b505f6084c10a81b1016a02dc3f987fb03de03240298777017a1f8c45687fd102e3afc88e8f95053a06e40dd800b01ea0bf45998edc83730bec2da829d0fca22743fa87e11156200c10a85c303de1dd40dc83df059e3c0214ec7e5113a1fd410a80b70fe63cf414e8efc9d7f3b4c7a08f6501ea48fa26cc4d91e21391e92684d31e952cd60e781b105e202d405b87f30ff6032402987750eee1ba47ca8f071da63d040e981750a4a3a6c40c89af113a2cd48d24b399d32475a292c1cf1e0e07440e98ebb1d36) (ReplayFast.packedGroup 6 0x3c8c5ced1851ead06ce3ee834703f202dc04180b500a61dd405e87e5113a212c3fa81b30fe63d0c5ce8f41236a13a476585ed01ea14f42a7814902fa3d125cec42509be125e05a80530eea3afa0d9c7dd068e020c0fc8053017a1f9444e87f5016e02d43ba915d0366125c5d685a91efa46d42748b9d1da92eb605a80530eea3cbc8da84e91d9217b407a853d0a9e05240be8f32829b014c9488f5b1d9a05f40a64497868e020c0fc8053017a1f9444e88110eee1de423284971e6248845d68f56892f020c02980bd092e0b247944ebf8bda14f423342c98fc222ac3e680530eee1de418782471e2600bc164806a892f109402980bd0fca227442580b50eea3afa0d9c08300a602f405b80b50eee1de4931927306160c3c188801d047a06cc8c284971ef94616274917581da032a24bc7e3115a1eec3f088ab0fae020c0298f1d1d3600bc24b41b38106014c05e87e3115a1eec3f088ab0fae45d4017917b1e623a3421281b2a2f7014c32582b9232545d63f188ad0f761f8445587d70106014c78f8e8b084a00ac0d9c1b3011d45761a3808303f2014c05e87e5113a212c05a87751e863c9c8ae8f41236a13a45ce8ecaa2bb02d40298775084a3afe325846d0a7a45723eec0b705960fcc05a87230e2e3d2c7c687f30fba1f2424e91b50772248a3eecf4b0fe63ce41f98f2d03f2020c02980bd0fc222ac3e685a71ec20afc3ee4b9d8bda03d41ce853d24651f7602987770ef201ac015802f1d5247ec79245a78fca227440887e111561f347a587f31e720fcc79680b500a61ddc3bc87dd057208fc3db830f053205b400e802107260e740b18edc859707e404180530eea1ddc27685a70fe63e543728f4122be2e74425889d0fca02f419c82ca8b4f1dd405a84ed0bda07e42d38f751d7e457c8da854f053a3c9c7a28f3b1d9605f415f839d0d75457e3e281b11e811f1623284cf0f893dd619c83431e513afe05a85a709da07e404180530eea1ddc05e87e5113a212c4088b9d1eea457c75f4f758eea13b42f6853d03f2020c8da829d1e4e0fdc7654ebf80a61ddc3bc8f2f1e823d545d6c30f057e08f414d4b9d8eea02d427685ed0a7a014c5ce84650f8b06c47a145a78eea13b495643f781ea0e7491940b78eee3afc2d38bad223a3e0405b87c505f63dac1fb81f123663c321fbcf970682135c04180b500a61dd43bc80bd0fca22743fa83f71e6a104c8d98393074e3c348df8ed887ef0d0426b83f685f71f1404181f905f51f1606787c485f73e5c1a08777223a3e0426b8053017a1f8445587d705f63d748ad84db10123a8a17dc0b50a4902de75f85a71f2e1ddc5d6911d1f02135c0418f4705f63cfc7b581f9016d0bee17d8bac9edf3cd47cb871f0e2e1ddc3bc8f810cd23d463258d3487ef020c05a80530eea1de48d984131e1a0e4c0f883f69e7f02d48c544978fd2023c24b81b383660042404c31510113c8627e80ca901320243f445258eee136c076852509693c0e01d8f6e9113014c79c8f611ef60afc94742fb816a1ddc3bc80cd019e0bec187801d09b6032a3f4c02b01251b263f4886311123e341a0891b07be1e243644d45882a3d5a364c4dd1efa3e346a286eb0d9219147c54d458eea1ddc3bc8d410e3e1c5c6a286b70cbe34ea77ccf8d0e3e1c5c3ba87790cd2488469d4ed1872a3cc275fc0b5175a320e2738777096a007c3ba834b86961b92611c0d7099e1efa5d6c5a70b523e2205bc0530eee1de43f9830f1e6a091c1a180b71e412e2606b80cf1d252cd606b84d50c921efa599c2bf23252a4e05a84e10eee1dd437286ff1526032c02f806124e10a763bb8779061e007414e4a939eae03ac541c4191e110d2e3bb834b09610a763be87770ef20c2c18780cb048e0a72426c46700d2207629e816d02c9149600f80ca8803138438f87170eea1ddc3bc84130dd20e9c33243f784860b048cd80bc8697140c065429d81c20cca10ec7790eee0c3c01284e7096906e6075926c8363138438f87170eea1ddc3f9926e816f02f415c802f175902d63ba8777019202d40d880d7019e02dc7738e8722b62e2496040b78362033c06b80b701921ddc3bc81b9040e082410e84c1053a0bc41fb834b1ed63e247cb83df25190d2e1fb829d0362033c064821d098206e410387750eee1de42008d231a4e0d2c3c4884c86971dd414e87790802349c06480b70362035c10e82f10372081476e834b1a3215042e48f930c0634721a5c0b70372081406481b101ae08741788f8504120d2a200c3f7019202dc0d880d7043a0bc414e80cf098206e41048207040a1c5c3bb872107be3b3c7b78f670d0610042ae92291ed110060dc8207043a0fdc1ef84811ec90fde06480b70362035c10e82f1053a06e41048207040a1fcc3ba8f3d1e823b2c7a38f4b0f120fdc6ea854125490fde05b821d0fe606e410482051e820d2e38b872109021572178c7750eee1b947ca86ff1ea90a760d880cf0192087426081b90412081c10280d7016e1fcc38b87750ef21c8414a825b06960f7c14e840105e23e243c483f70aba3e1c2a08d1a87ef087406481b1019e130417884811ef90bc610e81b90412032405b81b101ae033c14e84010fe6096c1038295040a1c8c38b868318450a763ba8777059e1b9210ec1b90412081c10281b1019e02dc3f987170eea1ddc3bc872108ca)) (q (ReplayFast.packedGroup 6 0x7660c480ed000a02d40fd81d9245a1f747b2806101951f767818f2b0e3e1c5c232864b0cd224f406541d983123cac041805309b613742708f671eca3cb478184250c9648020c4c005016a1c8c38b8189099a07648ae82fd0bef13343ba80b50bd21ddc3ee87c883b313343bb81d912363e5c26b84d3252a3cca0ecc4cd245906260fc8083016a014c0ec84df22ba3cb405e87e5113a212c3fa80b7092e2eb40ec84df03f2020c02980b5000a457479680bd0fca227442587f5016e125c3f088ab10061f343ba85e90bde1c8c38b90fb0bee062417ed1b507721f420c4cf071efe062411187b7039e074c78e89af1d3502de3ba80b50bda14f402980b71f25076600280b50eea0bf491681d91e6a3ce43c480ed128a032a0ecc1f90106014c17e922d1e5a02f40ec8061233f02d48ba483583a6467a0eccf2d000a02d438f87170eea1ddc3bc86691e660764325893d1c06348470483df0f121ae47a3835b1c0907663f188ad102e1ff40fc80050106169c07683df048606fc0e082f7106a03cc1888ec103b202b475442fd89c23cb48e484dd05f94726002871f0e2e1dd4232866923923cd479c8789243238228e4c1f90106014c05e87e5113a204400287750eee1de48e4864b1a4238241ef83ff0f123d1c8fa82a0a39307e40418053017a1f8c4568853102e1ff40028f970b4e136c36483df106f20dc0df91bf8b8212828b0c8ad10a545768ae92709e671c7c38b87750eee1de47c08f850cd21e247048d271c1e251435b83df1c260d6c7a04d0380a602f43f088ab0f9a01ac001919286b71ddc3bc830b06b6032a200c04901490bf6002871f0e2e1dd43bb87791f023cbc7c286690f12349c7078e0907be1adc7a08e1324c60c2c1ac8f1d05722daa0d9cf3902f319247cd40b788ca119c235841f084a47449108f8c81233a5c9398f3c800b02d405b81b3000a033406a91e709be3afa002c0b50eea1de420782fd02f21fcc0028f3303661ddc7b28f4d223a3e540ea928101210bf60bc80b51e6603b47a24179800a02dc3ba80b502f20bf487d833b236a45821a2c0f509450cee8ed8f5485fb05e405a8f33237d05e60bc86b5000a06cc3bb8f6506764474940417983663c0c79f80b703663ccc3ba80b50bda17a491680050bde14f404180630eee3cac7b28f4d2392479c88e91b5053a43ec935817903e23d9c7678f3d0122127407a824309461fc43fb88ab110e200c40d8223036a0bf21a0c5830abd0cee7968091800a02dc3ba80b51e6617b429e81b30106014c7b291b50a9e3b3c7b480f503ee05f4003c0bd239e0522002c0b70eea02d479985ed0a7a17a40d9808300a602441a083451e06001c26b8f4d2392479c19d81f1031202f43f087e5115622743e6884b00d20014233434588ca02dc3ba80b50bd217b40d980830e2e1ddc39086e91a06190c8ec8c830bee47942af84011e9a4b0c7b68c231ecd0d060488f33036602dc041805306823c0c26b8497068a212c44e87e5017a07c48f891e78eea06ba8e4c5f71ed10d062328f3324e106be87d8f008123119405b8775016a3ccc2f485ed0366020c02987170ef21c84048852523b248b478187c91a060d048f280bd239206bc7b351e5835a1dd43bc81f124563c048ebc3a708254726212853d00a61f9444e92849a071fcc3ba85e90bda1c5c3bc87211e7a06be2fb8413074e157a048c4651e6606cc05b8083016a014c9388f0309ae472424b884b113a1f9405e81f1012247642928f08812306cc2328f3324e23c0c26b8083016a472402980b7092e212c44e87e5017a06bc0db81f1108e22ac3eb81ad0eea1ddc3bc84911a062484044802b0122126c54690fb03d1125e26b84650eea02d42f6853d00a6125c20f842523a2488423551d18eee12d28e4cf2d237f03b475fd1730195125e26b84969a831bac3ba87770ef2350435f8ebea3372dfc5c286c117193afe3bc92031a6d0d1619d83451e5106ce05b80b50e461c5c3ba87770ef20fcc0d980cd01aa035c0678b9d12420f7c75f84df1e8a130487d8f091e0e3bec03091b523360ee47628f11237b0e743418c969d7f02dc0d980d5019e3afc06b8b9d12420f7c06680b51e663d148ad8d029e8b017c0654ebf8eea43ec7444d0388ca1c7c38b87750eee1de4938866921f63c247888efb0d063d425cec77521f63bfa490c77521f63bf49398e8889273d2c9398ea8836706cc3bb8ebf016d06ce05b80b50eea3d147c381b31efa018487d8f0908322e720d9c0b703663d143ba80b5099a17a41ef87770ef2124c24e8d031242140406551a58eea3d5487d84191e0d466e38f87170eea1ddc37491850cc93e1e23284cf15261f227a2c1b3067e07e405b8083016a014c3ba80bd0fca22743fa8f450b523df48da84e91daa17b407a853d0a9e05240be8f869f271dd405a8f5b0bda14f40298f852336153c07a814902fa3e4a7afc0530c86464c15f82c51ebd466e7c291b51db90fde0fc808307ed457603091849eb713a42768f849e8b06cc19f808303f2014c05e87e5113a212c3f188ad07be02dc05a87751e6617b429e84670ffa020c00685b503753cce26f80b69e47011c05541b3816e06cc76dc7771d7f13943ba80b51c8f17a43eec4f9096106ce0fc80b7016a1dd416587dd0366135c3e484d31c8e01848da87f31db643ec91b839d1e12) (ReplayFast.packedGroup 6 0x1ddc0f880b70fe6075405e87e3115a1ff440b8853092e1efc17d800b1e063d9488e8f670d064ad4252800d001e12dc0de82f9039e0c4418a8e9701c202a2005cf1d03aa07c404187770ef20f7c69181c1037e002c07980f5039e0bdc18883150626130441b8af50d921a0c49e91b51ef90bee3df849703e2020c0298001031202dc3f981d5017a1f8c45688530fc222ac3eb80050eee0bec78188031ece456c26d88091d2d0bee3df849703e2020c0298001031202dc3f981d5017a1f9444e884b0fc622b442988170ffa001405a87750eee1de41ef8d231a4e07040df800d001603cc0e782f706220c54189881d106e1b2436082fb08da14f42f648379d823aa4792804b059120763bc800507be1dd469380830186137c26d82fb25721e240518ec100963c923dfc001016e1fcc20a8f3c892f07c404180530002062405b87f303aa02f43f188ad102e1ff43ba8777092e207427086e91f2a190c7b287bf1ed9207602f8005010602d43ba877707be070400582f7062a138464186e901962a4c32180e11d4e3e546118e9a892f1fcc3ba877709c21ba47ca86431e821efc7a441b188fa3d8a05bc0b703e2020c02981b11e5a02f43f088ab0f9a000424b88368f7b1c7c38b8660892f02dc0f8808300a606c479680bd0fca22743fa8189000a1dec3be87bd1e722eb424b8f348f7b07c40d88f2d00020afc0418053017a1f8445587cd1f2502de0f8808300a606c479680bd0fca227440887e3115a205c3fe87e111561f340008465016e1ef41ef8f2b1e060afc32591f28f7b1c5c38f86690312001404187750eee1de46918d27038206fc690800b01e6073c36082f71d8222241888315009a3aa4164c0e1014502de38b81b10e3e11943348f2d03e20004002808300a61dd43bb8779016e3cac79e8f03057e192c70191931c1208f435c814d861a0c448c040b7836207c404180531e5a02f400080b705923c9a05bc00503621c5c38f84650cd207c404180531e5a02f43f2889d102200043bb8779057e05343de80b70dd6460418887d1061a0e4c11e8298816f1c5c38f84650cd200143ba8777016e192c7bf8e04816f020c02980bd0fca22743fa884b000202dc7cb8b351f351ef623287750ef23d2c923864b1a420ffc704414d83621c5c38f84650cd207c404180531e5a02f43f188ad10a600043bb877909be136c3de814d061d1ef67a582fb0c96492a0d8c1f10002062404180530362207496180bd0fc222ac3e687bd106f3d9479582bf08fa4a3c7b147bd8106014c05e87e3115a205c3fe8001000a1dd43bc83df1a4e07040df800b039e0bdc188831506261ef4177c053017a1f9444e8811057e0bba40ec4e1031202d440e829d1e7920760f884e10002062419c8f7a83e307e40f891e703f51ef674692131e250d1e1d887d0836311942709270829b08f47c040019e7e0624002808300a63d340fc81b11ec20d1c05e87e30fca22b444e87fd102e214c3fa80011eaa45740a687f30f7a3cea0a6c4dd1e9a3d840fc80050ef61df4794814d1eba125e3c487050eea1ddc707871f0e2e384c35b86611c1100060c48f4d03f2020c02981b11ec20d1c05e87e5113a212c00284970fe6000224bcf61103a137c24b41b183123d340fc84e103621fcc00082f0836306242708f4d03f2001404180b500a63dd405e87e3115a1ff440b88530362457414e8f3b24ca20da0d8c1891e9a07e423281b10003000479d515d8eee46aa7c9c06b00063e060418053017a1f9444e8811000a0afc14c83930fa1053605a87750bda155c29e854f02993dee7bd80b505393dfe9068e02903b119438b871f0cd21dd47a68f291ec23d74034c7890c963822000c08300a6062496180bd0fca227442587e3115a1ff43f088ab0f9a0bb400280b50ef2499448e81c101de003400080f508ce01a440e8ecc9ef7020c02980bd0fca227440887e3115a1ff43f088ab0f9a00147938f3d057e01ac000800303820fd414c4f339eba15147664e058eea1ddc7098e0b0d823812210cf4d0d923d820c4c0b50312017c21084cd22e910860c480b5084207e48f291b323b207ea210c0b50eea1de4207842103121fcc02f8005016a45d478ec4df09c2169c2e888610d9224f2430c4dd1ec91b263ba877907be1e2469345d189c213747c245a789ba3d02210cf3f0312108402f919e884306243f9808300a610842708b39017a169c26f8f6a8b4f1f8c456885309c206243f984df05f510860c487f3000a020c05a805309c22ce405e87e3115a214c2108f3d1e0614944018f668843020c02980bd0fc622b442987fd0186062402f80050eea1de42d383df1a4e10840e081bf0f123dec00685e7237e1b222d3c7e7110e21843f188ad10a606243f98005010602d42d387890a4a17447a184250b72128268cc5ed068217a249ec7770ef23e047a38f97223a0f7c9468f8885f700140418f971e8e0bec7c48803884a4ad2235c7750eee11aa3eec7750ef2349c68e85c91a3111ae6e7846b0d8237520fdc1f903f63daa1a2c0b50eea1de420983932366014c1608299230e08fc94f4189816a1dd4943818883b3473405e4189800a02d43bb818901da0764266922d25021f748ea41d9831203b40028083016a014c3ba81d91ed6479c26f81f1245a17b479687dd0a7a02f47b287e5236a227476787f50689))))) (q (q (q (ReplayFast.packedGroup 6 0x3ad476581c11e4d11b6270800d00021dd43bb8ee71dde0ce404386e90c863bd4611843f83ea002c87d8ede83ab4b0c0ea8f3a86b700b42f841c182e24892006c001029602d43bb8779016607047748f03039a008c006868306833d9c17cc4db0969003600681c1816602d417c83410fe60704260434185f2000405a87770ef20d041ad911d096a3bb401181cc86b70d040598f2d05f202d40e0835a8827014c76e8f4b1e7207f41ce80650fee221c4099187058a3e6a1cfc779016a073407c80ef231e00040a58053010e134c3418f271d6a3b2c0b8839d028e1fdc44387e7017a03540678efd15ca3a3a1cdc00100161de405a81cd01f203bc8c780531e963e5c032808512361fdc44387e7082602f21adc001029602d402987750eee1de47768ef71dc63bbc2528061010e134c931927306160d6c8c28ee11d0e032c0058ef3047e0ae406783570f12464c35b8b8c868302cc79682f9000202d402987750eee1de428185ed0a7a0d0424884b1096a12dc0128023083e10a48b18eeb1dee3b8c90d803109ae11b44238849109e22ac456886310861eec40a8441087e0c3c000814b0c1e014c3fd8ee5048647cc9248011058a0ae41cf839b0a2a48521a0c2f90eea02d428185ed0a7a17a423280b31e5a1c5c39085d1231e0d022e8c4650f9200040298ef71dc63bbc252864b084a498c2368ee1109e08fc15c8863102a0a6a281c0b305f202d40e085028a4b1de405a81cd01de463c000800b1dba1f1c79c839d2466104e06a80cf0825140e38b871f08ca19a400080b50eea3bdc7718ef301da1e243258951019507063bc81c0894b000495f42f98002052c05a84a50fe60be428185d085f3031c05987f30982463c3bc80b5039a008417c871f0e2e119432f44c18002052c05a8ef70a4a49fa252c00109be052c05a87770ef212942e884c1039a008418785038b4e1a0c29284dd1ef9130626e8eec894b02d42928001001602cc796814b016a1c8c38b87770ef212948c781cd0772008407780f9061e018c06a80cf068a104c3418f0915ca3a7a1a2c7170e3e11943348f4707f60d12252c4cd0002052c3bb87791dee3b8c777927f010e498c939830f1dc23a1c11e80cf22f5018e26680010296014c0318085017a1f9444e87f500ca1a0c7988ed508423af2032c0531dba3b042108f3880c71334029806300ca3c9c7658087073a02f48e7924489473b5475e8085005a05c4785449787660aaa24ac1fd1dba3b54249c6831d9510861ce924288273c445728ea887f73d2c3258f26868b1dd47a58f271d960bf63c4839d19e50bee2a285d285f31c8c38b83b305650bc61a18f268597192477a41c1a35e073400d80f90382032a100c067028e0ad41c982aa8383037c07481ec837f119c066c8010f9902ce270922c801b000405a87770ef23ba40068f3c80cb000405a87770ef23bbc7a1800da3860732005c1fd04023b648c78ef2800b3d0c9318f1e800302d400080cd001600148f884e11d7d00160058001019e035405980af016203340028083016a014c3ba8779236614942098f091d120e4c939917301963bf426e84e11e0e00ec4018855113a1fd440883451df60e9c9308ec48017000406b80d5000a002c0068065173a10847ae4065801a02d4002800b0e3e1c5c3bb81bf00be14940328f0322ea3d9c26e88610d063db432f86451c05019605a8005000206fc292800d019a1ddc3bc83df1a463d1426f80650d920fea032c0b5000a000400580cd037e1de47a284dd09be0354388871f0e2e1dec3be8f111f2e019459782d90c763e6c32f876d1a3e34843368d2480cb137426f8001000a1de403289d3220613cc3ee41bf801a02d40028001019e002c066877705963a5c781915b1ece1a0c4a081890363137406541899e563c0c38f87170eee19a47b2864b1c050036002800101ae002c06a8775001a2e747a68f611e763d743f987891e5206248ee8e088313000406b800d00163cec3f987bc801b02d40028001019e002c06a871f0e2e124c49080910596017c3f98f470a4a45d426e8f1d1e92197c322924a801702d4270922d0002035c0058f4d07be1de400280cd123a032a000cf3f0002062400287750eee1de400681b11236003c0df83df1a46349c36280b6837f00040d8891b0eee4a047b5911d0bed06c60068001099a02d40d8805f1f2a320c0df8f65099e3d9a0dfc7770eea133437280b5190600143bc83df1526348c24a80cb0a0634020d8c1bf000202ec26680b500a6018c3ba81c1059647b47958f6b1eca0afc2f691e721f6155c2a7853d1d9e393c07a84a30fe222ac3e68067006206c2165c00503e346a43e841c1837e003400084cd016a1dd43bb84cf09aa07047b58e471ecd070600084d5099e062400283df03823b6c7c341c185da1df43bc8f8922b60cbc7518315175d06fe00084cd031202d40df82f11906133c7ab41bf83123d340008005016a1c8c38b81bf1eaa457426882fd1eb906fe0008189099e13547ab8edb1eb9003600081890eea1ddc006891b001e06f426b84d3037e43ec2fb8807223a10647b341bf8eee471a0dec7751e0602de7cb90fb01531064788400fa35a3d82006c001031202d40068f3d001e493424884d105963d1a007c4d50f8a3b6c7a3400d899a0a72005c29d1e75000679f80010312001404180b500a6) (q (ReplayFast.packedGroup 6 0x1c8c38b84ed1e8e16ac1a3400d801a0cfc19e8f2a801b0bc479e400790161b82001c4ed24e1000679f8001016a1ddc3bc80031dd2073401183410002000c4748ee90ef202d40e680f91d7205c4077801b00420034260927d02961dd404380071e561fcc79e81d50d063c0c031800f03fe07cc0d78f6a801f014c00780bc80c713342678f951ec9003e02987e10fca22ac44e87cd0fea0802003c001000623a400381ff03e600268f38f6a800f00340018f4d000223a47748779016a073407c8eb902e2130491287cd11561fc43f08337010e03bc0298775017a052426684d10a7a17b47b54003801a000405a87750eee000c88e800700be1fcc0ea800f001207d400584e50bd214548c785ff1dbd00263bb911d000202d43bc806300123bb2031c777016a1de40318009000202d402987751dce3b0c3fd8ef701ae135c05e87e5113a212c26d91d1083e119c29e85450bda3bca031c001016a014c8c78ee70ff63bdc06b84d7017a1f843f288ab113a1f3442584db23a2008c20f84291dd600c4426400f80be1dd43bb84e70695001e3bb8003223a003400080b500a61dd400380af0176002c27285ed23a2145429e841f0852463c7758ee71dda3b8c01882bf037e01aa003c00d1eea1ddc001911d0922000405a8779000e45747768f2f01ae463c0e682bf01f20bba003c00d00061ddc05a8779000e00260e6802305f1001e7ba8007092200040298ef71dce3b8c90d84d701ae0afc68187b900120a6a003c777223a000405a805309ce08748e880230852458c7758ee71dda3b8c772803101ae0afc03587cd1156203c16591f2800700040a5817d00061fcc252918f092a05f400187f3094a1de405a81cd01f20034260918f0002052c0e08e99000e014c3ba800f0d8e3b5475e8f43005a05c40428063017a246c7c490fb0832201a031c05314a9003e0be80030fe612943bc80b5039a03e400684c1231e00040a581c11d32014c3ba8087001e02f426884d3016d003e000814b0fe60a7402987e111561f34007868306b63ad2007c7e111561f34029835b1d81000e003817d001a00043ba8f2d00c6463c00181fd03ea002c87d8ec4800700340be80071e5a018c3bc80b5039a03e4260918f000617c48ae400382fa3cb4006800700c6463c391871707720534001800f09a2134c0de400385220c440438779016a073407c80ef235e073c260918f00a602f43f087e5115622743eb87cd0fea01940ec8003246a3b24759808f02e23a34033832524b9000e0438053017a1f9444e88110fc222ac41387d7062200040a582bf06aa1adc3e89193053e126c001823f073a024c76383251d0907660298ecd1d6e1084794414d8ef202d40e680f901de463c1cf841280c7000405a8ef7094a3b9c7778eed1dc6021c269806303fa002c8da8ec280c70afc06b80010296014c3bb8779017a1f843f288ab113a1f3440880631d860e740ec82990d6e08f40a64063857e035c3bb877923860184000805300c61edc0338ee1005200c41238027084e3baa031c0b500c2014c0b68163072649a414c400782fa0034000814b00c61fcc252918f098212542528779016a073407c918f1d3211943e48053000e0bec2518f4285f71de405a81cd01de463c74c84650002052c02987170eea1c84043829d017a1f9444e87f509be17b42f4853d0abe17ec57e8148800f12943bc80b5039a03e4077918f08ca1f24000814b00a6001c04380bd0fca22743fa829d05f61a0c3e385d31d810bee0298eb505f63d1a14ec4931db9001e0298f431daa3af47c4808502e2151400341c19eae3cec3418f6080c711940be800d00023cb414e918f00c6002c26f851480c700340be8f2d053a1de405a81cd01f203bc0108717231e130423287750e42018c68c817d1e5a003414e918f09821de405a81cd004203bc07c806308ca1f24029846d017a1f9444e87f50a0605f40068f2d053a463c2368779016a073407787230e2e0ee426084650f9207041cd8291062210fa236c7210e2e11942b1871f0cd2021c7c68ed51f1248842a28936887f0afc23287170e3e19a402985252302192c90183f503b10e6e7ab92911d9a3ccc043923283830a748c784c10ef202d40e6802101de03e403184650f92014c0e0834507363d5c042824324422cca031c7770ef20c3c031429d88ca1f2400087751dee3bbc771843f0c96021c0008ee7057e035c029839503b105f600080b50ef21384236817d00be3e5477691af0d8a07320bec46d09c2003405a877902fa46bc0e6801b01f20a72177ced30ba23aea14ec0b50bed05f67ba8001016a1dd47738eef1dda3b8c06b82bf053a17b42ab854f1d863bc40fe839d02fa1aea14ec001016a0a7477282430296021c77382bf01ae014c3ba87770ef2002c77987df1ebe0bbc36f86eb23020bcc2d28d2688db138405a877908da46bc0e6801b0d8b03e42fbc0cb01d603840f645f19e623b5475e82bf0ba30e740b886ba8a2b000405a87170eea1c840fe81f500163b142f685e90bf6157a260c0b501aa035c8e08b888383109426780871eea1de405a81cd01f203bc8c78053017a1f843f187e5115622b444e87cd0f761fd440881c10982140e7648eb32462174a260c779016a073407c80ef231e014c1218011005a3adc75582bf073a461a0e0c779016a073407c918f1e76) (ReplayFast.packedGroup 6 0x24fc0a78f6510062154429889d115a212c3f180bd01a23a5c361803d00fe06647b485590a7e11aa0bec17d0313105c784417d80061fcc0598171a57a16ac0b886c902f3105c7884171882e3bf2032c4eb1f29000e032800306dd01963ba80651ece05c487d8f6b0e461c5c1d885ab1e56000473587110ef612347b4876f1eda1d9c6698399078a3b3c0ca8a0e82e301940018e3e829b178c109855e801f1dd400783f91951052e0008e6521fa1b2473c41498d0602a205bca831ead01960018d45000602dc20a877521f6019205bc41500063e0a034c489099501960328f5c80231df419781e9001a0f7c00880690b56020e20c8f0c80d31de45d78419062a3a22008c7791dfe3a4c7ae81d30b562a22004c001001239a2006d2a91e75002620c8e5e8007000439187170eea1ddc3bc8721000607bc0048ee91dde396c771808700ae0d0c05992bf1dee498c939830b09a63b847438311006a003400580d116e23b7c2e18789040a12341dc8ec31de215741ce8541198d00360008e5b0976122477540098012053c0064009801a000400484831ce500260598f2d001a000c391871700220ee403482090012498c93981e90906020c00087771cc6396473f8e5f1cc2395402b839d09a600d40e980d114fa482c24d8a7680131c8c38b8011077202cc0068483001102d6341892280d31c8c38b8011077202cc006848300021dd47318e591cfe43f473c839d016d0046059800d000608141098483000239fc87e8e791cbe1b24732927303d220d472a40058eee1de47a1800506160aec1ac8b2c801f1ddc3bc8c97191e126c644400d8106000c0f780c923f249c43e48f2d001a3d9c7958f031eca3abc212864b001e3b3c07a80690d063cf404892631e3200d400887bb115a1f8c42480bd23de034419a4069801e3b3c391871707723cac06492711e063d94325871f0cd21ddc917400f9e5603249388f031eca192c38b871f0cd2050c10291771e0216ac0c486831e7a024493981d303d22af2006c71700060324938871f0cd21c8c3ba8779001e3cc47c69221001a03249388f8d24421c5c38f86690eea08141098f890f123be470483df036a3d0c56f927303d1003e38b8723076216a43e8400d87723b541ce8c9507f233ca004c0011cca0f7c0a440038eee1de4001830f003a022c00187790eee0c3c00e80010012396c07280cb01663bdc7718ee90e461c7c38b87750cd23bb4325800d07723b0c1ce8cf30f12137c779400d8012003c77440098ef2000c3bb830f003a022c00182ed00d202449318f19006a3cac02b80b325023c0c7b380831e5a1de43bb830f047a3d94212864b001a3b3c07a81f700221eec45687e3109202f48f780d1001100360008e6b00061de43bb830f003a00a400640698ef2000c3bb830f003a01a4045c0ed036101a63bc80030eee0c3c00e80290e461c5c00783b901661c7c334877500d23cc476a8f8d24420bf47c4406981661c5c0078723077201a404587d080d31c5c38f866900d23ce47978f351e6e16ac3228ccc80d31c8438b85630b52333465d921d0f8e3e12007c77900061ddc187801d001e00a607691f6801f02cc3bc80030eee0c3c00687170e3e19a400087751cc639fc73890fd00d239e2006c021003a1c8c38b87210762058c0b581990ab1002e904809280071c7c38b87770ef2003400192bf03f207dc0fd8f671e563cf47818ecf236a1a0c3348f650312192c0db8d348007003c77481fd0016000c761400f83f207dc0fd8ecf000746d4001400d801a1fec3918717001e0ee405992bf016a052c0148f671e563c0c7678683073205320a7c001090639aa0a6c0f50486015c23287750eee333c14a84e90bda14f40a787f7110e204c15086471ed900a63918717077200343ba87770ef20f7c0148f311daa3e3402b824301ea0e7464d8c970f121b047c482a109d217b440a853d10c61fe40a740298e461c5c1dc800d08ca0f7c0a480e50052028e1ca8170811716ac26c839d1e6900a61ef87750eee1de44848c8f192e12742d5829d0d06127c07a8f391f2e3d6c12185ed0a7a0fdc0a787f70fea221c44e87c110361ffc00882f7037600a40458311039e028c754414b816a02cc3918717001e0ee438f87770cd2052c7b38f2b1eca3c0c767864b0d0648ba0a5c71701661c7c33480b5257e1c8c00783b90ef20f7c0a58f311daa3e34910839d1929052e05a80b3257e1c8c38b800f07720f7c0a587170e3e19a40a68171872e3b220a6c7770ef20e747698edd053a3d420a5c7170e3e19a43bb8779192e32543418f3902f23e120a4c0010eee1de47318e59237a39fa05ac0b3257e1c8c38b800f07723cf47a18f271d963d2c1ce80b508ca05240008e6500b646120a4c7751e8e096c05bc78919a902d638f87171e8219a41fd85a91999003e00780b3257e02dc05a80e501df017406540bb8d06350469e40b7801e02cc26f84dd016e3d9c7c48f8d07be1e2477c40b7816e3dac7cb83df0d063dba05bc7170e3e19a42d58f1d016e06243418f02816f1de41ef86c90366348205ac0010e3e1c5c3bb87791cc639ac7398e7f07be1a0c69190fd236a19a47a88e70810b039406540658b5607c2007c00f000239940728ee500ba032c7a5871f0e2e169c26f84dd07f63d1c334924a801f000473280e500ba032c7a18ee51e7a))) (q (ReplayFast.packedGroup 6 0xe6401c400f8ef2080c0e68021006a2b940d687ef231e1c5c3ba877d0e42002c16f8ead016643ec24684830aba004424484cb001e3e3476a8e9f1e3e3e2418b878917b900e61c28b90806b1ddc3bc830e8013000c00281ad231e1c8c38b83b90fde00d40048f66806b1de410181cd002a00848d781df15ca06b43f7918f0e221c8c38f87170eea1df41c6800b014602cc87d8489090618e4265866100220a340078ead1e3e3e3474f9221062e2e9a006c00d0fa1002e0008e731cca1a0c0598e7e800b000c8c7800b035a1c8c38b83b90fde000400288e91cd63d9c7958f0103e6021c01a82b505be3c647b6823f00120bb4148809106b203440038f2d1e064a043239192806b0004735803501ca016c7808f2b035a23a48c787230e2e0ee4388877b0eee1de4390807f007249cc187802122c6072c10781ed1ed606747b4876f0c1215741cc90d50be6337a01cc1ad231e1c8c38b83b90fde002679e868301663c0a002c003231e1c8c38b83b90e221ddc3bc8009006a001416f838b007249cc1878021039602d40f640398006463c3918717077200240598038816b01f43888721091204f42468532807306b43f7918f0e2e1c84241848d0abe06243ba800f09f2178c008868302f10016001918f0e461c5c1dc800901ca06b43f7803905da1f441b284fb000900e6001918f0e461c5c1dc80b3001203940d687ef231e0d9427d8038806b00fc01a4039801e062201ac7791dad00461a28f40801f1f4414e849b001e0e7479386831e71001e3ba8777000d0016002849b09320e5c00740059e623b440028f8a801b126c007400b80aa015c7644009835a1fbc8c780010eea1ddc3bc8e631ce6397c72c80570686021c0fa839d016639fc26986831cca0a449319273061e0c447308e550042034401a800b22c6126c1078cd50f1239e2001c00906de002400187f301664afa004c0030fe6000438887230e2e1dec3be8009001a39ac7b38f3d00223d3401c82db0eda3c64196838b062602a42d591d91ed502a65cb83d117cd00e60068003001200440008e6b00be1c8c38b811507663d340008e6b01c61fcc79e805f0efa0aac00b824500fe3c6419691d902da0c4c16391711ed500460008e6b01c61fcc02f87110e461c5c3bd877d05ba004406c8f19066200f403f819f03363da43b7838b1d720e147b682cd0ece2c4a006c00900061c4438b87750ef600e405480b7016a0b6c3b68d4521f61c8c388838b07be10547ae85ab001902de05483df00720024001805f016a02dc08ac233233a49ea05bc7230e2e0ecc3e891d91a8a1de42d580b71eba49e458b40b58072000420a8e688153000c3f98039082a3cea01cc1f90012000c3f987fb00be1c8c38b877d01d202cc59c803901520b7400880d906220cc401e927b00fe05b41d982ab047a477c40c889d0fea045405a8ed5256601548fe411583f23b7402a87ea81b30b7489940a98fe600043ba8e7f21f6052a01cc00901d2000c3f9805f00021c4439187170ef2399416e80111e2a02a401e927b00fe3b2c0b6819b00aa03d48d191fd07160ecc75a87f100720e144558c0318161fb40da81148153000c00480010fe6399400882dd01d21df405440b7872e1362054c33106bd020e10280ca80230b7402f87230e2e01048b6927b076500363bc8d2507a23072004c009029a38fa004c14d016e05340048483000605340048083001a0f7c0d980e70fe6075438887230e2e1dd43be87210f92004405482db02e20e2c19680a7240a131c0f3848d00fa13e4299814f027902a600483df0366039c3f9805f0e221c7c38b87750efa1c8492884890872123432f86390152036419680a7240a13e40f385e30322157a06cc05f0e461c84122828d03620abc01390ff0177054c08440a98e2e1dec388876b07be18246948149038100461ef81f90fe61fec38f8717002202ec15a82db0cbe06ec06c80a88177137c1ef805f0e3e1c5c3bb8779032a197c05d80a981523d820d8c245051500363f9800c829f03dc0d840d981b21a0c6a040838006053400481f90fe607543fd805f0eea1df43bb806509c21b9437486eb0c86020c0a783df0366065415a82db065a06ec0de81bf01b306dc06c8eff01a63a2206cc0d901a23a4a0dfc0e7236106f626791a48377016419d41b7817a1f8445587d7036e3bfc78b8e9303a600d418b808e836f489c8c041b38efa1ddc3bc803f007a4674021925509962a24546849b1509065607387170eea1c8403f848d0a0a178c2f4817d82b2157a0a7cf3b1dfa457c7a080d902f9020e3bb877509c21b9437480e70fe6017c0088089007a032c10b814f0fa216ac04182ce829f017c153815700fd053600187f300be0004388871f0e2e1df43bb80b3029a39ac7b38f3d1e060b7434184831eca197c7b682ad0c8a09142448f190c763d8c3148e34829b02cc00187f300be0004388871f0e2e1df43bc814d1ce63d0c7c682dd07be120c7be865f1f160ab4322824509123c7c31d8f710c5234b20a6c0b3029e000c02f87170eea1c840ca8483033200a42468505029906c62af85e2835f11dc2af419981ca0b741b241958fe600043bb87791cfe399434183df23c105f602c84252401053e00187f30ff6017c00087170eee1c840fd817d1cd63d9c79e8f011ed60b7407284d10b5602cc7818b390d06) (q (ReplayFast.packedGroup 6 0x5aa3f7c20d07d2102a3f6c6870fd70fcc176814e86530ca43f4c0df014d1f9e17986b9212d1f9605081ec8fc7167430447e18fc21f8c589867918ed1f8e33e867716151f866428b110cf631d2155c59f05551f7e1cb901a8fbb183431647db8c9e1f66178886a8faf0ff489f47d1824a06223e6c75102831ebc0b7413b8282005409d47c98d721e323e3c44f037d1f1639281f08f831a7c3c247bf83761c6c89847bd8f5e1e123ddc0e1014d1ee6898871905391ede39381c08f4f1d3c89847a58b1e07da2d6c5cb0b591e8e1b9829a8f430dcc0c4479f88b606da3c4c27b05351dce0ad876f8eba158a3b6c3710d891dae3ae83b28e23115428c81bc8e1b11540df47038f661e12380c07d03551b7e28c81f68d9f0dc414d449d8f661272364c58f03751b1e22d81c08d8b1d740ad83b28d870c0c1f846898d721a2235dc61503291a7630b81f08d371d740ad858b0ab91a663ae815b0b02157234bc131036d1a5630c8617004d195e3878784845f08bc11380ca8ca304cc14d4641824e07da31fc27b02e118f622a81ba8c7711f40dd463986060a522fbc303029d17ce1b583e68be304cc0bc45d39146220a2e8c4df0b4f142c0654557826607da2a7c015050d14ee2128059019a014a069c20901d647da049c61b032900de06984bb006e024a29cc03d014914de35884ca8757186c3724223811e0eac1114535855608da299c72b222a009c30b828e8a4b058c0b5855103551456144828b06ea0622233c6a108cd018e31180628a07194432b872a89b3189439544d7886610c439544d38daa07ea266c37102e1130602e82110195129e3aa87ad0bae07e2252c21302c5128e35181f4894318540f8408380ba020a24fc7030e021e1224ec6a90f09126610a840a805308540144497842a444224ac139028203ec0b844938dce1b9430d81f488f715f428c825088db1b3c065446b81ee05aa234c21100ba49b21d5d21f10090e8e1d583a30e55119e30a81f4887f1a7c0fa4421a47a088a195c32b0f09106688a828a88270cec15f43fb823a09a401343f7a22a0a3a1f6c4dd00210fae10883df81ee058a1dbc6a30f090406010810103120a3a1d7c0e115f10e7e0c28066873b10b4215872a81eb019c8c680f487371e5c20843918f5244121c7c7ad0eaa175c0fd438d8f5e441a1c5c0e3033600fc3e1436f875e1c741db435b809a44321aac56516ad0a7e09490fe81e703cc57b4081810248ea045c0610115051e04087e880d71cb4884405380a601aa033c05300cd01b6029806c81270204049405980b211a2047c081011d015e02b829e80ab01540a34087810e12821a5c087094d00ce3968032868f229444c4345914a21e21a1c8a510b50d06452886e867f22bc410433d908220fa19dc84110650ce64208824866f21a443343359126221217ec89310f50bee4498870857722cc15d42f7916621fa178c8b310e90bbe431887c859f22b442242cb915a203215fc89b0e190aee44b870c81eb03d402a91908567036c01e87c285631d348ac42af8eea4542156c72d22490aae396877285431cb4887429d8e5e18ea14dc733071d0a6602f82aa852b1ddc34b425b80be0aca121c05f055d08f602f82ac8467017c158421d8eea1e9a100c7750f4907fe3ba87a083fb1de41f641fb8eea1e7a0fcc7750f4507de398853483eb1ddc34d416380ba058a0b4c05d02d105ae02e816a82cf01740b3416580ba05920f8c72f0c710766397864083ab1cbc31e41c18e5e18fa0dfc7310a7506f6398853683771cc429941b78e6214e20d9c7770d31067e3bb869c832b1ddc34a41898e660e320bcc733072105c6399838a82df1cb43b6414f8ef20faa005c491001500060009238829b1ccc88c414b80be435a0a4c0011cf104560008e7681b3000473940bd800239a205bc0011cc902d60008e5e8167000472c40a380023952048c0011cd501fe0008e7c80d31eb43c24065840a01740c791a680c7188401340398f6a1e1201ac6b1065900ce2c4874f0ed50046030847a8017000c3ba877900161032006c5c917ad002e93b8002800b010488f4003800a000c6a28f668007000c0d687230e2e463c1d987ef000a00043bc8087006a080c57291af039a073c0ef80210036002c4748e6b1e9a3a5c75c805501c6034c019800d0fe63cf434183151e06023c03280630fb6032c1598f65113a13b4321884b23de3daa006c003006a080c572800b1d2e46bc0ef8eb9006606b44748055000a3d343bc81cd0042073c04387771e560e6415e8d3f066e034c8c383152311002e001918f000a00d41018ae5035a1c8c38b83b30fde00e40058011072e003201cc4151d9900d60028e3f000a10547c140118efa01a2005c087040646bc0ef81cf15ca463c00087751cd239649208e551cae0ce402a81fd0066002c04787d9115a1f8c05e84d121f639e2005c00106220c541488e64800b000c0d6800500220ad40b782dd00150046002805f0006463c39187170ef2004410181cd0042125a008c0050fe6017c001918f035a1c8c38b877d0766472c3f7916d05560cc40058017249e494424681a4801700143f9800a801f008c231400980420732002c003231e06b400087110e461c5c3bc83b9000a080c57291af039a077c01080350012003c4748e6b1e563a5c75c8f3d05be4a0c1c68f191d5a) (ReplayFast.packedGroup 6 0xffc7408c530f19267e4d983c7133d2c3e4828af9878e23c2458c3c7183110861ec8b0e81ab035421042238ef21e12068c0d104451496109852487f709e41fd410181ee04023edc66b0fb5207639f8af889bf137c40e435582860d5244bc3db1161206e3988896847f00bc11f45ad8412206a1f2c7ad07c9060628b85ac81e706040794081805602025c4c20f171124d641a8934831f08140c7463b8eaa18ea69fc21123ad34d633587dc80d71ec40354d2d8ef2072c01187770392032425a820d000534a61b9814e8d771a8435d47a78afe1e9a2c2c7b10b0922763d5889c8d231a448964d2786f20ec23fcc5a1220d1efe3c087be8fa71644898439f8e821e2a078c57d037502e62ca87be8163162c2ad40af804200541464067848a090a02bc7270cc9015630a86a1053900b61cc817b058203c401680b100aa02e4057805722fa019a058c02d05821fe488d91990fa6015c058839e9a471ca41da4d2186e607f268cc2d922dd05a60b4846b0355340e27682150f3a17a264dc7ad03f1209e2d885bf0b7a2a5a0e8c1d1104e4102644c2c51f4e05cc7d04c838e8a1cec3a08e4a9847279c2da895e9807037c193836297bb1d6c309865e811f00ac0474baf90c61bc229cc0db0a712eb6123828a974f1cac1ce8b9d8c3e009a5c8c73721c21e2a5c6c24d0611023e067808f00cd2e2627285e894b31a8c31084a9032928e651c8b89149e098452c4b8984ba097c5344a399472291c1318a3a95cb1ecc5724b71848a096a3edc60d0fba1afc3ed4b579f4205ec7fa4b398ad615bc2b88da8924f2ce4494856d124d2ce62b9856912652cd6465806100ba159c2b988c711aa156c2e182968c0318043c241db8a461caa0e8c1db03a23f5249ac05d00c2156c06380c5126a17a2599c75d07712cb60f88b178e4a06da210c1750842019a57ec2f321b12be635f864c95ef018402e87250e32158a57ac6bf07fa2052572c6ab0f092af6063805f00b6007c8e88a938016036249fc757127d2a36309829c93a71c9438c855e92a31ccc3c246678c1a18aa331c6670e32198a3cfc5190f3d251e39b878a92831d4c4a049358eaa1912495c0c5017e05b411c864692270ab454644418d4e07c2167c441059e1f3a323c05d00b6191a433c75111cd1e9e3a7864580c2017428c855e8a87018402e805b1f8e3ea42a18fc4852f0a5c8a282970f4e1d2c3a8874d018a017c02e91070f5e1044322891312a2214a3d3c0c7018a1e9c3d485e88f4f031c06291310f4e1d2c2f5486582fe3e8a323c2c50c8e060c427c1771f39191e02e82c500b60eae7d181731f3d0b160c3818502f63fca14bc8650f5e2a4c2ca80c5055a031c2c485eb157a1594030805f00b62a341d5884f0c8e1bfc174892b10ce0a5c4e982c4925705b406280bf0471213e06280c70bd6017402d884e90cb2a4c06282ad018e16242f585950aca017402d8645151a0eac427c913128e24ac49a884f0a2208644324abd80be017402d8fb702f64072322c0c700c2017c32186e70c8e422c84386452119191e55e90c30c8e431255ec6490c96433a549c5a1152525461fe89508757031c030805f0e9a05bc33286670f5e0eaa549c2ad151a230c46582ad11ae031c062805f00ba10441fe88530bd615fc2db88c4951b031402f805d06de1d44541c3b506f2103a52ac33d1179274e110891090cb17d4432912a9283018402f86d10ccd0b1602f805b209a3ec41629060927f017c02e840506f20ee2156c74b055923b635782810f6e05c2473c05f00ba0dc41da48e580c2017c471c6130cc9219642c886490cf239447380c7018a017c02e816f0ea21d2c47188ed082217ac1fe886685bb0b743e18017053124f6392872904ad24de00c801f004a1af40de44d38f56134a491c96d07a2256a490c6d90c36197a48ec4c3123710a425649098eae07fa474c24f053122ce21b872a831f063c0b248b187ae0f3c58948af8b061ffc87148ad87b62722455c1e9251607b231dc5d70af6146431d8558914b05941dc48a3914221b4315489d8da2226e3a981fa91331ce43b448978a32224e3ae872a87db0fb424748898b2a0942443c60f0c55221639b876890ff07a40f38045014d21f630981f090f71d742ac487986ee048414d48758d6e184434248718d620284197486f888e1164013400f802a003a434c25f069a0c7a433c5c910a5218e1a0888e90c301f417542af8ea60aba42dc3f303fd214e81683992101213e0a29013030e3ea2426c59b226116162c287a69097437c3c6484780fa069a422c59703ed210e35a878c908301f42c58477091d20fe03e81a8906f1d640d748358af61b7a419c60f0c5920c619a88308a77133c29d43e58bae18220a3c02b07ca48440a3482783ae3f5a412c24d0479094e12982550e552086395825507e120762f580c10a19206e2fd85ea857303b4286423f857208fc1324819825205e240bc0df0646029a40ac73f0f19204e0748811840e032a407c0e90412032a190c321048e0c1a406c0230fee1af409c42d185a23eec160907a9017038c02087c285a30b4c15e82d11f712026458889e900f11bc01347ff80ba1ffa2abc57b0a32155a402c60f0c5d200e37887cb114d2006306861119c91ffe030855a8ffb196c12d408fa422023a3fdc04f004d1fde30e87f58eb61caa3f8c20b01fe)))) (q (q (ReplayFast.packedGroup 6 0x98c78e811f024e285c26d84b5004a10dc147915b19b6059c80b51df8a360be28ebd1d708b6477621484b2a3af475c8e791c6a3b7146477351d98d5a1f128ebcdf1239e47562d98d70a39f1ab48e6c1f1086e0be28e5c1df038d47260b18562a38f16e42d78d64957f16ec2d78abea387049c0df51c198be16bc63551bf8d4e076280bc145202d3c962e38f24a37b16e42d78d60a36b1aa41114af384c609845794ee78afe3b9a8d8c5c9211946be1e78a0ea35b46b42d985af1ae946b66fa85b91ad13e0e7c1814ea3571d6c8d4c61f0e55469e6ff85af1c3946962e585c71bbd2b3e8d18df50b6a2b3a8d1c5af0b762b0a8cfc4fb218546668cb85af0b720f6c4ee5197985616cc62c49ad87b626b28c9cb8d029d2c161ec8b049e6b0de479a80f907e1464663285af18e1463e18483f0a313316c2d78c6694cf462453385b518b146262d785bb14c935ae8c485af0b7235aa8c6ccd70b5e332a8c4cd770b6637da8c3d0ef0ed1375e2e58dd6a30b1c9c0a751818c3209ac14e517d8d4e21f28bdc61904de0a728bbc7590e5545d663785bb14dd45ce8b98aa30b722b3a8b9c5c10b7635d287dd0fb1856170453350fb8b7216ec52f4c4387a2310a845d0c30d5243ec84551718b6a30ea8b6cd970b6635427b7c6c11ede465440a515f9b3e16cc6ac515d8b9642328adc72d0ef20de43a8872a9cef39dc18450d5995a16bc6574aa9979616bc5e64aa7954e16bc2da8aa8954f364c2dd8aa6a117435484551598b66355a895c411029d422e845912b07a245466ce85af1b51451e1dd8caea27f0d64199512ba1aa44aa899cc3b225b16cc612512ba116449661e911f8b5e30ea846cf6f232a423288dc3bb199d44662d78e0ca2231aa43de510f8a2614446e9510d84321072884c6ab044543862df90e0a20b3b2c637508b8a0a422a881c5b10b7a358287fc5b10b7a30a2845d08b0d523fd2744c3c1193d39de30c8e7688433a2421050fd8b6216dc6f8508ba11643ee3bc87bca1c316c42db8ab8a1af16c42de8d6aa117422c86ac4ff218543161ed89b4a187136c258508d8d821cfc3c54f67854e3d9a845d04107a2421e2db85b11be942061e68b68a09b16f46b450418b6216dc62c501387b22c1a7fac5b10b7a16dc6af4ff38b6216dc6fb4fd78b62319258ac3d916293cd61bc83f11e6a071a7eac70f0e26197a7e2c71d0e4e197a16ec0e505b93eee2de8aa29f7317243c54fb78b7a30ba2e9c5d30d093ec62db8a789f530f445404fa3879e27aa7d0c3cf13e93e7e2dd8c3c9f3b1c9c8914f9b8eb60ed27cbc5b7159d3e562db8a669f2716dc70e4f8d8eba056c2ae4f8b86ba032a7c4c75908ee15627c3c75b02dd3e0e5c68d269f0317046a74f7f8b8230927bec5bd15353dee2de8a5e9eeb166c8a348b3886a22ca7b8c75102dd3dbe30886c10d093db68cb878c9ed3139c0654f678eb6349a727ce4f18792a567b38f69152a16e45544f698b7617046a64f678b7a16dc2df8a989ecb2ac42e08d569e7b3bcc79e8c469de70f447794f639b560ff46574f3987a23ce27b0c3bb19bd3cee15386649d273a4c1e88f3a9ebf3ccc5374a3b87a228ea7aec35904ee0cb27adc0e101493d5e1e88d409eab0eec6534f5185d614e41994f4d879a2d027a5c3d916013d2643781f09e8f10143ab81f89e871de41bc87f69e830eec79fc3d1196d3cf61dd8cb69e770f345ba4f3987762a0279bc3bb19a52c4e58983c3182d3cd61bc8403029d3cce1e68a4c9e631dd43aa872a9e5f087c82d4f2d823e009a510c3db14413cae1e78a249e5303242084969843e25a2793c3db14153c962e48dca9e3b117434b4f1991060d044434f1787b22c0a789c3cd171d37e63608df89e23226463f4f0d80320a32785c3c719cd3c261e98b6a9e0f0f3c51b4f018e5a1ec43c24eff8a3e009a77ec15b01613bee7618c6e9df30bdc4454ef78e860ff43c64ef5988e3bce1e38c069de30f1c6054eef844a032a776c2a70cc53bae0e181e89dcb10147724ee981d607a2773c74f0ab13b963ab821c9dc70adc3274edf86b20b8a735c2551cd53b763ad83b09db714840134ed98ce2226276bc7590cbd3b5639287190ab13b4e228887c9da309dc14e4ecf8d7e19c48b44ecd8766082c07f81c69d970f1c6064ec9878e3052763c6770de13b1627386e49d8716bc6314ec18c263aca75fc27703b13af64408ebb911a1bba75cc73f0d7e1e2a757ceaf1b793ade07683649d6b100c1d94eb38e9a197a757c6bf1b693aae35c86c11c453aa635c86c11b6d3a9e2e385c91b053a8e35c86c118f53a7e7ff872a9d3714843954e998b96376274bc0f707693a4e58483d918dd3a3e290815f0edd3a361dd8cc49d130f341e88b869d0f0f645854a3b87b228ea742c3d114351ef639687bc88431084640416982d206a2587cb0f07a23a061dd89169cff1eac1004e7d8d6e36ea209c611082539e635c8677172139de12381c09ce722143b4873b18ad39c60a185489cd7091c14e4e698d7245a2732c3bb19b5398e1e883bb19d139861e38a7a9cbf0cd445c878c9cb7117c14181c09c870f447214e5987b22c4272bc6bf1029395610180ca9c9f0f446d44e4788a20702324c649172138fe38c81f09c6b069424581a09c0b0f1c52e4d458902198a6a0c3c71825321660a83c7190927962b689e498a7) (q (ReplayFast.packedGroup 6 0x39ae7358308a11b47cc0a748c98b5e36723d3c1e70fe206923c9c7f10351191e02e805b034d025e356803924121a7417c8793013a025c00d80c50f4e04f411c8647119216c446247a78d5a017402d801d0d3a0be48f481e121191e4e38586ad0f4e1c743c991daa4131c2c902c4fb0f6947a60d081e3211b07c4393918e8f4f1ab417c908d013a1e9c8fb513b8b5e279a846c7250e52148c0e081c5224500e622a803890a323ec8fb410b824e44ec90381ea807300e48f48efb0072042c8468851233e4412901c6110d6e1a1a8ecc9b3078a305a846d1d9211948061ed89a4a3331b9432f4efb86e602e60998188807300e42ca80b90f8b06ec3c087c498af3bec63285c518ad3bee2e485c7189500e60788038893717a457b4039821600e424d8133024e466477d51fd87b626a2865d0cb135215c462650cb8af215b44d2449b836e147428d87250072126c08581d51d1209c414290f3222e02fc2864e89a33e465a480d1ef03fa081c0f348f98cfa19d463d40398072126e2f1810b0d4e45f474481f10e4a186430b81b70966047c0988133004e445c47c890711e6240447d88ff0dd2171c360849b21953c464428f10a33f16e42d78c289d13467c74451fba3e607f28fcc5191e6147de8f9802723eb07148c75193a236071488d919303860592085c455021547ce1bf8381004d3e0e11581ed01b6068a348c379080a1d5c7c1410b82160ab434881b7024e042c42891f187a20eec1e789caa11b1ab484681b68d23042c428869123b20eec8f251ef83ce07ac06e8238a3db16cc65351e58b7216bc64f51cf8d5a07c2772c3bb079a2caa17cc2f909952146397877906f210143ab814f06123b94129469187a2042c34891cf037606dc08f812710a2464c8f2810b070a0efc8efc2ad1435473e348810b23be3b948f3469187a2042c8e78690a3d709f40ea46918e5e1a447b091e98f5202e28f2c3d123ca042a8e7c10b239e0f441568f60a3cf0eec1c251e58e161ea47b0519386f210143ab9193077147863c081fea3bf1ca4356870b0f32476e73b814e9dcb1ca438d84051f051a463bc83791dca10143ab814f0d221caa8e7c4050e521c6c0fc814f0f0239da8e6c7290e36443620283b2a11b473c88684ca9da71ae44a347a78e5e1de41bf86190e55042e3d38ed308aa042c6b540f18a3203c2085c10b0d5a132c2d7809d0d5a25148ed47a788aa1e9a796c6110d821fb440a47a7a39a0f44769810b211a1e9c79691c70d72477c2e487410f1622e43e586f30b720d445dd51dfa35a35342dc8d5a9e5b16e46b347a782164234356870b099602743d387b5052e476a3d3c10b0d5a132c04e85c903e23cb44a187a71261476e79681f0a11b1de48468e89235947362d78ed2a387356c89c89dca363049c2cb81bea2bb1d6c15386130cc13a263538e88a21b078c760508d8d4e1ef2769ced307a237d47ce9003877633227cec7511edf16548a24f2d8e4a186430b8f2d036d3b4e22a83d102163b4c7b7439f8b960e7a7b7c5b3235a0eec1e78ca113be3db63a8859922893b4e3568e8989963b040f18e889d8307c47ce81d89d131ab45964d4d8a3215fc0dd4b8987a23d821f7c45522f9042e08584e5171217a410a83ee82170e0c0854cd98b5e367a42fc6ad1da51c2e39786ad044512d66c985b31a9900e639787790d5a00e2085c10b223a12d4248870b23b6217c25884e71d8235ac2d785b91ab646c46b1470ba33e12d4085870b0b7216bc42f8e8923592fb6356845b03e12e462e4856d17211c2e385883b07e63b145f6885f1ad52fb62d785b9223a3b042488f6f1ac6217e356845b23991c2e3bc91e0821712d48cf810a870b33242d98ca0821744743bc849102162f7c1c285b317790e165fa872f0d5a116c3c287b523b621f45ec915d17d9042e88e87790922477c8f091db02160e1442f870b1ede0eec1e78cd9138237662cc82a090bf09646b586ad08b60762385c3fd199232f42d985cb194242343854385821644748ed849110760fcc7628385079e3b0442f86b91ede37bc6ec8a150b96049c801483b8ea21e7e1bc8f828217042c3cf812710570eec1e789c08f3f12441dd8cc919c216cc65086ad08b61e7c43e8cbd22ba3362385ccd90d5a116c43e410b86f21d440858f8306f2447424883f31d8a3b0441d882b070e0f3c385870910be1ae47b6485f9ad6287422d883d8b32470a41dc883104621d40938839879e2852085c75106f23e0c1a8911d09220fcc7628ec10216107441d88391102437c43a8e2703031ae434287070f19042e08583510432079c0f681ad01120c7c40f885f05ee21d46f78e270306060450a91391bb1208e1a88823107a434418f82ed0112053c0f683f32219478639787b50f0a1ab41e891aca3bf1cbc6f98e310b6635cc356845b04461ed443e8e23211a172c8ed8ddca3af0ab467b511b86f210140fe511986f210140a750178b420a8278ec74f228912d625a8ed91dcf16dc2d78d989db343f46d24e198ea62e9a40ec779004e0dfc5d342f18c1a34d443582fb21be0bc44538eb9103a14fc76c44b5896a471c8ea8df0896b113c1e884b51c3244643d48f470b5e446a70cce2b0f523d1c73244b587a212d48ef85af1112383225acdf11c5a12d42da8aca896b0f448eb8e191c56477c6f8911d1dce376c2e581b717de) (ReplayFast.packedGroup 6 0x3e741cf46f3804247d21cfc7792222183c1cf8b9917ea2f7c5ec8bf117461ae428b8ef717ae22da1cfccd906a2356c5f286b90de63bdc1cf8cbc97cb33841dd8c7090cf219c00687910bea33445f24d5ba0063162433c791001a219c2d889e9079e30f2433cc59079e281a3c8c373017212d41b980b910ce1e425e6cbdf0b622f32433c83b10ce100c7904791801a0ab489e8779222248d40e184111a520bb43c88d5b0b623d8a6adccc907fa37da3c8cf310b6236146d585cb0f21336666e83bb18d9334682085b120052f968a38c3c97c70f144d447ed9d561fb471847919b4e36ac35c879097af0da43a4834694ab16dc66c48958d7e41e23c8d263232a1e42006c5af14aa225400685b91852359c3d783bb1ee2327a554c7af1f0d29561b9800d017212d24cac04b036122562d7800d112a265429e85b9233e12d41e791c2941711dc7764995855a00346b585b9238e356c5dd86b90e8217241a89284912b1dc489e800d055a35ac2d788950b722eea44ad1c7112a4a0245dcfa3187d1e2e1a9878a907b09640b8478b8cf21bc22c6c58d1e3918be7d08c48801b1dc43bc91110072003431785af1bf918be0068039055a49e4317913d0b5e00e47928be11bf6316c1a886b9231a0de493d462fa4f216bc7928be1141237ec6e582210d721d043c588b5117a0cfc19e8e6b079e316a006c7792222003445d89950b5e44f45f28c611c163744131860f0776334441d83f30b9a494445a883d10da10ec3174995932a16dc9228aa8932b16bc1a8913d0b6e29545eb92870e821d0c6258d83132a282a5ebd2451dcd29569228ea69417282c6e78cbb0d7220ec1f9879094171d042e6878b07e61ae441d8cce932b20f445a8263087621b440248bb801a1de488882ad24de49f489e85b70b5e46446cf8e0f04c6049c41e92730c1e10ec39492470c5d17d63a883378b424512006c779222249a4505800d0b5e2f92006c00d0b5e26545eb8be3044215bc3a086b90f1622ec19b85f4941749a43bc91110b5e282c9288a0d1df60f3c6304a0b8b5e0ab41a888951416373c4fb86b9250e08843a18cbb10760fcc3c88a550839282e156889506a216bc3a0928314164a1e35c92858f161bce45c87cb0de54a0e1b9928101723b9a940c37306a21ae493dc6890de522561a885af0b92373c35c86f3111a225419f833d24f549fe2e385c91ba149ee93582211cd60f3c62b4f6f8e9a3dba934c2ad24f646442d79268a4f70dcc2db85af0172367a735c351083a39ac93d527d8b5e384a93dcaf721a149e62d78e00a4ef16bc2db8bca801b171c0065273824e49c62cc81f6a4df16bc5f4526b8b8e17244fb5269879e284272fce5f24c549961e783bb079a25ca931c60f0d0d4986131831d24bb495441948218ef220848c752578e36451292ac33910e549462db85af1b35493e2db85af1b29447e2db911ea49b097c4b8518d87764632925c8630de949261dd89bea48f0d044115245889e46c2921c5df248311cc2ad4f2189de3c82905c0250a45282e62f83cf14152bde12c814c9287135c008470b8aba157c27485e8893716841c84097818617aa01cc9430936482c38587a9012e00e438587a9248224b457b524195ee24fc1e3890a9287126c905870b0f52025c2d8870b0f522bdc4a1893f078e243a91fc51f21e548f61e38cdca467091c0a6520d87b22c62798ccc9078a281a760c75303fd39ae1f982ed1a51214628f8f308fd71f4450b449ba41613ec905870b09361d843da469d87ba284224dc7eb0d3a126c62c8df506e644f431f8a0707ae2d7a24dc69d0fd6482c228920d0d5a126c04b894315ed1a763f585af2416483434e809712922bda34ec6ad08a207c430c86171cd6214224dcec103e207640e281c30c2e126c34e923318ae0a5a91dc4e5096148e613d81d4a46f147c3954af786e61ab457b81c524621a740f8829d089643ca91ac37322460532735c6ad1cd60dcc69483f1041a07140a6923384e243cc4338309082234a2918c12f245f0a1414d47eb87061faa916c5c91d711fae04b82ad0fd548ae6cd8351179548a606e804903d5489e42f84b48fd700e43f584b4a2571ae477b47eb8d5a489c3f581c308a207c473587272255489e90686ad012e11440f889130d3948961dd8cd4a44710440fe522186a21bc290ec45903a9486e202883a9aef36ac2de8d769ae716f46b947ed8d6e389a3f5c6ad08a23b023b8c74f0ee100ce3d780328d132234445888121be1e2c3c887070fd90606446888b1102437c34487eb030130962db85b9184930ae61e85bd1855355e2dc8d56a43316f46ba4097812e482e01c84b4a3ef184c7fa508b8c2607527fac4771dad352e3ad8d4a9cef1a9c5464d4b88ee199225acff5096903760f381eb01ba029a25ac4b50b7216bc6a54af7a416448c14e47f58e5e184c3fa479984fa076234ec6190c2e47da04bc6ad08a21a74385908b012e483473b81f10e4e18640a791f70f322bda90ac44b0381484e1e383d915fd484688e8558a41b1ab400c809d08be0be224dc1c50386186430b9117093647da845c0970e161ed4228908aa4171c9c30c918ea41337d42898da8a3d30f344c4499fa3e2267a845c6ad1d8200e40e190f9038a1ab439787792116132c04e81f103b21c94393871915ee14ca04bc451012d476e02d805d0351))) (q (q (ReplayFast.packedGroup 6 0x31120c0c689001a1de439981810d661e143d685a50b62435c2de8d671776359433b88038d720d4440145a58302457c2d285010ba7366c2d98d548b4b354c2d98d988a0319dc44288a70f962284440860f1cf21ae437886850b4a48aa0c0c1810a0216c42e987d110792f567c381708ba716c42e983c7199e453c79345d38cee16c42e98be90d7222145ea8e688ba719dc2d88351078e174c8a78bef1e31174e66a87370ba53b6635c867722d222145eac3f31142447c0a7483d87b62832280c501001a06042d88ec3078e243c01c45d38cee20f444541818302470c659914f07b627ba0c0c60f238e06045e58bd117aa19dc73c86b9110a16942e941818302453c8ea867706a23b645f7c6b91007200c44241818ec206045f78cb4830319dc1a891c3195a32e40c086b90de147561ed89f0a38f14045fa51c38ec22fba264c4c903d114060068405094e14028d7c3c7196913262648784a3571acc3c24ebb90da3aea8d0c4ff0019465e282800ca3230f3c62351899d022412344d159209a01ac006431fa4aa0c7a0c0c6b90d1216940c0515989f200328a3c74d109917b627885eca2831ec42cfc59f226144163a8884d8f622132826d04d0b624562826d04d1b393d56761803900193cde8d08d349d87101c0e181fc9c17166c1c845138a26145c6c74501a29e464a15dc5db019500e628084f10195003605c8039057600347058e1c9aeb091c8a042bb857602e401c8d751ea9393e1e891889aeb0de41b98dca857702e40068039234d02e615d80b906f200345c480b906f20dcc00682bb220931ae2d88cc8908b049c42242bb98d60aec05c837906e616bc7784c6b87a20aee00682bb01720de42d78f36857702e41b9800d1d8502e615d80b8973b0f3c50d4b358eb21cac3cfc61d173902e60068f550f3e37d405c85b31aea0f3c9228a1a914b1bcc0a781fd171a070c45247eb8c3e0a94332479f8f3e0aee1e880b981723d5415d914707b646444d44369a356009a05cc0b905773d5415d8c6b228e0f6c3f542bb85763d548208c3c85770da48a382bb1eaa1bcc3bc91c302e21f4412c91af07b2465c59a883310d6437c17b8f2d0b62471a59ad1af0aca1ccc33691c70aee2cd47278a14a38f1ccc4948da31c9f393c7c351c386d2451c7aa87d11b2615dc50351af97ca36142b889e8a32f2d1c2bb897e86d3451c15d87371eaa05c40c487d104b2465c44583690cda0f6c1e388cb142a25fc4e08f6307f5467e1ed8a06a32f0f6c4cb5191a48a465a15dc2bb1eaa003405c8c710d2244128c6c449036d0aee7aa82bb0f21451e7aa800d228e31ba8aac741028a1f5c2a4c85d0a91451e05c879ea23f0bb4440926286d3097c1b44f558b5e3d527f9c07d05cd3d567aa83d11fe53d567f98f55223e467c1ed9245134d447e7aa911ea00747c48ec4ff38b5e1e7c0068f5518c60f3c507924523593e8e8d78c629eab02e42db8f549f431cec39e8cba9f2710ec8d84f8784d209e40134f638eb60a9c30e84710cc92f5e1e38bd69ec30f1c58f4f558f3e2fd48a785af1e7f0f6c4f34f31878e2c6a78cc3db14213b661ed89f49d570f446244e6b9f2636c2732c75d22a91e7e00690870f3d393e28f861d22ed232628f87f68f3f00348a842bb857600e4464879f1c17382c707c3d118cd382e1b980390fa2376e1ed8a1291931e7c01c82bb0b6e23226e5c3c717bf0f446074ba387a230fa464c3c70d2232c23cfc2bb001a00e46d88039001a3e4a15dc2bb0f3e372c3a4c3d120810aee46482bb0eaa1d245ef8bf117452f7e1e38dca8e931e7c6e588c917be43f469482ed0e6616c425a87491be62bdc6e74bdf880a2f7a6e8c61d004d373e33b925d21a11e7e4648dcb05761d546e783c70f3e32ba6e7c405078e32ba6e5c8c9001a421c6d44dab9ec231ba6b5c3d11de123262db88c89ab701f42474ce18f561b4444e80290e0933667aa8c34997b3cdc6314c078bbe07ea464c2bb001a232465e8cd90eaa1e7c6034cd9880a301e1e38f3f180d334678c9262997b232415d875517e20dcc5fac3c707b61f444dd48c9801a23225f8c4050f3d2fbe3e888288e931eac8da45298cda19ec5b743698cf6222a15dc52917de003472782bb07a21a44006852917de393c76582bb801a38ac5f98ddf18de098c15d869119bd0aee1b4874905752fbe2db800d0a5223243488ef297b30f445ca488b8ed243bc419452986e61f44445852917b2464c5efc5b117bd2f962bb856913f12f7e1e38cc897b314a4006908697af0f6c4df488b8b6e14a2425c3db0b6226fa294c3730fa2464c006852910530f1c1e289f28a5332dc1cfc3db137500360068039073e37b42948cd70b6220a46d0483b9096222a414c39f001a00e41bc80b918ce1d441e791450b32284a294c39f001a00e4294913d078a284a294c3bb18cd0e7e006839f1be24754006839f21fa369423d800d073e2fbc2948c6b0ef2444471488291c5a43f46d283511be2098c6ed87410b960eec66d883b07e61e3c45a88bd067e0cf418f841d01120f3c10c8a17175f049c0f64829801a0e7c2948c6b24363992294c37301720e7c0068ed8873f1dc41cf43878cf20d4c5d788328577183c28882bb10d620a44028529070d1e467f98daa873f0e7c3c888679f3a12d23c8c00d0f220e7c8f39196873f00343c882ad10ce) (ReplayFast.packedGroup 6 0x58a8ecc20d0399153e010854ea3ab10a401351d1a3a2000a8e3c4350959470e0db91b58e5206228d0c3b50762465e1088164a3271cbc449872f1e2648fa896c05d004d3c9e6418f26a23f04940d350d78a4603f40c450c58e4e1c644e987d103121564109811d02c53ed611e8e649a8f3ed46004cff9a8e0fd467f50798c2a1a9c0fa82471e21224e1b8889292030f641ed898a832f364c08f81c50212079c0cb89009eab43cc77a8f54a0eb0ec426083b4a09f1d6c772872a9e2f0bdc3434a5587a23c5a3c8ca550f213f5e1da81030e553ed672882f31a8d3d5608e81889e271d7474d4ae987a22ba2788c30703e93c1e08e80269deb0dd41bb80269d4f11347534ee586f63b921d7c05f13cd012602483ae9de7084c0d445538aa615343954eef82a6068a772c37d004d2c161e88b049d4f04cc76c4dd38b92374a643cea7190d3b6643c829b06ea009a764c5b70b7235620f0c1e101fe068249dc94b128a171449d4b15962a0f447894e798eba14841be872a9b271af4013811f03ed362e0f681eb044a0732599cd030bd2178c1098b329b03056c1b74d7f824a05e26a6c72907612e7e5cf83d1218932361fc83fd1919105e20a8417209d35061fc83e093b30fd44ec4c879b0a172c6c94c81a4d6281c2e589f898bf28442e28a0498871d7c39548979dea225c8f44971912e0f644b84c37986e0f0c1e28988986f272c1eb8b2a905320a465b497387b60f1c1ec897298630f6c4e64bfb96a20f346234bf587fa0fe464c476f82c21dba168c2d105ae0b4c1618fb495ff499457f83c512e12f6e07d80fd0e552f6606180c904712f261158eee962b2c546434ba7a1d207a2589cfc901023fba4ffc3f91cad279e02e80c5081e0dba4cfc22f0196025445549938bb205842b1493f8e72379a458c8a51dca2c4a452c3d12425228e86b915e904320842b4857713ed201640285690aee27fa411c57113e120864f385711b05207640e85690aee264a40ecbc90ae22642402cd8b0ae227ba379c729037517b63f881a28993448469444c597a62f6c2b5899a815302a426284c90e520de477981f7024e17b2252c55f094a1562264d19709920f4426246458fe2079a264cef3098a310c0548805103a456429991590c1e132436f81bf104610ec33b88a31ce5132630786f30e621de40938131099214643ae81bb0c8a10ec5d38821112b19b433b8c7a8993456441186771ce622844368887087606ec38d88a507e639a4264482398c216cc61948218c5643bc788481d8e6200343bc87ad127e3d548d54805898a310c6a084c5188602a4398800d0ef2456435987850f5a22c476c8ec88bdb310c2d3c76107b6267a262c00d0a0a13122c8cfd71e0d14ce61885b318bd132663285b3186d13167798591188602a4398800d0ef2131426483790de617b441a85190eba206c09881bb104219141ce881d0c4a070c29986e104a600e425985a717f632047268e511c8a098c44a45a79cf2169c78345ed898a17b46bf80a909920de42f684c518863bcc78385a717b206fc21d880506822fd42d98bc5104636025eccc43098a17b40548f07024e3f5a2f6c0a9248a02a477987c7001a02a42c884c91de635340e181e30bda2f641284d4d86f21bcc0fe83f108062e340b28d4c97b3146c29782f88bdb1e042f68bd89a9b0ed438d82508f7f089c0ef9222899302a46218ef3098a132489c9002899313243df87f12006049c0d247bf8f7e079a264c00d045a400a262cef3001a1ec4755800d0f623bcc8a5800d0ef23c0435980a9099213146a644c9801a02a43d887791e023bcc35987310b2213245ec81c30bd93f5e1e78f3f941e16cc4f14f278e7e3792783cc630b6630d277ac89713653bce054858f00193bc606084109aff38342d98d7e8b4f169c13185b317cd2e7e7838c86899300343bc9223044e13222c8d1970b211efe09390028b2316443bc800d01521cc43d687850d661efc5cf8729098a06ea5cfc00d1d86053c5cf803897b32f640ef86088f7f1de400680a90e621eb43c286b30b22310c3df4eab8e3a44c273cd06b20ea1a0c83c47bf880e10143bc800d0e621eb43c28039098a1efc8c44591801a02a431d8c430b22164c8c990028b4f2f141318c3489ef13dc2d34c439df602a25facbe7104638425ecc4c5037d2e7e00e83088d1316c42de8c9e81532e7c054837906e62f643444b9f8d1202a41b983791de527761e88b9281531a240548b9f13ba45645f8c3d121fd27764ee800c97df0f6c4c749dd8f661ccc8da85bd0b620f6c3e889dc97d311dc2c1848e973f02a43448be90d122e7c8d083d122592fa60068bf517d2453c3d98733236a16cc1ed89da97d3453c79f4bd98b6235aa5cfc3d1187517461e38ba08303174444e40a98d12060405485a507a214062d88c60815302a434481810a022fa45ec83d10cee2e7c734841517dd2f661e8867706a22fbc7eb45019886140475540a983021a2405483d10d223b22054c1810d1202a45ec4be98b62483a054c0a9078e0f443488c1281531d842d880a906a20f442d88677001a1eb45f485d71e8e3bc25f4cc4b0e761da445387cb0de21adc62e875317e23bc25eccc4317b219dc1a883d1001a1eb43b08be90bae3d1c77a4be98ec230e439d8769114e1f2c37886b718821d4c5f88ef4907b1d6c33045a587a2)) (q (ReplayFast.packedGroup 6 0x24ac463402d80ba016c0d3802d118e15e40c2402d80ba016c0d3806100be15b40c288d71266150c860908920763fdc324802c83bf192c0ef853f0b6e24ba0efc0c7018a17ac29f801b0026192c09f813d118a17242a1829721c2017481d805f211205b402d81a905820e640ef81e520923fb407ac0cf005603d2462c8f712760a5c462464b92760a5c47e893b052e031c06285eb0a7e02fc02e805b0a86192c48188d5024e23fa481c56f02f640ea325c3d10a860a5c29f805d120a15b481d890311b2049c32549038a7e073c11d8f2e91ff08dc0d448fd91fe24e2462c3d1127114f629e874b0e9e24ec14b453d8a7e14f447e856d118a23fe1e888f6918b23fc11d853f0a7a23f42bc85730aca006c00991db026e24d446248ff8a7a23f438d88ff0a7e15e42b68565124e190446348ff8a7e14f447e85790ae61d741e3890b2272230a47ec9050a7e14f42b2805d00b623f411d8907127215bc0d488d491fb14f438d89110aca14fc870856f0c82235229ec8fd11fe0a5c48289030a79252648c853e8a7b23fc14b88fd0a7e14f448cc5b7125914f647e88ff123214f42cb88fd11fe0a5c48283cf11a914f6063853d018a17ac14b853f0e3602fc2db892d0b76238432088d5047247a248cc8fd11fe0a5c48848ff91fa14fc47f89110e961d443a7890d077623da488c9051272241e3ae8e8091ff23f429f853d11fe241448889038eae3a0247fc53f0b921d2c3a889070776246247ec3d111fa14fc57c875d0eae252447b48fd8e3214fc02f805d07a20f1c478875b0eae0dbc47f890707e62024767866d120623f435381f109f6115461243c187820f54461464b82f62302324c64b0c9125262e48906927714fc49d85c90b8e24c2499c8d70b92231a494c455088124464aa85c91271243648685c9123123ee1cb83952039237e09f81a68fff1d744734541818a017c02e8371029a0dbc1da8757081d14fe29f89490a821ffa465c7dd21de22622a0c53f12920f1c29f89491222232c2a0805d00b606848a7823a919714fc4a483d111f6049409688df0b7e24a23ffc3db119515061e888fa8a7f150402f805d12960a5c2e187ff1266018480c853f2036168494488ca8a83244c48882970b861ffc499894b00c2017c2a28541028a44b4842494b9296244c488494b8732252a3ffc5890ffd252e14b85c3018a018402e92891196244c1568911129640a42d080b11266104429f83fd205540a64898911055a0314030805d072a1044814528992260f1448851d78e621cac296829aa2f71d6c8f98727077145063ad88e6a25b168446546398d4a18e288ec45510f9438629e8927125a159c4a44f858cb608f275fd14d05191f6e39f87da86ab08641aa4537814214da553d0e1154d396e3588e5a9cff1abc75f46c78d5a1b1a705c6af22f5063e07b818e98271d448a0403b8eee3e1401d911d00052036012880c94fb1d747eb83b5190644b24e3c35904e60baa100c2011c164a2248ac27302e1167e2c383e4857707c48c0886e8403271c2cf8cf707a20f641008c13164e167427089c70576141448a87530dc5245603e8507035206ac2348119094e326c2ee816a8b3f1eb42cf4201871e271c15d87ad07b22c9c2ce807d02d206a42ee8211040117ee1bb81888b3f1d2c2cf42bba3ae0aec2fd8c9b040e1eb40fd891507b6271c118926c8bf717ec67b83db138e08b4454ca7d0b6a333a2fdc5fb05761eb4898480184b218c215dc9150e9633dc40088a919ea0f6c4e3822904624a3415d8e7ea50f164c0fb48a98e361cd43aa874b19ee1d4c676867111522284436871d07b20f445938c1302e2096413d8d3519c920061f9874b19ee1d4c67687550e6a1c3c38d82190f5a1dd43c288010a0a33d2400c671100222a61ed8769138e159494383d103ee04b460948018ce22284454886d067a4a3c5d486af0d6233944008ca50c5610ec21e86c919654a3e1a8841ca51b1b54065528b84e60532944c3db19ed4a1e6598569198147ae03e815b0b16069a472c37d06f61d6c47286131ec621bc8f58ee490132024442528581861b92941c0c90dc94a060af89d2a4fb0d74171527b8eb60a9c93cc15f076949be7728f12a4d7054c1da526982b63e34394876aa13b0b6c1da40db81b6029a587c3af161d3b2e30b844d03e1105e20b909d083641425c4cb891d95400e2d39002a4cb1d742af525da366000a92ac40f076149461b782d9053a491e3938719076548fe1518256a46f161c4e94f278e6e3c9a91ac6590e5526de1fc89b6a457085420751f38eb619920cbd1f3032d3a9e2308ea6832f1af40cb8026a34b1b2c1874df5840607326e9d1a51ba637d290dc6191d91486601381c523f5484e28f8438a41f0de47324c838eba48da4b8c1c50177045c05d493f990624fa44bc89707a225c27aac2851ea93d367a68c34a3eb420463151f1850e43fe1228e64a11f0dc43fb431b85e60c6a148d0ff2265028e05e8291014541be226851b036d3a6e3ac8e9aa0d70f0c5d54d57a0d6355c6d4506b8b6e4862764c6a70539002600483069aef3b246bb4fe1839a07a27eec21503f93f667ec908f1fc20c5c8374fd99fb20c4c18c8fdc9fb33f6418a906aa3d3088482d4aef841605921afd1b906bd0a461488aef062a02da5abc247061906165ab818502e63e9a8f3c20b01fe) (ReplayFast.packedGroup 6 0x1da445387cb21b502e61888681017116a67428a130c1e174450c8677110e21ac17d882d05ee229c2f985650ed20f64384873d12fe27041f389d5080a3d9a1f3c2f307ce1a2c2d48a068be73a1450985d1143219dc443886b05ee20b4307868114fa2754179868b13f2258c80c89e91ba206fc50381330b5217cc4d450198b62281a6e8cff9089e277a53ec31101733a1450980b912c627e62da8a0690b729f481486b1132e1a8c50b87810ba228647428a130ea615946e889a9055a286c33b89f904b213340a68171138227541b3873d05e61da4450882f11020f8442d92629ba3159481486b1132e3a14509826313f2477a42dc6b510b529f68348a1b203641a450d83d912fe40a43588e850ea61dd429f8dd1054e13341b88a7d076a0ec413c8211020205926e8d069203127e61ec897f1d0a284c2e88a190cee40a43518a170ea61dd429f888b0e7a1cec4e089f9203629f61538783099a0dc48a6826904f20ed407b8dd114f941a63c087532261419e13c8170a0533fe44ef501d8242062280dc3d113513e0e02280aa8ba30abc44e82150da214fc7c1897f20360a9c33184e90ba1406e156901994360f1c4e04f83855a3e0a742c2ad14363a147fdc3d912fd3fe62d98a069fef0dd40b84fdd8d5e0a045464e858c2614fc74289a924723f7431f4e85855a3a127eec459088e3bd27e6c2771f4f1abc14e4f8387b2286a797d26f004d3b4692586309d8f1d542f081f89d7b083c7ee4e818ea61b5c3304e378b1e118a00ec025003a005c846478f8a321d740ad855e8a931d042a4878e81b700f406d4e35808e1eea6f2d1d10852000a34cc5190d31353641a857b009a06ea63ec4ed0dc9301635681d897df25b41e3895c978f23dc51b4bc58d4207c2211cde5145615ac6dc42cf8e363532029c7590fd6252c01340318062108c25d82cf019e014a166c6e10dc613b40fc42b7856e0b4c16682c320cd0ade5e282b7058e41ea5e2d071057a41a25e1c2a705c51f4e3d887d296ff3f347fc81d31ff52dde5bb8bc316f62e2c3358b8096ef2f145bf8b790ce22dda5bfc66d0cee2dfa5e2c6750cf619f471b4bc3978639043398e38978719bc33c8e48978305dc0c3818b1f4d2efe272891a977b094c183484f820605aa1f1c36d07c5060e0c18219058a213a5dcc6350b352ede020828d050e1abc0f84ba18d4a3c025c9c21321f126be4d7832304ad0936126829895df47bc10281e681ff03fc57740e381c608e2587c4e3085e004257cc2a710790b0635082c095d703dc0b349dd878e0f44602498f82b606a2477c12d02f110b623a84c0877f0efc5e2842d13b9174628480ca8b37013c14743bf885a2e4c2e8816f220e1d445d0859b176e16641df898e8b37174488385b70b362ef22e8c7b1177a1ebc5e185b7176e1654150914517821c6c33581bb08aa2efa216c8ef0ba22f145418bbf085a1ebc3d88bc3177a19ac5e082a10b2a16dc5db442d8ba22f141568bc7085a2e840b791070e9e15945dc806b0b4216545de898f176e17242889154950709ec0b8871d0e4e05bc4f3c7810539174621685d0926b3bd40138119031123be575842d07862e82216c42d178a1d440a08bc3099a23bc57589350ce62f02477c42d178a1d44266914d009605045e1837111de18fc5df866b17823d8c1538f8702020ed2216c9e706e218fc5df8677178610b45f749e795d619d433d867d17822efc5e18e77126b1d6c57589e7178605045e2893517dd279e3ad837111de19f433c8bc5177e09c40b787810ef621f43fa914d01fa21ba4a5c61d08f2199249ac6750cfa2f0449a8bc292770dc449cd0ff1f6924d63ad837111de19ec5df86a722fa39dc22390f302a604641d98e350f4233848f1492f825a165c0de442d8f9a2f141b888ef085a2efc3368bc10eb60a9c7b1807d076a0b9c0a98f86885b1a9c13d918121ee0a7414d842d009a0464013492b8266453240ec4e50959131640e84c4924f04947c149198e66423a488c6bf1a6a218c76349078c361982178c67105e1240e35e81ba91ff0fcc14983b085fb205417e88b891fb09ec26648f79cae485c69a48f58cb6123a342cebd0d09231688992108c97013c8ea464980ba47ec07f80268bd733c41dd8c7c8adf1aa435883608a87093c121453d85b645ba1e0c6a50c2a3b42160c615052906163668704827b150c160802d078204f429e805f00ba0eec0c289168a870f441604185876a1ca40c243cb8d9a0a521e0c02d058214fc1e88918805b04f424d802c85830b04478813d005a0f1c24d8904858314f402f805d076a1ca409e81df11ea06162cb818483bf16dc29f418580ba016c0d48641047504f6016813d1182061447883db122624120c2c02d027a23041e582ad120904f609e83c1030a0efc15688d4830b0ab448b413d879e0f4448988d4805b00b429e805f00ba0f4409e83c7076a23c209ec05f078e23c41bc89e6818f186c31c402d805a031c49c81850036004c2ca85a1027906160638939005a24ac2d088c6818f031c016853d030a14fc14b85c90b6e16544974185920a06141df8916830b031402f805d15060dba063c0c70a7a061402f805d23122c3c1bc83b4830b168401640c78a8614fa016c0c7018a17ac29f805d00b6077c0d3802d058206142a1c8d512660a5a0c2c56f03090b0602e805b034e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d4c1e88c4b07b627dc8a7823100ee2ad41ea85bf1b050f562c9812d035501c61f3873b0e721cf439b8735128a37dc6ea8cd51c12142c63283d51422056c2c383d316d60a9c8758f8d0abe39941b785d508f23b940388af90352204c17043d58e6e142c1ea8c648a171cdc28587391c121cf466a873b1baa251439a8f1902b6161c37582a7055213346e6851f08f2157a6e6caf9121d2ce630e84790cbd2be60258041034d243e01381191d7d142e39b873d19aa1ce4704861315f2142a375c3711cc9142e39b83d916d50f9e39b83e71bee1cdc2858c651e121cdc2858c650e72382439e8cd5054e1cec6ea890f00ae1baa487c7370e72382439d84771ba91bae73283d514211a7623b88e28a171cdc39c8e090dd6384c369873d19aa1cec6ea89450e6a2ce45b5869d0a16243a59cc371054e0ec41da894b02be13047c3927c8dd71cf439b8cd506e21ccc39c8e090e7637544a287350dd61ddc36c861b19063c4c6e68b3916d60a9c7c383b1076a05348dc84c09b9b0dc40ad8587121e399411882a9034a04a40134b398e6e1a72375c737128a1cec6ea873d19aa1ce470486eb250a3c64487c37102b6161c73286c50cb6125c2ad43e796720f9c4878d030e7a332439d8dc907a231641b883db0d8a02e26c2c27f0f45243e39d8b3907ce372423b873d19923bf48cf43e78e7a0f9c4878fa10bae129c23b85830ab6084487143e787ce175c253873508ee160c2ad887b074e1c9433243e78e7624c41f3840921c533361b8891487cf1cf439d8cbb0e6a0f441ec8c4b07ce2d4a59cc73b0e721cf46668def1b9a22be25384090bae22ba53ec5e10edd15d659c85750aee15e46c24a0780be3da218cca0714f90c4e18c8fe31fb60c4c7ef45759672377c59c85751b1d49be2e28de8a4db37342e48dee97cb37cc93f8e1293cb279450d89f30ace280a4f2c9e517ca27a24f2c57313c9484638d872907652f0602f921090cb2f0443246df8b021b7a931c6af0381498638d863ca4971a84182886f0941124621d84910a6d200621d8800a46b079c3f8807d0341191632281a0a2a31a9418181f49f2f09fc09a829a9b533e5c2df85bb1b51421e8439150a3971e0416484ca8013080c00487a101f2472a836c7270e320ec242ac6b70c2221524ecc6af04ee2a324dbc9b707fa276218cc31921220c5c838431986320c5483652198dfe0d8a90bc6e10dce139c0fa409d813a4862261c4c3240d484612287faa3ff093c11e51fb8c2a07028f4c0ed24d9477e32a865d0e55476e3299234a3a3094c18746938c361a4c33042d780be0e94395839d02061af4291408580b60212066c2d700b2033403747fb873a1fea8d4c21302c9462612282db0479461e0ab83b2a2ef0d7407382eaa02305c48a68faf809604e2721c3db143d34ee8bb83cf07b630d263cce4318f12b5e56b85b51c0134ce2bb85791b4133fe35583591ff520fe2c5883e99e734ec1fa8cf2992b33ac1fa8d3299270ff41fc8c92949f0ff41fc8c9493b327644db4233949e08ca4dbc9b7139921964328faf02f64042432c18d10c92fd65fa8cfe949f2dc417541139dca1daa088c161021f1d742ae410d822604345298111149d0436086810f1729044e4c8895902262632763c7ab1d8d45de4f183d1134100462758010a2ab1cbc3998245051900467c2865b004a0042896c3d11615051e0678146a227013409f510787a22c32483c153034d23ee365890690a723ec4294d1b87e208340a74d178452182265cc5b70b7629021d5ccb907ea345a162cd1b07ea331a0c1c2c503060eaa87fc5bf0b82354278bc6130da21d4c78b865ea1f314648bb50e188fa07c2602c45118092dfe22a908a83a307445bf50c188aa03c2847c58f0e1942363b088969e2f11f48be485586360bcc78b881e884b0a9c17440578e3a015a043c425099e12ec043885523fe0162844c2a70cca1c9c1d8508584e635fa58bc11b02aa16040d346c788b62c5c363507b8eea1d4c8d45069a30e221a7cbcf97156140a62dd85b715552a1e81485b50b622a1a814ca890b7e342a034c77500d12a2e5458d1d0b762a22545c5b50b5e2a2a80dc889089e146c17c4df18662029606f80a484df186413786c6957f2afc56585b51be13fee139832c9ff305343d0804b0d15399e2c587009cbb397420d8e669eef27cc2db8a1a9e770f6c1e889aa8e271c4c38784771e753a163978733112a31cc3388c749ba3020c0d34beb88e6157a579cb0918ce097c5cc425d95e62fac12e8b6c8803131c2004c8188fa3dda62fc3c714fd134e2ef84d297fb17544574a7d9b4615e44f64a078ae615dc50a49fb8ae615dc50c49f98aee27ea4efc3cd18ed27566408c5f1439216e3ad83b8905b1a9430d82948d170c0c182828a8be70d5c19940b98172477a2e8c40902c902e642d87530eea14fc05c8a170c361b5c14a809307a226a439983c713820dc439584350e6613348a6804b048e16a65ed80268a4f1cc41d883b504223f5c40d81648173406c05c8997078e27041b889151ff50f9e1b88bfc817316a47428a130c1e174450c867710b602e44ea82f30a4e17cc384873d13820f9c435862d04b2098c26689a887cf20b417b83e68a4f10ec34085650a4e27a40dd81bf140e3fe428d85b513be258c17c8133011249844d445f39d0a284c2e88a190cee) (q (ReplayFast.packedGroup 6 0x4b4c0658b5323494b9612282db0912462496c829925c71d6c96f52e19fae06f296fc37107654b7648c8d909db706bc28f8eda947b28f41e183d9150128f651e83c714994b6e02082db24a54b66020828d0c262eda48cc43512313a1e3928e86a5af1d9c7b252d5840e08da969c75b048a2f7432f828d0c3a3642968caaf0b823552967c2a10bea019a966c3d912ad4b2e5c5835115f54b268a68298a58f03f408c87f505194b160c880f717660592961c41b21594b061b8875b17ba184c26b85a8a57f14bc7ff48758f5a326c7dc8608897321b44408887097221d295ed15109ce18e295dc3d116154ae61e88c689f771a943118301052938a613981789c3f1fb471448238ad2208a6ebcc710b96313256ecdd71c3d292656e8a4d0cda292256ec66f0cf62b722d4c05b007e16a27b2cf650b7e3eea5fccbf717fe300447b8bf8995732ac95c89cb0ad226f295cc56b0aee3312655c9bb195615c465b52b7840e478c20583710eae0ed2728c72b031203f43fd4e499c9239420c2c7ab03094ad6394851b0a3a3e1c328431f869a097c18f52b38e3a1c9c330523f8602188c91f52b18602095a957c2a305cd4ab62cb87c6a51315940d24fb58b16056c0d2898f251201f4010852101f606bc7da52ab88a2100236fc5190dbe16043c78fd7084e06ea41fc15b107d4aa636b8092807709dc1ac91bf00760cca088c5d902214a7e3938725253b057c08448df8026006c02d88dea513056c0d2898f007e04fa7a4ce0b1e9115862b091c70abd3ea67d48a5ca433099c13a8026a3a3074c04751b78a3206ea7a5c3db13452e765ce8c6e9d0f04243cf43e387ea0f8a40ad0df10293366393837d1e9132561e88e869247248c64a83db14dd32561e7892293bf277c5bd4c2d985a261c1e78b10985b0f341eb89b095970f447a549dd87a230b2110c9dd19b1086e1108acb0436285a10fca19043e25aa585c3db136126ae4d58b0b079e26024d5c3d7079a26aa649cc931929460e79d8a25079e31da87cc71d0e461ca48e84105820a072a663c73d0e6e331a70acdd31c293f5e08d812b004d3ee607592888c9f1cfc3274f27a0964a7a0d7c759035d3a063a08fb89aeb1cc487c40a98c4e02a24a0c941055d35362cb929c87ab17bc1ea4945826a25123e0c7ab0f812ce63ac8b389a7f0c946ba4bb981da4862051d1b701452e863ce8c7c9297186c740493f8eee2e823f9c24b17711e3e2c0878e8e231d644a543cb8d3e0f2a341c57d0e21176e3c38f2689a71d8449f44a18f5a176a200c6a109410d563aa84d2841714646a640b78416460a01dc0e10801000638f87170cbe120c33087750ef245fc3bb84fb0962000c69f850508ee178c0a4925d016a1194000803b0fe602dc3418481022a0d540594e198eea3862670c37d1fad2cce34f8f1089db13b459941e181f207824a0c94119c1040600a810091271ccc449493f8e6e24fa4c9c75d13254a9e4b98c369ebb1abc7ae4cbd9ad632f28a1c04b2285348e38d8d22a54b04c408f879e8a6b14d40b44969913a12641574221844225a2951c12d0dbd470609385970e190d261a486f48a6714cc8e052a18d56455a94fd28d00191fe63d787f89ce3143c7389210a53b04ac94dc4570379213e3098c7d0cbd11ae427846b03ed4a6622281baa52f049c0d552958b261902766c75722360de42028ecc8a6713e4299529384ee3012948c4770eb214642ac528d8d62088a944c4e1102149f623b87592332138476b47038e621c0a920c4890345321664283bb07a233ea724d2411c921b0472652418d721afc7224e519c96394c35b8e50a45f1d642af43df84220e9c1ef4d91926a04a48a6464f8c221b0432745d18eae0ec42e883b4940b36442bb8a049d771ae475d8886a43b1b9c0ca51ff90761bba8fdc0c30dce1b943bb91daa3e3157c07b84a4a33f0c1412b5193a3fe0ed28b3c20d08213aae7558170a27f1a84394851b0a3a43cc8fd852f053543ae06d81a0a0b30dc48c9504b8d46088a7f1c12503553f7e35091fa9fb7056c8b38af91dca47c27d0d14d099a04a40d848438c161c1c42182948dfb0fe42e645518aa203fa37cc6fd0df21e127c6c72706fa0dec437844090f71ebc1ac8704857f18343a282be8bb71d4c2ed86dd03f5201e087887b02be201a0f9c017004204e206ac1f301a93da6097811d0f3d3d6e20581f89e33012c02381ea9e270bcc9014eff81fa3bfa784c5d524812c5e09681f70e52146c28e8f8705351a1e343883107c10da61b8891906d1093e237875d0a321cc422b847f1dca01fc58b8e65049e009a75ac6950502498a709c2811db137ee07c81c6808b01147ad4dab8f661e620d7c58b035d2e265c48daa923b07d419884e7123937e634f86a506c537de6e98e329b9b00941834dc980420054145431f863e18b2314d04b0c5241626c2c69503a9356e2c58d5a9b0738046fc8dfa997704bc6c24c4b8d5609d489f47c18d9a07fa3ccc7770f810aee15d91810d2a21bc3cc4b5382ae0de475a4ab59dea0a6a508c1d50e4e0a6a4fbc43d0c552516394922e926311740db450b8c2648721f3c37102520a6a05cc37102e21dac13f815f004d01c61ea80710e7a332439c8def0e7637241ec8b5f054e0f441ed8c590dd602e21eac3d900e20f9c1c7873b0e7a32ec39a87ad03f6177449885db0196) (ReplayFast.packedGroup 6 0x276009809c8ff7004c3fd464b8026192a596c01323d1044e0098112963b004c827469580261a52481c0131205014e00980528373004c0dc4935802624d215dc01305752bce0098bc8832f004c0cb4abd802647524f2c0131ea9267e009905892ab004c6c94181802606024a9c0131de9253e0098ea68073004c01c44f7802613da4a6c0131db125260098ee49267004c4cf492d80263c82492c0131f0d245e0098e1890df004c437481180262042406c0131019203e009880e9027004c409422f802608ba069c01301a50fee00983fa853f004c14f4913802643ca065c0130195243600990e2804f004c01346bd80261af2485c6ab1281242620284a6920b0dcc3a5910c91e7188442848f1880a446c475c0ff076523a604f833091cf1ac44a848e186f2101436248df80c618e246ed28d209645623ccc7330f31236e30687451e6d236609287e487971c9c1ba830707950b6e16d883291af1ac4050833091ab0a9c4a542db85b621ca014c0130eae242401481fa91a7008490548d18ea61b5c8f092a8919f0c0c8c29150919b018c39548c787a214ca031c01300c5230608c88be818f1b5c06348bf80262f520c2c69f0309226e36b889a907b1a943c247ff8c361b5c14a878111351c3e6fa81ec8ccf11240dd464787d207222a0c013025e3c1a074c0e906c914fe154883c875f03dc0b243339f56061c80a42f782f605dc7d942f18d52455a02fc05f053508ee099805f0ca1077e062829a827b43bc33340c58e5207da05fc133036d018635b922080bf1ca40db405d84f6015202dc6b5244100b605086b10665007e3d68ec08027017402d801f005a0f1c1e8801311e2017c485806111b604940d0822d03bd0186009802d078e007c1e888f100be16fc485405f8b2e04b43234013803e017c02e8d2300c2004c2cb859d0a7e04f48a785bb0b6e2372009c01f00ba017c6918061005a0f4402d81a90026239c05f4013803e191c02d805d03521c3c3ab83af018a453c096814d002608ea062c05b003e01740d4805f1a46018401683d1017f04f4062822d04a223642e088f2805b007c016805f00ba02fc48283bb122e348c030813d0b3a03141289295124a1704470406180c201742c59264817f00b400f80bf005a007c323812d024a24b42df88e0817f165c2ce8948803f00b455e805f00ba016c05f836f07e6007c1ed83d7079e23ac48285410e6645044f2825904f6253c4aa894d11ee254c24f82e8803f017402f802d017e0dbc1f988d507b20f4445f88c10ffe1504399914106e22794463825904f6233c46b83af119a19b417887dd11a621ac86f82f70b9a3cb429f8dab11a1004e55e806100b6007c009848f09f2181c31b8462818b017402d80c50351230e3d988e8852f04cc8e140c5845a237a05fc0bf078e0f6c46140bf922e0f1446a402d92260ab403587710a7e0a5c486802d078a24ca016c771005a031405f805d00b6168488f853493cb1d5c473402d80d61dc4016468b8d1634a2474c6ab12a12126306866b0c55209e393871d0e461ca447486648fc711fc33247c5977a07d23b2c1ed0fe243aa3b1c8251a4d1a06356845b165918f622a85950f8a44c22bac71b0b2a18f229ec619048a0a7229cc4091d8d006e011801b229a0fec266425d84ba2bca1a5cc571bae316216dc33906350666200868a80b343a46fd403785b6091411e805925b6122416d82450082016c96c8119024a15d40d880370d560d2c013853d08e21d6c9698b530dfe469427d8198869700dc96d807909ea3d120ccc539065d00de0cc92db006e050c12282db09124b6429e92e30eb601042ba8059024a0464096848d259e01e402d834b08121e7c01380cb08e2439a1a5d2e307e61d6c76d879f004e11c432f86b50696196e27c8aa68b5716dc6d8434b8b563d9439d87630eca1cdc1a590a48b5716ac3408f650cee196a340cf6507b2209c5a445ab8b563d9432dc82707b22d3a2d5d1ff114515d612282db0532122412282db25b2016496d838b10fa1df403c8037028601048aa92e30aea3e14960457590fa1e04350917d10be2f74270850d17421f8a26ac75d0abe274c390872905a5016612282db00b208f2268c34d06a62ffa24bc73b198d0ea62c781be87431af40db434b9bd20d4c5ae42d399063cba0cec57513c9021e04383c707862d6a043cb1d07b2331202cc48905b60914043403789120b6c12292db006e064402c8087a5924b6202cc19105b60914020805b00ce054c75f869500b100de16d8037112101668a68bb6806f00dc12282db09124b6496d804100b645bc9698471126900de0ce824505b6122496c83a125b601e4020805b0cb214f4270837125be06241c5803710fa217c20087810a1a2e8430440378cb24b7c32d824503623adc188914f0bea13843218497121e032c20f8409041a1b9434087770d4a4b742498d3f010e00dc02c4087810e40c42689034810f1354267903880b3401c20d9004806f00dc81190211f9e409c81285ab010d00de01b8059206e40cc8068fd105a61d9c0e98a4c806f00dc20d900a806f212401b841b201d00de90f9161006e0d2c2d58fd2833b091416d848925b24b6c0ce92c88743122496d8079090613d427d82db048a010402d918925b245f40d892e522de0ea41d0914d0fa2011497386ff25a54b9e3558245065e))) (q (ReplayFast.packedGroup 6 0x15c388875d20b20ed481a8a2285cb402c38f8725054e11dc02b871318e64a047768a7d166a032c03a848f01da0b9228bc08b0cda19dc28b9021011619dc28b866d0ec22ddc5d785471b6e2c5c70d47e1845a4a5a2a3c08b0cda19dc28b83d1112a453c2df8ada8a2f145c04586770a8e19ec42e45478ec2145c04586770cf60f443f0914f1806292a28bc3db202a0f44153875b011619dc8b089b0839703e40e541438a2e1d6c0a185cb0e4e151a80ad143175f022c3368677175e4054810c3db14514056045866d0cee2ebc71190150b762b6a80ad14f1c370f4444a4baf811619ec33b85a510ba0a9c04586770b4a1d6c1e88b0b06e2333481c83b5206646dc51145a58b4a022c33d8677175e300e2da8b66975f1d6c1538f6300fa443421282e71d4e2b4607683628b4b022c33d86770b4a292c045867b0cee413c42ec3db130d1a5e394894908ae1a5a2a3c7370eb647cc33084650d6a151c42e89468b4b16940458ad10cee0f6c4b54ad187f6022c536c6772575288e153901505cd16967b182a70eb6022c33b807d221a0b9c49285a507a229b22d2c75b054e44347b1807d05ce3a9c2128c0322022ebc045875b054e44347b1807d05ce249433b85a507a216dc636408b8ec2386c0458ad114462ddc8798c758b0601f44c7822912192de62c1807d045a263a511cad10116386c2c185492042288c6398b7895a319c45688e1b0116152433e8583204231d2873c5d703f5408623b8583094e175c76a855b074e47ca63ad0e718e711dc8058a0b0c3631f476a42e5809e0b922a4c4771dfa1764486408b8a92022c879484780fa3f6c1f39021108e009a569c4d7091d022e2a4808b15a6386c639876116ee0f4463a8b170b7e36ba423c119108d31ce2a48c7321e5409e090802698e7152470d9143204d1526338854915a3022c56886711c861d845bb8e1b0ce20f446398b170b7e36b28dbc1010ba146961ed8964a32f01ec21251858ae215a44f54fcf8eb60a9c886873307ce0da22a4c08b230a19f45b085b51f9d050e2e5851707620ed41f981430a9146262df8b48a30b386c8a1916f1e75152e23281430a9545be153875b22c30dc41d89155a2820ed28a5c5bf0b622aea8a1cf63054e1d6c03e910d084a0b9c753850706c54506108913f82ca447e07b914ca21b0df493541fb8f5a07ea045c08b221a43cc8a7900ea21b19c47218671229e3ee2045d10d0116409a886c67d0116439c827c761229e413a871c7ad0b3a3cdc486408b87f63cec70d822d054e167403e81ab03521094091811702ae1e7c04591f29c37438c7278e1b229e43ce1ed8a2296f30f745bc50ef855247ca1fdc75b229e0dc48a6801b099a0a9c1fd83b1076a1c448cb50e39c36393c871867d229e439e1ed8980a1c7386c727914f0ce2453426683fb1ec6390a82cd00b1416186c803c4e10dc940162dc85b71a9d386e80390051c3619f45b686711c2e40e47075005a00a401c33e86710b76291c568903914d30f44534504f87a21f8281cc14d04f2333439983790ef21d6c15383b5020222fc3cf903789ae47ca81ac15f124940567768f63054e1d6c03a807b129241d2803d0150cfa401c7e785bb16d9401e80382a70eb63d8c81a83d107b629a48118964a06b401c81a875b054e0dc41da8ccd206e0ec42048eed010a3d8c08089249ddb11d436e8eeca04301f41f39020a06f40cc81ac5bb1c1d40ce153875b06e249d41d850318eb6198481291f2a00f405433890071c2d405680a8ad2a04f0f645bc502588ea1b92811c37100fa0f9c1da90219fb6054c01350158b76386a807c3d118e9403667091a0a0170a9c6a550078b762b42802c5bb15a53f6e151826905cd0f9e13c83e69faf25243954fd3a05216fc5634fd186e2453414f81709f9f2b4c33e8a469f730f446394fb38a3e2cd27c6c6bd0ccd3e2e25491ca90870fcc42148df86e632ec36181c511bd2c5e2c98b169f0f15ec8db4ed982663b640fb4f858d5225427b4c2f31cbd3d563da89509e931e0414a4f47845a079c05b81a49243085c06549058db2032a271c6d91242138c049425384a60c322a8cf47080a452c48285511a413cde2ee8d169e5f1fec14d42cd859a07fa43ac519166907ee43a81fa9e5b1d4c3cf872a9e4306dc02f851d0a3609fc13680269e0f0d5c065421d8ea61b5c10e4eff8bbe032a77cc1f70a3a1c3a64dd1d9039a177464d470f8e1e07aa77acfc902f640f2772c5dd12653b6e17986b724063be49104d8b8356069c112816a866302846c540df865a0cc406f836495df03fc5774515809e145276cc133236914461518026810b0b8c04282e68743144446d431f838e37ec6e487a2830322742ee8180811b1834046831e8027004c1d04e558026395226ac01309a93a1e0098e8690eb004c43a42d380260b4a763c01325c13b060098eda8dbf004c36f4ebf8026450a75ac013256939460098e509d4f004c90c4e1980263f5a709c0131e9133660098cd89beb004c89f4de980263f6a6ebc0132549364e0098fb89b23004c6c84d8580263e2a127c013049d2c5e0098b16998f004c9254c578026384a5eac0131b092f260098f8c956b004c55a4bbd80263ad2487c013121d02e600980b8976f004c77f479f80261e7a59ac01316692d760098f68900f004c403436980260da2236c01308d9) (q (ReplayFast.packedGroup 6 0x27aa5c9c3db0b6e27aa59fc37102be404256ec44512a90d0e1a1866d00022b7450ac3db14292b761a18add000219b459f8b4987a226b259fc92b116f16ec45b4add86862b7256fc3db14592b7633680010b6e259e1ed89ec916f0f6c4b3434380020d0c33688b715ba2b248a792b895bb16fc6d19137257122de045852900fa22dc8a78add0b2e049c0d381570e252b76336800107a224de2db8c40916f0d0c524913707a2299a42dc3d118a10d0e33680010686389c2dd8adf229e0f4463f43438ece0f4439b852900fa216c3368001126e453c6348c2118a21bf42e488b7068616dc6208597024e21140d591e31ce124de3368529000224dc5648c69108e16fc6d149378a52292453388478b2e04b44238445126d292633680010b7616dc556485b80fa162c4c791e301a649a2365c5b7169114a604585050002216c1ec852900021b2c56e914f0b76291a294c0010a521d8456e914f0b76292256ecadd1f7219d48964add8cda19ec883485b90b619b433d83db1305216e1ed885a943f009400c828a92b703fc1b746cb8d962db242dc9810cea287a406cadd1bd91bfe2db8b4a8def16f46d046cb8cea385a329c6bd0e55120e2db85bd167d025e060809680231c943d240018002120c0088045825a4532008c4830002022c008895b0ca6011423b85190afa48bc2828b928ca704d4090879f02660dc439887750da2203429f8a6c8287102438940458a0a178a008c48306e200040a1875b0116194c27d850912b604d40908133008a1f0c3cf86cb0dee4a44247885b002211a41da46f78e621204296865f0e561bfc05146cb826a04843cf844508fa43bc53646538116000427d84f50ca61b2c37d86f70e6212c4001878492b74534241465389060dc4000875b0ca60aa468e848112b534763ad80010906194c154837110b6256e32f861d128f29b40c4485b8eb6194c154847108fa29b40df46538cc2198c392861f0c3a29b468e44838116050c000894712b6216c6eb86cb0da6165c27d85091b2612c426084830552194c0088d4d0352069435e848908723862241c85b011600044ad8dd70e26083436985090982165c2418d4d23e6015c3cf811b1a89120e045800112b6216c6eb86d30a1213042cb8d93090606a26ebc71302ae081c2cb875b03520694241807302361e7c32f485b8002256c0458143128e3a1436584fb0e26430c0ab800310b645ec15486531a9a1af46eb8c869a9b165c0398457091d216e238801110b61ca46a689489d0b256c00085970eb63a1c045895b00021c4c0ab8e850552165c23884831c32069a743c9f50cbd3a163ad866125661c941dc8d4d02a61e7a6ebc44508713516392929b1d0d34766a2847d0379321e39886bd1639251e23b85190afa48bc0b08712800300044a3808b0a0a31ce8a78aa68e2713d43894a718b6e3a4a4a3c08b0a0a1d840a1885d9d261c562db8a54874b11c429191de85cb321c4a34001811613d40a18761074a00043ad808b0a120b94065821307650e961b888968003022c27a895b06e2022c28484fb14e21d841d285a3033a050c3ad8d1d1bae0aa4000801118e63a1442e8715004d3a16399872b0312497c08a485d80322172000c3710e660e94045875b0002197c3958e1b88e2435a42ec42b10b9375e4ad8371011614243ad90749b0b3ffc64489d49a3b256c1b8808b0a1213ec5388761074a168c0a1875b0c3e187468e865518e606242a090109a3b0dc48aa906c98e70054007885d8f86123a3b7c40301950e9604584f50ede022c3ad8477074a256c68e865305521ccc42e872105a63a3c38a43a58e520e942b1476f8116050c6398477113a1d6c02b91f30e4a1dbc92a4c7389ea0de43bc84771d1e423439988c918e60aa40138d1d23b61c5638a901098e711dc63991f29a3b11dc76b8c738e4a2172601c01910192ebe3ad81891d2e40425a9c371077203fc6904a718a0a022a536c135204d292e22e81f70376112470c445d8a361af470c845d037d27d630f89f4940b1c946eb81f693eb1c9430e8e1903ed274e1bc88eb03f926d62d885b71a3926962a081ec92b7050c84648958a824532276c22903510fee392855523e5050e0458143054e11dc50583fb00ae1b4444a84ed019636148cb44ed8bb213b244ad00b0e4a0a9c1fd847710bb1dbc389c50901950abe15789a30ae230e2157c5690aee26920a1c08b055e14140a14517940a15a42b889f487f71b4c23a866286bb13040d4414387a20d740a1885d23f9050e1e8835d02862174900414386ba22541e882a70ada0f6c0a183fb10ba16ec4ad43fb87f6269a1aecf6307a2022c3ad82a7221a1c4c03e842505ce0d641ae89250a2e299a44ac3d1112a0f6c42e89b4912b3d8c045875b054e4434389807d084a0b9c1ac835d124a145c63885bb14e10abe28482ae90bb40e48194713854e1d6c1d8908906de4acc27581570196361403b84248a8f16fc7ca45178eb6145c5a9800d01961a7c2714517a3c6103c0ab83b50342048c4a442af9dda227415782e5842a032a045c76105ca2ddc28b808b0cee19b41e888951d0a40840ad858b00fa0f9c4238fdb08de1352172c5170116151c2a4867b0cee0b9442e45a588ee1d740ad858b035e3bf44e992111a06197a2a3c08b0cf619dc17285a510b90b9628b808b05ca162c53682a708ee) (ReplayFast.packedGroup 6 0x321a0e8c001026e00c404b838b0d5e423c22a908b24b207421c5d11d0001060e350911c822b1af449440f3a1820002055c77d0c66267a018c031026e03cc514813701e63474018c13701e62c4404b80010c4e13348a7859d05020a1449d81150d421ab431b914d01560d841ec86e116aa1bfc85f90a71fe2106c82f838b091e3f2c5878031219104565888001099a0a141388dd100463642079cb1106e2025c09b800101e61df435087f51afa386c5b740f3826e000404b8b11151a0a141388dd1086203cc1ee867d0306184c0f884470eb6314442f8371022a1b9454682710e5e184c0f887771ca11b96259925d04e2184c3ad83710e5e39421eec001026e2c44546861303e2111c42f80f30dca0f744f289e10b8225aa483c5b10b7a359a372cb670b622d3a218c5e91af903ce0008b1106e204dc2668271050a241c3be86a10fea24d42188bdd01e61b92483cb110002184c266828504e21d6c04b81f10b3a37446288119120d35f623b8b6f97ba2d6627986e496230f6458846ff96de466c35c86fe96871f248cd878c962304dc5a18b1096ab2d643388b4b0ad22d525accb4f0ad22d626a8c2a903a3184c3ad81d09687000442f8c56857316f452a418383062d0c2b88978830715a42bb82b8822b00042238183090e04520c1c0010c261d6c3978b1d17b6040c0c1884f92f216c44be42d7a116121c16b468396761704520453f8b7a28fa16bca8d0f02422c02a860908fa213a04bc1370002025c29f84550d060b5a514c67d0cea0f745144d4581f2448a16bc137012e0b5c04b813716230f4456dcb0d0ce22c42497c1d50e4a06ea341cc8904e20a1435e892f0d062e144958d450cfa19d456d85c11af9351609b80971a3b0f6c5c146838afa1a0c8b28121108d32260ea8a110c2e18645364c7b8d5e384a5c2d1cf0d02059638c87270e3e1c94397919301ee05941088d869707260c338898696df2dbc5c24b7d850634740f84b6f8ce22df237fc671170514fe09b809705a913762c5889685ab0b5433e86751b6e16dc71142d78cfa19d41e88c7a85ab0b5433886ff16dd0b565b985b7169d0ae6500867d12f50a1e913800083a3238c812866081eb1af43fa40978002184c3ad81370e5e0e4c3b080f3012e1abc70581f10912217c709911d21c233642238487057214345ee88e301c20304075928523f6499c2f480fd0206041c777819d1b0a322485180f505aa3f1a04bc00101e6184c09b876110be025c3be86a10a1a4a1407580e701c240c45ee853f08ee11c4240847d03aa0a1c846837112260a144d28c8703a10a1e6c89259035503ce26e84e117b9025e42f86130eb61cbc54681f1223a43846288459088e121c5ee88e31292138415486e50a1a374414387770bd203ac04b91fb05ae0e0c6a28bdb033a3614083904920b640040798fc69a8b09c46c84c5794aa16f45654a9d87a23d2a09bc505026d27e65368c569253386494343ef8a3215ec088413780021a9c49491810576005454e84550d7a04dc08f81b6826f000454e86a71252115487b82bb002a460435e83ef02a604dc0db43ef953a00045e489290d4e0aec01183ef08aa03c44fc859721ee13ec3b08c3f924628562e08d3a8bd31cbc3bb86151cf1085610a85e893f31a9c0f891bf07da1c6484e40f59fda3f1c81d80f5209124a60008c3f142a24a422a8d45237e0a144fc4a15987e13ec6a849f98d4e28544fc4dd190de1a540f84d45a11a351400091c114e135466a88a490b6e16e433a8b3a89cf471c27382949aa3354424185bd0cea35ba6d0c15f13f135163b08d45112d365e0af91929a8b00043538d451b2711542cb8ac89b0f186411e906c97d7162c5f54a7194e229526a8cda30cea2d1a538c76114e135362848489090e37440d54d4589f62a5268ec9f902a61a520e8c19d046a184c3ad872f022a1fd45ed8103020e32240e892cc98ff045c7774c5188fe00dc4714c3f80020fbc54ec4fb096904de07b813700962a72564cecb03e21c9430c8ec693f31c9c4fc4a9d83b20a742308694942b447c34a49f98e3214f2423c9130c2e267a29ec3b50a7a08f2294c0c3019208da1aad12f17b50d0e3ab84090bba07e2178d18513f2361a045c2f11b1215c44f640018116141400042f18aee15a44fe401b8b7a2a72000c001108e0bc400d892b1c1e19b495c401b86860bc442385290ec228541aa801b1c1d0d56045834305e22854423852906aa22dc6ed4a158686000417888470a521d843368a1500364ae250ac08b06860bc4000866d108e14a41aa88b714290bc6423808b06860004564892b05e230fc2dc89dc987f19b42dc83d1185d0bc63ba87ab05e12b26564924e80371d5c3ba873306e2453c00d84cd0b4622fc2e882690ff6135c5c9c037091d2b26000866d14d316bc2db8d96949316dc2dc8d50916f01f42c58af3131d211e45b8529149229a41e883db18ce211c5094a69916e16ec8d285bb116e14a4524884714d1292645b8c21205222de000866d116e2b2400085b51bdd22de3368001116e292433685290002211c1e885bb14d51f063ab81430f810d0e1a18c3f1bb60d0c61f8b930a52211c7074c3f8686022c27d91bc97270d0c5c98ddb06862e4c61f914f1c1d30fe1a18b9318433f4c6d04b9397260d0c1e885b7187e453c8144b9386862e4a4f5ca130ae6)))) (q (q (ReplayFast.packedGroup 6 0xb8a690cd210386032a679c6fb12a1312e04d8c4a949f1aac7a84159949e33ca058c1591d7a02c25e6d1031a9e16cc6ca4097812e32c25b7cbcd1b0d101e2038b6e846708cc1744aa18e722a822e3d26d0b8e3a626b6c86f08811bde80286f71ad928b66dd85771459361e7c08aaa9b0b43fc5564d33878e0f4460849eb9a6627aa6b7c489014532be0df92071df12f565ea8caf1ade35f60998297031235ce22b844512a535be6578bd5000200a46b3c5a7185701f489c81270b2e211428e8d8a984b30946154d07824a0ddc6c54ca9875616f465483f51a0d32be28284fb000232861e38c9d993a32842de8cae9ac3322413c8269184132762dc85b71939356679e85b7171135562db8b209aa305640d74d1d80fa3f8a65fc1251ccd32e66bf8c9f053604bc5db91f0993f1ca41bb84a4991305c40bc812f12a530c61e38c3098670f6c4db4c2192a615040c4417d8eb211dc0be4bd58a0a13ec0008b0b878e2c2c2dd85c119412a965ea8ab30b7a2a925eac5bf0b8235624ddc3db078e26ec2df895c84270f1c1098caf0b7629d25e6c5bf1ef92e0e03e812d0b2e06ac0d38205046d0d0e1b9814d06862dbe1b9814d2242053a5aac171031237247d74b53878e1a0a588c5c11c092c2e53985b914f12b6e57c828e8d071a0c64e85c114e91a0e2df85bd14e514fe34185bf0a7d1a763ac869c959340a461046338c6632e45a34aa18e761cf465f403b8d5600ea54dc2710d7929ae3589156915b0f1c4564a4994922a842d98ac0949317042da8d6694531d8464249fb84f635fa43ac73110e927c670085c51bc527862e085b5193d26c600085a6935b2aec2d98a9a81eb0f1c07a496b8b6a35824a2c72f0d5a01a2494c5bf0b7a2a8237fccad0b663272319c5bf0b6e291229ecd290687459c89142138b7e3ec207ac3db1385025e2d88cca80631e7c3304029914a00060008031005214f410984550eea025c37f80f504d609f431986131ec6321a07ac0010052115404b86ff006214f4109908b0c65025e00080310a7a084c1a18761000200c404b80290a7a24a43ba80f5112d24a622a908b03aa1c940b281b684271d5c3d58bc902861c4c1d9821303f103d61b88271050a03d229ec029008a00a400084550b2e00c456491b10d5a438c280c3d121f504de3538d928157115428040298156000447e80290a7a04dc31948af82ba0eca2bcc0db03d90b3693b8bcc805300c48718031059a0df43ab80ab02a60ecc20480010a7a00a413e826b115e15e247cc0eb046d0b3600080310a7a02ac014827d04d622bc34a80f30e0a0b32457c7570d4e2f246e8815302860eca014c001180a00c405580290a7a0b32382c44b239d1b561ab807705d500a635380290daa1d5c76491770e4e032c31bc409230d14f629e8031015600043ab82a70c261dd43978ce11ec603ca29ec031144602aa1a1c3db07b22e0a055c03101560b563d6834312190a1e16084670db612b2055c28701560b5229cc757080a44644128b5289bb2f6c09c43dd808e012c0f640ab8062000405583dd02861cbc3ba87570c6a2f2439586a71e2e14f40818bc107610f7601880011e2e050c6c3844080531eac0148704815700c40008f171d92050c6c3409780024304018877500021cbc055853904d6025c31a8e7910dd025e01884dd07ba000405588af012e10242bcc92d0599151e2a38f9f14c114e601884dd07ba00044578c0505990f76000818301570f44018877500020f7426e85390af2211c4cf80ab1b4115e61ee84dd07a2133429cc8f915b5137601885390e250f7601887570eea000439787610c2611dc73c88e3055221bc845899f006e137424742cd8af20f7204bc1d10eae025c0af82bb0f020b3204bc1d10eae025c13e826b07661c9c66c8949239e1e0423781f92476484a04bc1d90f02025a2e7c7272325025e3ab82cc8063000409b8031012e0f4422a84010dfe173c49486710d0231a42dc85bb185e18dc535468188aa1a02494c0010062025c22a86ff218204dc20085cf0c324aea37fc27b19111a062c786c9125e146c28e80f28c6f1ab4340811f0575186622a807d0b2e0fb428d91268a03075439286170c3238640db409787b60f4401880010a02015413d86370ce21bfc04b8c408dff140437f86370ce2000428084010062015413d83d112d518de0008501080200c402a827b026e0f446228451128914061e88031026e000431b8501125219c447e8c40925323f46224501800200c447e83d10c6e140433885b7125231a24b5c4511f6d24a627c8fb68a03000409b803107a2140447e89b08a03140409b800100620f4422888fd12891406000803112520f4409b8500928b16f4619492984f60f9c367811917a91bfe0008031012f1a8430a84010eee1cbc3ad82a711c6109c67080968dcb31fc15d4637806204dc00085cf8eb60a9c8ae85cf11c518ce1e88b0b0ce226b22bcc671086329246b785bd1b450f761ee8da70b7235521eec5b71ae50e2e4fd8da70af227c20e8c75d0e5e1ddc30a86a100aa10042f48fcd230203cc32587fb08560de43e241838c26402a079c27d04d6009a04bca8d230209f401340318002025c01880f30306423c22a858f0d9224bc93087290a360fb401b92c50769060e01880010306000409b80310c260e2c3be81d106e21fd428d89451aa2) (q (ReplayFast.packedGroup 6 0x2142828052810b26c46be879280a70f8c53d805300b202148a78407094d021625083710eb60a9c1da83b1042244347b18084880f0dc43ad82a7076a0ec4108918b126d0f8e53d8053005211a439e845314ea20043b488a110da20bc20380291e1646bc2df8a5b024a35fc116825903ce20cc0d68cf507c634f2400ca7f235d114e58b91370e7a00a42298f0b0ed22284436882f1576296c6bf8801052d2aee2dd923c88a704b42b281f708a61ca43e8446994f6014c55d84690b0e4a8c23b927d0e4a431427c892895774a8c53a440786e61f442034a7f8ad2330a53dca7b06e21d6c15383b1076a084429e913e94f7014c4564a0d941a16bc50c4a75a47a16dc8d746538f3e194a428c61d10a101661b8875b054e0ec41da821100b228a60a6840e80b3453413483710eb60a9c1d883b50422462c8a78fcf00b2463c2074a0b829a44fc502c3710eb60a9c1da873302be232449249d9824222fa4dace2d0b6e370249bc12d0d9e09a41f386bd1f9d02164928084926316bc2dd8aba9007200c2df85b114ed200e65685b514e91c36394918d0c3d19f66b08449052d191653d85b51995187e1ba8a6d1262254a29ec3710eb60a9c1da8f6302be22fa029c0530eb60a9c7b190230a7a45bc029453d80a63d8c33e900b0c3e225415383710eb60ed40ad8b3e80a71c3432280530fa20a6638e87271ac211c449b8fc480a71914386867d00521d844da8053078e32ac0548ceb174a200c6724053801a0dcc23b829904f2448c29e81c5171a014a4dac6450cfa00a41e389b5196616c466749b5873e16c44df8cd5191e15dc36ec3f91cd119163868753136a01f409287d10e4e27646b084710cbe1b74579864493b31f44394858b197e034c7c449b58cfa0f1c425839e92bb0b344ae90fd05e626d24aec95d05e6342c2d78d0c93630f1c4d6d0d50b6e31aa4aecee71b4924de2709198880f0dcc460802306860dcc0a69123080e071a386c67d0e1a13e45a9467b92a619ea386c2130cfb35f433e8f63229a133409089248cfb19f41b987790e6605343d0826904f2048435e879f0e561d4c1a1467d8cfa2c5c380c12d0b2e1c040758b828cfb19f449b86c907521c94394851d0a3604d401389250e1924de22b844512a61f8c30f82690e191f8e22b844514da1af43d2467d8f261d6c1b882a70cfa0ec41da857d22811e4e1e383db12ba16ec4e0470d854a0c2c12b467d8eb60dc415383b1076a084489f8a0b17424a42320c1bb0a4a06fa2cfc2510f8e149628d8a6c8a1719048d88a050e361f8a14cc58308ee1d643f58cb881eb4a0c63e91c88053000429286710cfa0f1c07a8029164a2fa4699402980021c3449b802901ea1d84285829911622f54386893701ea00a4285859f000208b442f859d13b21e4a386c5250ce200044d6870d1a6526b60008029078e03d442f8c9c8e1b00a4292867d01ea0f1c0008be91aaa2c6a014c93701ea47043868028926f26c400083c70a4a19c449b83db138924de000897319de03d61e385250cfa19c433b800119c62c8c07a89ad0b3a24dc285822d1a3a372a4d6c3c70a4a000433b8bd519ae24dc2db8cb0926f03d42928001078e19dc5ef812d255a332c2d98ca281eb0004292867701e9249e2ce822d1a39120e2418b470b722cea43fc93718d11c362cb812d0e191e4e03e85070f2621fa1eec9db0ae2352214cc22d024a079c0f683dd0b3a217c14c8fdd014e1fc4493452597aa00043b08c8517aa00041e3852519ba26b46be85b7196926b65ea83c70002149466e85bb14fd19ee49a8021117d149651483c7135a16745ea800118be19ec6738b1700fa142c3e885251a0d167e116859f1899378e096883498bf00045ea90d317d309ec3f48170953704cc11d81b7050a2a6a570c1eb17b23952508c4431ac11fa6393837506ee21bc91c4327864e1fa21eec45907ba04bc5084a8f8b06439a4d6cbd5000222b2413c5190afa1d6423b8c9f23e20622285c029135a217c677850b0cfa14fa285c00117aa00a44d68cef21a50a66677850b104e0a624d6c00117aa2a3c33b89ad0b7e3982292c07d0b3a2fa43ac847702aa003c279846923321e7c91b8ed5009a17fc2924a8f97aa00044d685bf18bd296e53f8ae114b62bf454748c191821e826edc169042206a2661c3c719850a6614c869c904f1ccc41342998532368613881708a170a142854cef8c26280491c863f088e254a413c82708e2254a4d6c3c7196100a60148001145219c46994029805233bc6d083d110be1a046dd496b935a17044b54dd785fe095a500c27d0a15208e4118d8d0aee2802677c3d1000238141e380010b763032673c00119ce19b46774d858b5e2a6200dcd8521fe006a6ddcdbb1ef629826ddc5bf1efd24a649492d0989b401c8fb4acd8ae615a46264a2980022f54514467b8002339c33d8b2882ab1d640aa4ab78b1e1d4c0fd85dd1219114e2298acd0b6a37ca229c56d0b762ada0aac4771ab61fac2218453004e055476044a7894e2abc2dd8da6894f16dc2df8acc88d3141c23b84a70bae0e3c2c184690ab51cf639d873d198536de0d580f7035132c60008cb50cee32c26d0cbd500021d8464286771b950e6e106839a9b27103411a82169b23115c02581be9b1743e448a4d878b2e07dc2cb92991c31293e1ac8a4e9a9f0d641398cff05ea) (ReplayFast.packedGroup 6 0x442a32ac655076911d6476828108ea05e22e9cd9b0b6a2aba164c9070ba5004e00986c684df16e42d985c11571004e22d86ad20de0be4023801304de0b22520c9a10b66269a505cab30b6a367a24bca0b0b82125a4fdc9fb0b8216cc52b49fb94a216d45dd491f923e17042d98a88923f34042da8a8491d323a453285b114c123a62df91709153290c2d88a4090d3347c2d88d0e8fef452c6ca85b5155517b62da85b315310e7e52285b516bd0e163fb879f1639077e8f5815b0eba483c1518f45176e2faa043c3c7010e22a404bc3c7010e0e7c48f89fb010e0f1c474820119f20e7c116802919ca0e140ef81250bda32cc04b81ed17524564660808909fe325c2b48cf507f2221476788a119da0cfc01a8869164d27ee04383c7194a16cc667491f9eae0f644fd8b2691d3021c1e388e9194a0e7c922891e91d30f1c04385b919b50e167ab8087810e13e41c24087878e021c34447a7882a1bc237fc2590639021e0438385073e1bfc096908e8dff1d84458839f070a021c2c9908f08aa1b2408d851b01e624ba0d1d1390f4d021e1c287e3073e021c1e386ff1006025e2c38125012e068c8ac8f46812f17b43444087873e0f1c1c287e30dfe200c1cf83c7070a1f8c37f80970fc60e141cf8029010e29ea37fc12d03be4ab443d41df9bc613e40ef46898d121bfa3f1c385078e1d844748f3d0b7e1f8c7d448e98ec223a47d485b51ad529ee11681251afe079c12c87f12512222a53cc12d236a4a1a53aca790b6a33221c2c385078e0e7c53a844b135929d61c283c7073e1d846ac8b890b7649147d4492187b22c823dbc27b0f6e1e22043c73b0ec2021c01a8aa0870b0f1c8f2838491d31d846b388b0899323a42de85b71ae1112e09692ac87cb0a041f2812902322ef4225892087cb0a04358829b07ca1c9c90a43e585020a6c55a87271cb5068e2c3822d024a0f940f681e701b6068c05b87a3008e029c77884c891b301cc02845ed845a236222fc44b08be009a0efc593025a08b40f681e703be036c2f64a739bda16d45634a5f825a15dc30f87d094b72e542db8b989417297c2d98a64940f2b3461c856d187927e660d85b7183d27961368ab4938f01f44e349e186fe0bfc4e8c3f11a3637ea3f1c7611162359c79e85bd09f208820efc3a90fc609b40ef49b184b20d223d3c22d024e164c3d3494f8c3e06224a6c5bb0b7e27a23f0c2810fc124f691d8002926f012c5d64515922e1452490c95302e124763098d748a07140c2b140e981d200b248bc297089a1292487c131023e1a5228ac5f10266145414b4349869200b2474cd530b7236921aac355027123063d587751f09212e38e8c9f08de254a2d3c5e11dfd0e7e1e3884b078e0e7c1e385a71afa20041ed85b5137d21ee4f08a730b6629da05fceb5017d21e635e82ff1279194e13d865290331dd43d592a090031d841ed8bee8fd7361454b47e18d5e3b2c70581d908c227e230fc7290c3d1e563aa8a8e8e7b0dcc46047058f5a3cda369c5930fc11b463aa90e68aa31ea42a84653929e2a6a323c20d0c8d17ce21592be8bd71aac43d459f8c2e1c122bbc51b231915c68ce803d802a34b43bc803d007e1c3a258c91d05290a36487828c86d31ccc1b4442386e24042045c08b0845129e69985ea894b279464444978b6a30a223ac04d0929114e50284cc854b0a942b4857713a10a964e785711a110a6648a80538e5235cc364403580a600d413988ef210a33341098053006a38a409482990cf601f42ce84710886123a14cc053199a00d413988ef210a2d4a01ac05304e6053401a40998d6202642f941a188721c6c3324105861e235a01ac03500a6041402fc2730e66017a082c03500a6333471489150e521c74082847723e2160c25a410580a6245438e8ccd006a06840828ca103f6128477289ba820b014c666891506ea041401a89bb0532245211dc471200e3f120d0c03503421d842d18053199a26ec25089150e4e1ca46b084710962121c21c41a180a600d40148ccd092e159448a8769113e437c61889bb186635843c684710d6a3f12082c30f19fd03be1ce804d08c5021611781e680bf38a448a90f900be235c00c849480bf1ac439990f911d2254a02cc7530eea194a01ac0530e661d8401a805909f2017c3da8d8b19fd017e473872312290166029827301de014c6b98914806b014c1398879199a1ccc3ba875300b2059c04288e7089e017c3d6823b026a08d43cf81a10e5243e44a98105006a11c41ab8fc50cca10e450387950f2e085a0d0c27310f21dd4473844f00be04d43cf823b0d621d4c39991d70e56072c2cf851b054a1fac17c866108ea02643ca8797124102160298273010a03be11d8ccd122a1ca43648b0a810b014c1398457088a21e43998d73129a14bc48b405988ee14642be84a480a733bc042875b054e014c07783e7221a0164368803081df0dc43ad82a707620ed4108918b01de282c20740ef8eb60a9c1d883b504221b4444e866309d21424077408580a61414042417d84f22062042c053010a114c0be82130fa20ddc6bf892504f2049403e84fb08e203747e287f10da62bcc0d0417d80a6021427a84771ab635343ac84770fd6162c0948bb702fa1c4a229c453010911a6394851d0a36249414d44539afa1c02203c7e30d910f8e3998519106a082c0908b34810b))) (q (q (ReplayFast.packedGroup 6 0x1b82196d0f103ea401a165c0c30dcd0b163108b32834318740d042658e521c9c21c8d60848335f46ab423f9aee0ff464e423b991a0b120e5c0971aad071e64984db17e9002e4f985b1141d002600484f90015033e6e28e7d1b8100be1e38802801700bc005806da26e2a9a004c00b005e2a94036859d00fa1cf4011928b06e600240e340c58cc62ee4174406d8e7a008c1b9806d038d02c69619064814b0d44488406d88de02c2004c009040e376a017c00b018a245438e833700da13e40628273149e03141398311081a002c0b68383056a01f4052808717ea00bc48a817d047619ea052c00b00fa0314139891506ea25b400580c5122a09cc4778e2900da1674352817d06ea28240e5807d06ee1c8c188840d02da1ccc15a8861014a181c06792d7208e41547e091d11fd105a66f8832c80db031400589c7018a05a448a87230f6a239a017ce490dc241cc7e1802f00da1f3c1658265047e0904841814b212d05a600580c504e623bc54a40c5818a14140b440c5801605a4062865514f201ac04385348cab05f455989610cf609a43108a1a8a6b29ec6ce85b5156103165f4800b02d229e429a80c514121a0c49483c704b22eec7b2453b810e3d92062c00b0a6a0a84062865487570eac1fc83fd1915033e03e8643056a3f947de80cf005619ec238848f21622af429d90b2926b0d8c43040c5825a031232acb531ec914d6005859d02d3002c49a807d202e16843b8838d0caa05a4075853492db096c17349618eee05e40b881290e521c74393896c926b25843468aa50016275c13c82691566286c3108934954b258454a4a1b860e128a4ebc171001605e409489611b521c9c38e87230e52021c4b68a9493773f7c3508abd0f8925b63998ab30d461f124b0c00b025a165c062495f89b62582456c60512a1002e456806b0016257c4dd89f30b7e25b24cdca3314562f1c512495f80160f1440141018202059a0bfc0870dc2392485c817f205d1f9e51789d71466266c3f38a36915b002c55346f392da16ec50d468d810e36a232acb6f0465137e2db895e89b719dc456400b8de609a413c800b00f71af4203400b8de6002c03d41bda12a427c18a8fe88017002c27d85950f2645ca06ad061083642a2005c00b0de601ee134807b031229b4222864080f70e246b981bc80171bcc13c827b04e609a439985950afa1ed45c68189024214b4298800b00f6121401b80d50ef21e14536834300c61cac346875e81ab1ed439984df03122bac39981cb0bc6364c26d873301aa29b226dc5e3081a1ed404386b317ea19547b5878481ab1ddc3108aa51885002e5c681890a6214b409085950f6a15f4379827b04e609a439980d50ef21e14536800b076e0d0a005cf230d66002c310843909b6143406081c681ab15f45c681890b2a1ed437982730e660ad406a84df876e0fd60438ace81ab103457582351e46137c0e583f5030e275482290531f7e40b406a8fe687eb1ed41fa4b8d9ae61bcc1c491c28de705c45c68d730de52e360b8858f0b2a2e345de83590d5613ec7a84bbd8e461ed44a888e70d4a2e825c6c1710e461ccc2468b8d05d603b41b182ea87eb2fd41fa83b7010d247e080816287eb247c1fa887a941332a41fe868280cb081403243b78eee0eda4b2c9650b6a28225ddc7b11d5503160628188831b0634815817b1f7906360bf818d1f492ea60438f3e974b16ec6af4ba1810e45ca5cac5b51ad12e3624f82ea830f2e340c381771f492e36804817b1f592e0e1b989531b9a2cd24b0ca25078e270a0e9c77708923e2c8ab40d58056074c4b080d496df03041b141c7838e488a1f5d1e707d607f25adc3c515012cfe2f189d5216925862d78960967727cc2de89e296731d5436d8c0694c329846d84b358e4e2c9c4a94a458d7e38823f8c4711f8900261b9814f03fa1fc400481a88b8b17145224aa5920a198a54dc32115352a861838aa092532dbc494801b11ee2a92595cc230b7e16c44b0484b8b06212a593c4a909452c96310819e9647476c482807b05d12c76238839d1726199207acbb70eb22c7407a8b388cbb0ba432e848e93e336bc2d88dfc901b16ec56a45c791161f7451345c5901a17143358f2513e117162e38e090b8a379a406cb230cd62032591c5c71c4d2c3e6e185b11c21002e2388b0f08661d7c005872a8cab374c6fb8e150b8a37aa2fdce2f0b6e370a06ccc8904da09fc610400b800603640518d190015158e1b8873309ba1b1c32a45598ac6064c2ac406580ca17ec0b14b1d8eee186c58dce9b1f66009a585c7770c3635d24a7c94f052d2b8e00683051a512b363098164828b26240a28b2a8d1b06843468662958f3bd40c6817f1f552aee5448429128d2ae657185b51c19172e5018a0f0b9628da4a3c953128d06f68da81bc956712a433d4aaf8e3610e24dfc9bd139a172c4df44ab920a024c25580ca95572eb43ef4aa1a42e0a5254dc7df0dce485c31091168fbf018c14a479b8f361d7a1cac04b222a1cac75f861705150cce1998399072a40aa199c7df20fd0bde17b83329533008c00c8138952f4b146914a8f97b6108a544c04d009e05e2528c6b923fd253e2988449129d29165228a5094ff1c9c21c4145828a2d6a53dc5bf0b622b0a530c5bf15a929466ee8e310b962f92522d27f24de2f92476c0eb0a191b1e0b881890096) (ReplayFast.packedGroup 6 0x1ac5fa840d00161b847248ffd0046062c3f3816702e640ba082c009030e025c0ac806b17ea35f4012840d001604940c58aeb02fe041459d80971c921b840bd417f812e01ac5fa840d1c921b84575830d0fce05ee0bf848d02f5062e0048187012e05640358bf5081a002c3708e49003200944258583122a42e418687e702fe062c032905682f740bc0bd8fc2830f05640358009031a062400581c71ac21d7c09987770e660e7445987cf030d071e0048d61001206340c4811d02e21f4448a81590b0611bc27c8e35038e156c2ec85ff1fc1071e8f3806503d106f60de81ec831b00246b0801901ea06320dec32701b608ca0c6c15900d600240ac84f90be2061e8268101878e1a2207ac38904e600ae1bb870f1706020406e400b80160dcc48a802b0685034627c904c805700240058d6102b20dcc3d0814d04f224540688a590f7e00aa068c00b029a09e41b98009122a056436c822f09f200ae015808583fa070c486402b9de210440538eea801700246b0847102b2451c004802b012e2fd40058171122a2d5c07a863f0fa20404206808516b2198c3f38037031902160058915001205c401580f502b2451c3e8863f0202025c5fa8b57081a1ccc2468084818b22f419e928e810b024480387e7030e089c302892d235500ae23887770c3a00240058189026603d448a81710c7e1f440808269081a05648a38733005600dc16f86650cc61c6c36c822f060e2c9c06d81e91646083c246821719560f1442983c70b9500ae0058171122a1ccc01580c521e21ddc30e8b1d091e1964042402b82b2180c015408588522c92015c159228e03d4004800b031204cc3e8861d0c7e24540b88101081a17bc0e780c521e20b6459381c7136e243471a81ef039606f47e090551fd200ac068400b82b203d4004800b024a08b491a400b80123584238800b1c5200641bb815900123f1404292831d8a10cc0e6844301b902167e2801906ee1b645c1822f010a07b4040c0a700af03040e6400b88e23f140058ec5086600240ac9147012e04cc221904c80173f1402b8009026603d40ac91470db208bc04082dd03c6085c65583c5078e002a10bc40d082d078e246808181ea1c8c1bb8009071205648a38fc50db208bc0b3840d039e1ccc17581e3091e219421489b70a0e2ee46fc83110bfa124c191808083c70e2417580f50e460ddc004813302b2451c7e286d9045e01540b3840d039e0a5c5dc83110d4a25441ab84ab0bf2085c0f1823f136e020604085cb078e26fa11fc40d05ee061c5fa83ab192619dc48341cb92be2cea0e3c40d05ee071c0c340f580121ccc07a877906e605343d08d6104f204747d940f580121ccc0e581710fa206241348279023a358423c80f48397056400481cb0012358411f8158852f1c8c39986a30c0108fe00c884a839704942c38f4682b300240ac83731df6358448a800d0396296425a423b964a1fbc0f441cb801205641b98915001a1de40e5823b0d3e1ef211dc00902b208ec165816309c2348211dc1cb0d6a00240ac8d6106e62454006814d04b23bec3bc87330db244d43a68781073a22cc24982ed096a132c27e80891a420fcc4d68791059a1d0c18e878d21be207a0e5c1cb09f60e0a0e5c00902b21ccc3da8f271df612d20b1cf290dcd05660048d6102c605640e58d4f02b200240b181cb1afa142400c8023004a0c3411d823f09f60e340a08771014e168438e874d02ce05c418a8487052d0c566bb84310d82132214bc40d217a42bc84b8feb205e0a5c2de83bf062a428416f82d91f86420c0bd839913710a5e64e84bd078a276a11fc00902c605640e580971afa421a11dc00902b235f427d823e8397006401180250d3e1f7c183891504e60d643f8825b05c505661c1844302c60e0c52c800903960a5c0ac80cf0b3e103485e823b0b8a178c85d423b94b2025c3b884da82b3002414b8163070629640e580cf00120a5c1d581630706296404b8bf503960094082859f0ee208ec27581590e8a324c6e6854508ca121412c856b0c1a19343ec862c8a8b0a5c52c809717ea167c3b88dcd004615142b5c5c50bc6257484d45458ee208ec86690c70b4226dc0b3903f02ee151483290cf17b216b2067c0cf0b6e387c3f68a451369033e0678ea91d5d0416139810483970e0c0b180090c3a110c23884371d66072a242c1710e3a25b4242914489d715942b59145136e1c743e844399b5a36cc35f8dae886f1874557865e88671ca453f41cb88520a5c21b86630fe23b5c32f81710fa2168c01b82d90cb9058e206800902c610bc00181cb1ac2109c3e786a911dd072e0048d610012058c21784eb004a109c21987fd052e10e44b081cb02821d343744961966609cc76f48ef88e21b8221cc16309d611c4373442f885e35820b1c40d070610e400181630d531aa4679416380120e0c21c816311de1b843a686e11ac2138430e919891df28443e7c5370d073584303c62104cb37345934163881a10e400483830e661ed41db80970dc24a149418bf502c60024508838282c700240b182650fa1058e004829704723584011861d2426058c2d1819d20562cfc0bb905088730e0c21c860722221c5c0a0460780120e0c6b084a9012e10a426dc297210d10e60048d6109523b121c1c0091afa12d2040cfbf1fce0204816817b1f7d0cb619686651542)) (q (ReplayFast.packedGroup 6 0x1d5c3ba80a50e660d548a6410f8ec20a9440282f1098a0e0c411410180da0f9c08080250cf50406036914f00b615943ab810107ce0dc43ba8733004e0e7426b817f06360ed41d88aa704222432080c3710232085c14d40bfa29e2a52052c05b0aca01b41b887330eee07ec0a687a104b209a413c8333017e022c1698bb70c42018c6b0815f25023cd4087876b08e61a3c2fe821481171d8428b82f1098a208c052808a817f1ccc036837100b61ddc0fd814d0f4209a413c833304b2453c39e862105a602fc3518ab314b2138490e40bf877e1fdc05f8101014a006a1dfd15f0ad235742d98dd48757105448843338eae101488d8d27076603e45e0864909ae0c6a0fdc77700b601b400083710e6607ec199818d02fe09a413c82d30c423584399806d0002016c0fd8333031a0dc43bb817f04d209e416987250aca2a9c08881c900c64a7c1abc01501fa057c403922b0ed506363b08517054a1314411808b13fe1afc0c6434380c60b4a199c17f00da453c0fd865504b205f6543817d07f224a20fdc77700da0dc4399817f03f623cc6b0806d00b609a413c87570aca0dc439982d3124a1c940af855d0bae2a9a0fdc05b03f620841ed85b10b662cac34183dc83f701b41b88733229a04640fd88f3117d07ee036805b07ce1334134914d0232453c1b887330eee1d5c04b8565004e1fec03188b306360ec4183819f0f3a07ec553431b8aca2e4a10bc153221a00dc0d340a98eee018c01388b31e21016e03683710e66016c054875b054e00d43bb861b0e56149c0968468815301b402d892b00020dc405482170ef205343d0825904d209e409081e31e6a018c0e982ed1036134c3b488a1067e292486889fa842f016c036817f04d202a413c8217000209641a1892b06360d5a10bc259125600041b88777008a4534090821700c6206a10bc4d30ed2227c86f88a70f96085c17d860b14da099452490db13f5085e56b8e43066643ca054c05b00da0dc439980a90f4244dc1cc89d8815301b43ab877500b624ac00083710e6602a40bf825904d209e402286bd0e56182c1ab82fb0c762afc54583db042e28341c1c2f31b9d05fe266806c815301b40bf834304f2016c1b88733203a02a21abc3db12c90bee17d862c868701b4022805a863b1cec39c8de085f70bec453831d0ed105fe036805b06e21ccc3678135024204b4054c7570eea018c038c72b0a4e0a8c35e405b80da0dc40bf914f02e2016c3ad82a71f3600d41d88211227e1ddc502405b80da0dc40bf817104d209648a6812f023a453c3998071112a0e64000805b01520d5c45387cb13e20d0c91083830871016e3b087790002018c16984d30ed2228445387cb075627c45e6834300b629621d5c86d0fba0c9c1db84a90d461ed4278921c87331d5c348911b080a23cc47543838b62360a1abc885113238ea199c9ff0d7e48845d8431b86361ce439b8ade86371da4450886d07b6171a038c06d06e205fc0b88259229e00041998683000201c4434834306362264721431b91420cfc4f88351063628821a1cbcf0b622f82038c3430e7229a403885b112cd0d0e3b4888b114221b43ee8e030b6236d2199c32711962f32193d16d0b6216f46b1431d8e721cec1ed89fc82ff05fc16ec3db165505fe036800106e21ccc1f3817f0ef21e8439e81191d9a0b743ad82a71ece1e7c26b83f30cd21ad48b4817c85bb01b41f3817f0f423b340a6826904b21cf43bc800106e21ccc79a81e305da188416984d30ed2228419f80bf21a204020bfc06d06e205fc16e875b054e3b747cd80352372084430d89050cc10b760bf806d00022a1c080817d0dba0fe4767801b0caa380c2da8ad882ff01b40bf82a7129600d20bfc17f154e01b400088990ed20f542da85b1155906f62c386d082ff01b400088a70f9602fc86d810082fb282c2df817e8203174c2df85b1158102fe16e85bf0b6a2f2a036c00900da021c39980bf04aa35f408040f5824a35fc116817d037902fe036802f162e20042da8bd680db021c3b0806d017e03d43418ca0862b1d4c36b861b0cc2186c36b875321e21ffc14a849923c103d610980bf810e1d840368315026617c405f8189151203d218ac7010f250b7e1e3864485bb294c2d88a5685971dd43a986d70c360e3c74f42558d4601a2036c37300121ccc0368ec30fa23bec0a68d6104d2247c479819d0b46095214bc6210eea1d4c36b84d70cbd095625a89ad2096296436b879704b60cca11fc27904d202fc2228196847703ac69041d3826a29b435181d280db01b43c94217932e16ec4ac41ef93a209540f1d18f038e37ea0e5c5bb19bd071e1848d1a831b44a49104187830e412a0c5cdbf17a6345457e8cb6830f13e43da417f8b622b120bdc14f1a3610420b9c44514d9059e3528ffa82c71ccc79741598b0620da082c13500f5020e0758082810b22cc013400b9a620bcc5fb4009801613ec005815900d600246be8084812f135c88b8942810b1ccc6d58084810302043874085812e4132005c15909f20024082800b02b201ac04b8efb2099002e082877906e61ccc0048d6102b201ac00581670ebe22cc0a687a10f7e09e448a84f9010a3bc40b180a70475059e082800902b20dcc3d087d107d635842c1846f0ab63af44864105801235840ac8009124e00940c381051c520c34004809702b2) (ReplayFast.packedGroup 6 0x3bec0c5402b805600240328751228a01c40158009199a0dc48a7914d025e01942c487510f76036c1d980ff031e07a206dd1c523c607a2032c02b00e2002401a892b209900ae1568071005609cc2f8818a80570ab40158035048201c2015c02b0e6601a403288fd0a0a1aca032c071006a019413c80db0266413206dc18901ba1c741bb8c9a80cb01c407a87ad0eea1ccc0bc8171025e047438e837504b6326c06d8065041e0b8c37c92b703fd083e01581710e6601a43f486b2805701c43998777041e00ac0048371229a1334097811d04d20d0a015c02b04e60ab403885f1043d00ae156802a81b71e1406d81e8805700ac10fc035043e355a015c071026600aa10fc20f00e200d42ab85852099083e03880350e66083c10f819f001233341b8914d099a04bc08e826900c6358414387cd1aad0a1e3bb8d570ea23dc445980970f020cb40ca421f841e00d40cf8009220a41320cfc20f033d036e06d832905c100ae0c4817904f200aa107cd7d00e1053e1f8809f029d01c6038814d041e1e84134827906e624540f1821f00d62a5210fc3730ef21ccc09086bd00c61cac8ad874b0011083e01a8f65006a01c40a6826904f209920e4c455125d01c60e480090e6601c4107821f15061d441438f71066e1dec1aa801508450a1e0e480091f3a087e01a8f65006a083c09a8287043d01c60e4800906e201c415f87cd229201ac3a885a10d8e0ecc8dc840f0192143215fc07103f5087e0e4821e80e300d40e480090e660dc4107812d026a048403180710ea2087c143c26904cb01ec8b9421f899a0022107c1c9229a0022038c77700e108363118a6c801738f47208e392406002c71e41fb806a3d920fccce91c7a34c457e8bf683930ab401a81c922e507be3ab83b3235207e20e4c0351eca141414c81c917d21ccc359806883b70a1c21484668393067c15681ef006a076c1ba81c883df00d40ed87290f4a46b20edc19f031204d409087750e66076c1c8874b0a5a23320edc18902e209a401a81c9820a45ca0cfc2ad031700d4826417f83de47e40bec1f303c505d659c86db1e91059e65b8d9d1b1e36e46d88d150316144c1b6833b057d027e1f4879b033d016e55185b3158501360e4820d041e07e201ac7330ec200d41888ccd04e6002404387750d4a059c54686d70ea6186c4a08fbb02e238a402d84b700d2296430f80d912a616a404f804d025208d47fa85a3033a2bac432817505be19dc10f862882cf00d4666827302e20dd4080803504e605c41ba87270e3a38a402d8ccd010e1a9400487750e6605f40b3896d007e16a459a84950952112419184ca82fb1ccc01a8ccd010e1a94004806904e6026604c80a111ae0c040be85410952110c29b417d95c207b20bad05d1f9240f47f78175028d059e01a8ccd010e09cc171814b02cd016e01a8ccd00121ccc04386a500b601a413985f11941016e01a8ccd1c52016c096802e80b7016c01a8ccd0f25040603e896c80b71ccc01a8ccd010e1a940348008806b00d447e805a80db0e740ed405d8f5a1dd4394871d0f8a10a42568bbf01923d6a02dc03500ba021a01ac05b00da00d434f8941001203c63ad82a711f5022e09a8f8d14d901b602d84fb00da04040458371229a04840788445117d05ce8c58002811701b4080808b0aca05fc134864102e64532045c06d011607ec080892b000205fc12c896b05f6183c0be41fb80da0114080410f8ed22284436888b0fba35ec2de8db4811707ec0bf827904d2016c04581010d7a043c13287a0854b256c0fe426584d21ccc0b982a504ca0ba2152c777093d043e036810102fe09a413c86bd0116043c174914d02e6099624681ba821f016c080806d02fe09e434f8321229a04845dc87de8203016c06ac5050969022e087817f04f209a4045805b0d3e1ddc036800106e21ccc16c8037020224ac35e8703128e08d4310881b0e560eb42f180d505ee2752080c17f05b201b4087827904d2016c3bb800106e21d8439981010f420994169806301f207f4201871284cb14142d1819d0a12429420a841b216e41745ec876e82031ccc0bf827900da0dc43bb82690116040416986210e4a043c6b0914d0eba0dc421186c706ae1dac9158cfc8203016c0bf826904f2040401b810f00da1d848a685050b460fb424782c5085e2a62087c10f03f713ec02d418d88da0a52087c06d008a01b402d87990f6602fa080c00f08c6192c16240a580c60994013408b80b61f04036405b82fe09a4036808b229a05cc045817f04f209a435e805b0aca06ea045c06d011600d43bb82a70eb61ccc30d8ce106e20ec47cd821111aa02947b18924814b0dc451483b0811701b402d8101021e0dc40b88259031a022c27c89ea811701b41b8805b0202043c0b88259031a022c27c838a811701b4000805b014a0404087837102e209640fd808b031a1d7410b84f90631085e47b88ff0fb507ee51687dd07b621b4518899d146a2234030418d979a228c1648327075623da0bec60d07b6289a045c18d15ee022a087c0a500da0dc48a7810f029a1e8413481e2821f01b4080914f154e05fc12c84f902f90406052806d0d2201b41b890670202029402d806d06e207ec0b88259021e01b402d837102e209a48a687570eea15943998d6105a62edc26b8ed514fa175c2ef80cb09fa12d20fdc10100da))))) (q (q (q (ReplayFast.packedGroup 6 0x7e602981cb850a002c1bb837500bb1a846e840538e66002c02e80530a75017639386a100ba3f7a005c00b039607e20c3c271030d002e0c4812d001230dc096800a83a7074c0c0417f810e05fa0e5c0090312004409684f916a6072a139c3d91e61072e51e82690786072a134cb410b82293211fc64b0801088e2d78a42842f0e7c2d785b91679023669c8a91011a3412109c56912f105160a28afb166e0bcc80f4211915216d42df8b4483f7141c3e141f9842636a20f2cb510b7a2d020e9c3c319be16bc66941cb8b82329a0dcc5fb06a60f0c5d58cf11932215467b418f8ace337a07ac0f51715062e5ba85bb1499061e34a8d6c83032da42da8a4c82ff0f0c67b417d96a216fc52640ffa0d62bea07acb8717022bec59b92cb10a903b635e92868163372455540a5926229ca038d06f143d01960048039810e30da008c009186e002e4b98009801600441b98009054e3e6c8a680f71ec622fa004c733001600441b9800900e200e44288d6100220dcc00480710072019448a801106e61ccc005885100e21d4c3bc817f0c362f6c45f40998ea60e3c2eb850280e3002c00883730e664a2c39e87d10f42009414b81e280731ccc0088779001600243a9837300ca01c45ae872b023a04cc29189150132004401c800c813300441b9800b0e660a5a01cc73300220dcc0058ec3030201a404c827b052e00e204cc14d002100e601c86b280e3019400580090ea600441b987790e6601c454c81f31ffe1cac30d891503c501c6399800b00220dcc0048065026a048402c8025117d01963d080108057135c45981a08023002c008802b226a1dec3d48453001100ae01580110a7a002a01ac13510e900ae0158009001600443ac80350252019413989150e5219ec23c85590bbe17840384065801600244b4802b006a01941c48085926a03b44304065801604a4008873310a219ea01ac02b0022399c00581890e521c9c6a881b91fe900ae01a80650056421a032c0090f2a0042015c011104e002a008c00b002244d43a682a10f5200241b882a71f36453407b81932341004601a8011210e35f401a8acf002300ac005875b06e21ccc1538f9b076208448c5801100ca44341f383851ec6148a032c00b22de00aa008cb170056002c3ad8371054e0ec47cd821123161ccc80683af002100ae27c8035005609cc03285f1209901c6783886080cb07ec14c802b801600240c080350e660c5401580690d66194c826402b806a00ac58b8f64805700d40058009062a2ea41e291ed01fd002e005802b0e9e451400585890057002c39980650ef20dcc48a80710ea2026401580f51ac100ae032814d04d20dcc48a87a103c60214005806500e21d440a6827906e624543d0877900561ccc35180a50e7a2acc1ad91cb04450296042800b00e201943a8837300561b1c1d98403125902160388065010a1e8204cc551229e3b32032c00b150600ac399806500e233341b8892b0f9a1d448a7914d099a047488291a10d060b646b082ad1ee21b843c0877b178222cc26581e5019e178c05885c52156106c831408580161d441b88ccd00561ccc0908135025a46841518f71228a1dec298808480cb019455380711f3a002a038c00b055a002202fc6fb14b1002e0e5800b00be33341b9802b0e660a1c3e88d610732061c8ac405f80160dcc48a800b00e2017c8ac802a80e3002c1b9891500be002c1b980710e7a062401281e280e301c402f800b06e605f40524071806a002c89b807080bf002c04c87330056002412a805e814b1e84005405f80be0dcc11f8650813300d4399802b001209546d4802b00160dcc22780a50132059e18189d0814b1e8c2bb81b70a3a249204cc37303a60c144e8400b805613ec05280990012133412c82bf11fa002c3ae8371199a00d40c780650b6e38bc70e8e33042e3892052c2870132002466686830055026601a800b057e1e54843405f806a421a005c2bf00560a1c01a800b001233348a688fd099a04bc08e825904d2029402f84ff210d017e724805f1ca6350c5ff8e411c9a176c1fc8f6880bf39240b3805f0132062c7258e450bb60fe472f418b9a6a21ac43990df067227fc8688c00813339240b3805f1a8e0fe45fc88f705e6391202fcd39176a062c33588632441002e15f828700560264005908500bd002e04c802b11820afc01a800b11fa133412c81f883ff1fec24741679a6238e45fb81671c7907e60c78b0f0b62381c6928be71c1a059e1a88854801700d414382bf0016049441485b101ff334c1e28a0e801700d401582871182026415f80ff031205e41b3837704b2059c0c7800b03fe16dc0fc41ff8b6e38ba0fcce250742377a005c1f91062002a0c7cd15031e36e20b3c2590e3a0d9c64d8167221e07fc0f3822d058a0f145158a3311b6280a162ccf119f6236c6624099850e00ac39982550d0609cc8428098857f00ac33e8287805600d4120c4f9159d087e3ab8636841f22cc26541ff9a6238e46d88ce903f238f4887874706da104a0e5c4fb0055067e03681c0831f2f4c6d88dc31b7e0d4433582da831734e46988d351a8503fe35687890f6e0dd41bb845e810b02148e5407180ca1bcc5ad83c50395019627c802b8e6601c4015877906e6358448a8065033e00243a880f591661f34882800d0c423dc43c0921d09c20652032c0710056) (q (ReplayFast.packedGroup 6 0x30a05bc0110242002c1b88009018622442e840598e661dd40058371002201646018757016e1c9453682a9201902de02c800b002204d409083710e6600e202cc0b7001601640048361002204d4090875706e21dd43998b77029e03e412880c6829f04d428d852f00a502de005801102420dc43ba8733016e300c0a740b780220484005875706e21dd439980b70e56146c0a7c9130187133400540b7801602dc00840598016004409a812106e21ccc29680c320f60162061c00b002214b406187750eae04d426680f980121ccc20c40c79f061d5c3ba80c704a60c4c4fd40c78eea1d5c46640c380161ccc3ba83710eae0044296872b016f00240b2409f85e64242033c3ed0027010400940658e4a0dc40048733047a403202ec00f00d900161598005065d014e1f680138012494a008d14d0017002c1b980130fa20042009c00b06e6017402980c3002604b455340138016004c18180648027002c1b9805d00261d54005877506e60024399814d0f42012c1238bb7175a1cac1ca86151a8901764e887a080731dd4796401380260024005837302e200e402e809f010e019c061409f84da002c65d83730eea002439980c70d86237c34581c50f36009c03188b322a1017602e80390012002c1b9801302e21dd43998dc9143e00340618133025e15047ff8063016e0924571907b1d7e43d404f40b7801a1a8c399904b00120a2c058879715c50176005837300263b0c27b800b0e66004c3d688dd00161ccc00980690012017435280870f42019e0928c3680bb002c399801300d200e4004837302e21dd46e48a1f0d66030c099812f0a820b2c7ff8bad00c6445487a814e8073002c1b980132462030c08e80b702e20a0401c805d001900e600480130186049439980690d4200e2015c0091ff1006e08c8129004d004e005837301862744009873300361ac4181806907e9006e00d800b06e6030c4e8802b246603e2015c0091ff2002a00dc00b0186004c00d837313a2053412392ab03c5004e399877500160dcc03387530026030c0cf89e1036a03bc00489d1049a06640dc802b053d06e6005801300ce031c03241b586e61ccc7cb812100b1067e39986af0502184c3f08bdb033d004e033800b06e6002406189d1002624dc0cc40138016004c0a640f986e6002407c918e80270024005875306e61dd4399861304e21cac009918f038e4372033c0c300ce002c1b989d10606021c02d40f9838e0c7a033c0670016030c07c805a83330534005418f8b66334a07cc37313a204a408c8087060a00240a6819910de2eb2061c7a10015019e005837300121e844e880670186002c004814d06e61e844e8824700962eb40f186cd0d76179c0cc4067801600243d0837313a2019c061c3030071019e0058009029a0dcc3d089d1048e012c3ba8733175a078c30a806709ba37d43954067801600240a687a106e627440258bad048e078c1b080670332331c07c81fd0f361aec48d80c30f860b444b982688303445426c40dd9e32037205bc3751b4101360998f2108ae11144f2802680271b5c026400b8026002c00880b709f2297c84340b7802602dc8d6417f8012145205bc00b002204943ba87330f5a08b40f681e7016e05fc04d832b156a05c4011871d193505fe092822d21d607b2009c013010e002c00881250e6601a411682550f2a079c3528764828b253c76c4105878633c200dc7e1003501c61e38b18801701c456783d900120844038800b25461e4a038c071001618ec29a40718012002c31d8070801704140058ace803f2da42d98b4080171eb400f877511ce002c0828f6480172adc005405b80b617045ca4105803e002c04380090c361a9436b8295049a252a038c2110792200a026c2c10d760934349401f801625a4082801f00e21a3200fc00900161d4c3d6801f0616021c1b0804d02fe060451e906b069e0f0c1008c99028a334a0c0cbff1a862b9c7268e1105e606d41a69042820b06040828ace8303002c2508105001230dc2c9812d0e0a11ac0df92410462032a0bfc36115f62e1c59b8a4d25962da40a2c2f3036a410a082c08700e30c54005401f8f5a226c2ee86d70816007a00dc3e508e9002e00d808700e236a4038801b00161dd43d688e70a7501c60828071028a0f0c66f85bb15010516004818a80e3041453c807080cf002412180671fed041600d808681ff32dc0c78cc481eb084c4bd401b80161ccc35280690012006c0e9408d84da251a038c009186d006e00587330d4a01a4009c009078e24841ec85af163d002e03883f500361dd4399849d00e2021c29a80090016004c038808716ee0d841ba830d00361dd439987290e3a150c3868389025a0adc5758145157101c600d800b0c0e187c5538053a1c6004200dc01b001245cc10b83c910f5006e009800b06ea1ca40048053010e25ac0c080ff02fe0d34038866f080e006a038c25f05b60232029c00b00260dd4394800907960c1c1b08b7700e203fc07a8053209903d61c48f83062501c6009800b06ea1ca45a9810500a700240fb81b702f201c40278e368027002c0048053037209641c48285128a2e0c043801309f603d20dcc6ad0e4e391a029c05303962e8207ac1b901e9072e0e5805300162e841bb83750e4e1c7439487750e663f7c22c89ba80a7002c1bb8053071207e4489906f0a75) (ReplayFast.packedGroup 6 0x1b46eb410986f2071408b815321ca0422055c0390ec202ac61f4197960a15b474940ab815605d20c8c3d1092d060615192b082f31d5c2028763223105d601c813e828722d443b87610286225a0b5c3d1055d05962df8922829f1cec39c885a82871d8458a842102860fcc5a1878d07a63a8a0a1c15b0ed6360493483790526170c3278ed322a60fe469b413f87a236ea09cca550ad22c1207ec725121e06da077c3d9090503ae392871f0b9d038e09f81aa81bf14642c0875d02b61c2a061c2c911463b3c19340b18d5e2a32054c305032d02760d581a7040a05aa036c82501bd019e3c281ed045a1ed201cc4cd007101961548f9b059e01660ab840e80af1d8400580091201014e02a8028808f0154043403982e20ddc1ba808710de3f7a009c3d90a7d00463bb88cc80171ccc3ba800b06e2016400980530022446c88c81c5007232ec17f879f16361d5c202914f13a500e62028775001a2b8c468821d1232139440e809d04762692008c05900222304009800b0eae1dd400480390142011c08e805d01d200b40f4805706c9017608e83710e6609b42a087fb123214da023c01100b200e4050800b00a6453c3f281eb0406017201cc0590016004c1b8873300722144036403980b20044005801306e200243998047023a04cc097803911a6030c42f828a808f002c02c8053229e1d5c1b8800902f22bbc0338dc90e1e0194023840903620ee2033c01110be004a008c00b00b2004c03380110e660dc442880d88023019c0298013001601648a7875706e2030c13680a90b4600445ae80b10a8102de1ec8980812b025477440b18e661dd458e40a9801624ac02c406780161ccc009837100ce214402c806d80222d742a082a91a95019e3ba800b06e21d5c02c806700a6453c2d1801300121ccc008811d025e2d7401c806d11a6148c26b80c30516174401b88f517b9019e00481330ca2245c6e480fc80a70b54005401380161d5c1b880090026101488c88250761004e061800b00b21d5c1b887750e66004c008811d00a609b42a087fb116614da029c00b0eae014c0618059002204bc1b8800903620ec4204892d0027002c3ab837101860024009889102860ec2009c059002204cc00984b480cb07348f7401380a6004c061800b00b2453c3ab83710eea002439987ad00d21acc136832b00ca04743ca823d0ba101963ba81eb1936008c083818080a7030c0058059229e004408e827105021d5c1b8877500121ccc42380650729004e061800b00b2453c1b8877500121ccc009911b1d86446429c8305038a242447988470a8234fc02e81ec8027002c02c80c301521d5c1b8877500121ccc008811d025e004c35183b700a609b405080d90ff6083a029c757036202c43cb83b08027030c029826d00b200440978133023a002c05480b700c6004a029c7330016016406180a9002204cc3ab877506e203bc097811d001202dc8a78a1f175a0a2c0d880f900a6092c1d883b502ea10248ec84c10aa61554070848f01c607a202ec0eb0471014e061800b00b2453c2d180668027030c0058059229e1d5c1b887750e660b4c2d1805d00a6004c56940fd81ba1c3c0238080815302dc8a7875706e21dd4004873324620a041388615015208f4395811d02060ee4083840923dd02de8a7875706e21dd4004873300d2095435286a11b9202dc09781b101f20ed48d0854d0da102de3ab8c9b01b9025e18084b0811b002405b40598016025c02c808d02b61db40d784770e4a3bf43ce8ed681cf1344965408d801601648a6812d154e1ccc3ba800b06e21d5c04b80c3011a01648a6812d0232039c1d2803705021eb447380fd01de123a07ec59d00b1039e005914d023209fc136875706e21dd4399879f206e006a046c00b06e2016406180970eae1dd4004873301ce00440968119025206c404686ad04220f6402d40e78186025c02c800b0eae0dc43ba8733002204b409480e71ffe17cc48c84d70341039e1b887f501f10236309808d03e1025e00580590012025c05bc93b0999026692d80ad131d025e00480e7001601643ab83710eea1ccc88683b5002204a40c981910132030c05b826d012e07fa05bc00b0eae04a409687750012287c7ff80f881531a840544099801601643ab8371076a00440c88193025204b488687750e66030c138808d012e123a046c63500d90166046873300160dc402c80b701fa030c13f80110eae1dd409c84dd0d8e1c9404c8aa682730aa4399813881fb002c02c80b7011a004407e8009132a030a09cc37110a229b207ec75706e21dd43998613123a137414284cc811b02dc0058371175e016405b80c3011a09b4399800b06e221445368010816f002405b80e79122030a063c371041a206a05bc01100b2002c3ab83710eea1ccc04680c3009609b414083b502be1b1c40d80630c4a135c1ce85190afa201c24780e70b4d0236008805900161d5c1b8877500121ccc06183b502be1b1c28c839480b3002c3ab805906e223c202cc01100161d5c1b8877500121ccc02c80c30096023409c84dd0d8e03f456680f91216464a046c04b0f561d5c1b8877500121ccc09091a103de22441228409113a300c88b85050bc90166008800b0eae0dc43ba873300b2030c02584dd0d8e491c204892d05ba3d9202cc7330eea002c1b88011016e300c02c8135011a))) (q (ReplayFast.packedGroup 6 0x483c8f1408580a602bc5bc8084815f014c282817900a602bc27c80530ec202c42de8a5523621224369417980a602bc0a7c22d0b3a01f40d481571219037e1e883d9161902be042805301be093c358859d089e00fc057889100d9037e3b080b10b8228ea057c6c907522a5c1f64085810a13e40294085836e09d4133823b0495014e3b08053010a44e442e8053010a02bc27788b6815f014c042913903850216029808501be02ba074c6c51b020dec11e40df88f609a2057c62718ae06dc2c0827a812f203c4099268810b014c126847b036e099c36f40678d321e3c274858101be08541048d81006e263a029c05314e2025c033876100a63a4c582856d0002053c3b4889f10b2437c40c8b150b9a17241f98e711089019e3b080531d262c142b6814f0002189c04286b1012e02845388731024e1f940f580e9044a02bc8b1806702f20cc204bc0530ec23a4c2dd8a3a810b1d843b488a110da315c280808508423e4c44340858d4a049c8d8884508ae1114392851d0d7a021404b405384a613ec1298359052a09240a7800100a6218412c888b118d014e000825306b2061414a824904aa2284436886104b218c43ee805284a70a5c14a800104a6071a14bc24d052b0a5410ed2450439087e3bb883c8197087c065429583021402145c7b30d561334136873307de3e1c3818abb2212103c00140938eee1a9448c8092850f0f645a641718eba0dc40b886c703c722441da410f8ec2067402b8885113e437c450886d0e6e074c2de810f05f61f740f18d891b461bf4688427b82b601c457c8949127107fe5db84d5100e0f7c49e40b9899a09b413f914d176e0dc423b800108462a643638e8f017220dc2e183f303fd09a631983d30a8d07d641681f50db2471a05fc269017e315a13cc75b1f3601641d84269808a1d8412fc0b10b723a4a12ac3d11ce50106020844909520c9426541c380121d840e181dfa3d620fc09182250456162c0ad875d03be032c9218beb081e48420b5c761029e2a7495d8b4902d616f43b4860d05f634ec45382590f960d22129c14f04921da445088a710da1f2c1e8887f04a61f742db8259069231b2129cc45188226c43ee424f87a223a2126c3d10a8d092e004813e80a70f44029424987a2281a098c21d00121d8469d85b90175026e38d87190376095c21d82ed19a1014604d827500ea115c0988050848f00841bd82a32341090e56e8902843b01f48d88597108a115c22287250e5214744aa8ea70546095c1708879102e087211dc6bd1b0d0606358844f00fa165c95681bb007e046c392872908ba3a9c151818105c226bc17c423981961024457423187a2432a113c2230d920ea438d87210e4a1ca428e851b02621444293422380fa1b4a10ec597024e3be210bc4a9004d084e0058f54841f3adc016420da0824492102c53709520362101d283165907e638b8656810b1a94042870f064a139c0fa4071804a3c32017c3c703ce07e4004807112e600bc2c9812d0f8d07e61e383d103f1080615e87da83ff159440441fd860605ea0fcca5d0b6a302a0f7c5af16cd079e53a85bb03cd07a61cf85bb0445079e2d78a7683c71a941b985f70606210a0f0c3c7241907763d0802b06e627420ebc7dd102a21aa05bc3db016d031e3bb85191126188406341d5854639920e9c3db07b225da09ec13d113106e61ed92cc836f01c4266819081cb03947c340c78eee031c41a407187b206dc03881b70ec2170451e41b787a21d840048b11044106d61e883c7181106be3068341068a3b8c3ee41a1854e3fca0cfd07720ba3fbc0ee8a388333188c8cf410d84de1faa021c5af0bd901063108b26807f146c333403d8aea18f200bc7c30ae20acc02080171d5a1c8c01f829b0e42010c0db8eb1021a1ddc3bc830d1e2a3c6c00c877d05f212cc78f8e8b097600f477081d7153e0bcc542417588b62e1209cc477074903ee07d92c68213165c28540e5849e1e3a06ac0f907ed02c65658f4c81570dec66c4085a2a24af42564053985e10f4620404780a602c401cc05316fe014c02380390ec202ac04288968157014c0238039010a02ac8718a708157011c0298085007205d43ad8a711cee08b416b40859cee2f0c15382e701ca0d8a029c0530156021407e81d481770f448fe408588aa014e01c87610386014c0558047237e02143578e7f24c6067c0368719221a1a52042c053237e0214084405380721d840e180470156014c02a80d5017604e407740bb80aa1abc03e8fa71c161c9439381991a5e0aec0f080ba83331c9c3928971033104e605580530d5e011c116859d021201f437241098072315a06acec924361c94393871910de02ec88681c505ea3d7411e405380a600e40e340538072014c2238459039615940558039008e08b408480d50271042603e8c7f0a220b9a03cc5bd1539014e01c81cb00f202ac02a81cf00a605b42ce830b037103565bc8c5680f300e40e580d500aa011c0558691036a116401c8053045a16740848695035e170c03c814f0ed2227c86f81a080f31674116920f131e175403c8f4483971d840e141c787a230920e1ca9d0b7a34ea0dcc489009241dc84c8fef062e2c4a0dac0c1044e070c90381e8835f08b40d74111822224320d7c9e70c11068645183271d720b220cfc09b024623620ccc6af05760de422c886f0d2a) (q (ReplayFast.packedGroup 6 0x44ec4f44111879e31c2087c9ed079e3102086c83918d10426002800900620424085c0ef0b623e8a084c109006200240028fa30b6a16cc4918d3b089e089a084c005001200c407bcb9d0b5e3e8a077d19113e503b67bb83cf18de03a62db8c4680bf21ac43690df111a017a072c74114a100c601880df8b3a01f402cc0591219035641d9220817f36346228da717a237146898dbd0dfa0dac17988b5105e3502018c5f50061017e35f805e806300c4002908680bf1e9c72b405982ae13b2018c03121c600c402f803f80fa00fc0958059047500fe2c99287037e147428d84571d4e00fc08a405f806213e401880051826016c02f80568063035400280310b2e06048a4917280b3099c957403f854621e402c4031817e165c03e92ad089e11ec01f803107d9010e13780428063046c095807d0eb60a9c2128bb90061035692280bf9eda00148d6405985460b3c02c8d22817302e44ab40af84c64932039c2a71f35010e0868043174900160028073015e00241ed83d9037202e62da897c815f0014039800912560f6c1ec884e80e70f6c1e880050ec201cc49185b5134d02a67cd80f7234101ce0028073153a0f441ed85b1134d01ce1e8800507b601cc3b08897044e113c5204073800a02ec1e883db003b16bc4d34005803a001431380730dd6026e0048fa080e701cc27c809b0ec23a4c3138005003a019c38a809b803a31d404d8627000a0074033824c8137077c00e408b82b61d748f5858b022e048c0138bb708de157a042cc710b6e3122039c627000a00740338c57000a189c00e8067027e00745bc807281030dec0ea407387a20014313801d184a019e23d85190b0244e4398815b0eba000407281b715f2019c3ba80d4803b01cc1ec801d229e01de0048210803b01cc225801c80e7007427c807300eb1d241e8912480e70014039801d00021d84313807705122c142cb92ad089e00fc03a83ed24b6066c0cf856d09f23a4a03ac01d0b2e292c1bd82a900ea3e6a03bc01d0b2e292c12882a31a4601d60ab892c80e7491400e405f824e164c11692950da6292c0df872500ee3d1c0f684c322b20c14251401d803a01cc8a7805e80e700745f883d12265007600e8a79003a001402b819080db3a8c2994057845a049c2bc86d2803b01140028057003a14242808597024e46c442280dd195e36443f9844521d20034054869f031900760028761003a097a02bc0570ec20014000862700da06dc0d08127236221147498b050876115c08587290a3a1af439d856d20d202041548199084101b6144806380fa2b4421240578ec20014000805704b206dc00e91b11d262c1406f843b0ada04f202bc597000a00043b0805720ee00740cb40578b2e0014313828900fa015c0d381ab02ae23e48d8822b0b360a8c1b182e880af049c280401d836e049c8d888452452111422b87250e52147435e80810546095c054800c800b007427c8004803b018c00e800903a60074031805700120f6c1ec85bd12f1018e00284f9003a453c02b805f8012004a02bc005003a0106266826d229a012c03d400580da007400480050d62074c031892b00bd001600e806d099a09b43b0800b00121ccc000804100ae24ac03184fb0f6a084c946807f061e0012031c01d001203ba02bc041003a01b402b8737099a0964004800100e6018c03a80b902e101d611a8761033a168c445821b20b9018e11a8761001613341368259229a000404585651116086c787920514d5017e2e081b880830074266826d229a012c3b08777008224ac08e8c2100c6254402f821280c70074036805700021d843bb83710e6613348a6804b00c6320c0ce8885113e437c12c800903a6043c2de80930d6a0b92020c01d099a45340258073154e09b4020894680e701b400e800900e306e42e081d280db00748a6812d18e50146290929c803b01b427c801d039601b402885830a320442036c01d017601c400e80bb003a1d84028847b00a716e469d40518ec200740298051153a16f427c8d3a80a31d8400e889700e61d6c12380530b1e01b4028824280e700740298761000214140398a9d02d60592039c01d169201b4029858f0ec2007444b8001044e01442228243129200841518267048e48fc2e888c7173e1b0404d406d80a600743b0892309f22852029c01d00e6007405d8761112e014c0368f630eb6091c15380510d2e009c7cd811f15dd014e00e805300e702ec038c5b71539014e00e82310ec2225c0298359169200041188899114221b43068761112e18ac17d843b04b20b8c17582a300ea12344814053803a02ec5a480011132229c3e588a110da1d8444b92bb1a6a0964029834900db16ec4914053826206da00ec053003a152400e85a500a5007603984f900e6167403680530ec2189c05885bd14aa141c03881b7045a46c409386d3034a115c7a380ed02120e9c17f801c80e327d43ad80711b220a344a482a9076a0ec421691f280e701b40008b050e761d84749856d0ed2227c42c805300e61c542cb825113ea143c22e82a91a46152c8f94073817e01b6029875b054e44347b18ea70341014e0298505010a037c39c860d0c4e014c057858704f6056c3ae80010ec201b489c822d0f2a083c52a898f1e120694058856113ee01cc08b886d02861b9c3528063032901b60db86b108f606f4074806d1f6a) (ReplayFast.packedGroup 6 0x14d2008c04503021ccc01886270022005c015804101b2147c23c8f4313262ff44994041a29a04bc266837103623e6c0b0890c8057005c008804503020dc4015914d099a09fc1368bb700821b1c0ac402b802e0044022818106e200c43138b550eb60dc41f1851904162c2c2bd81fb099a287c0d888c51525005e0228181015e001400b892b01a1005e00b80110eb601140c08371015e002c01880050056453405484cd006e017436383b302fa070c02f87790166478c91580b5029205dc2e5405f800a02bc0cf818106e21d6c36383b307e6453426680a9006e00c40b8800b0e66127435881bf0cf2080451b80e5140501760c0802b099a09fc1b88011229a02a4154807b008900ae0c083710062189c5aa801103020dc40188627229a133405481350361005e008875b008a06041b887330062189c3bb861b201a1cac1548017099a45340b2854100ba1a9448c809303ea454436c8325045e2e9c499401780221ddc0c0873306e21d6c30d900d0552011400b8a8f2299005e39987770c361cac35e851d026a058c1d44011808a06041b880af00161ccc018800500561d74063892b099a4534097825900220324136805f0316075c572823d00fe0ec48dd801681931d740c08371015e002c3998031000a189c06481b10762017c0cf818d0ef246e41af84ff0f8606a20c6c49d02e316f40c6405f96d216c45a840118302031c2668259229a04bc08e8045006200ac3ae8371015e002c39980050c4e36ac00881bf16ee147c5db805f01b209140e540c78062060401580c702e103265bb8194818f031c0188181008a00ac057800b000a189c064828b099a2ddc12c81d681930114063802b0af6082c28c803103021d7431384cd143e03e40d888c503f62a4a063c02b008a060401880c702e100ae02280af0302002c3998031000a189c064892b099a050412c8717005607345bb818b093a07920e6c1d7093a07940c685bd033f0f5c4f9402b8c4e00c40c080c91256050438c871b099a09648a6812f023a0114057800b0e6600146d581bf16ee017c0e686a504da067c0ea86390056485a0eac6a515360b44159880b176622aa0e6c7331b5604bc0d881cb86c20752064c045015e00c431381bd0192072c05780050302002c1b88031039a133412c826d027a1c5c46181d7837e392402f83870385073605780050302002c0188505032b039c1b081ae819301140578031039a1ddc0de804503020dc4057800b0e6600c4002862703c61a94266825904fe09b409e8719047a07cc24e87030d8e2a640ee836f07e646e43e1840f019212b421f819506421ad41688b8f03ae2e020f9c181099a09b4018823d04b201141b880af0016001431381bf00be07cc363836f07e60f5c4cd4201958e22b417b41f384da09fc03d41e3837a01140c080af00161ccc01880050c4e133412c8dab037e078c02fcb8f00be2e020f1c7331b560d8402581b103ab07ec16841cd8c4e072e2828b76831b0f5c4f1418b8cde0632022c0af000a06040c5914f008a36a20e1c3d7145d06361eb8a2a831702bc0c08031000a062c495818d07ae3dda0c5c0af006200140c583d70de506fe5c583d7146500d60908034837b45340c041af8dc206ba054c75b015106be72490ac8353029c051419f8eee0da411e4181815e067c002818118c600c427c85b3016106060cf8181015e00c400281a9035d06e60dc8bfa835306a45fd84f9037316f405841a9a48a06a20dbd24500ad06be0028031015e3ccc2da908083571704058419f800a02bc0c0819f18de45d42dc8c35248a03a20d4c0b10b6642020cfc0af00623a4c002819f006202bc74981a9030216e492280b0835302bc01880051d2616ec799419f8b6e2fea0c6cb750b6e2d420c0c0af0062225a057c751109a02ba0a0c3710302453409e826d099902be3a88141033e0634639819f031a02bc266825900622a9c25a81a507ae283433c83530dea3b44446843b10da08144198114834b06945a385b116bd06962d785b71689067e0c680af229a1334025826d0d7a24ac4448042831b17d40c6803102ad06360c69148833b3aec2488684831b16843a891450b6e00c42ca8143831a0f340a1419b87ae26820ccc977079e2c020c6c18d1605064e0cc8193228906661b881e281831d440b7877b055a05048a683710e5a066204ac75102de1dec3c08141099a09fc8a683710e5a186c271872b09ba2f6c06c805d086a14348a880c1039a02520cccb5d01b21cac21a842b08e2401c21b41978cf21cfc35f81af111e1bc41638200831b0f3c4bc414387ae268a057c5f5015d017e02f87dc815f1d440188627015e3e740a0814306e21dc40b28b5483030dc40b2813f053637240bcc891234105961b884cd229a04bc08e81b12341050e01881570c4e0a241b08c2d02ca05e41e7814282f316dc4bc416582ca19e41a7907082d716ec26f416587ae0f344c6415782ae0f5c1e689a882af25fc1e78b08815f09640188627099a02bc12e83cf07ae09642668751006245142ca81438b6e2c0a09fc1f3027b08f474b91a0815f02bc4b78261131904c61be9278825738cc2db8dc6822b27bc2db8a1682130f3c2a34031821201ac08a8031001204ac2db83cf0b623162095c5b72031047e1e78c6c822b04240358109006200248a48595022a046e1e7820c822b)))) (q (q (ReplayFast.packedGroup 6 0x17e00280170bea015c01c92450b55015e00280a4802b1cb400a40399c1e387200bc007002e01ac01c82770d024a4c0238d3b0b7a03ba01cc01700d600148c14017800e005c13b803900ae011c2c84057800e4a4c00b4039800e005c9498866802f001400b9182802b1dd43d490ec800f005401c8005192a001c0318acb00ae470415c4057802a018c0c8405187a2404a01cc039000f00543b08897000a3cec00380631a761a0403c401580a20054003805f1826018c02b81b880c713e4003405f802a0114003405583320f340cd4051800e00540228c1309f206ac7af4045a20a225a020c37d00a1005600a803981be001a015c2191b6d00560039105021600543408006802b00140038015005636c400285bd09f235e2015c06b000d00560038015000a00ac63b82231e550056003800500d6005456a402b8ea21f4a00ac5b51bfd001e002802b000e005444b8c95007204dc27d81c68073001c00a8093002a001c0158e93112e001464a8039160a15b4000873b0ed2229c3e590db011100e62c580411bd200e2020c45110be1ab4397875d02b6162c0758de903810056003802b000a277c7498897159e16dc8e08bfa800f00140208007008a005405d8e0f0102056c5e4876b0a12025a022c0070082015400a80bb010220fc8f5910110c209f45db80d30d3500560208055000e02ec0538074800f00540038757015e0152003c007010a001c00a8041000a3cec5cd80450102056c41f858b23d6022c4708573060e440456d80991fb1001e020805f000e00ac020805f0b7616e403a861908aa34ec05f91ce80bf01040028f3b1736018c002900f00020c741e88c4f06a215b43b488a70f961bd2018c5b71745005602080010056015403686a72302019c3ae805f00622f2415d8509002a008c0af8113076a0fcc04b8293173e2d24463864f0d820bf2033c04100aa01b401580b317921a9c15d80730b76019c2208075017f186407e892280e7008c397875b09ea217c07882a70c2601cc2578ce102ba05ca036c05500da021602085b721822a740ef824c80db015401580b300da2e7c053808480db02cc0208055000e00042dd85b70b72019c200806d172230e453180bf184d02ce1e8804080cf114422a8c24800f1cbc3ad8f6310be2394153861322ba001c01c4055808200147274041805600140208e1d00ce01545e484f50a12032c5ce405580ce00ac00280411c3a31bc5f98e2f00aa060c0e88e250d2238ac35b86111a5603241b582f3107e02040458687220214a418484150dc6424a033c02b000a010470e80670d4e2f248c082bb01661d740af83b30a12025c5ce40b3805600140208e1d019e2e72033c02b008238cc5f98c6f000a38747178055030607447128e2b0e7e019c6958379173a20fc362821907e603143e440678c221cfc1b58f1311060d1c860920880ab01040158e2f17e6001470e8b9d06a2029c02a8e2b1b52355c006885f180a34ac0638e2480ab029c06840418082015401580670d4e460415d8509002a008c0af81130166025e41f808b25a9019e020802b000a31dc795883f0102056c2c5808b15b614a404b8860808300ac002804118ee019c07b40af8d4e2f2428482bb09ea08e2020c0550056010405780cf814e421a057c5b909f634ea02ac0af0056015407b8081011645d2057c055005602bc06480810116468a064c02b0167430407640af800a02bc040808b101902be0028f2a80cf029c074405580ce1cbc05787570eea01545118f6311ca0a9c30980f3221a403202ac0af00ce00ac06780a700aa1a442db8d571b862f4c6dc8dbf0192345202ac72f0eae1dd420080550c2a1a84228826b057602ac0a9872b03b64734183400780e60ec4079800702060e8a057c067019e02cc03380cf014e00ac06d80af001a36a206dc067019e029c01580d1880211446ab40cf80ce00ac2dc8d3b0b7603b42288923017f03f45f640b38eb606847b182a7221a03ca057ce490b6e04ac6e18bd31b1e36e468a8dbf1d02465478940a78b2e18640e491651ec62804309826b190d019e0158005234d00c635391810e5e1ddc30a803100cd024e1e88e5881130f64574405f80be39da033c6a7230201542f4823f20f1017e13e82a70e22252493d80f2808316e42db85bb00560014020405d9a063a3a022c0051e76019c5d1404195aa36c46bc83cf248a2892015c5f5055a1d44396800500ba26ac3b8816f0f021dec055802b0c2621f40208a8c8057001402e89ab0ee21d440b7877b0f0202ac022863d0f9a055c059802a80bb1dc43e6802b002e3e743a88f710f02024c8b582bb01560054057800d0166043402e805f017e0ecc1f991b901b6395c04480a7116a301419f82cd12ba1bfa05fcaef02ba0eba059c00d0b6e033c08780bf0c5e02cc6128a5b13f214cc064cc0506a2031e12c88548167003408d81151322273c30882f306d60fe434340af8e5a185402a92ab0e562f6c08380dc802f00147ce80170b6e22ea049c75102de1e0443e8a8d0ef6184c39682a711c6338421380f280630de4018402b80563e74084894d12c5017e0888a1c80bb047c50c40458ea21cb402a8615080201062a78bc1201900c60f8829d009e0b4a015cf9d021205aa00bcc67079e284a008c7510e5a1184295844d1fad00160c08011229e02bc00281bd025a) (q (ReplayFast.packedGroup 6 0x495c939400386a60d344cc4001800e1ccc1b88001003e001439087790eea0624266804b002e0044138877d0eee217c23b869d23ee21f48ee81ff10de000c2c1805c802f1db437582a92456006c23c8772800b007c0008007000a184c4cf84cc800b000400383710e66007c46480050dd63f4404d40058002001c1b88733003e23243ae8009000a005c0238041006a012c018826d01b2009c58d85630b124a02018c0070012007c00083710082011c025875d01f206c41fd8f9a803f0004003808d000e000400f914d00a61d741b8800900621c7c266804b04e200dc01d8039088100ee1b0803a806f1f0c01b91bb076100ee05e84150836024405a80ad014500c6003801f000213348a68009009609c401d899e803f0004003808d002300040038009000a1dc400b4001800e002400880011552002c00f805322fa00c43bc917f1bca0d7c0248d6e8063004400f800706e200048be87f50be6062200fc0070012001400880011552005c8a78371031204b43fb4001800e0004009c2ad0015000602080070012007c029836100221d6c018914f00261dec0b784cd007e00dc05e80e7000201fa01fc7790eb60dc40048f9b07624b148dc91790145004e0188041003e00443ad800706e21ccc3fa803f0036135c00988e2807f0dc4138814d00c900c602080070012007c029836100221d6c1b880a9099a00dc009877b00fe02f40b7803080271d6c30983710e660aa43fa8bdb0a4a17cc09c801280630004073401f8022001c00f8051003e001c0208119002204a43cf914f0eb60dc401f8fd1006211c413c866902ce401a018c0070012007c020812d00620114266803700b20024096859d008900fe003801f008204b48a7801106e200240028361007e015c02f8f9a80af026c0034051a02e002a018c01f202e004200fc011000e00240028017228e001c00f80110eb600240b28005002e24ac04a80c0803f00140038009002e010400f91051591007e008800706e202a415480050012005c3998a6d18061dec158401397ba10048034011800e004c8a784cd229a012c08e801f030e004200fc01f000e0024009914f125600c41ec83db01e900c6266914f0022014c0048371229a04740bc80010ea21cd438b892b0ed2229c3e5803103a601441ec85bd050e2d3c5768061169501461b8914f1256453400484cd023a05e438b87190eae1d4400880311122014415283f30185014626686a104e2014c55040318d5a13e4109401f800e004c8a784cd229a04740258011030e001c0048013229e13341b8914d023a05e43a887570022129402982710b3e039c1b0803110de10043708e490012453c2668371229a04740bc8751047a007c161907c8063039c1b080310d4206ba018c86f1c7d004e003803100ae0024028801280bf4b141684051800e00c402b8041001204b40384031800e00c40288057008e09c414282651ec9015e32d80310d5a01040038047050a09c4028800b06e20024096807b024204f40c387b503f101564c3835112dd014e14084cc80a300c4003804100121d4401e83710bea04fa023c4cd000d0116002804507b239aa022c6cb16d901068a680068063001c0188011001200148a6812d007e0f64003914d025a0014530403fa312291a018c00700221d44004914d03261332008c009000a004400bc0b716f60f5c512401186e200243a88141229a04840bc84cc800f00c4008859d000e00146098017007e0104357875b10fa2a343098e0b015611646288c7b02a636dc1d981a7236603ea020c017002200c46098007000a00fc0238017002200c460980450162001401f84550b7a0102022c017002200c46098005007e001c2288046807f32544ef40318022005c0224011802e001c0188011007e169470586af007207640f88283007500e601c886e807f005c44b87710023005c0088e930b5e00fa023c6af16fa0762008c5f5000e00c43578017112e055c3a880510c2621f48a2816f0ef600440234051802e055c01885b900aa05d4023c5b70285010652a8bfa807f01448fa403b8e5e1c9438f86170eba25246cb8026807308f40234031802e001464a8031002e00144ef4031802e00142fa89aa802f00c4282800700620d6400b80391896018c13b8fcd1cfe1a54175848b08fe4a0201cc007006200ec02b4031800e00e4018803e807300e4020801716f2005c01c858500a61642020c017007231d40298007007e1abc13b801700721a0473f82bb0276111c22c815f0082044c323816880a7001c949803f802e00e42c2800518ea460a01cc007007200c400b803f0102001404580a4807f00e40028f3a8073001c00b803900a6056c35782770576162c03e86d510c200fc9284053802e017c3b880531739017e00392930073005c002805f0072460c040883f011614a447640478eba04c2018c277008d005e003803104ee005c023cc05008d005e00b800700ce304c01880a72526053c7b24067800e00c413b80170072029c94980471aad00fe6db81a7040e045c11b4031800a005c0318c13007e01b401880670b7a2772033c005182601b42de8d78807f001400b8063182600fc8718c78807f018c00b80070f0e00fa031c0630062019a036cba31b61019e00286f680c7005c003821d00ad00e62fa8016806313e400b85f5000a015c92280390062) (ReplayFast.packedGroup 6 0x16400c8311083e008c027804708fa026402080070f06190c7ea84e10106073c047809b01c20c9428690e30925020e39887332226025c04181a68137010403e8e911d3a3a9406b84cf01990206030844300b3013c04c87330082000403e872f0e5a1cc43c18463090e12dc26384fd09f213bc17482450b360c441978ea7028e026c0a580811e8a054475081551d2a3a0c3b3839701fd011e3978731085212fc231403780c210ec3968733013a027c27c807500ce1cb43998731008a1cbc01b8059013201f41748245014a3e64335804710823f5401f84810ace3e42052c72d0e661cc402280590132000403e825b10823f5401f84810ace3d643768f8e813b027421d80a38e620264247859d0091027e397872d0e621ccc01b8045087a019204ec07d05d2091400087fc80fb1cb400b807d00c1026e73d81471d4901f6398807d09e6012203ec09b0b3a1414283807d0efe0d8c78382291de6345a04dc731009102663968016805719ac01540979b6e038a02ac0550719017e45c87cb0f15015628280548063366435c8d9a8017002402240078786002c1ec80068017017c00580350129002e1e682b50002010400e8031182e405c2d0800b18220e3460c8c15032e303c01e809585560122018c2b50061024e0008b1e81230004605408d80024922045c013055a00ca044c08b01123192045c00100122dac1e18cd48113000491240858c8619fa040c81106b900862d0807d0b1a405c04e802112d901fe3a18c5280f700d4024407980820072039c3bb0019004618186a5119e00441cd81b280d30dcc0fe4067809200040178d7d0ec201d43b085af0065018e922801680830f140b6805e806f010401b8c7680bb0eec02f404b803a002400a403b807628fc2d98a42807716d42e08b3c802b00ec001c0030172019c0a28048800701cc00f806313020174001866b00f1000e039807b00ba019c39980b90f6223744ba8985009601a400a830b0ade25bc001809e809701cc00f807b00ba019c03189810e6602e43d888dd12ea26144c591d300ae0fe4025896e80f7019c3bb86a31e02017203cd147130501ce02e80730e2e444403340739eea25fc2d7897c80bb01744c44063802e01ac031804880ab1654024401f803e07bc5b9400b8002002a01dc00115fd00e600081e0806f00047314033800232f2014c66b0971007e0148987078a007a014c2ab17160004869401f80022ca2006c075001a0214634400d800200dc006801f006631bc33880290cea31b40c28359161100ce03d8036803f303401b807300f231bc019801f00f231bc638800d007201fc636833511722bd2019c03b006e01cc03c8c6f161219cc6368033069500ee01b8073181a015463887d7116a220403c8c6f00fe007e01d801e80ff01e4637800d0782382c7e68e7f0a661c9c01c8c6d24060bb4437929307e2071487d403984ee00e203cc00d0ce200a433a866d18da0c0c03f8b0880e731c46068037001a01cc03c8ef7116a20bc86c83c305da2c2403d8c6f0ce219b4636807f9eba319a03dcc0d07862c24321800d003e00ec7058277020100ee3fc803a80f331c400686b50d7e31b402a85eb171100de03a803718e201ec63686bf0002303457a88b90f961bba01bc0750936022a015c7470d7e0202006c08b00f231bc2d0800d072231c2006c07918de168403f8c6d006e0224634800d17321cfc35f808d181a2bd41fe8081117a015401d833d00fa1a8415d802b0839023603c85f518dd022e00e8001078a3032044c079011231ba006c07918de0034044c01f1bb20122040c3fd01a9003603f808118d200ec636853317323b6c039800d14cd021680b801e810301e4637803d009101fe03c8c6f00f70e342d0801e80a70ffc02940798ec201d60008b8880ab01540008b2107762c2202ac00107860f34606400380060152039c001192201d460f807900e501d6004800100e901e60048c1f0776324203acc9107862cc2039c3bd166101c603e802680db1d343e9401d80da01ac00e406d80ba26ca00ec01d1351019e4bb85b312f90196000822080c31cb4399802680af1ae402b40078002001a00fc01f000220ac030805f003e2f8a030c05f003e002403083c312fd01861e2805f803e000402f8061105630341eb80091641018e01e801680c3007c00081e7003e01246be85af0002302c1e7805f802e017c2ca8001055a273402f8061137a007c4e0838d228a0a844e4871b138a06ec916843b116a21b4424803d138501862bf8f1c80bf007c024405d8ec2005a00fc06b002f007c00b405980023212025c2f3009500660128019051d002e1c8800a80af183c0ce405385e61ae41f0868706761c1c45e87c880a3000479e800904e501260248001077626b2025c60f1cbe1c24343402d840600b442b88708093083400481a500020f0c4d640478002129c02380091701011e0008104803f002400f404580023cf2020c0011b9500fe00081b51d1a315201dcc6d0cd6319a01cc7af237e1a9c24387b8806f31b41a88b98806b04b48da9270806300044524027800222c2005c00b1161007e00092a68037000401740178002400a008c6c30e4e4542003c007031e329a003ccd30b5e337c2d885b5196e2a040038011028a400a008c127045a07b2003c0070346272a003c0a102da05fc80140058b32))) (q (q (ReplayFast.packedGroup 5 0x22c044803f007600448ac802518c22e5c2998019183900960458089008a0034008803b22b200240038023803e2bc45978b6500330db4029401180661ddc35180111e020062010c00d0012009200cc00d00b200ea008c00d008a00cc0458089007e31845cb802b18ba451c01f804518c200cc0458089001a2e5c0158c5d1ede0122006c0450066022c044803f007600640048c61001a30740088021127e008c35f8c5d009237640254023814201fc0d6804903d6049c025402181421ac41fe8533005a1ae47818f0120360122008c019001200fc0228c610066022c0448c29002214cc89588b505223a24014806d18b9004600c8009007e0084019400d807e0064004803300220034010c93f1d11003600c8009007e0044614804518c200cc045808907fa1d0c1c985330d72397c176817b00121c7442685b90019004601f804b001e008c1bf838100764a3401f8045003200246308033011602241c980210062015c29982170021008e01d803f008a00640048c610726022c04480230062015c0fe8532806300cc335901718b9008613a81230041008e01f804a8033008c0228018804700cc01f8023006a0182011c00f004600cc02487b1043e13e40458089167a00dc6b24023801e0114019808b011200fc25b85bd009a008c01a8049168a1ec410f803100bd008e01f8022806b00d4025404d806600ec630804d0591017e02f8ef6809b04cc2ca804d0a3a07da02cc17f0091011601f80450097001c1e2804a808b1fe4019403f807e00cc01d8005007e0254019403f80820232019c007000200fc01980091ec100fe01f80328077011401d806b0065011601d8059008a01ca030c3bb004501162dd804480b300040f34045800200ec53283bb14ed00ee0038077008a016438d8889000e00ea02cc0450b2a44c402287b1000e00240f4403b801200ea01fc009007d01160048045007d013e0048047800e024a022c0010012001c7b0403f800e2da201bd12b0d72017a012c00715e1008e0038b06801f0264007872d0e6601c2007c731001e14140244019800e007a007c00f00fa1cb4399809910c2009a007c00f014601040038037001e39b403e8f4f01ae01bc3ea82ef00c200042408c8105d23dcc12287fd0ece3de4376808504b5003e030800100fa013c23e800f1cde016401280230032096c174401988fa01f47a98099090e3f54270808315e6106c782400f809e11f4030809900fa1cbc3988019008e121c7ea8e7509c200fc007808315e6397201fc72d0e661cc4022809909f2055403a8567007d011e030800100fa2dc4174401980c2000403e823300c21cbc04084870e66) (ReplayFast.packedGroup 3 0x2d44007c7610022000400b8067010e00bc2ce800f0f5a006403481251e8d006600087e28023006c0338761002e06dc02884f90b7a0042001c5b10005003e007821e8027004c2ca92571111004e00984f900cd004e031824080231d8403280090071003602e801c80070044009808900120034019803b000e011c5b083c500aa129400186171afe44f41408023088e2f12008c03f00f200fc0068c5b006600f461d9041055600ca006c00d009e003401f8090801b00cc0458089007e01140068011003231845cb802b18ba0a440368e888033001c019808b004201140048089007e007c0158b63202e012a008c00d008a)) (q (ReplayFast.packedGroup 2 0x40018009000e010403d8014800701ac000c00f0006000400b800b1856009a005cd7d0007000c005801e801b0104006400f801e004c00080191e82004200cc0110b7e3ce2008c0070022002400c85bf0035004600e85bf0021007e0038010801f003c02d401d801e293200dc00f188d00660078a6e8023) (ReplayFast.packedGroup 0 0x600041558049000a004c0214003801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43817 : (runProg 6 (evenMask 217) (s43817,get4 s43817 0) p43817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h87 h94 h96 h100 h104 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s43817 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,Z7167,(R u1 Z5 1)⟩,⟨(R u7 Z725 7),Z4873,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1579,Z5312,Z1579,Z1579⟩,⟨(R u104 Z2497 104),(R Z5827 u109 109),(R u104 Z2497 104),(R u104 Z2497 104)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3803,Z7602,(R u7 (R u1 Z195 1) 7)⟩,⟨Z908,Z4964,Z908,Z908⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5413,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2719,Z6032,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z427 65),Z4298,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1056,Z5077,Z1056,Z1056⟩,⟨(R u104 Z2071 104),(R Z5534 u109 109),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u104 Z2920 104),Z6316,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z557,Z4762,Z557,Z557⟩,⟨(R u121 Z1280 121),Z5185,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,Z5750,Z2272,Z2272⟩,⟨(R u126 Z3201 126),Z6644,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,Z7240,(R u65 Z31 65)⟩,⟨(R u32 Z777 32),Z4890,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u1 Z1663 1),Z5335,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z5843,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z293,Z3859,Z7704,Z293⟩,⟨Z943,Z5009,Z943,Z943⟩,⟨Z1893,Z5457,Z1893,Z1893⟩,⟨(R u126 Z2803 126),Z6086,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z476,Z4406,Z476,Z476⟩,⟨Z1103,Z5095,Z1103,Z1103⟩,⟨(R u121 Z2125 121),(R Z5561 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2959 121),Z6392,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z593 u92 92),Z4788,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1378,Z5211,Z1378,Z1378⟩,⟨(R u100 Z2288 100),Z5768,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3259,Z6744,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7303,(R u65 Z64 65)⟩,⟨(R u1 Z817 1),Z4911,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u36 36),Z5377,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2612 u116 116),Z5860,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3986,Z7827,(R u71 Z320 71)⟩,⟨(R u28 Z978 28),(R Z5033 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u104 Z1954 104),Z5477,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2836,Z6168,Z2836,Z2836⟩⟩,⟨⟨Z492,(R Z4634 u109 109),Z492,Z492⟩,⟨(R u7 Z1145 7),Z5146,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,Z5583,Z2196,Z2196⟩,⟨(R u57 Z3030 57),Z6468,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z625,Z4806,Z625,Z625⟩,⟨(R u28 Z1398 28),Z5263,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5785,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3323,(R Z6854 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,(R Z7486 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z879,Z4942,Z879,Z879⟩,⟨Z1758,(R Z5394 u109 109),Z1758,Z1758⟩,⟨(R Z2661 u116 116),Z5976,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4114,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1017 u92 92),Z5051,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5493,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z2873 u87 87),Z6240,(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨Z538,(R Z4743 u109 109),Z538,Z538⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5166 u109 109),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2240,(R Z5726 u109 109),Z2240,Z2240⟩,⟨Z3071,Z6532,Z3071,Z3071⟩⟩,⟨⟨Z680,Z4856,Z680,Z680⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5286 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2446,Z5802,Z2446,Z2446⟩,⟨Z3382,Z6988,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3472,Z7193,(R u1 Z13 1)⟩,⟨(R u71 Z740 71),(R Z4877 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1598,Z5318,Z1598,Z1598⟩,⟨(R Z2503 u110 110),(R Z5831 u109 109),(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨Z247,Z3824,Z7627,Z247⟩,⟨Z912,(R Z4971 u109 109),Z912,Z912⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5420,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6044,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z436,Z4313,Z436,Z436⟩,⟨(R (R Z1072 u69 69) u87 87),Z5081,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5542,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u57 Z2941 57),Z6328,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z564,Z4766,Z564,Z564⟩,⟨Z1322,Z5189,Z1322,Z1322⟩,⟨(R u100 Z2276 100),Z5756,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3231,Z6664,Z3231,Z3231⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z7258,Z35⟩,⟨Z791,Z4895,Z791,Z791⟩,⟨(R u65 Z1692 65),(R Z5365 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z5847,Z2576,Z2576⟩⟩,⟨⟨(R Z297 u69 69),Z3864,(R Z7730 u116 116),(R Z297 u69 69)⟩,⟨Z958,Z5014,Z958,Z958⟩,⟨Z1903,Z5463,Z1903,Z1903⟩,⟨(R u126 Z2812 126),Z6100,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z480,Z4562,Z480,Z480⟩,⟨Z1118,Z5099,Z1118,Z1118⟩,⟨(R u46 Z2154 46),Z5568,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2963 121),Z6408,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z597 u92 92),Z4792,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1385,Z5218,Z1385,Z1385⟩,⟨(R u46 Z2304 46),Z5772,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u126 Z3291 126),Z6761,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7392,(R u65 Z68 65)⟩,⟨(R u65 Z845 65),Z4916,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z5381,Z1743,Z1743⟩,⟨Z2623,Z5866,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z331 71),(R Z4018 u109 109),Z7839,(R u71 Z331 71)⟩,⟨Z982,Z5037,Z982,Z982⟩,⟨(R u104 Z1966 104),(R Z5481 u109 109),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2850,Z6184,Z2850,Z2850⟩⟩,⟨⟨Z515,Z4666,Z515,Z515⟩,⟨Z1182,Z5151,Z1182,Z1182⟩,⟨Z2212,Z5708,Z2212,Z2212⟩,⟨(R u57 Z3034 57),(R Z6488 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z4810,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u28 Z1403 28),Z5268,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2407,(R Z5789 u109 109),Z2407,Z2407⟩,⟨Z3328,(R Z6879 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,(R Z7499 u116 116),(R Z163 u36 36)⟩,⟨Z892,Z4946,Z892,Z892⟩,⟨(R Z1788 u36 36),Z5398,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2665,Z5988,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z368 71),Z4174,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5057,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2021 71),Z5497,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2877 u87 87),Z6260,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨Z544,Z4747,Z544,Z544⟩,⟨(R u57 Z1239 57),(R Z5170 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R Z5730 u109 109),Z2245,Z2245⟩,⟨(R (R Z3092 u58 58) u64 64),Z6588,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4861,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1487,(R Z5291 u109 109),Z1487,Z1487⟩,⟨(R Z2451 u109 109),Z5815,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3388,(R Z7007 u116 116),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z7198,(R u1 Z18 1)⟩,⟨(R u71 Z748 71),(R Z4882 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1604 u87 87) u96 96),Z5322,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u57 Z2518 57),(R Z5835 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z269,Z3829,(R Z7641 u116 116),Z269⟩,⟨Z916,Z4977,Z916,Z916⟩,⟨Z1871,Z5424,Z1871,Z1871⟩,⟨Z2758,Z6058,Z2758,Z2758⟩⟩,⟨⟨Z456,Z4342,Z456,Z456⟩,⟨Z1076,Z5085,Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z5546,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2950 121),Z6348,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z574,Z4774,Z574,Z574⟩,⟨(R (R Z1340 u92 92) u94 94),Z5193,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2280,Z5760,Z2280,Z2280⟩,⟨(R (R Z3235 u61 61) u64 64),Z6698,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,Z7272,(R u1 Z39 1)⟩,⟨Z802,Z4900,Z802,Z802⟩,⟨(R u65 Z1700 65),Z5369,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5851,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3880,Z7778,(R u7 Z305 7)⟩,⟨(R Z968 u87 87),Z5019,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R (R Z1921 u69 69) u109 109),Z5467,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R u126 Z2818 126),Z6116,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z484,(R Z4590 u109 109),Z484,Z484⟩,⟨(R Z1127 u94 94),Z5108,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2177,Z5575,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6428,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z605,Z4796,Z605,Z605⟩,⟨(R Z1389 u92 92),Z5229,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5777,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u126 Z3302 126),Z6790,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z87,Z3651,Z7457,Z87⟩,⟨(R u65 Z853 65),Z4926,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1750 100),Z5385,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2651,Z5871,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z336 7),Z4034,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z987 28),Z5042,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1992 7),(R Z5485 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2856,Z6204,Z2856,Z2856⟩⟩,⟨⟨Z520,Z4706,Z520,Z520⟩,⟨(R u32 Z1197 32),Z5155,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2222,Z5712,Z2222,Z2222⟩,⟨(R u121 Z3048 121),Z6504,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4817,Z653,Z653⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5274,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2425,(R Z5793 u109 109),Z2425,Z2425⟩,⟨Z3353,Z6910,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z181,Z3780,(R Z7520 u116 116),Z181⟩,⟨Z899,Z4951,Z899,Z899⟩,⟨(R u100 Z1794 100),Z5402,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2671,Z6004,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z389 1),Z4254,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1027,(R Z5065 u109 109),Z1027,Z1027⟩,⟨(R u104 Z2058 104),Z5501,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6280,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z548,Z4752,Z548,Z548⟩,⟨(R u121 Z1265 121),Z5174,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,Z5734,Z2252,Z2252⟩,⟨(R (R Z3121 u92 92) u116 116),Z6608,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z707 7),Z4865,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1498 u94 94),Z5295,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u46 Z2458 46),(R Z5819 u109 109),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3422,Z7033,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,Z7220,(R u65 Z23 65)⟩,⟨Z758,Z4886,Z758,Z758⟩,⟨(R u32 Z1614 32),Z5326,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2542 121),Z5839,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z289,Z3837,(R Z7683 u116 116),Z289⟩,⟨Z938,Z5005,Z938,Z938⟩,⟨Z1877,Z5429,Z1877,Z1877⟩,⟨Z2769,Z6072,Z2769,Z2769⟩⟩,⟨⟨Z469,Z4366,Z469,Z469⟩,⟨Z1088,Z5091,Z1088,Z1088⟩,⟨(R u121 Z2112 121),(R Z5551 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2955 121),Z6368,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z581,Z4781,Z581,Z581⟩,⟨(R u28 Z1349 28),Z5201,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2284,(R Z5764 u109 109),Z2284,Z2284⟩,⟨Z3247,(R Z6710 u116 116),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,Z7280,(R u1 Z43 1)⟩,⟨(R Z809 u96 96),Z4904,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1706,Z5373,Z1706,Z1706⟩,⟨(R Z2607 u116 116),Z5855,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3884,Z7793,(R u7 Z314 7)⟩,⟨Z973,(R Z5029 u109 109),Z973,Z973⟩,⟨(R u46 Z1929 46),Z5472,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2827,Z6136,Z2827,Z2827⟩⟩,⟨⟨Z488,Z4614,Z488,Z488⟩,⟨(R u7 Z1137 7),Z5114,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2187 u110 110),Z5579,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3020 57),Z6448,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z618,Z4802,Z618,Z618⟩,⟨Z1393,Z5259,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5781,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3318,(R Z6816 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3716,Z7464,(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,Z4931,Z864,Z864⟩,⟨(R u100 Z1754 100),(R Z5390 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2657,Z5964,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z4058,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z997,Z5047,Z997,Z997⟩,⟨(R u7 Z1997 7),Z5489,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2863,Z6224,Z2863,Z2863⟩⟩,⟨⟨Z526,Z4734,Z526,Z526⟩,⟨Z1221,Z5162,Z1221,Z1221⟩,⟨Z2236,Z5716,Z2236,Z2236⟩,⟨(R u121 Z3058 121),Z6518,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u46 Z661 46),Z4825,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5278,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2434,Z5797,Z2434,Z2434⟩,⟨Z3373,Z6955,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3787,Z7563,(R u100 Z185 100)⟩,⟨Z904,Z4959,Z904,Z904⟩,⟨Z1805,Z5407,Z1805,Z1805⟩,⟨Z2679,Z6020,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z418 65),(R Z4282 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1046,Z5070,Z1046,Z1046⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5505,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z2908,Z6296,Z2908,Z2908⟩⟩,⟨⟨Z553,Z4758,Z553,Z553⟩,⟨(R u121 Z1274 121),Z5180,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2261,Z5741,Z2261,Z2261⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6626,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4869,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 Z1557 32),Z5305,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2486,(R Z5823 u109 109),Z2486,Z2486⟩,⟨Z3428,Z7064,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,Z7171,(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z4874,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1591,Z5313,Z1591,Z1591⟩,⟨(R u104 Z2498 104),(R Z5828 u109 109),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3805,Z7604,(R u7 (R u1 Z205 1) 7)⟩,⟨Z909,Z4965,Z909,Z909⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5414,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2735,Z6034,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z428 65),Z4302,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1058,Z5078,Z1058,Z1058⟩,⟨(R u104 Z2072 104),Z5538,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u104 Z2924 104),Z6320,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u28 Z558 28),Z4763,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1288,Z5186,Z1288,Z1288⟩,⟨(R u100 Z2273 100),(R Z5753 u109 109),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3204 126),(R Z6648 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3530,Z7241,(R u65 Z32 65)⟩,⟨Z780,Z4891,Z780,Z780⟩,⟨(R u1 Z1666 1),Z5336,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z5844,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3860,Z7727,(R Z294 u69 69)⟩,⟨Z945,Z5010,Z945,Z945⟩,⟨Z1894,Z5458,Z1894,Z1894⟩,⟨(R u126 Z2806 126),Z6092,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z477,Z4407,Z477,Z477⟩,⟨Z1105,Z5096,Z1105,Z1105⟩,⟨(R Z2131 u109 109),(R Z5562 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2960 121),(R Z6396 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z594,Z4789,Z594,Z594⟩,⟨Z1379,Z5215,Z1379,Z1379⟩,⟨Z2291,Z5769,Z2291,Z2291⟩,⟨Z3260,Z6749,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7332,(R u65 Z65 65)⟩,⟨(R u1 Z823 1),(R Z4913 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1739 100),Z5378,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2613,Z5862,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),Z3990,(R Z7830 u116 116),(R u71 Z322 71)⟩,⟨(R u28 Z979 28),(R Z5034 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1957,Z5478,Z1957,Z1957⟩,⟨Z2837,Z6172,Z2837,Z2837⟩⟩,⟨⟨Z493,(R Z4642 u109 109),Z493,Z493⟩,⟨(R u7 Z1146 7),Z5148,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,Z5584,Z2198,Z2198⟩,⟨(R u57 Z3031 57),Z6472,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z628,Z4807,Z628,Z628⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5265,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2401,Z5786,Z2401,Z2401⟩,⟨Z3324,Z6855,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7487,Z141⟩,⟨Z882,Z4943,Z882,Z882⟩,⟨Z1763,(R Z5395 u109 109),Z1763,Z1763⟩,⟨(R Z2662 u116 116),Z5980,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4130,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5052,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u71 Z2016 71),Z5494,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2874 u87 87),Z6244,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z540,Z4744,Z540,Z540⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5167 u109 109),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2241,(R Z5727 u109 109),Z2241,Z2241⟩,⟨(R u28 Z3080 28),Z6572,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z683,Z4857,Z683,Z683⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5288 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2448 u109 109),Z5806,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3384,(R Z6990 u116 116),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3473,Z7194,(R u1 Z15 1)⟩,⟨(R u71 Z742 71),(R Z4879 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5319 u109 109),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2507,(R Z5832 u109 109),Z2507,Z2507⟩⟩,⟨⟨Z259,Z3826,(R Z7630 u116 116),Z259⟩,⟨Z913,Z4972,Z913,Z913⟩,⟨(R u100 Z1859 100),Z5421,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6048,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z440,Z4330,Z440,Z440⟩,⟨(R (R Z1073 u69 69) u87 87),Z5082,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u104 Z2076 104),(R Z5543 u109 109),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2946 57),Z6336,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4767,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5190,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u100 Z2277 100),Z5757,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6668 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z7261,(R u1 Z36 1)⟩,⟨Z795,Z4896,Z795,Z795⟩,⟨(R u65 Z1694 65),Z5366,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5848,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z298 u69 69),Z3866,Z7731,(R Z298 u69 69)⟩,⟨(R Z964 u87 87),Z5015,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1909,Z5464,Z1909,Z1909⟩,⟨(R u126 Z2813 126),Z6104,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z481,Z4570,Z481,Z481⟩,⟨Z1121,Z5100,Z1121,Z1121⟩,⟨Z2164,Z5570,Z2164,Z2164⟩,⟨(R u121 Z2964 121),Z6416,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z598 u92 92),Z4793,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1386,Z5220,Z1386,Z1386⟩,⟨Z2310,Z5773,Z2310,Z2310⟩,⟨(R u126 Z3292 126),(R Z6762 u116 116),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,Z7407,(R u65 Z69 65)⟩,⟨(R u65 Z847 65),Z4918,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,(R Z5382 u109 109),Z1744,Z1744⟩,⟨Z2632,Z5868,Z2632,Z2632⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z4022,Z7841,(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u28 Z984 28),Z5038,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1975 u110 110),(R Z5482 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2852,Z6188,Z2852,Z2852⟩⟩,⟨⟨Z517,Z4670,Z517,Z517⟩,⟨(R u32 Z1187 32),Z5152,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2213,(R Z5709 u109 109),Z2213,Z2213⟩,⟨(R u121 Z3045 121),Z6492,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4811,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u28 Z1404 28),(R Z5269 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2413,(R Z5790 u109 109),Z2413,Z2413⟩,⟨Z3335,Z6880,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3775,Z7508,(R Z164 u36 36)⟩,⟨Z894,Z4947,Z894,Z894⟩,⟨(R Z1790 u36 36),Z5399,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2667,Z5996,Z2667,Z2667⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4182,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5062,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2022 71),Z5498,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2878,Z6264,Z2878,Z2878⟩⟩,⟨⟨Z545,Z4748,Z545,Z545⟩,⟨(R u57 Z1242 57),(R Z5171 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2246,(R Z5731 u109 109),Z2246,Z2246⟩,⟨(R Z3118 u116 116),Z6592,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4862,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1495 u94 94),Z5292,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2452,Z5816,Z2452,Z2452⟩,⟨Z3390,Z7008,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,Z7199,(R u65 Z19 65)⟩,⟨(R u71 Z749 71),Z4883,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1605 u87 87),Z5323,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u121 Z2535 121),(R Z5836 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z270,Z3830,Z7642,Z270⟩,⟨Z917,Z4978,Z917,Z917⟩,⟨Z1873,Z5425,Z1873,Z1873⟩,⟨Z2761,Z6060,Z2761,Z2761⟩⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨Z1077,Z5086,Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z5548,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2951 121),Z6352,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z576,Z4775,Z576,Z576⟩,⟨Z1341,Z5197,Z1341,Z1341⟩,⟨Z2281,(R Z5761 u109 109),Z2281,Z2281⟩,⟨Z3244,Z6700,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z7274,(R u1 Z40 1)⟩,⟨(R Z805 u96 96),Z4901,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1701 65),Z5370,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2593,Z5852,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z306 7),Z3881,Z7783,(R u7 Z306 7)⟩,⟨(R Z969 u87 87),Z5020,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1922 u69 69) u109 109),Z5469,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2821,Z6120,Z2821,Z2821⟩⟩,⟨⟨Z485,Z4594,Z485,Z485⟩,⟨(R Z1128 u94 94),Z5110,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2183 u110 110),Z5576,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6436,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z606,Z4797,Z606,Z606⟩,⟨(R Z1390 u92 92),Z5231,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5778,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R u126 Z3304 126),(R Z6791 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3663,Z7458,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),Z4927,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1751 100),Z5386,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2652,Z5872,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z337 7),Z4038,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z988 28),Z5044,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1993 7),(R Z5486 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2857,Z6208,Z2857,Z2857⟩⟩,⟨⟨Z522,Z4722,Z522,Z522⟩,⟨(R u32 Z1200 32),(R Z5157 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2225,Z5713,Z2225,Z2225⟩,⟨(R u121 Z3055 121),Z6506,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z654,(R Z4818 u109 109),Z654,Z654⟩,⟨(R u28 Z1409 28),Z5275,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2427,(R Z5794 u109 109),Z2427,Z2427⟩,⟨Z3355,Z6914,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3783,Z7538,(R u100 Z182 100)⟩,⟨Z901,Z4955,Z901,Z901⟩,⟨(R u100 Z1796 100),Z5403,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2673,Z6008,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z392 1),Z4270,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1032,Z5066,Z1032,Z1032⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5502,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6284,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z549 28),Z4753,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1268 121),Z5175,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2254,Z5735,Z2254,Z2254⟩,⟨(R (R Z3123 u92 92) u116 116),Z6614,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z710 7),Z4866,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨Z2461,(R Z5820 u109 109),Z2461,Z2461⟩,⟨Z3424,Z7038,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,Z7223,(R u65 Z25 65)⟩,⟨(R u32 Z770 32),Z4887,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5330,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u121 Z2544 121),Z5840,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z290,Z3841,Z7686,Z290⟩,⟨Z940,Z5006,Z940,Z940⟩,⟨Z1879,Z5430,Z1879,Z1879⟩,⟨Z2770,Z6076,Z2770,Z2770⟩⟩,⟨⟨Z470,Z4367,Z470,Z470⟩,⟨(R (R Z1098 u30 30) u54 54),Z5092,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z5558,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z6372,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z583,Z4782,Z583,Z583⟩,⟨Z1352,Z5202,Z1352,Z1352⟩,⟨(R u100 Z2285 100),(R Z5765 u109 109),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3255,(R Z6712 u116 116),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,Z7287,(R u1 Z45 1)⟩,⟨(R Z810 u96 96),Z4905,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1712,(R Z5374 u109 109),Z1712,Z1712⟩,⟨(R Z2608 u116 116),Z5856,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3885,Z7795,(R u7 Z315 7)⟩,⟨Z974,(R Z5030 u109 109),Z974,Z974⟩,⟨Z1931,(R Z5473 u109 109),Z1931,Z1931⟩,⟨Z2828,Z6144,Z2828,Z2828⟩⟩,⟨⟨Z489,Z4618,Z489,Z489⟩,⟨(R u7 Z1139 7),Z5138,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2188 u110 110),Z5580,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3021 57),Z6452,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z620,Z4803,Z620,Z620⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5260 u109 109),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5782,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3319,(R Z6837 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,Z7483,(R u71 (R u65 Z115 65) 71)⟩,⟨Z868,Z4934,Z868,Z868⟩,⟨Z1755,(R Z5391 u109 109),Z1755,Z1755⟩,⟨Z2658,Z5968,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z361 71),Z4062,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z999,Z5048,Z999,Z999⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5490,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2865,(R Z6228 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z529,Z4735,Z529,Z529⟩,⟨Z1224,Z5163,Z1224,Z1224⟩,⟨Z2237,(R Z5717 u109 109),Z2237,Z2237⟩,⟨(R u121 Z3059 121),Z6520,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z663,Z4849,Z663,Z663⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5283,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2435,Z5798,Z2435,Z2435⟩,⟨Z3375,(R Z6957 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3789,(R Z7586 u116 116),(R u100 Z186 100)⟩,⟨Z905,Z4960,Z905,Z905⟩,⟨Z1817,Z5409,Z1817,Z1817⟩,⟨Z2681,(R Z6022 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z421 65),Z4286,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1047,Z5071,Z1047,Z1047⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5506,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u104 Z2912 104),Z6300,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u28 Z554 28),Z4759,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1276 121),Z5181,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,Z5743,Z2269,Z2269⟩,⟨(R u126 Z3195 126),Z6628,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4870,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1558 32),Z5308,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2487,(R Z5824 u109 109),Z2487,Z2487⟩,⟨Z3441,Z7078,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3470,Z7173,(R u1 Z7 1)⟩,⟨(R u71 Z736 71),Z4875,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1592,Z5316,Z1592,Z1592⟩,⟨Z2499,(R Z5829 u109 109),Z2499,Z2499⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,Z7614,(R u7 (R u1 Z206 1) 7)⟩,⟨Z910,Z4968,Z910,Z910⟩,⟨(R u100 Z1853 100),Z5415,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6036,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4306,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1067,Z5079,Z1067,Z1067⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5540,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z2926 u116 116),Z6322,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u28 Z560 28),Z4764,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1302 28),Z5187,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2274,Z5754,Z2274,Z2274⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6652,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,Z7242,(R u65 Z33 65)⟩,⟨Z785,Z4892,Z785,Z785⟩,⟨(R u1 Z1672 1),Z5363,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,Z5845,Z2556,Z2556⟩⟩,⟨⟨(R Z295 u69 69),Z3861,(R Z7728 u116 116),(R Z295 u69 69)⟩,⟨Z947,Z5011,Z947,Z947⟩,⟨Z1895,Z5460,Z1895,Z1895⟩,⟨(R u126 Z2807 126),(R Z6094 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z478,Z4546,Z478,Z478⟩,⟨Z1108,Z5097,Z1108,Z1108⟩,⟨Z2136,(R Z5564 u109 109),Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z6400,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4790,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1381,Z5216,Z1381,Z1381⟩,⟨(R u46 Z2297 46),Z5770,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3261,Z6755,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,Z7367,(R u65 Z66 65)⟩,⟨(R u65 Z840 65),Z4914,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1740 100),Z5379,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2619,Z5864,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z327 71),Z4010,Z7831,(R u71 Z327 71)⟩,⟨Z980,(R Z5035 u109 109),Z980,Z980⟩,⟨(R u104 Z1962 104),Z5479,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2839,Z6176,Z2839,Z2839⟩⟩,⟨⟨Z503,(R Z4646 u109 109),Z503,Z503⟩,⟨(R u7 Z1148 7),(R Z5149 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z5585,Z2207,Z2207⟩,⟨(R u57 Z3032 57),Z6480,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z631,Z4808,Z631,Z631⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5266,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2402,Z5787,Z2402,Z2402⟩,⟨Z3325,Z6866,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z158,Z3758,(R Z7488 u116 116),Z158⟩,⟨Z885,(R Z4944 u109 109),Z885,Z885⟩,⟨Z1765,(R Z5396 u109 109),Z1765,Z1765⟩,⟨(R Z2663 u116 116),Z5984,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4154,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1019 u116 116),Z5053,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u71 Z2018 71),Z5495,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2875 u87 87),Z6248,(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨Z541,Z4745,Z541,Z541⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5168 u109 109),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2242,(R Z5728 u109 109),Z2242,Z2242⟩,⟨(R u28 Z3081 28),Z6576,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z689,Z4859,Z689,Z689⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5289 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2449 u109 109),Z5809,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3385,Z7005,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,Z7195,(R u1 Z16 1)⟩,⟨(R u71 Z745 71),(R Z4880 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5320,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u57 Z2509 57),(R Z5833 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z267,Z3827,Z7631,Z267⟩,⟨Z914,Z4975,Z914,Z914⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5422,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2748,Z6052,Z2748,Z2748⟩⟩,⟨⟨Z452,Z4334,Z452,Z452⟩,⟨(R Z1074 u69 69),Z5083,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u104 Z2080 104),Z5544,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6340,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u28 Z566 28),Z4768,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5191,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2278,Z5758,Z2278,Z2278⟩,⟨(R (R Z3233 u61 61) u64 64),Z6672,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z7262,(R u1 Z37 1)⟩,⟨Z797,Z4897,Z797,Z797⟩,⟨(R u65 Z1695 65),Z5367,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5849,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z303 7),Z3868,(R Z7732 u116 116),(R u7 Z303 7)⟩,⟨(R Z966 u87 87),Z5016,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5465 u109 109),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u126 Z2815 126),Z6108,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z482,Z4582,Z482,Z482⟩,⟨(R Z1124 u94 94),Z5101,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2166,Z5572,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6420,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,Z4794,Z599,Z599⟩,⟨Z1387,Z5221,Z1387,Z1387⟩,⟨(R Z2321 u61 61),Z5774,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3293 126),Z6784,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,Z7420,(R u65 Z70 65)⟩,⟨(R u65 Z849 65),Z4919,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z5383,Z1746,Z1746⟩,⟨Z2634,Z5869,Z2634,Z2634⟩⟩,⟨⟨Z334,Z4026,(R Z7851 u116 116),Z334⟩,⟨(R u28 Z985 28),Z5039,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1977,(R Z5483 u109 109),Z1977,Z1977⟩,⟨Z2853,Z6192,Z2853,Z2853⟩⟩,⟨⟨Z518,Z4686,Z518,Z518⟩,⟨(R u32 Z1193 32),Z5153,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2219,Z5710,Z2219,Z2219⟩,⟨(R u121 Z3046 121),Z6500,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z4812,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5270,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2415,(R Z5791 u109 109),Z2415,Z2415⟩,⟨Z3351,Z6897,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3776,(R Z7510 u116 116),(R Z165 u36 36)⟩,⟨Z895,Z4949,Z895,Z895⟩,⟨Z1791,Z5400,Z1791,Z1791⟩,⟨Z2668,Z5998,Z2668,Z2668⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4186,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1023,Z5063,Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z5499,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2885,Z6268,Z2885,Z2885⟩⟩,⟨⟨Z546,Z4749,Z546,Z546⟩,⟨(R u57 Z1248 57),Z5172,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z5732,Z2248,Z2248⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6596 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4863,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1496 u94 94),Z5293,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2453 u109 109),(R Z5817 u109 109),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3412,Z7031,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z7200 u116 116),(R u65 Z21 65)⟩,⟨(R u71 Z751 71),Z4884,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5324,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u121 Z2538 121),(R Z5837 u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z287,Z3832,(R Z7658 u116 116),Z287⟩,⟨Z919,Z5002,Z919,Z919⟩,⟨Z1874,Z5426,Z1874,Z1874⟩,⟨Z2766,Z6066,Z2766,Z2766⟩⟩,⟨⟨Z461,Z4354,Z461,Z461⟩,⟨Z1079,Z5087,Z1079,Z1079⟩,⟨(R u57 Z2093 57),Z5549,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2952 121),Z6356,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z577,(R Z4776 u109 109),Z577,Z577⟩,⟨(R u28 Z1346 28),Z5198,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2282 100),(R Z5762 u109 109),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3245,(R Z6704 u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3610,Z7275,(R u1 Z41 1)⟩,⟨(R Z807 u96 96),Z4902,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u65 Z1703 65),Z5371,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z5853,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z309 7),Z3882,Z7791,(R u7 Z309 7)⟩,⟨Z970,(R Z5021 u109 109),Z970,Z970⟩,⟨(R (R Z1923 u69 69) u109 109),Z5470,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2825,Z6124,Z2825,Z2825⟩⟩,⟨⟨Z486,Z4602,Z486,Z486⟩,⟨(R u7 Z1132 7),Z5111,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2185 u110 110),Z5577,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3018,Z6440,Z3018,Z3018⟩⟩,⟨⟨Z609,Z4798,Z609,Z609⟩,⟨(R Z1391 u92 92),Z5233,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5779,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R Z3315 u96 96),Z6807,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3665,(R Z7459 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),Z4928,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1752 100),Z5388,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2655,Z5956,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),Z4042,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z989,Z5045,Z989,Z989⟩,⟨(R u7 Z1995 7),(R Z5487 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2859,Z6212,Z2859,Z2859⟩⟩,⟨⟨Z523,Z4730,Z523,Z523⟩,⟨Z1205,Z5160,Z1205,Z1205⟩,⟨Z2230,Z5714,Z2230,Z2230⟩,⟨(R u121 Z3056 121),Z6508,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u46 Z656 46),Z4819,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u28 Z1410 28),Z5276,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2432,(R Z5795 u109 109),Z2432,Z2432⟩,⟨Z3357,Z6928,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3784,Z7553,(R u100 Z183 100)⟩,⟨Z902,Z4956,Z902,Z902⟩,⟨(R u100 Z1797 100),Z5405,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2675,Z6014,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z398 1),Z4274,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1038,Z5068,Z1038,Z1038⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5503,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6288 u116 116),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z551,Z4754,Z551,Z551⟩,⟨(R u121 Z1270 121),Z5176,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2255,Z5736,Z2255,Z2255⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6620,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4867,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1554 32),Z5297,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5821 u109 109),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3425,Z7049,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,Z7224,(R u65 Z26 65)⟩,⟨Z771,Z4888,Z771,Z771⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5332 u109 109),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 Z2547 121),Z5841,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z291,Z3854,Z7701,Z291⟩,⟨Z941,Z5007,Z941,Z941⟩,⟨Z1885,Z5454,Z1885,Z1885⟩,⟨Z2771,Z6078,Z2771,Z2771⟩⟩,⟨⟨Z472,(R Z4390 u109 109),Z472,Z472⟩,⟨(R (R Z1101 u30 30) u54 54),Z5093,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),(R Z5559 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z6376,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z587,Z4783,Z587,Z587⟩,⟨Z1358,Z5204,Z1358,Z1358⟩,⟨(R u100 Z2286 100),(R Z5766 u109 109),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3257,Z6731,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R Z7288 u116 116),(R u65 Z62 65)⟩,⟨Z811,Z4906,Z811,Z811⟩,⟨Z1729,Z5375,Z1729,Z1729⟩,⟨(R Z2610 u116 116),Z5858,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3886,(R Z7796 u116 116),(R u7 Z317 7)⟩,⟨(R u28 Z975 28),(R Z5031 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u46 Z1942 46),Z5474,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2829,Z6148,Z2829,Z2829⟩⟩,⟨⟨Z490,(R Z4630 u109 109),Z490,Z490⟩,⟨(R u7 Z1141 7),(R Z5140 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z5581,Z2189,Z2189⟩,⟨(R u57 Z3022 57),Z6460,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z621,Z4804,Z621,Z621⟩,⟨(R u28 Z1396 28),Z5261,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5783,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3320,Z6852,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,(R Z7484 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z875,Z4937,Z875,Z875⟩,⟨Z1756,(R Z5392 u109 109),Z1756,Z1756⟩,⟨Z2659,Z5970,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z362 71),Z4082,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1002,Z5049,Z1002,Z1002⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5491,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2868,Z6232,Z2868,Z2868⟩⟩,⟨⟨Z531,Z4736,Z531,Z531⟩,⟨Z1227,Z5164,Z1227,Z1227⟩,⟨Z2238,Z5724,Z2238,Z2238⟩,⟨(R u121 Z3060 121),Z6524,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4851 u109 109),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u28 Z1414 28),Z5284,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2437,Z5799,Z2437,Z2437⟩,⟨Z3376,Z6978,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3799,Z7587,(R u100 Z187 100)⟩,⟨Z906,Z4962,Z906,Z906⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5410,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2684,(R Z6024 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z422 65),Z4290,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1049,Z5072,Z1049,Z1049⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5507,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2913,Z6304,Z2913,Z2913⟩⟩,⟨⟨Z555,(R Z4760 u109 109),Z555,Z555⟩,⟨(R u121 Z1277 121),Z5183,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2270 100),Z5744,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3197 126),Z6632,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4871,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1560 32),Z5309,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u104 Z2488 104),(R Z5825 u109 109),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3443,Z7144,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3471,Z7177,(R u1 Z11 1)⟩,⟨(R u71 Z739 71),(R Z4876 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1595,Z5317,Z1595,Z1595⟩,⟨(R u104 Z2500 104),(R Z5830 u109 109),(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,Z7615,(R u7 (R u1 Z207 1) 7)⟩,⟨Z911,Z4969,Z911,Z911⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5417,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6040,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4310,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5080 u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5541,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u57 Z2939 57),Z6324,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 Z563 28),Z4765,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5188,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2275,Z5755,Z2275,Z2275⟩,⟨Z3211,Z6660,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3545,Z7245,(R (R u65 Z34 65) u69 69)⟩,⟨Z788,Z4894,Z788,Z788⟩,⟨(R u65 Z1689 65),Z5364,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z5846,Z2560,Z2560⟩⟩,⟨⟨(R Z296 u69 69),Z3862,Z7729,(R Z296 u69 69)⟩,⟨Z952,(R Z5013 u109 109),Z952,Z952⟩,⟨Z1897,Z5462,Z1897,Z1897⟩,⟨(R u126 Z2809 126),(R Z6096 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z479,Z4554,Z479,Z479⟩,⟨Z1114,Z5098,Z1114,Z1114⟩,⟨(R u46 Z2147 46),(R Z5565 u109 109),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2962 121),Z6404,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4791 u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1384,Z5217,Z1384,Z1384⟩,⟨(R u46 Z2299 46),Z5771,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3263,Z6760,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R Z7368 u116 116),(R u65 Z67 65)⟩,⟨(R u65 Z843 65),Z4915,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1741 100),Z5380,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2620,Z5865,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z329 71),Z4014,(R Z7832 u116 116),(R u71 Z329 71)⟩,⟨(R u28 Z981 28),Z5036,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u104 Z1963 104),Z5480,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2840,Z6180,Z2840,Z2840⟩⟩,⟨⟨Z514,Z4654,Z514,Z514⟩,⟨(R u7 Z1149 7),Z5150,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2210,Z5586,Z2210,Z2210⟩,⟨(R u57 Z3033 57),Z6484,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4809,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5267,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2404,Z5788,Z2404,Z2404⟩,⟨Z3326,Z6878,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z162,Z3762,Z7490,Z162⟩,⟨Z891,Z4945,Z891,Z891⟩,⟨(R Z1787 u36 36),Z5397,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2664 u116 116),Z5986,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4162,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5054,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2019 71),Z5496,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2876 u87 87),Z6252,(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨Z543,Z4746,Z543,Z543⟩,⟨Z1235,(R Z5169 u109 109),Z1235,Z1235⟩,⟨Z2243,(R Z5729 u109 109),Z2243,Z2243⟩,⟨(R u28 Z3091 28),Z6580,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4860 u109 109),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5290 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2450 u109 109),Z5810,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3386,Z7006,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3498,Z7196,(R u1 Z17 1)⟩,⟨(R u71 Z746 71),(R Z4881 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5321,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u57 Z2512 57),(R Z5834 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z268,Z3828,Z7639,Z268⟩,⟨Z915,Z4976,Z915,Z915⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5423 u109 109),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2752,Z6056,Z2752,Z2752⟩⟩,⟨⟨Z453,(R Z4338 u109 109),Z453,Z453⟩,⟨(R (R Z1075 u69 69) u87 87),Z5084,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2083,Z5545,Z2083,Z2083⟩,⟨(R u121 Z2949 121),(R Z6344 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z573,Z4773,Z573,Z573⟩,⟨(R Z1339 u94 94),Z5192,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u100 Z2279 100),Z5759,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6694 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,Z7264,(R u1 Z38 1)⟩,⟨Z799,Z4899,Z799,Z799⟩,⟨(R u65 Z1698 65),Z5368,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5850,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3875,Z7775,(R u7 Z304 7)⟩,⟨Z967,Z5018,Z967,Z967⟩,⟨(R Z1920 u69 69),Z5466,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2816 126),Z6112,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z483,Z4586,Z483,Z483⟩,⟨(R Z1126 u94 94),(R Z5107 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2171,Z5573,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6424,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z603,Z4795,Z603,Z603⟩,⟨(R Z1388 u92 92),(R Z5227 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5776,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R u126 Z3301 126),Z6789,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,Z7440,(R u65 Z71 65)⟩,⟨(R u65 Z851 65),Z4921,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1749 100),Z5384,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2635,Z5870,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z335 7),Z4030,(R Z7852 u116 116),(R u7 Z335 7)⟩,⟨Z986,Z5040,Z986,Z986⟩,⟨(R u7 Z1990 7),(R Z5484 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2854,Z6200,Z2854,Z2854⟩⟩,⟨⟨Z519,Z4702,Z519,Z519⟩,⟨Z1195,Z5154,Z1195,Z1195⟩,⟨Z2220,Z5711,Z2220,Z2220⟩,⟨(R u121 Z3047 121),Z6502,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z652,Z4816,Z652,Z652⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5271,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2418,(R Z5792 u109 109),Z2418,Z2418⟩,⟨Z3352,Z6906,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3778,Z7518,(R Z166 u36 36)⟩,⟨Z897,Z4950,Z897,Z897⟩,⟨(R u100 Z1793 100),Z5401,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2670,Z6002,Z2670,Z2670⟩⟩,⟨⟨Z387,Z4210,Z387,Z387⟩,⟨Z1025,Z5064,Z1025,Z1025⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5500,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6272,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z547,Z4751,Z547,Z547⟩,⟨(R u57 Z1254 57),Z5173,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2249,Z5733,Z2249,Z2249⟩,⟨(R Z3120 u92 92),Z6600,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z705,Z4864,Z705,Z705⟩,⟨(R Z1497 u94 94),Z5294,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,(R Z5818 u109 109),Z2454,Z2454⟩,⟨Z3413,(R Z7032 u116 116),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,Z7212,(R u65 Z22 65)⟩,⟨Z754,Z4885,Z754,Z754⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5325,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u121 Z2541 121),Z5838,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z288,Z3833,Z7659,Z288⟩,⟨Z926,(R Z5004 u109 109),Z926,Z926⟩,⟨Z1876,Z5427,Z1876,Z1876⟩,⟨Z2767,Z6068,Z2767,Z2767⟩⟩,⟨⟨Z467,Z4362,Z467,Z467⟩,⟨Z1082,Z5088,Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z5550,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2954 121),Z6360,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z579,Z4777,Z579,Z579⟩,⟨(R u28 Z1347 28),(R Z5200 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2283 100),(R Z5763 u109 109),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3246,Z6708,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R Z7276 u116 116),(R u1 Z42 1)⟩,⟨(R Z808 u96 96),Z4903,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1704 65),Z5372,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,Z5854,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z310 7),Z3883,(R Z7792 u116 116),(R u7 Z310 7)⟩,⟨(R u28 Z972 28),Z5026,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1924,Z5471,Z1924,Z1924⟩,⟨Z2826,Z6128,Z2826,Z2826⟩⟩,⟨⟨Z487,Z4603,Z487,Z487⟩,⟨(R u7 Z1135 7),Z5113,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2186,Z5578,Z2186,Z2186⟩,⟨(R u57 Z3019 57),(R Z6444 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z615,Z4799,Z615,Z615⟩,⟨(R Z1392 u92 92),Z5258,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5780,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3317,Z6815,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3666,Z7460,(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R Z4929 u109 109),Z859,Z859⟩,⟨(R u100 Z1753 100),Z5389,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2656,Z5960,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z340 7),Z4046,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z990 28),Z5046,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1996 7),Z5488,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2862,Z6220,Z2862,Z2862⟩⟩,⟨⟨Z525,Z4733,Z525,Z525⟩,⟨Z1220,Z5161,Z1220,Z1220⟩,⟨Z2233,Z5715,Z2233,Z2233⟩,⟨(R u121 Z3057 121),Z6512,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z657,Z4824,Z657,Z657⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5277 u109 109),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2433,Z5796,Z2433,Z2433⟩,⟨Z3372,Z6942,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z184,Z3786,(R Z7562 u116 116),Z184⟩,⟨Z903,(R Z4958 u109 109),Z903,Z903⟩,⟨(R u100 Z1799 100),Z5406,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2677,Z6016,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),Z4278,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1044,Z5069,Z1044,Z1044⟩,⟨(R u104 Z2064 104),Z5504,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2907 104),Z6292,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u28 Z552 28),Z4757,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1271 121),Z5178,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2258,Z5737,Z2258,Z2258⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6622 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4868 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1555 32),Z5301,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u104 Z2485 104),(R Z5822 u109 109),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3427,Z7050,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,(R Z7236 u116 116),(R u65 Z27 65)⟩,⟨(R u32 Z774 32),Z4889,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1659,Z5333,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z5842,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z292,Z3858,(R Z7703 u116 116),Z292⟩,⟨Z942,Z5008,Z942,Z942⟩,⟨Z1888,(R Z5456 u109 109),Z1888,Z1888⟩,⟨(R u126 Z2800 126),Z6080,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z473,Z4405,Z473,Z473⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5094 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R Z5560 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2958 121),Z6380,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z590,Z4784,Z590,Z590⟩,⟨Z1359,Z5207,Z1359,Z1359⟩,⟨Z2287,(R Z5767 u109 109),Z2287,Z2287⟩,⟨Z3258,Z6733,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R Z7292 u116 116),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),Z4910,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u36 36),Z5376,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2611,Z5859,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z319 71),Z3978,Z7814,(R u71 Z319 71)⟩,⟨Z976,(R Z5032 u109 109),Z976,Z976⟩,⟨(R u104 Z1951 104),Z5476,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2830,Z6160,Z2830,Z2830⟩⟩,⟨⟨Z491,(R Z4633 u109 109),Z491,Z491⟩,⟨(R u7 Z1143 7),Z5141,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,Z5582,Z2194,Z2194⟩,⟨(R u57 Z3029 57),Z6464,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z623,(R Z4805 u109 109),Z623,Z623⟩,⟨(R u28 Z1397 28),Z5262,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5784,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3322,Z6853,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,Z7485,(R u71 (R u65 Z126 65) 71)⟩,⟨Z877,Z4941,Z877,Z877⟩,⟨Z1757,(R Z5393 u109 109),Z1757,Z1757⟩,⟨(R Z2660 u116 116),Z5972,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4094,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1008,Z5050,Z1008,Z1008⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5492,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2872,Z6236,Z2872,Z2872⟩⟩,⟨⟨Z535,Z4741,Z535,Z535⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5165 u109 109),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2239,(R Z5725 u109 109),Z2239,Z2239⟩,⟨Z3069,(R Z6528 u116 116),Z3069,Z3069⟩⟩,⟨⟨Z679,Z4852,Z679,Z679⟩,⟨Z1461,(R Z5285 u109 109),Z1461,Z1461⟩,⟨Z2444,Z5800,Z2444,Z2444⟩,⟨Z3378,(R Z6980 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z188,Z3801,Z7601,Z188⟩,⟨Z907,Z4963,Z907,Z907⟩,⟨(R u100 Z1848 100),Z5411,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2691 u36 36),Z6028,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u65 Z424 65),Z4294,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1054,Z5073,Z1054,Z1054⟩,⟨(R u104 Z2070 104),Z5508,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2914 104),Z6308,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u28 Z556 28),Z4761,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1279 121),Z5184,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2271,Z5748,Z2271,Z2271⟩,⟨(R u126 Z3200 126),Z6640,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4872,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1566,Z5310,Z1566,Z1566⟩,⟨(R u104 Z2489 104),(R Z5826 u109 109),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3445,Z7155,Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43817 ok43817)
