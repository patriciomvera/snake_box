import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s30313 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117018060974129252) (lf 90117) (lf 90117)) (node (lf 1026919682631049378) (lf 1117021358502264872) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99740291233317385788735498) (lf 1117024657037197408) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 7674737348549831868472) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 12214599734) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 8412670159695316156468) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043744303020015894674) (lf 7969741112153366380552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293467)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 8855337977568157040698) (lf 99517816152213) (lf 99517816152213)) (node (lf 990912328639266970) (lf 909804097522712588) (lf 990912328639266970) (lf 990912328639266970)) (lf 3490125)) (node (node (lf 121506840682651) (lf 1035922479140667432) (lf 121506840682651) (lf 121506840682651)) (node (lf 13758963907) (lf 9150566957436944203852) (lf 13758963907) (lf 13758963907)) (node (lf 66527500754985) (lf 747685506053357600) (lf 66527500754985) (lf 66527500754985)) (lf 13422878792))) (node (node (node (lf 1335431) (lf 128653330300956) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 8043681230626878980140) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432139) (lf 134701315325990) (lf 14027432139) (lf 14027432139)) (node (lf 66527500640313) (lf 972891875701358672) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 253963) (lf 136351925076026) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 837769592691966006) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 936823494652968968) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522857)) (node (node (lf 810733704834072708) (lf 9150359765465805717532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 100617327796375) (lf 1080966172667281466) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859683) (lf 738671709728833556) (lf 1859683) (lf 1859683)) (lf 3490139)) (node (node (lf 2080595991) (lf 963870381587218472) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964864194) (lf 8486484175180238897236) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 199018785882154) (lf 765702103586127908) (lf 199018785882154) (lf 199018785882154)) (lf 1116978477548142603))) (node (node (node (lf 1122437) (lf 16107044904) (lf 1122437) (lf 1122437)) (node (lf 31339370061833) (lf 981879283209945132) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465223) (lf 5903624711100845686792) (lf 5436465223) (lf 5436465223)) (lf 3252619)) (node (node (lf 5435957261) (lf 14227865684) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 954863183003811894) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348821) (lf 6789068428839538032652) (lf 53332287348821) (lf 53332287348821)) (lf 3391797)) (node (node (lf 963857191810515078) (lf 8486403079600620503068) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136351858475188) (lf 8855392028460266979400) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876069) (lf 936830093333495828) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 88521290514576) (lf 1026930672914726952) (lf 88521290514576) (lf 88521290514576)) (node (lf 127008023060679) (lf 8486484176279750525014) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676909) (lf 7969786164642314584102) (lf 15906676909) (lf 15906676909)) (lf 98962489376779))) (node (node (node (lf 9740061023700435124228) (lf 109963242962996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167055019) (lf 8855256909476329340980) (lf 129205167055019) (lf 129205167055019)) (node (lf 1080978823225868432) (lf 7969714090555602108424) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3211535)) (node (node (lf 14027202705) (lf 131956025983066) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 1053942375477149750) (lf 12148170915) (lf 12148170915)) (node (lf 136354006221012) (lf 6125057699778824273932) (lf 136354006221012) (lf 136354006221012)) (lf 3277119)) (node (node (lf 120409073901723) (lf 8486529180390187106332) (lf 120409073901723) (lf 120409073901723)) (node (lf 1507504) (lf 1053952271081799752) (lf 1507504) (lf 1507504)) (node (lf 108203214755541699262988326) (lf 7969714100451206758426) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3449251)) (node (node (lf 29139809902627) (lf 117654187327528) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729796874249) (lf 1080983764853325914) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177937) (lf 828755796904312874) (lf 16175177937) (lf 16175177937)) (lf 1117004866834595916)))) (node (node (node (node (lf 155659) (lf 1117021358502264843) (lf 155659) (lf 155659)) (node (lf 1026919682631049348) (lf 8043591158634331406380) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 129207314768067) (lf 9150666049822886068324) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007253) (lf 936849884542795832) (lf 2007253) (lf 2007253))) (node (node (lf 95118293082253) (lf 131953610063926) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 9150548929844295155764) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531272257522515988) (lf 765686710423339016) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3211553)) (node (node (lf 29139004465157) (lf 900805692213231644) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098977826827436180) (lf 7896161328929044070458) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832804045) (lf 6125012668180596998164) (lf 14832804045) (lf 14832804045)) (lf 3342673)) (node (node (lf 88521223348365) (lf 819754091852234792) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369609411) (lf 1080976068271931468) (lf 15369609411) (lf 15369609411)) (node (lf 62129454227497) (lf 7969930276531855818784) (lf 62129454227497) (lf 62129454227497)) (lf 14362402902))) (node (node (node (lf 1597603) (lf 12080021544) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 9150485875051465343020) (lf 31339370061863) (lf 31339370061863)) (node (lf 13758980237) (lf 134703462809670) (lf 13758980237) (lf 13758980237)) (lf 136905573990584)) (node (node (lf 81605370723245044590002182) (lf 119860189937736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 7896107283534492270646) (lf 4228243495) (lf 4228243495)) (node (lf 14564384979) (lf 7969885227341442498568) (lf 14564384979) (lf 14564384979)) (lf 3375405)) (node (node (lf 954862087519248516) (lf 7379517370382741323804) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101167352037526) (lf 9150639005135377612858) (lf 101167352037526) (lf 101167352037526)) (node (lf 6913024067) (lf 747678908983590932) (lf 6913024067) (lf 6913024067)) (lf 3391845)) (node (node (lf 10805829783) (lf 1035927976698888232) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276964814980) (lf 1053958868151566420) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 15772442827) (lf 792723701350400036) (lf 15772442827) (lf 15772442827)) (lf 116557292929064))) (node (node (node (lf 11074183301) (lf 102266124582956) (lf 11074183301) (lf 11074183301)) (node (lf 89464347826477860678582308) (lf 1035922479141093420) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 53331750395977) (lf 6789068426640514777096) (lf 53331750395977) (lf 53331750395977)) (lf 3383707)) (node (node (lf 3288604689) (lf 131955623329876) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 8043744286519220420662) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 7674512144379207122956) (lf 66526963769431) (lf 66526963769431)) (lf 3522869)) (node (node (lf 1269787) (lf 954848889352650780) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 8412679177889687191624) (lf 102816351084699) (lf 102816351084699)) (node (lf 195719848542244) (lf 6494019608349008805910) (lf 195719848542244) (lf 195719848542244)) (lf 3285391)) (node (node (lf 2886000675) (lf 1117002666804314152) (lf 2886000675) (lf 2886000675)) (node (lf 8486466154191170060422) (lf 1035945568885276758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974503) (lf 909818389160509478) (lf 1974503) (lf 1974503)) (lf 1116991672695062580))) (node (node (node (lf 9740205152083120300038) (lf 119858847760436) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1053944579064430763) (lf 7527172400960118521908) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5839167571) (lf 6789140484234552836104) (lf 5839167571) (lf 5839167571)) (lf 3326223)) (node (node (lf 1812111379) (lf 15704342624) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 8634103147273783115830) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 6272640659568023879692) (lf 1794139) (lf 1794139)) (lf 3162439)) (node (node (lf 981886983952629915) (lf 9150620974244193681436) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12349472928) (lf 8634103157169387765832) (lf 12349472928) (lf 12349472928)) (node (lf 15504007335) (lf 6272640667264605274138) (lf 15504007335) (lf 15504007335)) (lf 3187075)) (node (node (lf 55528894308389) (lf 1117012562409111592) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270279) (lf 9150621008329054142554) (lf 14564270279) (lf 14564270279)) (node (lf 132506990543024) (lf 909820590197129258) (lf 132506990543024) (lf 132506990543024)) (lf 1117009264881107028)))) (node (node (node (node (lf 548883) (lf 94568469331996) (lf 548883) (lf 548883)) (node (lf 88859811120685952419553286) (lf 8043600165833586163756) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1053962173263995074) (lf 134699302060040) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8121147447) (lf 114356189265982) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552966797) (lf 116560715481146) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 1035926877187604532) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237843) (lf 7674638242969750470664) (lf 121510599237843) (lf 121510599237843)) (lf 3227941)) (node (node (lf 10182981046450943836164) (lf 1116978477548240924) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638441930775) (lf 963872581281824826) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794263) (lf 6125039689778361270292) (lf 1794263) (lf 1794263)) (lf 3473749)) (node (node (lf 990879889489084564) (lf 981883680853491752) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13758963845) (lf 9150621000632472748108) (lf 13758963845) (lf 13758963845)) (node (lf 66528037642313) (lf 6494001601647080685604) (lf 66528037642313) (lf 66528037642313)) (lf 15301927012))) (node (node (node (lf 1409359877) (lf 13690830888) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 8043735273822407524396) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906513101) (lf 5682227753418909384712) (lf 15906513101) (lf 15906513101)) (lf 16376496348)) (node (node (lf 1302663) (lf 128656283091016) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 8633977046484216512566) (lf 11745452199) (lf 11745452199)) (node (lf 14564384919) (lf 972852293282758664) (lf 14564384919) (lf 14564384919)) (lf 3522861)) (node (node (lf 10256777044238822162438) (lf 8855256896282189807644) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279136309) (lf 918844281589432392) (lf 66524279136309) (lf 66524279136309)) (node (lf 15369789635) (lf 7453277320681902964756) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 1302679) (lf 102261024309288) (lf 1302679) (lf 1302679)) (node (lf 56629748359235) (lf 8634103163766457532500) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177963) (lf 936838889426518052) (lf 16175177963) (lf 16175177963)) (lf 94567060471852))) (node (node (node (lf 188423) (lf 119858310889516) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 9150611975841031946284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750363153) (lf 7674521149379438624776) (lf 53331750363153) (lf 53331750363153)) (lf 3260681)) (node (node (lf 10805715085) (lf 125358687682646) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 8855401025763917086774) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426865737) (lf 6125012663782550487052) (lf 66526426865737) (lf 66526426865737)) (lf 3277113)) (node (node (lf 85232590957989897410068490) (lf 963856088607408156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 9150548940839411433544) (lf 102816283967642) (lf 102816283967642)) (node (lf 15906676901) (lf 7674737329858134196246) (lf 15906676901) (lf 15906676901)) (lf 3391859)) (node (node (lf 15235063971) (lf 963886874261880872) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 8486529212276024311894) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925295) (lf 7969885243834116915238) (lf 1925295) (lf 1925295)) (lf 1116992772206690358))) (node (node (node (lf 109960357789828) (lf 128654940913716) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941055131685) (lf 900818887963639860) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 738665112659066888) (lf 14698586323) (lf 14698586323)) (lf 3277077)) (node (node (lf 10403094675) (lf 128658162139236) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 9150639002936354357302) (lf 1482805) (lf 1482805)) (node (lf 1558295504352788506) (lf 7453250294686092181516) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490121)) (node (node (lf 18143888236565) (lf 837764092583575592) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663171) (lf 9150620998433449492552) (lf 1663171) (lf 1663171)) (node (lf 62129454243941) (lf 747682207518474266) (lf 62129454243941) (lf 62129454243941)) (lf 3178881)) (node (node (lf 99517413499043) (lf 131948912312360) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335817) (lf 1053967664244621408) (lf 14564335817) (lf 14564335817)) (node (lf 811091) (lf 7674737344151785357360) (lf 811091) (lf 811091)) (lf 1080983764853276683)))) (node (node (node (node (lf 1204357) (lf 116558702215196) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 9150404810258172526636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 182524299550794) (lf 134700107366420) (lf 182524299550794) (lf 182524299550794)) (node (lf 2039929) (lf 972886378143219782) (lf 2039929) (lf 2039929))) (node (node (lf 918828892453732493) (lf 125356808634426) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1062944631225090188) (lf 8855473082258443518004) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832836821) (lf 7674674271766769500168) (lf 14832836821) (lf 14832836821)) (lf 3260711)) (node (node (lf 117110136283283) (lf 8043555121041219354652) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 9150566947541339553850) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14631485598) (lf 6493992585651732906004) (lf 14631485598) (lf 14631485598)) (lf 3359067)) (node (node (lf 1302559) (lf 1116991671687872552) (lf 1302559) (lf 1302559)) (node (lf 15369674957) (lf 8412679184486756958292) (lf 15369674957) (lf 15369674957)) (node (lf 108807751488355205487591464) (lf 7969741127546529169444) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 16107233392))) (node (node (node (lf 2483200005) (lf 786472) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 9150539918246993887276) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832738445) (lf 6493884492663606050824) (lf 14832738445) (lf 14832738445)) (lf 211114286514272)) (node (node (lf 1187857) (lf 131955086458956) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 8412634131997808754742) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 6051198665889813790732) (lf 118211661586583) (lf 118211661586583)) (lf 3260721)) (node (node (lf 118208171532435) (lf 9150422815860589019164) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 954873078608461896) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 7969822183543728963604) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 1297089471455674384) (lf 954873077803057192) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 98531217821735768226848774) (lf 9150639019429028773972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177957) (lf 6789194543922755797030) (lf 16175177957) (lf 16175177957)) (lf 1116987274648551468))) (node (node (node (lf 1237127) (lf 131952938975276) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 9150666019036560490540) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178579089) (lf 6051252706886319079432) (lf 132505178579089) (lf 132505178579089)) (lf 3244301)) (node (node (lf 11879456905) (lf 14630518874) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 8855419040162426601526) (lf 3557187603) (lf 3557187603)) (node (lf 136903762043081) (lf 6051252709085342334988) (lf 136903762043081) (lf 136903762043081)) (lf 3473723)) (node (node (lf 102814874558611) (lf 1035913683048071196) (lf 102814874558611) (lf 102814874558611)) (node (lf 1432179320012783646) (lf 8634058121173113978952) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 57731273482279) (lf 972859989864153110) (lf 57731273482279) (lf 57731273482279)) (lf 3539315)) (node (node (lf 12013887651) (lf 1035944469373550632) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 9150666042126304673878) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161873) (lf 972868785957175334) (lf 7584161873) (lf 7584161873)) (lf 112159246516300))) (node (node (node (lf 352267) (lf 109963377180726) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 9150485879449511854132) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134467) (lf 747672309095251976) (lf 14430134467) (lf 14430134467)) (lf 3293463)) (node (node (lf 12013723795) (lf 131956831289446) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 8043681238323460374586) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510733439179) (lf 7969786150348663422988) (lf 121510733439179) (lf 121510733439179)) (lf 3375437)) (node (node (lf 1279039888305635340) (lf 963864884028997672) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161600707) (lf 954875277631717452) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 6125057710773940551712) (lf 66528037642343) (lf 66528037642343)) (lf 327691)) (node (node (lf 125906229502117) (lf 1117018059967332392) (lf 125906229502117) (lf 125906229502117)) (node (lf 972891882211819656) (lf 1080990361923141728) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2007251) (lf 936845486496284720) (lf 2007251) (lf 2007251)) (lf 126452897726560))))) (node (node (node (node (node (lf 155653) (lf 1117018059967332363) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 1117024657037197352) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 8855473108646722584676) (lf 120410282221763) (lf 120410282221763)) (node (lf 134155586912434) (lf 7969885253729721565240) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 81000833945388945089052676) (lf 125356540198966) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 8486457135990288580660) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 747672311913824264) (lf 1744981) (lf 1744981)) (lf 3440925)) (node (node (lf 1220629) (lf 774704900767809564) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 9150485882748046737466) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853205) (lf 936825695286984716) (lf 14832853205) (lf 14832853205)) (lf 3539277)) (node (node (lf 86322065875085) (lf 1053936877918584872) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295834819) (lf 1026932871938179148) (lf 14295834819) (lf 14295834819)) (node (lf 57731273269289) (lf 7453250305681208459296) (lf 57731273269289) (lf 57731273269289)) (lf 13691314252))) (node (node (node (lf 1597575) (lf 131951865233436) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 900814489917128748) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510062301387) (lf 1103500667370799146) (lf 121510062301387) (lf 121510062301387)) (lf 13872496543862660726840)) (node (node (lf 385055) (lf 112163608428616) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 9150422830154240180278) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 972852292208803848) (lf 1761367) (lf 1761367)) (lf 3162411)) (node (node (lf 954848892909928580) (lf 7379508363183486566428) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101167352135846) (lf 1116994970223116346) (lf 101167352135846) (lf 101167352135846)) (node (lf 6913040483) (lf 6494001592850987663380) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 4228112411) (lf 981884780365135912) (lf 4228112411) (lf 4228112411)) (node (lf 954875284611940484) (lf 9150566961834990714964) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 1630361895557480490) (lf 6789194542823244169252) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94560953106443))) (node (node (node (lf 10000375941) (lf 16643981352) (lf 10000375941) (lf 10000375941)) (node (lf 57728186064937) (lf 8486484153190006341676) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302214727) (lf 6051198663690790535176) (lf 5302214727) (lf 5302214727)) (lf 3260675)) (node (node (lf 2214731785) (lf 125358553464916) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 8486457137089800208438) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603593) (lf 666609714825691148) (lf 48934106603593) (lf 48934106603593)) (lf 3424565)) (node (node (lf 963870385950048390) (lf 8855337961075482624028) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 9150539933640156676168) (lf 1531963) (lf 1531963)) (node (lf 195720049893474) (lf 972858890352525332) (lf 195720049893474) (lf 195720049893474)) (lf 3457387)) (node (node (lf 1335331) (lf 1035937872303685672) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 8855419057754612645974) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906480301) (lf 792724800862027814) (lf 15906480301) (lf 15906480301)) (lf 1026919677798285323))) (node (node (node (lf 9740205138888510980100) (lf 112162266251316) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167022243) (lf 7379535397975390371892) (lf 129205167022243) (lf 129205167022243)) (node (lf 131955422757008) (lf 720650714149552136) (lf 131955422757008) (lf 131955422757008)) (lf 3244303)) (node (node (lf 7674638256168252833928) (lf 136354072559706) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170899) (lf 1080963973644025910) (lf 12148170899) (lf 12148170899)) (node (lf 1117012018962530504) (lf 7453223273088327909388) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3309887)) (node (node (lf 120409073868947) (lf 8855464061865049227292) (lf 120409073868947) (lf 120409073868947)) (node (lf 1507488) (lf 1080973869248675912) (lf 1507488) (lf 1507488)) (node (lf 13208400238713586106406) (lf 6272631660065350516762) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 3473785)) (node (node (lf 29140078370853) (lf 1117010363385823272) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745161) (lf 1117012562409160794) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175177905) (lf 909820588183765034) (lf 16175177905) (lf 16175177905)) (lf 1117004865827602443)))) (node (node (node (node (lf 286731) (lf 1117024658043895920) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 810742497369554988) (lf 56628540153895) (lf 56628540153895)) (node (lf 119860459299010) (lf 9150639029324633423974) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007221) (lf 972878681561825336) (lf 2007221) (lf 2007221))) (node (node (lf 112710479126669) (lf 136351656640566) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 981883681256456244) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522515988) (lf 6789194527430081380360) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244321)) (node (node (lf 46732801187861) (lf 981870486713860124) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296204436) (lf 8412670162993851039802) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832803997) (lf 7674539170375017906196) (lf 14832803997) (lf 14832803997)) (lf 3375445)) (node (node (lf 121506840682645) (lf 900818886352863272) (lf 121506840682645) (lf 121506840682645)) (node (lf 15369674947) (lf 1117004865827766348) (lf 15369674947) (lf 15369674947)) (node (lf 66527500738633) (lf 936836690403262496) (lf 66527500738633) (lf 66527500738633)) (lf 14630469643))) (node (node (node (lf 873787397950718084) (lf 12214255656) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 918828888426643500) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849485) (lf 134704133898320) (lf 121509793849485) (lf 121509793849485)) (lf 2007277)) (node (node (lf 1187975) (lf 13422559304) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 8043681236124437119030) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748167) (lf 891787499989942280) (lf 119311441748167) (lf 119311441748167)) (lf 3391789)) (node (node (lf 1237015) (lf 819740900531290140) (lf 1237015) (lf 1237015)) (node (lf 100617260679318) (lf 9150666026733141884986) (lf 100617260679318) (lf 100617260679318)) (node (lf 6913024035) (lf 7969759133148945661972) (lf 6913024035) (lf 6913024035)) (lf 3424613)) (node (node (lf 1319071) (lf 1053942375476805672) (lf 1319071) (lf 1319071)) (node (lf 1026937276964864132) (lf 1080980466318442580) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 15772442795) (lf 828752498369429540) (lf 15772442795) (lf 15772442795)) (lf 9060483112))) (node (node (node (lf 1220741) (lf 109962706092076) (lf 1220741) (lf 1220741)) (node (lf 89464347826474012186542088) (lf 1053936877919010860) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 62127843418185) (lf 7674512142180183867400) (lf 62127843418185) (lf 62127843418185)) (lf 3178761)) (node (node (lf 5436088337) (lf 136353669906516) (lf 5436088337) (lf 5436088337)) (node (lf 16174686381) (lf 963870382258569270) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882121) (lf 7969660049559096819724) (lf 66526426882121) (lf 66526426882121)) (lf 3359031)) (node (node (lf 50031738724379) (lf 8412670146501176623132) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550815914) (lf 8486466154184659615816) (lf 12550815914) (lf 12550815914)) (node (lf 195720049893412) (lf 7453250300183650320406) (lf 195720049893412) (lf 195720049893412)) (lf 3408241)) (node (node (lf 11208532131) (lf 112156629106728) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575462789254) (lf 1053959967663194198) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175128751) (lf 972868784883220518) (lf 16175128751) (lf 16175128751)) (lf 1116991671687872523))) (node (node (node (lf 79174032212100) (lf 12080382004) (lf 79174032212100) (lf 79174032212100)) (node (lf 1053944578930204834) (lf 7822320306140008218676) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6107603027) (lf 7453223270889304653832) (lf 6107603027) (lf 6107603027)) (lf 3178773)) (node (node (lf 1812127763) (lf 16107044960) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 8855464076158700388406) (lf 12550824099) (lf 12550824099)) (node (lf 190221619183690) (lf 6494001588452941152268) (lf 190221619183690) (lf 190221619183690)) (lf 3227975)) (node (node (lf 981886983818403986) (lf 9150638988642703196188) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1597507) (lf 8855464086054305038408) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 7453232287984164061210) (lf 127008828350631) (lf 127008828350631)) (lf 3219847)) (node (node (lf 55528894341157) (lf 125351037239336) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512009) (lf 9150639022727563657306) (lf 13490512009) (lf 13490512009)) (node (lf 974947) (lf 972870984980430890) (lf 974947) (lf 974947)) (lf 1117009263874179083)))) (node (node (node (node (lf 548899) (lf 100066027552796) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 819749696624312364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128657491845314) (lf 1103463281961631756) (lf 128657491845314) (lf 128657491845314)) (node (lf 7986798679) (lf 118754235842622) (lf 7986798679) (lf 7986798679))) (node (node (lf 774704907479523460) (lf 117660227125306) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 792728653582860428) (lf 1053941275965521972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564368595) (lf 7969786148149640167432) (lf 14564368595) (lf 14564368595)) (lf 3162407)) (node (node (lf 10182981059645553156100) (lf 6641602571436743295004) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 31339772698647) (lf 8855401027962940342330) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698602655) (lf 7674566191972782178324) (lf 14698602655) (lf 14698602655)) (lf 3490133)) (node (node (lf 990879889489084556) (lf 98962489376808) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15369674953) (lf 9150639015030982262860) (lf 15369674953) (lf 15369674953)) (node (lf 66528037642281) (lf 6789149506826970382372) (lf 66528037642281) (lf 66528037642281)) (lf 15436144742))) (node (node (node (lf 2483101701) (lf 14227767336) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 954857685445673004) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432077) (lf 5903588682303826657288) (lf 14027432077) (lf 14027432077)) (lf 991345)) (node (node (lf 1433735) (lf 131954818023496) (lf 1433735) (lf 1433735)) (node (lf 1433771) (lf 8855337975369133785142) (lf 1433771) (lf 1433771)) (node (lf 119311441649815) (lf 5534689831825006821388) (lf 119311441649815) (lf 119311441649815)) (lf 3178801)) (node (node (lf 10256777044239291965446) (lf 9150404801462079504412) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 66524279136297) (lf 8412634141893413404744) (lf 66524279136297) (lf 66524279136297)) (node (lf 15369789603) (lf 7674638249566820237332) (lf 15369789603) (lf 15369789603)) (lf 3359079)) (node (node (lf 1318945) (lf 1080966172666970152) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 8855464092651374805076) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726117) (lf 972867686445547556) (lf 15906726117) (lf 15906726117)) (lf 94564442800139))) (node (node (node (lf 319495) (lf 11543511084) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 8634112148975479734316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 675614717875765256) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293449)) (node (node (lf 11879456909) (lf 128657222615126) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 9150548930943806783542) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 6272586616372495335436) (lf 66526963769417) (lf 66526963769417)) (lf 3359035)) (node (node (lf 87421711769747) (lf 981870487116922908) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816283967642) (lf 981894676372734024) (lf 102816283967642) (lf 102816283967642)) (node (lf 1099008066820260004) (lf 891795196571336726) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424627)) (node (node (lf 11476983971) (lf 981901273039798312) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 9150611998930776129622) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892527) (lf 891803992664358950) (lf 1892527) (lf 1892527)) (lf 1080966172666970123))) (node (node (node (lf 109960827576452) (lf 131953475846196) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055131661) (lf 8412616116499787612212) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 6272640657369000624136) (lf 14295916739) (lf 14295916739)) (lf 3162391)) (node (node (lf 12013707411) (lf 131956697071716) (lf 12013707411) (lf 12013707411)) (node (lf 1387139475112869924) (lf 9150666024534118629430) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832853203) (lf 7969759128750899150860) (lf 14832853203) (lf 14832853203)) (lf 3195211)) (node (node (lf 18143888236557) (lf 900814488306286632) (lf 18143888236557) (lf 18143888236557)) (node (lf 1728707) (lf 8855491107652069310536) (lf 1728707) (lf 1728707)) (node (lf 66527500755045) (lf 7453250302382673575962) (lf 66527500755045) (lf 66527500755045)) (lf 10470088732)) (node (node (lf 125905692565667) (lf 136347495694376) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399305) (lf 1080989262411497568) (lf 14027399305) (lf 14027399305)) (node (lf 811059) (lf 891809490222497840) (lf 811059) (lf 811059)) (lf 1117012563415990362)))) (node (node (node (node (lf 1335429) (lf 10469769244) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 837764095133827116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495239061920104460) (lf 1103475378200330276) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121032793) (lf 7969930299621600002122) (lf 8121032793) (lf 8121032793))) (node (node (lf 918828892453707908) (lf 126456320278586) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693858444) (lf 9150639001836842729524) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237781) (lf 7969822176946659196936) (lf 121510599237781) (lf 121510599237781)) (lf 3309863)) (node (node (lf 99516339626117) (lf 774704904257503260) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 1026922976333529146) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288977) (lf 6789140490831622602772) (lf 6510288977) (lf 6510288977)) (lf 3391835)) (node (node (lf 2214846491) (lf 837769590141796392) (lf 2214846491) (lf 2214846491)) (node (lf 14295867525) (lf 8855401042256591503444) (lf 14295867525) (lf 14295867525)) (node (lf 1925227) (lf 747687705076613156) (lf 1925227) (lf 1925227)) (lf 16107044875))) (node (node (node (lf 9463472261) (lf 15301640232) (lf 9463472261) (lf 9463472261)) (node (lf 31338833158153) (lf 963864884700430380) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906480269) (lf 7969624018563054534664) (lf 15906480269) (lf 15906480269)) (lf 3162371)) (node (node (lf 1140957193) (lf 136353133035596) (lf 1140957193) (lf 1140957193)) (node (lf 11215841098488869093392) (lf 9150503894947532996662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430036119) (lf 6124985642184786214924) (lf 14430036119) (lf 14430036119)) (lf 3309873)) (node (node (lf 118209782145171) (lf 7896107269240841109532) (lf 118209782145171) (lf 118209782145171)) (node (lf 136901614297269) (lf 8412670170690432434248) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772442819) (lf 828743702276407316) (lf 15772442819) (lf 15772442819)) (lf 3178857)) (node (node (lf 1297089471455658000) (lf 963880277192015912) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98531217821735768159698950) (lf 9150666041026793046100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177933) (lf 792724798043455526) (lf 16175177933) (lf 16175177933)) (lf 1116987273641295883))) (node (node (node (lf 1368199) (lf 136350985551916) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 7379517383576880857140) (lf 102815948431523) (lf 102815948431523)) (node (lf 132505178546321) (lf 6125039683181291503624) (lf 132505178546321) (lf 132505178546321)) (lf 3293453)) (node (node (lf 14026940553) (lf 125358956118106) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 9150566945342316298294) (lf 3959873587) (lf 3959873587)) (node (lf 136903762026697) (lf 6125039685380314759180) (lf 136903762026697) (lf 136903762026697)) (lf 3506491)) (node (node (lf 120407060603027) (lf 1053928081825988636) (lf 120407060603027) (lf 120407060603027)) (node (lf 1432179319744348190) (lf 9150566955237920948296) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 57731273252903) (lf 6051252716781923729434) (lf 57731273252903) (lf 57731273252903)) (lf 3252619)) (node (node (lf 15235113123) (lf 1080980466318344232) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 1026940568519573594) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454063665) (lf 7453277332776530870314) (lf 62129454063665) (lf 62129454063665)) (lf 1026932871938015243))) (node (node (node (lf 614411) (lf 116560447045686) (lf 614411) (lf 614411)) (node (lf 1351106279510458380) (lf 918833286473154612) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430134419) (lf 7305658325498614562824) (lf 14430134419) (lf 14430134419)) (lf 3326231)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112755220) (lf 900822186498523194) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698569931) (lf 792710507210866700) (lf 14698569931) (lf 14698569931)) (lf 3391821)) (node (node (lf 1279038238836817932) (lf 981879282806915112) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235342531) (lf 8412670172889455689804) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243913) (lf 7969732118148251156512) (lf 62129454243913) (lf 62129454243913)) (lf 11543830572)) (node (node (lf 125905692565637) (lf 1080990361923141672) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1117019159478976608) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 972874283515314224) (lf 2007219) (lf 2007219)) (lf 128651921014880))))) (node (node (node (node (node (lf 286725) (lf 1080992560946429963) (lf 286725) (lf 286725)) (node (lf 1026919682161262724) (lf 6715425585324827770924) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129206375243971) (lf 9150621013826612281444) (lf 129206375243971) (lf 129206375243971)) (node (lf 2040053) (lf 891813888269008952) (lf 2040053) (lf 2040053))) (node (node (lf 81000834017446539126980612) (lf 126456051843126) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 9150539922645040398388) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972369429) (lf 7453250292487068925960) (lf 48933972369429) (lf 48933972369429)) (lf 3490077)) (node (node (lf 29139004465171) (lf 810733698323644444) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098979476296319140) (lf 918836585008037946) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853197) (lf 972854492306014220) (lf 14832853197) (lf 14832853197)) (lf 3244369)) (node (node (lf 121506572230805) (lf 1080958476085461032) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369576643) (lf 1035940071327137868) (lf 15369576643) (lf 15369576643)) (node (lf 66528037642341) (lf 7674737335355692335136) (lf 66528037642341) (lf 66528037642341)) (lf 14228185172))) (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 8412616112101741101100) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738507) (lf 134701986414640) (lf 14832738507) (lf 14832738507)) (lf 16712106200)) (node (node (lf 647199) (lf 116561655005256) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 7527172402059630149686) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 74773770518536) (lf 47834326425623) (lf 47834326425623)) (lf 3195179)) (node (node (lf 954862087519248530) (lf 810733701276532764) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101167352135830) (lf 9150611983537613340730) (lf 101167352135830) (lf 101167352135830)) (node (lf 7181475939) (lf 7453232284685629177876) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 4228112407) (lf 100062001020968) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878649868420) (lf 1026937269984690260) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 15906726059) (lf 7453277329477995986980) (lf 15906726059) (lf 15906726059)) (lf 100059182333963))) (node (node (node (lf 11074117765) (lf 98967589650476) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128457) (lf 9150566939844758159404) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 6124985639985762959368) (lf 1712209) (lf 1712209)) (lf 3318163)) (node (node (lf 3288473609) (lf 126458065109076) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 8855392018564662329398) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 7305577262904345001996) (lf 66526426882133) (lf 66526426882133)) (lf 3473717)) (node (node (lf 963870386419851398) (lf 9150485866255372320796) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638576050203) (lf 8043744296414825070664) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727339044) (lf 7969741119849947774998) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506539)) (node (node (lf 2617548835) (lf 1053952271081603112) (lf 2617548835) (lf 2617548835)) (node (lf 963880284776317062) (lf 9150566962934502342742) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8855504637150434525356) (lf 7969822193439333613606) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1053941275965161483))) (node (node (node (lf 79791760605864921497911300) (lf 116560312827956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837765199746654370) (lf 837768493180338228) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 131955422724240) (lf 6125057697579801018376) (lf 131955422724240) (lf 131955422724240)) (lf 3260687)) (node (node (lf 1204243) (lf 15301640288) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 1116992771199860790) (lf 12550856883) (lf 12550856883)) (node (lf 136354006221000) (lf 7969732107153134878732) (lf 136354006221000) (lf 136354006221000)) (lf 3350935)) (node (node (lf 837756402579759250) (lf 9150611967044938924060) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1441952) (lf 1117002666804510792) (lf 1441952) (lf 1441952)) (node (lf 13208400238163494748198) (lf 7453223280784909303834) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506553)) (node (node (lf 55528357437477) (lf 119853210615848) (lf 55528357437477) (lf 55528357437477)) (node (lf 12101532535098593321030) (lf 8855464095949909688410) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16174948529) (lf 7674755355251759988778) (lf 16174948529) (lf 16174948529)) (lf 116557293027412)))) (node (node (node (node (lf 548875) (lf 1117024657037197323) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 9150395803058917769260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128656552321218) (lf 9150666050922397696102) (lf 128656552321218) (lf 128656552321218)) (node (lf 8121147495) (lf 936857579513495614) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552868493) (lf 109963645616186) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 9150566944242804670516) (lf 130304007577765) (lf 130304007577765)) (node (lf 186922681647124) (lf 792708305369038856) (lf 186922681647124) (lf 186922681647124)) (lf 3277089)) (node (node (lf 46732801122309) (lf 85768349745180) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499191) (lf 8855392020763685584954) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 7969687075554907602964) (lf 14832738461) (lf 14832738461)) (lf 3391829)) (node (node (lf 121506840682637) (lf 918833285130780712) (lf 121506840682637) (lf 121506840682637)) (node (lf 14295867593) (lf 8486529206778466173004) (lf 14295867593) (lf 14295867593)) (node (lf 66527500738601) (lf 972865487422292000) (lf 66527500738601) (lf 66527500738601)) (lf 1106016))) (node (node (node (lf 1089541) (lf 12482723880) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 9150503889449974857772) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871693) (lf 134704670769240) (lf 130305886871693) (lf 130305886871693)) (lf 2007261)) (node (node (lf 1302673) (lf 125357748158536) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 900819987475267638) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748119) (lf 7969930263337716285448) (lf 119311441748119) (lf 119311441748119)) (lf 3440941)) (node (node (lf 10256632915856606773254) (lf 8412535038512355262492) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1515577) (lf 7822338331533634011208) (lf 1515577) (lf 1515577)) (node (lf 15504023779) (lf 6789194534027151147028) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 10671579287) (lf 1116992771199516712) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1117009263874277460) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 891802893152731172) (lf 15772246187) (lf 15772246187)) (lf 125351036780555))) (node (node (node (lf 1351813) (lf 116559775957036) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 1080958476085887020) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 666607518621007880) (lf 62128917192781) (lf 62128917192781)) (lf 3211529)) (node (node (lf 5436219409) (lf 119861129461846) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 8412679167994082541622) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287332425) (lf 666609717644263436) (lf 53332287332425) (lf 53332287332425)) (lf 3408183)) (node (node (lf 85231410240267290920763402) (lf 8486457122796149047324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550815898) (lf 8634040106774604464200) (lf 12550815898) (lf 12550815898)) (node (lf 15906676963) (lf 7969822184643240591382) (lf 15906676963) (lf 15906676963)) (lf 3482023)) (node (node (lf 11476967587) (lf 1080976068271767592) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575395639430) (lf 1080981565830070358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974447) (lf 91266444935206) (lf 1974447) (lf 1974447)) (lf 954863182198259723))) (node (node (node (lf 900799099506311300) (lf 125356405981236) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053944579064422562) (lf 7896107282434980642868) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6107619411) (lf 7674584199774221926408) (lf 6107619411) (lf 6107619411)) (lf 3195157)) (node (node (lf 5570224147) (lf 16643981408) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 9150611981338590085174) (lf 12550824083) (lf 12550824083)) (node (lf 190221619183642) (lf 7453232280287582666764) (lf 190221619183642) (lf 190221619183642)) (lf 3293511)) (node (node (lf 981886983952621714) (lf 9150666010240467468316) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5033746499) (lf 9150611991234194735176) (lf 5033746499) (lf 5033746499)) (node (lf 15503777959) (lf 7674593216869081333786) (lf 15503777959) (lf 15503777959)) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 126450683084840) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912455614601) (lf 9150666044325327929434) (lf 114912455614601) (lf 114912455614601)) (node (lf 974931) (lf 828759095439196208) (lf 974931) (lf 974931)) (lf 1117010363385823243)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265050841116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 8412535047308448284716) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1103472078591655956) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 7969930297422576746566) (lf 7986798647) (lf 7986798647))) (node (node (lf 918820095555379332) (lf 119859250413626) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1062946280693907620) (lf 1080962874132398132) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14832804051) (lf 792708308187611144) (lf 14832804051) (lf 14832804051)) (lf 3211559)) (node (node (lf 99516339626131) (lf 6715389547731715719196) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 9150548933142830039098) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794207) (lf 7969714097152671875092) (lf 1794207) (lf 1794207)) (lf 3539285)) (node (node (lf 990878240020267148) (lf 1035926877187244072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295834757) (lf 9150666036628746534988) (lf 14295834757) (lf 14295834757)) (node (lf 62129453998121) (lf 7453232293481722200100) (lf 62129453998121) (lf 62129453998121)) (lf 15704342539))) (node (node (node (lf 1409392645) (lf 14362001448) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061861) (lf 8412670155297269645356) (lf 31339370061861) (lf 31339370061861)) (node (lf 121510062301325) (lf 6051162634893771505672) (lf 121510062301325) (lf 121510062301325)) (lf 991329)) (node (node (lf 1433759) (lf 136352864600136) (lf 1433759) (lf 1433759)) (node (lf 1433767) (lf 9150485880549023481910) (lf 1433767) (lf 1433767)) (node (lf 14430134471) (lf 5682263784414951669772) (lf 14430134471) (lf 14430134471)) (lf 3211569)) (node (node (lf 84023517546408279781031942) (lf 837755299040804892) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524279119913) (lf 9150503904843137646664) (lf 66524279119913) (lf 66524279119913)) (node (lf 15772475619) (lf 7969786154746709934100) (lf 15772475619) (lf 15772475619)) (lf 3408231)) (node (node (lf 1297054836638056464) (lf 1116994970222805032) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 98531217785703672605851654) (lf 9150611997831264501844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726093) (lf 6494019617145101828134) (lf 15906726093) (lf 15906726093)) (lf 1053936877918584843))) (node (node (node (lf 581639) (lf 125355869110316) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 9150620983040286703660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298454544) (lf 5903651732698609958920) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3178765)) (node (node (lf 14026940557) (lf 131955757547606) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 981884780768084022) (lf 3691421747) (lf 3691421747)) (node (lf 119311441764553) (lf 7674539165976971395084) (lf 119311441764553) (lf 119311441764553)) (lf 3391803)) (node (node (lf 102815008792731) (lf 9150566931048665137180) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 8412697192288196706376) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1892455) (lf 7969930271034297679894) (lf 1892455) (lf 1892455)) (lf 3473779)) (node (node (lf 12013854883) (lf 116554675683368) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 9150621006130030886998) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957100691630) (lf 909818391173873702) (lf 131957100691630) (lf 131957100691630)) (lf 1116994970222805003))) (node (node (node (lf 106507) (lf 136351522422836) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 8486403092794760036404) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 6494001586253917896712) (lf 14295916691) (lf 14295916691)) (lf 3227927)) (node (node (lf 14161191059) (lf 136354743648356) (lf 14161191059) (lf 14161191059)) (node (lf 1387139475112869908) (lf 7822320309438543102010) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14832853195) (lf 765688909446594572) (lf 14832853195) (lf 14832853195)) (lf 3260747)) (node (node (lf 15944730714125) (lf 918828887084204072) (lf 15944730714125) (lf 15944730714125)) (node (lf 1859779) (lf 9150639012831959007304) (lf 1859779) (lf 1859779)) (node (lf 57731273498697) (lf 828747000811290650) (lf 57731273498697) (lf 57731273498697)) (lf 10469212171)) (node (node (lf 125906229436579) (lf 1035953265466703912) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270217) (lf 1117018059967332448) (lf 14564270217) (lf 14564270217)) (node (lf 679987) (lf 7674755358550294872112) (lf 679987) (lf 679987)) (lf 125353386082400)))) (node (node (node (node (lf 1597573) (lf 125354795368476) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 9150422824656682041388) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 182524098199564) (lf 1103500666968145956) (lf 182524098199564) (lf 182524098199564)) (node (lf 8121032761) (lf 936859780147445834) (lf 8121032761) (lf 8121032761))) (node (node (lf 253969) (lf 128655343566906) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 9150666023434607001652) (lf 1433647) (lf 1433647)) (node (lf 14564368533) (lf 828737105206640648) (lf 14564368533) (lf 14564368533)) (lf 3326247)) (node (node (lf 117110136348821) (lf 8412490002516081475612) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 1035930175722487866) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287299617) (lf 7453223277486374420500) (lf 53332287299617) (lf 53332287299617)) (lf 3440987)) (node (node (lf 2214846487) (lf 918834384642424872) (lf 2214846487) (lf 2214846487)) (node (lf 15369609349) (lf 9150548947436481200212) (lf 15369609349) (lf 15369609349)) (node (lf 199018786078794) (lf 7453250307880231714852) (lf 199018786078794) (lf 199018786078794)) (lf 16644104312))) (node (node (node (lf 10000343173) (lf 15435874344) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999397) (lf 8855401020266358947884) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898132620) (lf 630578721601978376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3187075)) (node (node (lf 2214731789) (lf 117661971955796) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 7896161326730020814902) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 972895731106496662) (lf 6272559594774731063308) (lf 972895731106496662) (lf 972895731106496662)) (lf 3326257)) (node (node (lf 118209782210711) (lf 8043681221830785957916) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622839) (lf 8486457146985404858440) (lf 16711622839) (lf 16711622839)) (node (lf 15772442787) (lf 7674755343157132083220) (lf 15772442787) (lf 15772442787)) (lf 3359083)) (node (node (lf 10805829789) (lf 981894675969933352) (lf 10805829789) (lf 10805829789)) (node (lf 118210990497987) (lf 981902372954128470) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175177901) (lf 7453277330577507614758) (lf 16175177901) (lf 16175177901)) (lf 918833285130780683))) (node (node (node (lf 1630343) (lf 100067638165556) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 819754094670823476) (lf 129204227498147) (lf 129204227498147)) (node (lf 131955422757064) (lf 7305631303900850290696) (lf 131955422757064) (lf 131955422757064)) (lf 3326221)) (node (node (lf 11879587985) (lf 126458467762266) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 1026920777310273590) (lf 12282405043) (lf 12282405043)) (node (lf 1117012018962530504) (lf 7674566187574735667212) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3162431)) (node (node (lf 120409073885339) (lf 1080949679992864796) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732412989545260630046) (lf 1026930672914923592) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13208400238713586335814) (lf 6125039693076896153626) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3375481)) (node (node (lf 8338730055520019054755) (lf 1117009263874179112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333810761) (lf 1035947767908532314) (lf 57730333810761) (lf 57730333810761)) (node (lf 7583965233) (lf 7969786166841337839658) (lf 7583965233) (lf 7583965233)) (lf 1053954470104891403))) (node (node (node (lf 1155085) (lf 117659958689846) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 9150503893848021368884) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569923) (lf 7453232278088559411208) (lf 14698569923) (lf 14698569923)) (lf 3195163)) (node (node (lf 12013756563) (lf 131957099724906) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 8412616119798322495546) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569883) (lf 7969822179145682452492) (lf 14698569883) (lf 14698569883)) (lf 3440973)) (node (node (lf 88521223397525) (lf 94564442800168) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 8855392030659290234956) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243881) (lf 738678306798600224) (lf 62129454243881) (lf 62129454243881)) (lf 12080701492)) (node (node (lf 125906229436549) (lf 1117019159478976552) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 1080992560946430048) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 972878680487870520) (lf 1859795) (lf 1859795)) (lf 131950455947360))))) (node (node (node (node (node (lf 548869) (lf 1117021359509012586) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 7379508371979579588652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314784459) (lf 9150639028225121796196) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007269) (lf 7969930289725995352120) (lf 2007269) (lf 2007269))) (node (node (lf 86321394720901) (lf 128655075131446) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 963869282746941492) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922882998354) (lf 7969759126551875895304) (lf 186922882998354) (lf 186922882998354)) (lf 3178785)) (node (node (lf 46732801122323) (lf 819740897712603164) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098979476296319124) (lf 9150503897146556252218) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853149) (lf 6051225691885624573972) (lf 14832853149) (lf 14832853149)) (lf 3293521)) (node (node (lf 121506572230797) (lf 1116987273641295912) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295867587) (lf 1053954470105055308) (lf 14295867587) (lf 14295867587)) (node (lf 62129454227529) (lf 891800694129475616) (lf 62129454227529) (lf 62129454227529)) (lf 14227767307))) (node (node (node (lf 1597587) (lf 11543085096) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 8855337969871575646252) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906480331) (lf 16442523710) (lf 15906480331) (lf 15906480331)) (lf 16712106168)) (node (node (lf 647215) (lf 117661166649416) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 7822320307239519846454) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419557713788998) (lf 7674737322161552801800) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3309867)) (node (node (lf 954862087049461892) (lf 8412526031313100505116) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 828762948696850582) (lf 9150620990736868098106) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 7181492323) (lf 7674593213570546450452) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 10805829787) (lf 1026920777309929512) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276696379524) (lf 1035944469373648980) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 130307900137643) (lf 7969786163542802956324) (lf 130307900137643) (lf 130307900137643)) (lf 112155286634507))) (node (node (node (lf 1155205) (lf 100067101294636) (lf 1155205) (lf 1155205)) (node (lf 57728185999369) (lf 1026915279752134700) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192783) (lf 6493920521460625080328) (lf 62128917192783) (lf 62128917192783)) (lf 3326211)) (node (node (lf 5435957257) (lf 128657088397396) (lf 5435957257) (lf 5435957257)) (node (lf 16174686383) (lf 9150539923744552026166) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348809) (lf 7453151215494289850380) (lf 53332287348809) (lf 53332287348809)) (lf 3506485)) (node (node (lf 7896026205551422750854) (lf 9150503880653881835548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414162721943142426) (lf 963880277863219272) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603338648727339044) (lf 747680008495218710) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3539307)) (node (node (lf 2885984291) (lf 1080973869248479272) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 1026938369496318038) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974507) (lf 828753597881057318) (lf 1974507) (lf 1974507)) (lf 1080962874132037643))) (node (node (node (lf 9740205152082650513412) (lf 117659824472116) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1053937981860438178) (lf 8855274923874838855732) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1728595) (lf 6493992579054663139336) (lf 1728595) (lf 1728595)) (lf 3293455)) (node (node (lf 1543675923) (lf 15435874400) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 8486529194683838267446) (lf 12282388643) (lf 12282388643)) (node (lf 136354006204616) (lf 738667311682322444) (lf 136354006204616) (lf 136354006204616)) (lf 3547567)) (node (node (lf 981871590655615122) (lf 8855473069064303984668) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12349472928) (lf 8486529204579442917448) (lf 12349472928) (lf 12349472928)) (node (lf 15504007367) (lf 738675008263716890) (lf 15504007367) (lf 15504007367)) (lf 3539321)) (node (node (lf 29139809902597) (lf 1035947767908483112) (lf 29139809902597) (lf 29139809902597)) (node (lf 14027399367) (lf 9150612001129799385178) (lf 14027399367) (lf 14027399367)) (node (lf 132507057660081) (lf 7969903260431649685546) (lf 132507057660081) (lf 132507057660081)) (lf 1026937272333533268)))) (node (node (node (node (lf 286739) (lf 10469310492) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 7379517379178834346028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128657491853515) (lf 9150666053121420951658) (lf 128657491853515) (lf 128657491853515)) (node (lf 8121147479) (lf 108858631045182) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049477) (lf 112162668904506) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 1026919677798645812) (lf 130304007577741) (lf 130304007577741)) (node (lf 186922882998292) (lf 7453277314084833198088) (lf 186922882998292) (lf 186922882998292)) (lf 3195173)) (node (node (lf 10182836931262867980292) (lf 1026906483658653724) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638441930791) (lf 9150539925943575281722) (lf 34638441930791) (lf 34638441930791)) (node (lf 995415378645057692) (lf 6051252713483388846100) (lf 995415378645057692) (lf 995415378645057692)) (lf 3424597)) (node (node (lf 720662262378037388) (lf 954862082686615592) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369609417) (lf 9150611993433217990732) (lf 15369609417) (lf 15369609417)) (node (lf 57731139051561) (lf 6272640672762163413028) (lf 57731139051561) (lf 57731139051561)) (lf 786443))) (node (node (node (lf 872488965) (lf 13422362664) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 7896161321232462676012) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832771277) (lf 5460866824533992112136) (lf 14832771277) (lf 14832771277)) (lf 1941725)) (node (node (lf 1433745) (lf 126457259802696) (lf 1433745) (lf 1433745)) (node (lf 1450159) (lf 8412616117599299239990) (lf 1450159) (lf 1450159)) (node (lf 14564384967) (lf 936823496263729160) (lf 14564384967) (lf 14564384967)) (lf 3457325)) (node (node (lf 10256777031044682629126) (lf 8486322014807327686684) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339772813353) (lf 7896125307828606435400) (lf 31339772813353) (lf 31339772813353)) (node (lf 15772459235) (lf 7305703368091958116372) (lf 15772459235) (lf 15772459235)) (lf 3506533)) (node (node (lf 1302683) (lf 900822184887795752) (lf 1302683) (lf 1302683)) (node (lf 47833655337027) (lf 8486529211176512684116) (lf 47833655337027) (lf 47833655337027)) (node (lf 1062978719843958954) (lf 7969930278730879074340) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 918828887084204043))) (node (node (node (lf 73735) (lf 117659287601196) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 1116987273641721900) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192777) (lf 7305586267904576503816) (lf 62128917192777) (lf 62128917192777)) (lf 3227913)) (node (node (lf 9731940489) (lf 14362083414) (lf 9731940489) (lf 9731940489)) (node (lf 16174686353) (lf 8486466144289054965814) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769429) (lf 6051225687487578062860) (lf 66526963769429) (lf 66526963769429)) (lf 3424567)) (node (node (lf 85232590831888008332066826) (lf 9150539909450900865052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550750362) (lf 8855401035659521736776) (lf 12550750362) (lf 12550750362)) (node (lf 15369789605) (lf 972859988790198294) (lf 15369789605) (lf 15369789605)) (lf 3359091)) (node (node (lf 12013838499) (lf 1117004865827602472) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1117010363385905238) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 7674737338654227218470) (lf 1925351) (lf 1925351)) (lf 100064618610742))) (node (node (node (lf 900799099506311300) (lf 126455917625396) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 8043681235024925491252) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 7969732104954111623176) (lf 14430150867) (lf 14430150867)) (lf 3227925)) (node (node (lf 10134659219) (lf 126459138850916) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 9150620988537844842550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 190221619118106) (lf 747674510937079820) (lf 190221619118106) (lf 190221619118106)) (lf 3342663)) (node (node (lf 1286173) (lf 819749693805658152) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 8855473093253559795784) (lf 1630403) (lf 1630403)) (node (lf 127008761233574) (lf 7969741122048971030554) (lf 127008761233574) (lf 127008761233574)) (lf 3383707)) (node (node (lf 88255274414894044026257412) (lf 128649974775848) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 119310502125705) (lf 1035953265466703968) (lf 119310502125705) (lf 119310502125705)) (node (lf 974899) (lf 96764003074096) (lf 974899) (lf 974899)) (lf 119855827910746)))) (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 8855256905078282829868) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 1103500665894404116) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 936857581124190278) (lf 7986667575) (lf 7986667575))) (node (node (lf 918828891648401540) (lf 12483035194) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062946280693907596) (lf 1116991671688233012) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916693) (lf 7305739390291907379208) (lf 14295916693) (lf 14295916693)) (lf 3227943)) (node (node (lf 117108525670547) (lf 7822194192156302082076) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 981886979791339578) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761439) (lf 6125057704176870785044) (lf 1761439) (lf 1761439)) (lf 3490135)) (node (node (lf 990879889489035404) (lf 1080962874132037672) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369576581) (lf 963886874932985940) (lf 15369576581) (lf 15369576581)) (node (lf 66527500509225) (lf 7674593222366639472676) (lf 66527500509225) (lf 66527500509225)) (lf 16107044871))) (node (node (node (lf 2483134469) (lf 14630469672) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 8855392013067104190508) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 6124949611188743929864) (lf 130306155323533) (lf 130306155323533)) (lf 925793)) (node (node (lf 95668115996806) (lf 13690994764) (lf 95668115996806) (lf 95668115996806)) (node (lf 1450033) (lf 918834385984782390) (lf 1450033) (lf 1450033)) (node (lf 14430134423) (lf 5903624713299868942348) (lf 14430134423) (lf 14430134423)) (lf 3244337)) (node (node (lf 100615985488019) (lf 8855274910680699322396) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405154423445291048) (lf 7896161336625625464904) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15504007363) (lf 792714905257377812) (lf 15504007363) (lf 15504007363)) (lf 3424615)) (node (node (lf 1297089471455674396) (lf 918844280247222312) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 98531217821732469624815622) (lf 9150621005030519259220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726061) (lf 7453250308979743342630) (lf 15906726061) (lf 15906726061)) (lf 1080958476085461003))) (node (node (node (lf 1122439) (lf 128654404042796) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 9150638997438796218412) (lf 102816082665643) (lf 102816082665643)) (node (lf 132505178579145) (lf 7969687068957837836296) (lf 132505178579145) (lf 132505178579145)) (lf 3195149)) (node (node (lf 10805715081) (lf 136353804124246) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 8412697182392592056374) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043093) (lf 7969687071156861091852) (lf 136903762043093) (lf 136903762043093)) (lf 3440955)) (node (node (lf 120407194837147) (lf 1026906483659112476) (lf 120407194837147) (lf 120407194837147)) (node (lf 1432179320012849198) (lf 8486484168583169130568) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 57731273482311) (lf 936831192845123606) (lf 57731273482311) (lf 57731273482311)) (lf 3506547)) (node (node (lf 15235080355) (lf 1026937269984591912) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 9150639020528540401750) (lf 57730333745223) (lf 57730333745223)) (node (lf 1974385) (lf 936839988938145830) (lf 1974385) (lf 1974385)) (lf 1035937874518523976))) (node (node (node (lf 221195) (lf 102266795671606) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 8855337974269622157364) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 6789149491433807593480) (lf 14698602707) (lf 14698602707)) (lf 3277079)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (node (lf 11363446580124630417428) (lf 7896107285733515526202) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14832853147) (lf 7453277316283856453644) (lf 14832853147) (lf 14832853147)) (lf 3342667)) (node (node (lf 18143888187405) (lf 954857684640038952) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 9150666034429723279432) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 972862188887408666) (lf 57731273498665) (lf 57731273498665)) (lf 1105960)) (node (node (lf 99517413499013) (lf 1080989262411497512) (lf 99517413499013) (lf 99517413499013)) (node (lf 119311039013001) (lf 1053968763756265568) (lf 119311039013001) (lf 119311039013001)) (node (lf 1666396739890462770) (lf 7969930285327948841008) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 125351037239307)))) (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 7896107278036934131756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 182524299550732) (lf 134701181108260) (lf 182524299550732) (lf 182524299550732)) (node (lf 8120901689) (lf 972888577166475338) (lf 8120901689) (lf 8120901689))) (node (node (lf 647185) (lf 131953878499386) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 7379535399074901999670) (lf 3288719403) (lf 3288719403)) (node (lf 14832803989) (lf 891787497708175368) (lf 14832803989) (lf 14832803989)) (lf 3457321)) (node (node (lf 117110136283269) (lf 8855211860285916020764) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 1053944574500405306) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223393) (lf 7969732111551181389844) (lf 6510223393) (lf 6510223393)) (lf 3473755)) (node (node (lf 4228128799) (lf 954863182198259752) (lf 4228128799) (lf 4228128799)) (node (lf 15369674885) (lf 8412697198885266473044) (lf 15369674885) (lf 15369674885)) (node (lf 199018786078762) (lf 7969759141945038684196) (lf 199018786078762) (lf 199018786078762)) (lf 16643981323))) (node (node (node (lf 11074084997) (lf 15704342568) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 9150548925446248644652) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465227) (lf 5682263782215928414216) (lf 5436465227) (lf 5436465227)) (lf 3195139)) (node (node (lf 3288473613) (lf 119860995244116) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 8043735279319965663286) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777753) (lf 6493920523659648335884) (lf 1777753) (lf 1777753)) (lf 3375413)) (node (node (lf 819742003734659206) (lf 900805693824106524) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622837) (lf 8634031099575349706824) (lf 16711622837) (lf 16711622837)) (node (lf 8634112179769926238370) (lf 7969930269934786052116) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391851)) (node (node (lf 10805813393) (lf 109957605818408) (lf 10805813393) (lf 10805813393)) (node (lf 127007083520195) (lf 8412697199984778100822) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676941) (lf 7674638259462424887334) (lf 15906676941) (lf 15906676941)) (lf 98965106982964))) (node (node (node (lf 1122313) (lf 102266661453876) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 8412535051706494795828) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912656949392) (lf 7674566185375712411656) (lf 114912656949392) (lf 114912656949392)) (lf 3162383)) (node (node (lf 14027071633) (lf 128657491050586) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 1035927976699232310) (lf 12550840499) (lf 12550840499)) (node (lf 119311374647496) (lf 7969714092754625363980) (lf 119311374647496) (lf 119311374647496)) (lf 3244351)) (node (node (lf 102815008776339) (lf 1116978477548699676) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416589985) (lf 1035937872303882312) (lf 12416589985) (lf 12416589985)) (node (lf 13208400238713586335782) (lf 7674566195271317061658) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3408249)) (node (node (lf 1351717) (lf 981902372551442472) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 1053962166686449754) (lf 48933703852041) (lf 48933703852041)) (node (lf 1657386792259289136) (lf 792726999885283370) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1080976068271767563))) (node (node (node (lf 42334217805837) (lf 119858981978166) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 954862083492184116) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698569875) (lf 7674593206973476683784) (lf 14698569875) (lf 14698569875)) (lf 3277083)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740181) (lf 8486403096093294919738) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698504347) (lf 7674755338759085572108) (lf 14698504347) (lf 14698504347)) (lf 3457357)) (node (node (lf 88521223397517) (lf 1026915279751708712) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 9150539935839179931724) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 7453232291282698944544) (lf 66527500755017) (lf 66527500755017)) (lf 12214919222)) (node (node (lf 810742502000967812) (lf 1080992560946429992) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99739700883462732043010058) (lf 1117021358502264928) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 101162049585208) (lf 1859763) (lf 1859763)) (lf 1080989262411497483))))))
set_option maxRecDepth 524288 in
private def p30313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x181c2a943098c160c22717c05b1c5d085e02d8216843f016c10f421b80b6086a10cc05b0431087602d821c8943182425043c780ba0f1a09fc059027d051602c8144828f01640a3414380b2050a0a0c059028101be02b806e860f182c183430b8c160c2a182c60b06090f2602e83c8879701741e54e5b8c16396a7a0c3770789392601f8e489c4f016c7134eeb9dd6018275ec1a900b23af279fc53b00553cf62da86309e7709f479cc6c50d5f1d343574f378b6217a279ac2031e6716fc3184f0180b206a409f462589b2189277cc2a301920aea770c1a300a60c5477c4ec19d820d721e6c05d07991c8e77086e38e461b8a34dcf010d351bde37286f69e63039c0964f2f835202da796c1cb04053cae1e084bc8d4b1a9412a466580ae00fc03740a98cca02a275fc03b00ae3afa794c03f1ca13c9e01f8e689e2300ec734469381c202da33ac693010901ce02080728ce31d243384663809e02a402786630eb619d4788812c9e4b1ba43254f238ea21cd2776ceed03713b4676880a89d5f0a9475746f38ed61bca166c2cd016d3c8606e81c09daf02a476b812e9e3f016c15680b69e3b068c03b8f1c9d770c5475d4f1d81d60c547744f1b805e0212320c0c50886190278cc04f07aa0ed278acf1501513c5e06985e89e2b198c32780648cd319a40544f13893a139a788c30d042d190612283db009e190232fc65f01513c3e1a28358841308241074ec19d8202a23a8c76d0ea217da786c1cd05353c2e027822500660182784c0c304560a8475dc04f1dc21c8c34d820d001e001475d4ee1809e194c33c8ee09da33b441084ec18cca1b863a486e08c7f00540548ec10c7d3c1e02c81b109620502781c1a300ee3c0a782c1cd052d1bbe37286ee9e070d540a686e31e031c8c3404eff9d363a9a349c69301513bf60e681fe8cc319840544ec3868a02a4761814c9df700c402780c302e2018c326810e9dd73bac0da4ef981d604b2128c34504a13bde23684ec9d4b016c75246d58eda1b5277ac04f018606740da812d1ddb3b643454ea180ae00f475046a780ae3bb232ec7090dca197232dc6a70e46196a773c0d305163b9a410c871118e042c4104ef3855a085a778c6c50d3f1d3434f406b815a02c40354ea5855a3a9238dc76d0e35199e33380a88e1b1db43864eef85ae0bd2776c0d900d53a9e16b82f28cdb0da40688ea68c9b19b43b5864c8c8b033c32246a581523b0435246a38ed21a8a34bc75b0d2d3bae345864f8eb6193a774c05101523b5c09a46d38ede1b4a32bc76b0cad3aae75582bc9d6b17dc75a87269dcf01140494ed58ed61a92768ced50d2d27fe02989fe8d27197c3b486548c8b00ec049463d8d261a6c31e86450c961bb476846eb8cc602a2320c0a90cbe198c31e86410c961bac768ced100c93b963ad86ea93ff072410749b393fe093c4d94ee380a2031412080a90cbe198c31e86410c9619d4770c061000604b276fc0811dbb0aec32b876b0d6901ae01e806a9db73b5c0544ed39da602a276cc75b0ce93b5e33a8ed58eb6198a769c6651cba04b235dc6450d753b4600383b49d4f062475346738ed219ca767c0510066030c754c06101523aa4325467f8e9219fa766c0d106d13ade75b86929d9706840964ec98d2618f435982ba9d8f1da4349467d8ed619f2762c1cd04d91ba63b486e89d8719f4760c76b0cc13afe067806a9d7b03bc09f46778cee1d2434c4ebb825a018475cc6731d6f1da43254eb58ede1d3a759c6450d351cfe3b6873e84131a6c05486450ccd0806100801b04113ac61fa80709d5f07241064ead81ee05b2755c0a90d663aa63b4865e9d4f010c0494ea58396085a038c05700e13a8e00e802903fd01b6020806c9d43035c0354e959d2a1b4a314c60909ae18a274fc1d503ae180a73ac50d1ce93a7630284db0c493a6e3af86c18eda1b0274cc60b1d31129e30983b3094d3a6616e83069d2f396401546cb8ede1b2a74ac76f0d7d3a4e23584889d230b5410583168ea71d4c2fb4e8f8d061c3e3b0870e8c4f1814313471981be0da2324c6490e3213aa746c7210e4a1b6a745c70b1d131dbc38c4e878c0a1892742c4ed0bee1c743b087529d070d341a782eb04cd3a0673d86028d871d843614e7f86ca39f616782c7016d39ee01280270a7d39e60ed8e778566099a73ac1bf0116064a739c2b104cd39c62618e6f88d2121a736c019004e0e8a735c1cf039a0d42734c05701b201aa733c377081539961bb841287af0f5c65683d319510f5e1ee8caf07ae329a731c121004a0812730c0ad097a146272fc1b10976146236ec7690db90f761ee83d1195539763a486769cb70b7c1824e59839e074430143c580ba0f1272bc2af016d395607a84809ca706ac28c4e5181ae393e02b806a9c9b03bc0914e4b8c0a18a2724c05701b201ba723c1ab038139061b88e409c8b01741f3836f078d390e02b83ed078d01b602b80db07e601b2720c421081538fe23c847b0c0217e41828e3d83fa07d40154e3b8b8638e62fc8e378a1a18c271ac5a51c670acc13447298eda1ca2718c3fd09e138be2b68e269c5b03fc0b34e2b8bfa15bc15a821697372e6c5d584c517992e6e26484cf173538a623984750055389e0e982b1043d0f96263844907c938967128aa909a62b2a712c4c909962ab2711c44b089e2e2a1f2c3b307c9) (ReplayFast.packedGroup 6 0xe5c0155069808e026a833c5250a8a3f3e7e78730a0cb17fc18250638c2a082c79150618eaa417e3898486a0bb1c4c3aa505b8b7218c282cc50d0879415e2a290558e5a1b12829c2d505e936d608181949a93352418a8db4a0a3343c0b98cb8a09f0794826c5250a8940c60a59030a097170410250498b121512823c525049e167a822c3fd09d5410e1fe824f0b41378e26b8e869a97093c1fe8d4b1bc541060f1824f207f0ff46ce4d4b9a960c546db503d8a4a093c81dc3fd0b4540e6244903785ea40d63648714a06718bc0c95031849e40be1fe8d729ad3093c6b4502d88da38c2815c24f068e167c39e86d8a0531cb42a1502783ca3f8a7cbc4431f2d40963058630a04711dc2804cd582ee05c466a502182ea337a80fc2b103a608620c5c0dd203a072c77982ad04060b440ff85b90a5a0b743188603060e0c9424a818b1c9940761569016a037011c04b501983b2076c30150178396086280ac0e108c518ee02981c50c75404e02180d30506025a808c49909cd403e06e900d835602da805c2ab050240260e68264845308a464a822f1b8508a612182290482320a803c58b0b0a2dba802c5790afe15cc5b550038a4a152237bc5230a4e2ba200ac6f70029400606f80d119913ffe1ea83b89ffb01240934ffb8ada087a0a6c1a101d6053276bc0c7087e3b5a7fcce41198d3fde07380eb19693fd607e816c9daf014476b4ff3809a00aa7f8c5370c053fbe16485c3011a0a5a129c29f038e09c41294fed835a03dc0a34feb895e0f2a76dc19d1db604ca7f4c28f1fcf034c04b4fe585ca0d2a6a2c50d0122065a188cdc5062235127f1c5230a893f8623484c109113f7e3848726825303c40b24125825200640924fdd8b6218c27edc5431fb31bec3a04fd78b7217a27eac53303e6154a1d5c6f908390e861d0801d07553f4e06a80969fa30dc41d14fcf8d920bca7e6c50308e212827e5c70d0e52150c2f884869f9307e41844fc78bfa154c026837307453f1623784a09f871ccc35446f98e661be27e0c53300553efe38e870f09113ef6299853100550b3616282cc9f77173405b4fb9823a0c227dbc10b02f53ed60d981789f671ac413e4fb185960d927d7c2d7068d3eb60e68266883701ec03a841a9f5701ec03c8fa69f530b7c1a582b30ba9106e226841a9f4f14942d14fa588d613c2376c0530dda3b9475986eb0016083a7d1c0d1016d3e8600c81fe9f3f39d405b4f9d8a0a14027cdc36f07d20f12791cf230abd3d760da8f5d01013e6602380949f2f0db41ed8f25876a3c940324f9583563e4e06f80b69f2300d402880bd1f1e1d4c32ac6730ca93e3e0bb80809f1b0a8c7604f8b807602527c4c1ad01ee05927c3c4fd1c593e1607e82df02c93e0e0d6813e9f03067c7754f7f8402080c17083069eaf16cc7ab4f7d87ee01ca7bdc5e508c93cfe29e8f3e8acf159c3014f798a7e180a7bbc5090c1218c27bac50b0c613dce18a835486f70dec1bc86029d8701e41538ec28d4b01e415383450d493b8618a8ee10cee08320c6c435031a02527b8c77107453c2e0e28f0b1d6e08327b7c2dd06093db601281209ed706c409f4f698b6a16ba797c0591e5d179e2f386309ecf16ec71b4f65824604a407983049ec7128c0a04f618b7618c27afc04d07453d7632b86889eb71dc41d34f59841e004c1da4f578a5e16ba32cc66f0cb10cde19b8eae9eab04bc7a9ce5d0c853d461b783a29e9f00a41d24f4d9cb2080a7a5c6050c613d261b783cc9e8f14243184f459cb2081a7a1c36f078d1b4632386be866f1a6436883369e63115c2f44f1d812e14340c847178e2e1d5278dc36f07493c6606a8433012d3c261b783a69df7066c0b880311dd53b7e2db82969da3194c35d82ba9d9f037c0e04e63831a18c23b8c37506e6180a148c2910c611dbe0308eb91d951dae1508221017e00dc13b876a8edb037c22f466380b6198a3b5c0751dbd19d603a86748413014c104476980a63b42320c07b0c8118f602a863c8ec30674767425180f209423adc2a305811d661548f1c81d303a477d47578092398a3a9c19d1e611d3602e86928e930674784474388823c6239bc0751e350f761ef83dc80cb013c0324061809e0182033c04f00cd018e027806280d3013c034414d80ee0532106c0530419021603a808484a701e4129414f80ee053a0a8c07702a10ede02a83b6876b01541da408180ea02021ddc05507750ee602a83b88427014c109420f80a6083a108c053042104d60288134825f0144097413180a204c2099c051026504b6028812c87ff01ec1ff408380ea020a12ac07904a9100603d84008c4b1814312472b8ec21d4a392c7610e6d1b3e3b086ce8df71d8439546e78eda1bea355c76d0d551a463ad86908cdf1d6c337465f8ed2197a31dc7690c751b2637386c88d631b9c35846a18dce1a82390c7250e411c5e39287168e271c9438947018e4a1c02378c7250de11a1639286848e7b1d343a147398e9a1ce237fc74d0dfd1cb63a6872c8c8f1dbc32347338ede1cf2384c76f0e651b9637287088da31d24368468d8e921a32347c76b0d1d18e63b886388bef1d642fb47558eae17da3a7c7550bed191e3a785f6802b191c00a46438c86005231dc63b00293bae061804f1dd50d561a281a3054e0d52757c0531d5d3b2e07580511d953bce02d8ef28aa7)) (q (ReplayFast.packedGroup 6 0x9f23d7c4af1f351e9e0e5821684f701ec03c87b50b6617042dc85bf0fba1f7c3d785a100ea01e43a386b104f60ae43d347b58f6a1f6c2dd87ff0c6e1fda3dac07500f21ed43e187c70b7616d440287b71f5607ac7d987468f8f1f0c03a80790fbe1ebc2d881eb0fba1f1613e8fc31f551f0e2de85c30fbd1ed63e187b50b6e170c3ee8fab0a4a1d0437d87c10f4d1f0e03a807903d609f435686a90d861ccc7d587c50be60bcc319832d0c4e1f0a3e2c07900ea07ac13e86a90e663eac35686fb0d861f042a285850f86189c19682f305aa42bc3d247c3901216d43f147b58f5e16d43da8fab0a4a1d0437d87a30f8307a482447bd8f821ef431b87c68f7b16c43e285b90f863eac3a2870100f601d42dd841d0f7943862bb9026a1bf0ab410e50dd804a006410250db8636086a86cc1cb0435435e2058f56a1ab14bc2d98552a123031431e4f8180623e02810c2df06993be61388ef88ee70acc2d685d48c7b1dcc31e4d618392424266bccd72042358261fc5870af6164460249ff916a15e445743d793fe0f5a1eec9ff195e0f7465849ff93fe30fa84ad09516da164c4e050958b2a16444fc50058ae2161c2c28b709f172db48028b669ce703fc84a46778cee04ca493c0cf1f1524760e682029227180c3b8890f8a7200aa482c36f0789240e0e98e728c9b1934481891303d22472481c1e303ca249a326c903121e07ac4824113874a0ea41e7848300c6193408950d383020702868c0ef063a04fa867c25f052943361568218a197011c04950c98a1a065a863c46b090d431624c8630a187109431850c189d2146285fc4ff02cd42f60bb8f5d817a3d7285dc07500f633b266bc17702e2335a85cc42108bd315615080c518a942de282843c810705dc05e8082a163142c7e24111806a02f40884749862a1d223bbc2330eed3f3e0e2820c9f231c5436482fa9e4b0f6c1ec8d429c0f0f547034f0b87be380276dc1c90411385682a854a93ff0f641ed83d51c410a9615289fe98db08947854c55834a3aea347c68f0d6906e60ce81b89883181c2df8e36987f30fc1ef83e11c3130fe70a83e31c2d1df63be878c9867188c323875c986314b42a947998bfa12f23c9cc6d19051e463058e368f130aa475d47858d820bea3c1c5091f891e060ce8cb2822305dc088477f8ce604b23bec0170c6a1e723bdc31505523b6a1ffc36d07fd196632c8c41185e05cc61f46598cb230cc0ba8c548cb305dc0b88c308223020c32c81108ee7004c0028f24802f3a1c25f8793088a008c00b8627065a0cfc19e878d0eee1df43bf82d50ee61e0426c84db0f121e142348617090e1c2c38a86c90ef61e0c1d4844d0f3216e42f48f910aa61484323477b8efa0e3c3c881e905e51dce313833f0efa1ddc3c68793088a181402b801f002e3f3c85884490bd21e0c7c882cb0ef618c40f185090a1a049c3b98c4307c2348285ac5230a8542ce2829024a1631e347e784490b761e0a857c33d0c4d42b619f8626a15717043184fcf8f1a113c3cc46d18da20bca649c221044a324a6e7cfcf1fc5365e16a81e90a463f8c653c6151d6932563c68781098e1e223d5c7cf0ff2082c3d547938f263a1a636c22119291e4e3bb86271b2e0cfc19e805b002e00843c0877f215631b465382051b9e427c6eb820b0f2542ae30280ab08ca117c2dd90a9885e18c26e7c05d00b60f6c1198dce994f017402d8057194e32bc63f855b0b1e1e4c84f879098cf08b46334d978c4e136c1f88d96a14f141c31850a59a6e311c1198d22a14740d47774dbf80b60164172832a9b2f18943bb860518da365c6df85b90bd20cfc7c8c01700420b2c0ff4dbf8046007c00b8021075208142dd863105fa14142e385c909023de26cbcc6d016602ac02d805900ae007c00b8d970aa236fc6578dd71aae08ac6fc82d105160cfc1af826f1a06049c6c58e111a820c547c84dbfa13e017402d80571b7e329c63f855b0f2536fe84f8c6d0c0a02cc05880ab00b609141198dbf0a320b4414086310baa13d47ab4d9798da005c010833f040931b602d8057214642946cb823318d9429602d8057044e08fc63f50a380b6015c6578dd7044a36c26d1c22b044a368a850c77f0eee0cbc3be509f80ba016c38bc52d0add129e3098717094d35466a88d5707b631427a3c5bb1e8d18f631e820ea13b03f40798190a137422413650998a0e065a845c03b21153ac60208eb0a12f0dc4205509589fa05b2849ce9f042d0dfe1bf8602a1230a94109508f80960e941d4849d07f1423607d84b9028d04a60c18128826b069409a508b819e01ba843c37f0819257639e871e8ffb1ccc35f472182820caa2f6c60d0c1e18442f685eb0c6a18cc84387450e421ff45fc8ae3179a144428b8be10ba6173c27684eb016e2ff40a483fd171239d44ae814b16424226172834ca10f1ff45fc8ae3179a144428b8be10ba6173c05b8bfd0b3a167c1fe824d17123fbc526824f1fca2c8240ec86d103a042c46147738ee61e14085877ca10b016405b508385b6052c7424b8d8a4a149c5c6508188de180a83fc03d00e141f62928542a0f717b42f79038a0f307a417b86c50d8e1cb438985450be2122283bc62f20eb064c0c88043012d41ce380872e9fa3154c0268fd09fb714947ed859ca0e30b8c08c8308a0df149c2ce506d8b86024414b506b870a) (ReplayFast.packedGroup 6 0x461e2ff834ca2c70d341a782eb22c534965f1846b17592a166928a79152e13345424d25a30e34942698a6aa30f29c42688a7ea30b2b042688aaca30723b445a84cd1195401e8039162a3031644420517f804a12048a5517d80b6240c8b5d1610695360e8b58d8322da232a8b5d18122fe45f28b1d16322d546065cb8bad09962ce28bfc4c509a22d1a8becb6509862f3a8bdc141065145e62648a6ca2ef456428c51738c662a528b2c5270b3d458e0598266a13f21ac26488669c370d2c1b282ab01a60b4264acc950b22164c4c54c95932e165c53b4a998b26160454c43c98a160f24238815d229e14021e4c39f07160e6428583c91d0e451424e84d72296394c8b143c9873e0e2c28583c908de452c8b5905b213d0f268b9838b07321044285905b072611741cf860709ca459408b84971c3632548b6917502fa45841b289130d4e0f241eb863716ed45d68b0834c9c37139422e86350c6e2fb46078b9516ee0ff42248e1aa2e7142c82d9170a13f02cc84f85d4a2e323b48b7c63311d545962858e5322c945b626484d3114d45ae8b0802b02b20d328b3d08902b2459a8b4c8ab0996233a8b3d08922a605540a051658322055428c5163832e064480d8159015600aa8b0c2eb05da00aa76bc07b1dad457e00d8096a2bb05748ab515b8556099a8acc1af227d455e74182b3069d455630786111595454e1729133065545461a5827b0c05416e303905aa29f0e643e3514d866222028a5c60705d614cc3015149837e0d928a3c5b91e9545162498e868e430b94390514383c60bca8a0c3c50add44fe05a8e82a27b39640ff4db580fa36d289dc6ab0ebd44e62de8630a20707ac8815137804e007409051358a72180a899c90306953d1e3048f46a26307ac4bd512f8df61522896d05705f544ae5d28a3321c22752517c46d145d44a60f189d6a0bf41f482f872ea24f11ac2348bc4a24b0cbc1795123804a099a049c0d1012544868299035091d40de81b848ea23f12fc743511d85aa446e30a8646a23315dc1058d9aa22f1d0437d90e113253f062a9839d1f81445616a82f2a2270abc2f451118c0e18c2887c52103be154a886c4df1d0d0d4e3008352a0e710748398548a217078c4f551098d860bcc883c32d0c4d4416022809a86ff0df41bf510383d225f2880c4cf178d43fe03f827ca1fb011404a50fba0aa0be287cd00320e6107287bca8521eb18d453f50f383d23f8a878cbf509822f4a877c2e51fe143b602083f8a1d7401c1364e8f9d1e3f82874c5970afe27d2873c7410df641f2746ce8d068d439687286370c662eb2872cbab0c6a2eea871c5271dc1436e06d806ea1a7009c00e8126a19f007410250bf88f200aa85dc48d20931c4c397500783b607342a94ffb899e13445b04fb3899e13445b14fa5835a03dc0b34f918ebe1b0438682f51f1f17d42444f8781be11923c2c7850ebd0f7623d860287af0f5c1ee4e8b88d63e9474584869f07148c5fb4f818d861c72798c1a706c93bae59087bd16393a567d78e951d4d3b8639587410b453b0e19890529cf3069c05b4e738216206a735c63317f937261988dbd866a20aa6d2cf91091d368e0e982b104d9360e26684cf09822d426bfc4cd0982229a6b2c4c91179358e31a88749513133c2608a889a4b13342678a789a03133c43a4cf78ae2373a669c1a31d851a960d186a4991f035c0394c8585523b8263ec03100c131ae0d390d2900b16dc86747ff845e368a3fbc60921011fc62b990068fb700d47c747d38b763cc2128c2a704a11d6e064875a8f8b075486d47c3835e42fa041c03501051ef62b88fe28f6f0ad47fd47ad81ee3e0a0c6c0d103191d4e02887528e6f02ec39b47a385be0d2a3cdc1af1ce51e560d78f8684f716ac73c403b80f601d403c803b0f2a09ec2d28cf084f71e5401d85b10f8616cc3ff87bd04f601d403d80790b6e1edc0f5827d0d521b4c05087d31d12105403b879b1ae63674022809b09de05743f8479b8b4a00ea3cac03b0b621f0c2d987ff0f7a01d403d80790b6e1edc0f5827d0d523a2403b85a70f2a334c27f84ef0fe11e5601d85a70b621f0c2d987ff0f7a01d403d80790b6e1edc0f5827d0d521b4c05087d31d1201dc27787f109fe358c7358045040d0eae1b88410814301dc03c8fae80771e543de87c304f60eac3cd85b90fb61e8c100807b00f201d467885b904f60eac20a8d9d01423fa46f4803b190a08fc3fb40a180f201ec6ce807519e216e413d83ab082a376c05080cf190a08dc3fb40a180ea01e403d8cf100ee35cc00080a10132025c0b7817f0076360c64282371dd51e8e3ed87bd0f861e6c2dc827b075601ec03a89030f8a02bc133801b039a1e8c0698d012176338c11387f68f4716e403d80750f4642ec4028ce28f4716e413d841500ee01ec067809b0f5a060c3d147c58f7a09ec3e183ab12061f6c3cd85b90f8a178c100807500f6338c85d85b9100b33dc11087f68fbb0acc05b47c5920616e413d841500ee01ec04c8097003600ec022804304ce0aac3d187ad9ad635943ef87f68f4705bc03d807500f205fc3ee87df0f5a1e8c3e287f78f5a07ac3d147df8fbe31ac1158da48fbf08841128c8e8fbb36546e48d251b7a35fc63e82371f011f6e3de827b082a1f1e1b8840c875701ec03a85c10b7a1ffc1d58faa8f8718dc3c747b583d6))) (q (q (ReplayFast.packedGroup 6 0x13b438e86c30c6e1f240f59153065a0bcc16a87d123962bca8a9c36106c62a76157879d201d1f263e491cb1539439e00b85110fe6455c0aa91cb20c318dc5f640218c160b7c8ab81550f4643dc8a882b304f6240c01084b5239615bc2ea4e1b9d1246725dec635177936fe8ab815502b23f946df82e522a60acc13d91cb096e099c05b8603003606fc31681271c36065a7c1d0e723652ef600b87e9172f455c0aa91cb21c92a2616f860b22ae05243d19151049a119c8d9895d09d91b468ab815d22ce2a248e891d522aa45dc5cb8bcb14762a1c5658bbd0a4a07ac16a833108d61b425cbd17722ce2a248ea91550c664744262846923b22e5c5708bfd20c217247c14b97a2ae057454491d123aa18cc8bb91d908d213148b39155029214948308a1315aa2b8c0f585c915be15cc7f18b970e4d418616a9060a3b311a42628a93152a1724548857320bd475e2b9858d13d94756544801711d9474e16a83310da147464608a89a2ce455c0ae8149002e18d431b91d122ee2a2446b915702ba052447f84c10a4a461c2348a4515b62fb430b82d50b92191c5f4872721c227a28e8c63511952a265468a89230d45de8ab815902ba182c3d190f70052120480c461b898a233a266c3fb1f4d005e0ed84cd22ae055400b91cb11ca18dc47944cda2ee133430d88e8a39f40d4246461ba2ae0524856915d099a236443588c1220611ac276861b2005473630b82d50ea9133626691779bc645da266d17722ba18dc8ab8155002e13348e5c5cd1cfa47268a480b6899b052431288e1119213348c351c788d214948305177a2ae05748bb51c5a0aa400a8e1c1eb03ca264a824d049200519263248726a26307a489851c185aa185c39550798b1241e2378c6f10e5d46fe26b8fc4a37b14348da51bb8676189a8dcc1df060946de16982f8a36b16ec7a551b38a4a167a8d8c27d235f1ac439851ad83ca20a28d5c1eb20cd46a606b8196a34b149c8d0c6150416157a8cfc37f082546664ae859ca32b00a4240518f891a412483e5187a33e46728bfc3fd0831294e3b883a48fb3148c529461b9d121c9a2d0c37b07990f2686390490a95076e1e486070b42186c16f915702ba1e8c87b89030566076c0e68309030a416c2ea86030fb212d42b745a18b420f2446085a122ae05240ae88d908d613b438e870f08d63a1c25f8486a0730b542359038a24b06440c98043024d1f66014917e8b43168430d8637079244948ab80170fb223228bec2b5212544962d0861b224a416c8ab8017230d458e02681fea28f11a48305125a2ba168430d8c4122ee189431b88fd0c6e22e431b88e1234622ca2d0c3c918820b7c8ae9157029218dc31a90ad21ee1e8c0e6824d0612061482d8bed0b42303a261c4c3115543de73b87a2a00f18cc5f04e8b88f238f25e2c0fb028516865ca83fd0b422eec4ae9198975311e43014b979d1213b2261c4c3119d2a6e08d81fd06111f668c391468ecb0b543b244cd899a22ca3b2c1e32249187e8cd80470329186e8ae861b0c3e2a2c31a8a8c8c3f186c30f8a97153618dc3b28a9c8c3f186c31a86330f7e2ea454a461b8c36187c5f187f30c6e455c87b8bec8c3f18d431987ef17522f8230dc61b11da18dc30f89010ecb1d9462083c90b72416c1cb8385200e458c8c3834b0292055402c805d0fc21fa43008519097a0ff43d5c4bf1d15187e4038ba9181d186e62087650c6a18cc5cb846b232a2f148d0861b0c3e1f641fe84eb0e3a1b0c3d58ae3149a0b548c747aba0b60eac2e48397070a45f48b18dd50f56461a8d0c6350c662f146208b9708d646b43ec519f8e3a1c3c863518f85e6078c4f847d98fb22ea45c450f7a30e416a5e2c7fb17fa2ea682d918722ad2e5e31a83c921ca1f945d48b7920b646542e48ac1174e2b0c16a8527234e11b48d58b9697470f041fc4b31839a456a53ec5b918611d9662083c90eca2a1487b8ba30c6a29f45988a78974729ec5458a9316b711ac8d64b31951a2a6c23591a08ecb46546208ba30eca18d431b8b3116b62b6c5f587f317da133416a905b0b922fa430a852720c211a48d58bc4a30f05548d44b318c6a0f24598918723060b5423586370c6a23fc1fe919f16ee17245b886150a4e469a8c3c46b15e22ad48c591a0966318d445d4765974631048ca83c90eca34945f18bff1662460c8634b3197160ff48d247658c661d945a98ad517c2290426882d50c220cc42e48bdd0afe188c3af86c105e6078c4f247658c660f242358b31235e0b543088331231e1d941fe90c71d161c4438a81490dfe1b248c3841d05ea0bcc03e810303be065431785528ecb18cc5b08bfd0b92431c5fb87130afe1d9431151af88d6461457091ad87fa121c8d2c6490e152cc65c48b8716622adc26882d50c220cc42e48b850afe149c6194ba3988246541e4877d21ca416c8d28635158e2e8c5dc8b7f05aa17245db86150a4e469c2368b9d2357455c28b91a9830239fa8d3c3fd0e561c7427551a5879223028d1c46b07fa13348cfc449233d468622483fd233f121c20c86ff0e21467623584eca33706440ca80d1012d46568448155232946662358e30a32f006c01483a2a32b3f94303915305ca09ec28c84b70c05464e303852d0c054646267918f89a222aa561c6110c1a2b0a8c6c2b904f1462e57284cd1569462619a8331133d) (ReplayFast.packedGroup 6 0x3f8c91ed1b303be093414a523b8ade17fc1954a938ada47423edc507152502f605e87da9fab17047ea41138062044a3bdc0530ef53b4e0288ed29f1b067c7c6523985920b0c05b5237809639b4091523586ca0b248ab523382163bba918c04b074548be1718306a45b0acc0ed834f01fa059a915c36306c2403e157900ea4530a6c14c82c304d9489e023804b031d489615782d0a44704ec1e384bca443459c1ee521f8bfe0c928c2c46b091944fe8c2913ea3170e7c8c5521d834e05b290dc04b024d4866174816ca42f14cc90152159b6632c41128dd894ff29fc8638a8a858b0a6414d82c504d947a60fe91e8931b26441fe898ca427093c13c47fd849e47943fe859e8ecf1b243b386229bbb06bc0c74cf9a422377467c82751b4d4846908827104ee33ca908cce504e6367a907c2ab04d1483623b8602a4170aac1325209808201c2903c0ad08bd48160d68140a3b314bc2a9804d23b1480e2dc8552a40307341355163839e458a8ffc2df060d47f6844902106813a561278e949f4300947d051fb86e200aa8fcc9d504162e9a8fbc2cb053547d61d185310aa547b61be840aa30b461426991ec9d17181c8fa860707ba3a2a0a9c153032206a408051f585ba180a8f9c24f04f947c6283847f02b647be2068500a3db2a9c55684cf156947a671e91d523d147ae8b38602a3d30454183516d8e66167a645c36f23a91ffe6458c690ffe364a8b4d16d22d1479e0f18248a3cb078c75351e381f6180a8f0c3d307c2325a8efc4a91cb141968328552a3bb154c2ff85310a660c248edc1150055476629785af1dfa154a8eac2e105c600aa8c5c38b2315459e17391d49e33011c78c4bcb9796460a645d16719154756174802a9bdf117c2f44dcd9bde32941158dcca3a30ad410c51a7914a133c455519d9bd6384c1a28d76a31704748bbd07106120b840155167846e088463b515d823a0c2a6f6cc9d1bda08ac6e3515582a6063a8a9c47b05d2180a8a6c50b1c5200ac08b84a0931726542bf898aa0b3024482c513fa3162b1a6dcc4d115ed322e6dc87ff1915445e02583a3024e0b743b842298452091c121823118e903ce07980f50c0543ee2db8630a1ef0ba41914e6b9cd636e41198c8aa1cf06bc0c9503b93fe271c5b7858116ed3fee16b82d515413dae07c84bc8d4b07243524e858112064a735c22d048a31da692c5b71c62349430385b71c6d38c630390a69a4b097c29785b70b5e181c205802304be16dc0c3cd25069e055405b82c3052e061c3184dbf8c662e6a692c08905920a5a5efc8bf098a23325e5c84d09a2212a5e1cffb118d2ef642684c5109d2e5e70a82f2952f3dac25e4a9382ba1402544c5250b3928be2ba8c0c941b162c2c68585138d243e3af8622901711ac2348bc2900f178c1b2480183d225da3fdc24d1f051fd682490c68fe7055489f47bd9d6a1ef23f0c15506991b462358a2e89db11ac2368b9c83b70acc1a540218a16128200bc02103b613b43fa801717ea18cc3688bf28f7f257471847b18992234238ec5f5228513b631a8021002e076c40086370da23022010c017004213b45ff87fb0c661b445fe44ed8e3a008427682e505a61efc319915702aa45343e881eb0f62472c52647d1a38a0bca3dfc71d004213b416f87bf0c662a54368c6d122ad1c7600b88ed004318d40108017100e455c0aa91cb0c6e303a277c1eb21f6400a175ce7d06d1008631a852509da005c010915d0c6e455c0a481550e3a0bac2ce895d09dd0bae1fe82eb0fc2472c5ca42eb85da0bac7a3839b10161f3e1c3802a8e3b1fcc8e58bec8da305548e546ad8bb63aaa276c0210c121f44368871d09da292c0f587c917be005c5ff8bcb08da183c3198bfd22ce17245708bf70a46474a276c0210c121f4427686330a4a1c7401087c90da2459c8aa86ad147629045098a4d08da0b547a391a714551ab636884ed0e3a453436881eb05e2005c1a5824d0f9e1ab413c82b70ff30d041b044ed804218243e886d10e3a005c52781eb0f922f8c2928bcf08da459c572861705aa13b23e0c537121d1b4638e80210f821b4454947c1804218243e086330e3a1b445058a95069a3d9c1a585c902ba29ec1268a9115160ff488b8fa68f831c7400b87c1152d1fbe02683a50fcb00a4101471d8c6a008430487d10e391f3e37d86c305e617cc2a4471da2ce1f3c01080170f820d3443a86370292235c77b871d0e3e1cf447f846d0a4a47045798f4706962aec126903a8fa311bc8a847cf8f82005c3e48beb0a4a29143e781eb0696093489787410b3d1f3e00b8a8d0f9305741a647c18da200823dcc4d51f891b4608e830921ee07341a544ed8bee1b24179832f13e5008601084ed03b62392276c6350042076c00b88f480431b4428887b909da1f048ab814902aa00846df87cf1496282c5208a130a4a11ac30887c88f9f1f3c3fd91cb1cd51f3e29287d1239617243df87ef0f9e1fe40f5846b0c220b542b98eb51fc51f463198be10bda2a54571846b0f930b5474247c18f72005c3f28b9689db1b4428887b9002e2ffc5278be31a4a455c5448149152e36fc27681eb15ca1c7416a86c305e60cb48a947b98c6a1b445de8021002e1f245068a570a4a1ee42888a4522ae05240aa919d23961c7452c86fb0f82261a3e4cbbd0da2439c23580170042455c6df814902aa)) (q (ReplayFast.packedGroup 6 0x163c2c4872b0e9624042e5c3c10bf212f40d8862b0b9618e4842474b8c0a23ea395c60511691b3e30386050d9e23d2067c0d5019e0fe2367c4bf0aca133c30388e48acb181c30286090c5617e43a5872b176a1f9c2c085970b262ebc59d85650d9e2eca395c6050c1218ac2fc85770b1a163c2c48bb70fd22d0c3958bba8e97181c30286090c5617e43d489d713ba16142c5857313b626e44ec872b87821b3e25e81b10b9602dc31cc45b0bd203641fc45658c0e182459d83c1175d157e3038609173216344e8431785ae061e127834682f3097c131820281db03b418b8339110203b43c6817911da061c8b74317a04247fc1b1836102fa069c790418784f2239c30a878d01da05e447687a3049a171c8db88e90a4e167c3a087250abe082c41c4179867e48aa076c27911ce1e3443592af0c0a48ac196833d1072220410582d501da23ac2be817911d2061c42982b9228606ce77891e682f309e4473878d245620e4475857d067a22042cd8f410baa1d2c47280af05860acc2e08365069e31ac7a540ed90d64abc3c6922b067a220416a827911ce20e4105832d0c0a18642eb85c70c7223a4339852701da1a0c3a0859f049a0d2c1a782ed029206bc8e58e7d1036059c1b284f7036644e48da817910a601fc45b40ed8c2a1b3c392872b062e0c642b280ed034a129409752af91da18cc475878d0b8e46dc95783651f62456473e52af8b9a171c3c692af035639f47c985e8a55f1e342de85b90b76214c00b91572386080445b881b034e01fc7d18ce6a36f09e4473858110710d261a4879522a1061e2db825f030e1f0a3a5c27911ce23a429388531072177e16a861504160cbc8a1855f0e121afa044c089053509e62e788e90e9646dc44085c911d609e447288390b12177c19f8f4110d53dd63048f74a36f09e447288390bbe46dc0f492aea36f177c8db92af867221aa8dbd2bd0b9223ac13c88e5107216242ef832d0a4a413439387310e661b2475388971fca09342cf4f4183d20cbc16a906689f712bc7a0437d86fa13ec20945df8bbe189c476517183d220e27a7c01b1e9d1d2e2e491708bbb010c04d427984f2177c4768e870c4e0cb42df8399097e230461881df0c0e0cfc4358da51c6e39ca13cc5c911d609e495744198b8207e461842798bba106474386270c4a3a742e785d31182233c234832d097e14b419f90af10d6220441c82d504f23f5410b8f9b0add09e647488532286078c36286c70d5e1c4c13c8489049e39cc00b88968bbf17248b745dd8b9223ac9578419116e172447588ab089620e42ca8e870c4e174c2ef874b0d824aca20cc8b7256a22ac41c852d0f1a172447586070572214c2e08fd50c6230c4835839303be07e4460886b25724aec38887150dfe1b248db88d9257e177420c52bf87fa4af62e788e8a36f141c23f8e73236e180a95dd0c7091e23642838e72a57312fc74392aea56f17042a952b3865a0cfc857886b1072220416a914325654ad62e483cf11d618cc4768e87215e174c41c82b92567214c2e08f4b1faa30c424c8217009a0e8c93184dea563035c0e052af8c6623b2910d22100554ab60d7834ca3db11dc8f652ab8c0e398c21d85c120351e4e954879318e14aa6954822b044a36a2954cd9b046e370a347c04f00a2015462741ed818a0a7c0e3803304e208dc15d868f03d94a9e94882371da14a9630492a38a0618c2950c62f052d192623585250a860ff4324504588da41123e1c5b704be0d3c1a585ff01fa1f0c2d751c391ca470c4294ec984ee02fc764529f85663e4a668c17702e23342108c2a904214a7605d80649a2b0acc1364d1184521ffa52fca5f1975343600e806e9a13332c68681731a29297e68481731a2128564fa929d13f2280c2b889fc93eb4a7c95089f70af227d2502ca0514be078c50a4a0583d2079450252a18ae616144fd529f8b0216342c98c02a53b4a74604857d18094a762bb858918194a6e1158ceea52300cc9485299848a01a294bc03300c54a5674f8218923f18cc48f414f81d6053a949d01904c93a6e265860f0b2e0cd43118e9b22854a4611b8060a51f18c4218928d8bce11860708460a5170cfc72552898466156c31e528787ce2412942c07f10b549fe00c927ea50706bc0b2528183620512103c04d00560e2c103527f804e0e9293cc029004e49e293ec82524f718cc411527985de1dc2776c19d1dda04b27bec0db1ef9259e4a0858712cd49de495890d0416256293ac1d30562085a939c7a7007e02bc727520581ee4812938c377079949be16e833900920c1a936c6ed076a08260068013041115862b98560a4c316f414a4f53863249840288f52a4d703bc0a15269856a0872933c10b20a5081e0268206a4cb08540ff52638a6e0f0c2b750878bfa421c2805261862e0c640d2812ea4bf04747e6525d90a6133c426525b977a216a92cc5b51e95495e23d84bca4ab0d3c1b281a71f25494e19c8e989edf0ce47b7523d8a4a1cb439e923d0a89494602691faa49f01648ba80f7005542461509090a49b0d342fd8e370b6a170c7414f15834e05923a9c04f1e29195674f821a8107020c32a875287ef0fdc06d845ea48b15949228318a497082c2b14dfd862a37f281ad0351ddd49268299035a06a3f82923c0c500c949162528646a487052c77b52419fbe158291fc7290e7e) (q (ReplayFast.packedGroup 6 0x8fc1238cb91982072c3d3901d1e5e0c6c18685550ad2331430183db035e32d4765867b1cba1bbc3288ff300c611fc0038743076a33242218ff88d4738bc61780c3198602d4609876f061a3a9465c803324d2085c93a80610aaa15b40e18cbd0c963a7c66282a70d463e5c663837d035e166c6f68cb48edf30bc0618eab197200cc3b792a7835e32d2755cc2f01863cbc66283db00d2192c0d786731c873b2c65a4e2f985e330c0cc80b5197e0a8c6bc830d06b535e6617824519860a8c06187a7197200cc953826f04e232f40e98e2f1c4e099c66285550b5a3e5c66347618ec21c8e93a807919790d6e06182450e460d6a372c28105a11af618682168373393c617419b853e32fc0cd81b88d1b0a8c65f80e11e3d194e06c82bc88430ad42ea43ed87da343472142bd8082393a129c3ed1991066e03c856d198a015466680b9015a02bc1298c2f01b6035c9668cc9196e32fc22085db053e09c411c8eab057a1af4372819b1af2332a129c56d198a33342aa80b900660f6c11f80651f2e192c3298cc70d461a3435d8cbf053e09c412982bd0b36176c1b88cc908421032346c0e119921a34963c441252f15b4662468d81ba32dc05c80790d1a478e1538cc29d6f03e48f1468d809e197c255c19f1985051e06c8c2f0066038466480b9015a304c053843f0882331c662837709760f1493883cf028e15b418692c71976083475b80648373036461780dd196e038466480b9015e4b6465d81b925b608620dcc0b901b230bc06e8cb725b232ec05784ab198a06e410c44ab81ba32dc06c8c2f033a013c0708cc901720f5494b864f03ab4b2466141b98172036461780e11992037465b92d9197607540eb802918260f1c1e684ab079e332c94b851d0ca21a340dc52db982610fc2208cc7198a12d493852d9833a089496bc789198518866658cc11c96188442152d5879e02e466480db185e4b4e94c8ccca5a315ac30152cf81ae32dc06d8cc907de332c28e8838a59b015c06c80b6a5970d0c0b78164a59301e415386eaa58f08ec1128cc1063e32ea962c24719993fce3b88ff2833706640ce819b196632d425880f702814b0e7838ccaa58306c40a052bf8ab63332846cc130052075c0ea908d03a6077c06b80db01b232fc14981d3197a09c46658cc9196e1474666823912f942361f784ab078911560208e50819b03342ed84549db701e476d4e6589fe39920a3c147211a03e42b34ebb9d7632ca94dd2751979497680f8cbca34f08dc65c50778b7641da8c1d1832323469c8c884d31181206640c881b099e209274cc3051d32463e0248122a2db091411b8db2895712ac30144b5896a3a7a2b0c5230ac106d606181b4a14b497442d4fbfa2ce0c92735c84d1022042c4224ded868a09526e3c6070c16072c1024d93952615b401483cc9af3110428e83d108a933ae234918e98ef18d44f54c75809a0ea2634c8291066042c4074c6582c2408262dcc5b1b56371c1128c9c98b7316c119822718d1316e6c9823f18ed08f611e8d9b048e319211ec23b047a320a61ccc5b18ea30e41168c3698eb08cc1228cea98b733ec94d8c3c845308a47358dec88bf06bc27b8168886b035421a845e98b3316c6bc823318b1316e11f822718b513ae2358fbf09d531168528c45189a08ac6944c6781fa0592622d16d045a31123c9c79318ea36446334c758f2608e411f822718e94af606c80729fa33f441d04127809603bc09351d38c22474a684c469098a122266bccd71a1146661fe919909d545b611982451a4541462e18e369ab7484c127916d0d51343e03f841e9a0f41446834cd999b2356c0ba8d0e9b2308cc122823f1b214aee8f28f399e72484a66dc17519b5319e6338c64a57312741d34fc18b7e3f0295ac029004e0bba959c5bd1e95470623683fd23821d042ce52af8a16416a8e4c38d16c546de14c90ab81a6025216cc6072155041616c810505e905e672d91ff009205e28d7c635185718cc5714c29982230a46154a9d953a0cb41b1518984fe46bc2a4516f9e4e0da2885c63711d9440e476844d1175421606b86649027217443d810b10252a7654e9084a20318d443550a18c6a2972842c32d06c1340631a8838953b0cb42fd80dd1a022a748428dc91e3e0c8a842c331065a17ec30481a9037a0c94409810b23112a763028a9c9de301341024c2987aa30a2680cd011de13cbe0e58a929de3181430588749a03182c3d4862b222606ac06e832d0bf6340479783249a03182c8508e7c98d713fc7294b9da206442c523479d8be60bca2afc15d211103b630286090c1603b4465887511ae042c41288ed0c0a1e742af85172395157e30289d681db1814304860b01da2194680886a81db03b42af49dba47247222afc609090b18d446040ed899e12144ed855f107207a413c88e70c1a148c2a3872701da191c16b889693b7181c30488c3099e23924ecc27911cd275e31b89008fd3097c7f247e78a463ad42a147a98c6621ca3c6c2a1041d1d2e59c810b127d1cae046829a886710cc7cc458791ea24042c388b48c7321d40f588f48b97133c4734565899e23aa2afc5650abe172c41a455f8c0a18242af8b9c8b97181c30288d70b1a44022b2c4bf0c0e159431c872b09a220bc41d85850ae621042e5883c8e5718e430288428d9f116c2f44639897e181436785770b1a) (ReplayFast.packedGroup 6 0xd540a8844309d2331c2e884128427009410982b10192433465f42b184260df401283e3056232f4661856706a90f8e1098e4286fb001466280a91966007c012800f0882332415a8f930d26087c05b80db00be30ba109c21319990d760548cb300ee068432980511d810d560548cb300ee068432980511dd9084e6618005198a02a4659801f001e0ad47fc8213088202dc66490011c92038406d8cb70c9632fc3398ecb061a35e2109c0a9000a0ad47fc85551966068403b8cc500a2194c00f800f0cce19a432f86e30dde192c33e80b71c920f4c1da836d198e0d541ae8cbd068616b46d1419981fa03fc96840b1856a085a002ccc3016200140548cb3062a0662098c315198502c601383c701620f9c66440b1815232cc058812f834a330a058c027079a02a40588c2f1c5e0f1c1e784a31966194c072812f1dae3974663865106fa01a46428cba8163009c1f583c6800b006434a8005199202c486d8c2e8163009c34a83c5095e02c465f80c9004e1a541e28ccb026239743288ccd07c64a62058c0051992007c007806381c2395a002c0270d2a0f1c2aa83c50ca638bc2578ccb016230bc34d813107be32fc33c8e5d0d023acc3288cbb00c60014109469b804e1a541e284af199604c472e83df0ca21af234ac3cf0d36397432883eb185e1a5465d8681197e1af606492d286fb02a40128c130f6e34341748e6506fa0402340c025055a1a0234ac3eb185e1a6c72e86510cf23acc1e786530e9a1af465f809f0d291af61e78653190a1af4032474d845613ec35ec00504191a6e34d8cc2826302a465980e5094604c234dc0a9196603940d2812c8d2b0abc0548cb30ca6039400f800f016e1d3496680b901ba33246178cb7033a04b47698e5d000219443b746818ada086233ec0250d79159e186821a84ab1a043718f728153009c2b380a90d723312054c0a9056a32ec12a82b3197a07243298019015e0abc65f81b9257e083a0dcc22b0371095605482b51976014c07b8cb519860acc65e834503920abc65f80c91e5e01dc32980e5004e1a5434b8ed50cfa1bac12a81510886166c8b0456781520ad465d82b3197a07241578cbf0192330c07b8cb501f603e43298c130aaa159c6628ccd045a3b6c34d820ea2c313a42098cc69fef09146664f2f81ee32d40d18cc2815302a466146e199761a967878ccc815302a433f8ff901ee32d47978cbb01f603e40128c130d4a15542b38cc5199a3c3c76d86e119793b6e0d1865301ca009c0e483451db60a940a884430d2a13a46638ed50826166c12a4f0f801e08b41198cbf259a30ba370c5cf1fed1a960138ff901ee32d432981a31e5e32ec07c80fb003e003c05b916101521b8401286a51fee3c3c65e46a580a6304c2cd86030b561a9465e516198261ae46628441199245842218cc6a2c3478c22c85c708191ae625d83cc81533fe407b8cb503463cbc65d805300ee03ec07c8653182602a435c8441087e331466384bb0ace49c235cc02701f203ec32880f7196a068c03b86531e5e32ec0298ff90152007c00780b70d721a640128c1319921a4c06d8cbf185e08ac16085d722c233142218cc723c615541528cbd0b5a3fda8f1c5d50b5316a430151619826159c96a83c69ff3007c00780b9016d3fde1a6826c9e5f03ec07c8c130cee390a776c6670dc60d52724ccc901c2036c65f8c2f07b64a62329c6530b9e3fe414e8e43804a0862686c027004a1edc2b685a905d20f741e64653853a0094329826d23c632f2329c29d003e3fe40138019004a304c8b08653043219de2b486028ca7009c00f801922c203fc1a6435b801e050202fccb7033a0c3465f800f00be038c661868d06b63332008c1a50c9e014471792c9197a192c37480090022197c15482a3197632fc3298c2f0cee407a3a1c1a500a238bc33d8d0d0c96193c3748673026604b425180111b26331422087432592155492e4d0d9c5e1dbe03380628cf706940038003006604b465c867b203a1bbc33bc5550e864a5a27dc22b248d0fbe00782af2599091e061806281630dbc1e380b1033315b465d40b188aa32dc1e284bb1966067425183c70aaa33340588cc3062a19dc10840b1844e08b465c8e49197d019e1f08ccc801f019c6648e2f016232ec0078e43185d003e0338cc9001e10fc6638247198a066466583ef09f506660588cbb00ce332466181b119660c540d58cb7035e3fdc717851d1dd9003e6618067199238bc686876f016232ec0298067199238bc797819905521bac34b83150426003c7694f2f80ee4a9a721ce43199938be06380cb1c5d34362aa8247198a3cbc61783eb048e33140568d0d078d3fe67fc8cba9e5f3cbc6664c8584663332123c2470edf06c4659424780ce332422080b1197606640d58cb7019606bc6618cb51fee0aa418a824680cf019c61783f300ce30bc056807280cf33340588cbb04663cbc0618cb70352069c6598cb519860c543b78c850cf239740028eb30ca2019c2aa82109ff30aa46614f2f816232ec721c2331c853aae80c826c9c8b192c0344e43816232ec0cc81b125ae32ca064c0c9018a38be65b8455185d37b6062929080cf018403380c707b633247228cc48edf06a40d38e43196502c666680ad036206ac6598cb7057a02c2351ccb9047e3332123c0771da502c661780c3016a02c46098e2f0d46))))) (q (q (q (ReplayFast.packedGroup 6 0x38466481510946003461783d508824afc1dc406380b21ba4001801301c233240a884a3015e00346178c1301523a942aa8cb921263bcc25c81c3198a051c7ff405982a2018c001800d185e004c02c8cbb0c96038466480ab000a304c1ef806519723a940e583211fe50166325800d185e3214001801301c233240a880b9001a30bc02c8ccb096633141ea806880b30f7c034401382a2004c011c4bb1989004e65f802319760a840068c2f0456054425180590c961ba476380c9257e083c00983b6819305440068c2f07b2018e2588cca80b300346178cbf004632ec1158151000602e42588ccb07b201a2011c00d185e32fc0078005027e0c7c6608241199a003c002813f063e3c1c3104003819a084c65d82a101920034617822b0006001e0318cc28007000c6628005001e12ec0a04003800a003c00380a50005001e0068c2f019a03241098cbb054208ac95f81331999000e0018f63000601640118443000e331a011c0cd042632ec150800d185e08ac0648130800f08e4664800f016e001c1e790b8800f03341098cbb001a30bc1158ccd0566156c65e82a50d3a3b1c377864b076e001c27d400384723324066821319760a840068c2f0456032465980230aaa33341ed81330c82331c00f8243198608ac18a82110d323b1c72e864b026a000c27d42438946394c63584f5032a391a011ccb304723324066821319760a840068c2f0456032415b800f199a156c1ed90910c82331c00f8023197a0a947638e4480474a7c3b985ad00461f5c3e9840c847303341098cbb05420034617822b01920f5422092bf0c79087e27b816684270ad402d800f016d033665f80cd1999082615586e483ab49d47528298819b003461780cd00b61ddc65d41b983963fca099c3db0c7903360078e56801b0af46668057000a304c05780d9197e06e465d800d0472090c65c8cc10f4e072c18d8ff2801b333406c8cbf01b633242ed81d5198a0f4c2208455196e003465981330199003666680d9197e036c66485db03aa33141e9844108aa32dc00680cd819a1c1c35d875b1985003610480db1992036465f80b90aaa07546628ccd08aa32dc00680558546330a006c19d07a6110402a82130dd2197c00683b48427176c1e9873b0c6a16620dcc1d5198a333406d8cc907a6110406c8cbf017202bc104855508aa32dc78782a1042606e2104c1d5198a333422a8cb7041232ec2ad82bd015e02e406c80db1e1e32fc66481b9054211041e9821382661e04936420988aa32dc15a901f23a2405c2558cbd003632e4727807903aa331402a8ccd0172036406d8cbf19920a7c138823908821ab20eac21303aa087c65c8209197642348e84209999a0fbc1048cbe843f075466683ef197e084c05790171976082611681d504260dbc96783c683ab33341f78cbf00ae00142aa856d19760a8411681d50d6e1a5c10781c3038a32e401f820883ab0fbc65f8ccd0ada32ec11682a10426036c66485db03a9084e1f78cbf199a115465b8057001e02dc14e82b5056632ec65e8cc3045a07241098555041e1a5c35b8ef90eb632e42ed82530cc9084e22a8cb71986067c1598cbd00f20fbc65f8ccd056a32ec1168053053a03241098cc90bb61d6c35b86b30d2e197c757843f062a331c65983770d71084e06d83ec84130dbc01541d581920b020dcc2a108820f4c2ad80cd0e0a3b9434b8f5882a300141ad413388aa32dc002851d258504be01f80708167003c05987af19960f7c6098cbf06de0f3425184bb096a32cc35e864b0ce6086c186812f026502ce78f80a9a1be407465c803301ba32dc0708cc9009e02e405784ab013e330411d80610c9e086480f92db03aa32f204fc30d063e32cc3a18cc280cb00cc05c824700ca32dc11b80dd197d018e65981a51d75017e2db829a803f32dc617801f00be32fc2f28cc300ba33142218cc7013e029c02d8cbb016602ac609831518da32e4168828d0c62108c231401f801e018c00f405f80b602a200fccb7185e32fc0a8800f016e007c65d805f185e05446bc8ccc82a30ad4054ccbb003f1d2466140059826009c0028cc5003e32d407e80ff0152110c66384ff0b52104a054c0a901923fe41578cbe815302a4659812f1986001466280a91966082465d83150372054495f8653041232ec3528768837306e403c82b3197906e61578cbf015e082465d80a91966014432980190dd61a5c1598cbd03723aba104c2b5003e32d407f80fd015232cc32980e5004a304c7fc82090cee054410f830d025e3ba2104cff9003e32d407f80fd015232cc32980e5004a304c1048c2f08aa32dc0ce867702a2087c1868ed2841302a465984a31ff2194c0728025041204bc3314209803e32d4007807b198e13fc28c4151803e32d4013802500f201ec65e8151198d04c695f813082a316b41368163082504c637682090775007e0a88213197602a465981a100ee0014662865301ca007c00782af1ff202dc0708cc9088204c47694151815232cc1098cbb026232fc66181510192084c65d80a91966068403b8005198a01443298025001e0954330875906aa0d7437984a3197a0d0c136859b0b5a331c1b690c1080109560028cc5015232cc00f800f088202dc66480db200230bc3a48cb682a303241098cbb015232cc0d08005198a039401382b3198632f418a834504aa) (ReplayFast.packedGroup 6 0x19d2378d0a31d251bbe4658825021621d2376cc671d020592375c2e920d51ba640a810b11211b9658689370216299a371c5fb0c023aaa370c6350c662f32367d2830a0103f607e816a8d7b18dc5ca467d87da19f20cdc2e90335158630685608d77364495441b5833a06d21ffc44307fd1ae60708f7a8d5b170c85946a58ada1082351c2cb24c1090e017929c831316f48fb40438312010a0bec17d04851a760d68eac88670354219469b9cda445a162c5bd0589130e6bf84c28d330b9c89a458b8b1643a234ac0d11f311a360248e968d0f012c0904429808e0dc421483a4843f06bc0788185043d194e27f84128b3b148c2b984c50ca50f9637883e48ae3148c11c85710b39108e26b84230c511a062de8f748cfb414400b46218b06188233dc60109fa0d3233cc2b706c919ce0b691248cd3086480e85330aa5199616785b90d9d198e0e68d148cc31c5c618865f856a1e9a329c59d1cdd192e357827e8c833d241fc463d842a0772310c6170766492a30dc5c31ee9172e2e186308b53148c8d0459da0521c422ccc471009a3d322b3c10b091d1476484857d128113ee2a2905505f113d61108ec8897314d429c826c896b403c2f444b380964ae2256c4bd01de2a5a255c57d23490be616b82f888ab0ff43df859c884711bc7e2804b074a0dd41b784bd036243443fb440185ba3a2a1f7ce9f23a10fb62da8e3687cf0b6c3a843e383d61ca4360879d0a8908e62608e6e8427084c11c43bb8bc618c21dcc4b125010ede17482e720d50ed689b853f1cf6006c090437d85ae2e5a1bbc5171f750d762b98dce80bb0174645435b8096434c1d3435586f60f121a2c01b004a048a191c0250052465c7e083a68583046c08a87c08563012c7ad42a5903e2314085886e853b034404c427381ea42fa12ac5b71e95094e2de92a4848f03c40b3424381e2069c0b3404381a2010c04a423d80fe093c1058ce8846307a42c6912c8427316c118823c8007000c61f82130b1615fc6014213987e084c604423998b608f4117822318e1084e2a08c3f145d0846014820f85660992106c5bd20ed074e01280190405070e28491b4816718d40598622833742247f280f7203e0caa0a8c5bd059617a20a3d1d5061104d69378f6e826737fc6f083451ae904c61e08716816702cc2e485ec825b170c14d40cd8c160b747b7833924a60d841b183230092062a064c903065502ce3068bdc81572964527844d145902a62e588c4800f001c67d8ce704e233d2053c0a311da232c26088d6814b0b9490c40a38146186c46040a3899e359204fc2cb06c1016e02d81b880d30b5c0f58317049e1ed40ba82f880cf0e2c1cf849f22ed019617181151f91018e2628e6e80c305247d7405989ca128202ac50b07e21282011c1df2005007e78e818e802716dc12f85ae802307dc08f8308801f170c82c400d8bfe0c8a004c5271ab5001e0038ddf04ea36a2003c27704e63682001cf8b0fe240145bb400180120c3402c8cbb002632cc0008003000e3a9465c819b2535001e0038cbe8013000400f8cc3000603846648059197600240098cb3001a30bc00080a7014602e433d80610c9600443bf4009800602bc3708001001a30bc0078cc305461a3465f8cc90012027c9628cc0803f015465f400780aa000600980030172003461780010046007c8008063000e32ea011c065197e0034617822b004632ea00fc001001a019400180e3002632cc006801e8047019465f8001001a30bc01191a680cb000405280131966000c05c80af001a30bc0708cc900c632ec66186a50f11018e0318cc5001a30bc2b680b280c7004c6598003001a11046649001003d008e0e58003015e0034617821900463fdc65f4023800603849638cc880170b7c184400580be368a000c0131966000c05c800d185e330c0d28001004632ea000c013196600346178003000232fc06e8cb7000a3a9465c8761001300346178ea50d450006002800d185e000411b822b00ca32e40e58cba8003000c05c800d185e004c6598cc3034a00043c48cba800300140068c2f000200cc65c81cb000602bc10b4001802632cc66181a5001a30bc027800301723aa40028cc3002632cc00180af00f200040058cbd001232e40e6806500c6192c76380670f4e32ea033c3150419019600180af001a30bc11582171975018e00180b9001a01846174009800a004c6598cc3001a30bc11b800919760c543d240098e4600160098cb31986069400180b9015600346178005061a016465d806300f201ec0048cbd198e074c9288cb900ca3324070806680cb001403c8cbd03a601ec66380030156494465c8009061a004c65981a501720034617806500cf32fc0968eb9252101960068c2f013e330411d877880c70c340098cb3034a000c05c800d185e013c32f86eb0d0e3b6403180131966069400180b9001a30bc0278005001e332480080e1196e32fc7658f8d196a4b2c0da4063802632cc0d2800d185e000c05c830d015600146098063197e3b8c660831b037232e4019823700ce1d4a031c00d185e004c659830d0e8501660098cb31986069400180b9001a30bc011cc850f11004e00980231975004e0a880590006004c070800d185e304c054831f064233042b68677258a331425683f91e4a20ba02cc02300c632ea011c1510046016437480030026)) (q (ReplayFast.packedGroup 6 0xd141844f2f9e4e0b2c794c5c7002d3c9e1b29149037a3b2a1adc67d0c1617ec1a587e10efa06fc045835b21913c963198b4e9e3f1e540b382ed22a137fe6ff89449e3b15dc2ef4f0f81a602623eec5bd059a17a23aac75511451df63be87dc9cf31df473c44178efa105a23ec77d08f906e63be81b888ff1df423f47238efa1c8a346c77d0d193bfe3be8fbe83471df40d146eb8efa1baa25ac77d09690ede3be83b6828f1df40a34ef98efa4032191c77d064509ce3be82728f831df43e042c18efa0b02033c77d00cd39fe3be8e7e86ef1df41bb4eed8efa3fca772c77d24a1395e3be8e568f9f1df43e749db8efa276a771c77d23d53b6e3be8fbc840f1df41034ed98efa4a7a76bc77d22d53b563be92389da71df47c94ecb8efa3eea764c77d201d3b1e3be92549d831df48ee4ebb8efa47ea757c77d23d110063be84009d0b1df48a64e7d8efa4752732c77d231538fe3be91769c7b1df48b34e2b8efa472a175c77d05d538a63be917492271df44894c238efa3f0260ec77d20d50b363be82cc96eb1df47d14b6d8efa3e7a581c77d1f291a4e3be869295ff1df473e4afd8efa38f257dc77d1c7d02de3be80b680571df40154a638efa38a24e1c77d1c551cd639a91a092471cfc39a475591622dac454474b8b86409227dc5771e8101a603484fb0a224432034c9c309f6144427d8ea90742298c2e385050b7640944918b6d0e962d445b28b75128a29e408590351fc20cb4388870b0e2a1abc36986c900d2027c514474b8c6a2d1c5b08a7108d2183c29282d70e961d543898d0894c713ec28884fb0742141475485bb0c62171c75790251246360c26e8b6d15f618d45ba8a7914c628a257dcb61144629c4531c24f03d6308c9008c1c92830cf419f89408f7b148c30987bc92833a14556493d8c6e2d1a487cfcb121d248e4918b03135e13ec57a8afd215a298c0f4893d0aee172457f493d95f6152c39787130472144457b49239cca2c02452c5c31e9513ee452888d07423aa475c90af215a22b48de85c9124624f453789bd16ae07a4085852309f5248e8de8879105e11ac4918ebb14ea0cbc3a14923924634344a04ebb8a4618548414eb9916a18d44554eb78a4e4172757c2cb19be41b40e685c71a293ab63da8fc31f4d3aa674588b29d2f143492c4e8b8c6e22aa742ca71137e2d842c48f409ccb18dc57d49f793ee41325a9c60b20a127de4fb8730968718d45a949c3968618d459c45738b1a15cc4e14e5d8b022702724c3fd1fb539163be922a9c8711a482f4b6b87fa3a1c25f90c70e222a2639e8a888ed31df43b44b5d96d618dc5ae4e379fea180a717c0252329386e70d8ccb16ed386e31b863316c92db65b6863516b9329e2a182db194d2c0e581863515f537fe31989429bcf18043ed4de18c06377e3be8f3e9b9f141479e4dc781ae1e4a32dd21d032d094601b8275038e020432d82509b431df408d91da9b2f3adc0a04d9183f217048324d7f83f20a6a6bec2d706b935e616a82f69aeb3a249214d65823a3ee430084a0900f201c31841bb9fba005a0dbc5bb204902760dd809d036d356e09183089a27148c8a34d0d8aee365a683c577216933ee30385b30c61316662c8d7d18c608946c04cf589d2102a674c5c11ee9337e048812c99bb37041198dfa99b316f48124ccf846e3202666c1bf1d0906b639387310da61ac4364806881ef3e2407b8fed035a1c82665c63516c533263178cb896e333246658c050b1e2dc2665c5830aee2db2664c9c913f215d44fe4cc78c1a18444d44cc58c6627c2661c63513c933063198cbf8c6a27c265ec5ff0c0245f42b74cbb809a3dfa65cc5af196f0acc9494cb582a2161a659c6371655322e07f919a990b319c10d4c6d8296292c10583fd1ad531ae7a184bc98cf14cc0e58552800b00141494c5b97e2093c58d4a0d941a341a0b8c17102ea05cc6894171800205c466e4a0d99b205dc0b88cce93ef1ac490945878b0e283484a8b6b0b2e27da61fcc011f662eaa617c18f002e05b23ccc3a7074616fc618405780ae04ba32ec0a5069605b2229c63517e5105e25e87990c0211fa042c43f082e114c32e8084980703040658cde945f18cc44845698bda188a23fcba9244111f630181b988fe11f4015405780ae00fc0e58dc71c9e02bc80b9273180615a40dc8a2f01fe173c84d4a2f9b8e19da2b4d273007e393c05790171b8e015c0e58c0303723c9c2b480f3145e154433b80ff08fe0e3c23a8f291d7e063c609c50f0c6128be01f8a2e98070ba416e906b04092e5e26284cf13c1299e03c807b1bcd28be7969017007e371c0e58057040a0b7475f82970ee219dc2e18e29075124de2939198921310e47cc48c589962352448cb9b1201207e24e8124902b097c76f47f1955a2b7c1d98aca88cb02b423247d79dfe188a3dbd2c10655014e02880531a8d1e9602083a88f3b001c3c4c97d0c6a261a3c0c823021621ca3bfc18f21321a723bcc0e108c91dde8b488b48edf28cc31b8a368ed30ce491547618bd210f4069875ba19610f222ac46d029611523acc57521691d4e12e81dc8e9b15dc83344a7898e11b425344fb8aee13ea3a1c14b2466386c35f473b835e05a2391d167005614f43fb4707818219d2382c13b02011bce1e3879883473f5483541a1834606846a746e98dd2217a33ac417087e) (ReplayFast.packedGroup 6 0x14b42e49153192a3f0c7b74d7f8b0a0bc42cb838f072e0e1471e8fff201e35fc80e85d5097612c405789c714e540762ea82b506553ffe2d98ffea01f165c2c28fed8a2e173433280b69aff165c5b9c5850c0e14b41e091530e2e085460e47dd88f6488a21ac5cd0a2e171c2c28607009a07fc77682d90fba0b3417286e3086a4a82580c5b9144f3ef457f85e8938b480c61185fd09ce488a2cbc5971fd926be1c5900e92e7276c28745978c66172431a8b630b2e27c22b2c5651191164e86388368b23289c2c8859312e6271412789ae944f26cc2cb8b731602093c51349b39366261207ac0f52435265e8c0882e932b17046bf4579932a15e44cb5017816a02b41684d97826e365a5b7c0af1f3127fe10c82ad052927ee2708640938f02bc231457f8afe18644ff89c70b022dba2bfc5970b2215fc4fd4b979736164c552cb971549403e296839f155d30fe2698c3ea01b118c06f901506c91c6680a871908c540162938454a003181c29791529fff181c29791530346180c8f691d89ff318d44864ff78a6608640064f5f8b723d7c2a94ff5a1fa0a5a155c267055602bc6f74ff386be1db47eb4fc18bfe3f027f6cfed0b02165c4574fed905e15fc41e4fe98b723f6e63391d09f872bf4298840098470e246114fc1a2c6154a7dfcfbd0bd11bce29886f29f7b116405b4fbb82a210bc82d4faf9cf603ca7d6c3831d093e8e3438fcc97a300a400e8202975f407c80b829496cf2f445f78fe1175d16162c2858b8b162d9c2c08c7696cf18d45f7458b8c6a475a0abc1bd0a0e055c83a45738b1615cc2c58b669f1b11c42818f818d9e03c42804f4594c6180a6e3c63523852646898899081930b9400b80c88e4342240b087208b0b17242c24b558a722d525b4c2e5019342247f28fa501912d5610a8e3303b92cce3048602965f18242388602956329ac0154aaf8c12298c7714aab88b602da552c9d10992275254fc63504f129ce1fc90ed1c9d283e08f8a0e91530a54454829694d7012c25049bd88e226f20b5c0f102d5163631a8bf88b0b114c2c68585197d296e47584c911a9289674c8345082f04ec20b4a0f823200aa4e0d205065526f6304804d1e89114e3198452936f11e4489492981e2048a456c46b239e3bba376c5bb216517de048850d032505fe2dd879080d33ae485780691d523ae4304817f0b9a172410e85f70a0614541298599100e0eec05b8dc7105d17de6f181c38b8e146472981af1f62455a0bfc0691d523ae40e180691d5205fc2fb89bd0a2a172428184710c121bb43e385008bef3ae40348de300d23aa475c81c31d72189c196817f0bee26dc4de8929105e22b4425886114d60b543e888b0937b171c75449b985b613c2494ca9f141e24a452d8aab15522a9455882d709e3093c27849b7a15a3ae2454c045040917de7548eb90bee172445685c7105e22bc2bb89b88bef0b2c19f836082ff3aa403486090a161a047ee80171d5201a43048eb9237a1a047d182010bee11c428a817f15fe41fc41787930b9219522fbc0691d521a0475c91bd1f4618242858fdd08462704340884b10c226dc4de876505aa1b14364873d116217dc57b8b45207a2cba2fbc5250c2e17dc23688a8937b2a7c5558aa9154a2ac44aed03d12ba41124dbc1eb135e26f44e28f8d136d270651289c1155e2d545b48a7316922ccc3b28f8120893e8e19f811d1c96124c0bf4f9f85ca4ab27cacfa506552a261798a890d893e4e23690829f1b149481e912f0e813e2e29286d7a25e1b5a7c4c3491fc93a361278d72968f18d45a34e5d849e3b823dfc14b08da1efa5b3ce5d16cd13c61fe846d02963a3427841bb8d0206ea7bfc04d14c506ee304850b03753dee2728fcc8f7f1efc81e4f7390f20ccc4174f598e4e1ccc8d94f1d88de244a745c2fd1dd933de68a829696bb065c59fc0471fd12cf60aa8ed4967706fc0de8e530efa05741a74ab3837e06f4553c5d3016d29ae0f181e514e526e6456886110f23d04458417f8a161824318817f032e011c7f4836482ff49fc7a7850b084618240df817f032a39e472285d3067a0cfc2e88429a4f20bbc7bc417f837a10a40bf85010a31196e32d81949283145c0b644fb938e18cc4e444c3a4f20e92001c0031c1512d617e8cba86b74ad41aa4069896a42b4722833d06b617242e38069167629ac4dc8aa7167a13ec59f406980d212d41ad85c70eaa173485686050fe608048ab81af06922bfc78f83650a222dd426184df19f2212a3f9c5cd1f622c0c0a847559c5606f47d887f286b712d4722833d065a42b41ad8b3b14d626e45538b410b1207a416a8cf71e822cf42e78b3e86b712d4722835b0b9e2d74459863712810d6e1ad8069096a391419e90ad1d0e137c28b8511245a17543e18b5d15661d521adc0691eb2145c1ad85cf0ba6276c00b435b896a391419e835b16ba3dcc559ce8b16de271c5598a270a463c727b9c4b5215a1d56538863714ed0d6e25a806906b63d64288851713b617443aa8b3316aa2d9c5b4846b126d3d6688684b580d2386c7978f590b8e145c1bb8aff0a220d9406f84b502a218ac78f91569eb301a470d8f590b923dec0d58f7306c53dee0348e1b1eb217247b98aff06c13dce1a08f6385ca3f940cd901f0f6d3d6679782df255a1e8c16f8aff06ca171c0e080df015e05447d682671e7f))) (q (q (ReplayFast.packedGroup 6 0xe7c71f4af595ea132c58451b98a4a1ca43a8904d05a646e20a3c1f1028d47a61c7850ea3c70e2457e8c22a3c3170481251dd80ca3f241708c1ca3b711c48f748179036134c40b51d9a1a20c1a8eac1e92229473e17985ef0c45472e29687f6a3530f0c8d3c4e7152d46862739076a32b0e2c757518f921e20ca8c5c073211641fc8d4400f9d76003a8c0c52707cd32ee8ae811d19751b8e37182948f031e0446443bda0ee0ef473e517d8a2e02da760c5c10aa617fc7604a9b8b72416c54d850d23e93b0654d8ec0951f01940d141538c6a2a3a07cc143028a03e40a94b71849a09f2379c52d0de515ce2b98b7081eb125c07a4d658a1635928bbc02723e113d615084f484630cd41184e9985ba3a628bac0b5245919a61ed92888b3318242cc42ad855a19a2191c01b064545ae1569294a2cf034495551618b664762757ceaf20e945560258f64a29b49ac9178142a1630474858512d8b7e154a892c40d1f190ea602583a894a7182c0088a5292270e541c190710c16424471f84971225445e1e0846f09aa2a5a87ec6030ee2125c9184c3f8c3230fa7a2c38d09c930ce23482db18651f063e08f44a1d311dc48950db83be152a868c3872195433623683e6a1970e6c73e50bf89a609e219bcdeb1c160cdc6ec40e99aee350c6c680e91961408630587a306924082645c62f0c0603cc645506b9d262efa3d8c7b111c940ae0fa8c9482af02b40ab4fe785b6061a67ec63515c532f6444833310810a2e1458fe6938718d4475437980520de44e143bf8c160efa4d0c61113410efe65e83bf1cf92af655e8cfd15812af626784c9157939fe57184cf1589165e3198a9f0b2d32fe0858d088b2f165c2c68581197d38a631a8a949bbb0b548224ad18c1e18445684d5d816204c22cbc17502a205d42cb845b1d9634e60d58fb093ff116c4ff8eca99fb13145654cdb85da180495642ed82c214020afc02700323b5c714825702be02da09cc2ed08f604e40af810099a317ec65e458b9bba1462106c0ad037a06bc10642eb86ee02b40df82ea82eb165c0ba83930b15297e52f8cd119b635720bac5970b1603ec30c8175133e0d041c78cf38cca16e48518a9b1d82025c0fa8c1d1d96009c0de906a933f0d841b181bd15fd1ba61fe8e5c82eb165c2c585b90c0e0e3c0ba91570c62187627b850e82eb162c2cb8665071e02641bb861d19e61ba42cb858b071e172407d926902e91ba62dc838f0cca40942acce7f0a2a143a0bac5810c32138405380fb024a0d047fc8d3919fa371473588210dd205d42ac899f05b640aa679c6190b16165c332837709c2029c1c780990b9218d473f8959163a2fdc5248b85016a093c03f826919e542e60e68c948b1717242c54acf8c1a2b3a851c2e105c6307273fc1c11cfd356e0148027003a080c6ad509b8a16423284ac30721230e541c18e7ca11b0f0426a846f095a1ee26e4cdc91051420e1169212a0ef18041718a96a0eb0c14185811b1cf936866d08e7d060d41ae0fa8afd1b42455279fc305060e074c8c74c9585c23cfa4cfc9071312267c64a899ca0bb0e747604e5d85b63972567c60f0c222b3a82cc63517ed41561658f269feb3fd414a5045821640da814c6351521403e0688296a01b0e7c7ffc38b005511d6285811d07163594250847515f93fde1a08e449fe7170c7bb4f1f835e3c7a7f4c4d311d53d7e1c582e1141d3c763048f1c9c03478464c83db1c0139e6127807f19e138e631a8adc9bff16fc8594d9788f62bf26c9d279074535fe0928000992b01fc0858000972f0d0404f4b5581be39e24ffc1bd1f61262e0d78afe81f703ec2c283930b2d1bae05a85188aff4814052832a8903407c4ff40fb8ed203ea21ac0f3024503ee07d8481131615fc21a858516aa3f5460e8fd50dd6181c8e8832b0a9e365a5aac43501f601347d08ea303fe38f40e587b68903161407d898b086a18645cb804d090214b43038b551faa39146bf8c1d0dd6365c23e8c949aff181c7b8831b16e52d567d08ea303fe38f42c8c2150f6d1206270852d0c0e0e3c2df812f16e60e2410a8ee31c7a07fc015847d01ea03fc71c85cb078a394c21c842f07ae335c6ff40fb8b0a262c07d857f0c3210d41cb90d5071e17540578e4f138e27ea07dc5850c0e14b42c88397070a3b8c71e8c310b7e4adc86a898b086a18645aa848101f632561958d9309c2146480680ad14e52d5623e84fd21122d525b9c52d0e2e265e1b791408b23161461885bf232e14b495b90d50ba6099c4c585850a5a4adc86a8fe50b2210d430c84e31b0648246438d9f047e265a4c5c7690b0a262c1dbc3b70b923fa45b9498b9316161421a85cd0b9216e43038c951f8e39648e88ff31ebe3a8c6bf809e9fe717fc7fb87b71f4235fe7f98fb0992b01341c48fbb1c7a3fa47d087b693171614901898b0b0a17242ff853323a22dce2e68665153302dc4e2c1b10655262e2c284350b92480c29991d10bfe173419587b7026e2c0473644358b0a10d44c5900f072615fa4c5c46f0c0e1a644d745799db62ea221acd7f086a262c3b48a990af110d62c28fed0869262e5b98435992a15fc2c286071316153c8a98401086a0b9c0e58e59096f12dc195498b992a15fc28b85850b7235fc30c92030a6248244e291f50b0a15fc901853323a204d457f8793131532566bf85850c0e) (ReplayFast.packedGroup 6 0x1196066860b00060c1418582e1023e20542328f47093a0dbc7af849f00d20f5c2f3876d06d111960668003060a0b84185811f09c620547af849f070e17148124003800603347a384e3009a372c3f74141809a0e92001c811019a1ddc64d84e305e201341e58dcb025e15cc0e98069000624747968cb11bb20f5c117846502820cda3bbc8111c9504be09787769937138c066804d1936372e0fa838b1029326e796925c89c70334271809f1936370618282e10616047c40a88111b2201a46adc3cb1a9b0e1c22e83d699370334271830b023e0c142b6cf6f0ad9265e3198cbc89c7027c27181f703e207e40668997079601a41eb845d070e20524cbc62709c9138e27180cd03e207dc1b888159cfa491a271c4e306c1204685684e48fcb112422788b88adb017466844e383e203341618ee70c4e139435c84e324a60c1c10b85ff132e3342271c28d03ee07e424f843d07b30e941b78878825f45a41ec40cda41204bc2e380cc825f42b4271812f1b06033486a8587192a3dbc48f8c928413380c7038c9a825f42b470d8905019a04bc16f90ad09c6082430583d70866013440a86e30b660f5c318842f25210826271834b041203841eb8e1a825f03342b6812f03ea07e4408928904c904be09787e51b0615b41af833909c6161c6588dfb192608ac6ec92890f4d1f962b687e51b220d8406e92248fcb04bc6c1914d09c6161c7058cb1192609041178dfb1bb23a9490f87e499273304421456d825e0334305856d06060bf464981f503f220449058364902316cc297860b1021324e6c184e30b0e36346a1927d02ee34140228f5a8adb15b41b480cd0b6614bc305900b10233d5c8618fd08adb15b48a6812f1b06161c6588d8d06d235640ce8e0b05e23b9c8058d05005e20440e98e991d4a0cdc1178dd8902309bc0fb8f5d02e605dc6bb89291a8515b6271812f867e48b2066c0cd025e15b48458189192a494483f8073067e0c2400580ad059e035c2718d831f0a09ac66b8cf9102115b66a680cd1926356c2b68fd69ab703346498d5b019a0e842dd842f2049324e066812f1a9a0d7c64985b920c9369e94482169ab74a5c2f44d4d9a9a0d94649d0ad192603326a6c12f215a138c0668a7d2406416c1e585ff0a620c24918842f1f51324e27180691926333e48283d69927182c6a685e698673bcc1b249819302324c637822b1b4d26066e08ccf1b3125e641e882d106a20fc41c882b106e149c16d84a692e325c44c18527130125de17f804b1ab60e9a4b8c98712f225c44b78977159e30ca0c5c04b074d04be09780cd1b9642ac26f818b05fa0d7c91c8fd71bf921e61eb80688adb48ac82d430f8ada0f2a0c5d0ab09be033491c818b0b724a620c5d239229a372c85584df2516360c066860b0bd24a640fe818b06520c3c48283d710f14a6679f82e1040601a400e9292a473033491c85b9252f16ec1d052399b964094915cecf085e481a855cdcb019a0b2c0a881f103ee027c19f8cd9031a3b3c94492a1034e09b48fe83609b970d946e58363067e138c17e860b06aa3ea61eb8eb89bfb356c94980689b9717940664d4f8a4a11526a6c42f074126ce67c8788862718d44be431180923964301868d0a62080a187c311061e37f46a6430f86260c3c6a743118622372a48fccb11b66485411b8ef31bf5033606684df2516230e47f88a78c6618d45fe47e5867248e21e4c8c711e20f2446f46e38fca0e9a0b2cea506c10336066908b245618646c184e320fe04bc03880730016325400c80af015a035c06c826d02ca335c1498cf9123d033691586191b06138c461902b019a229c30584190b820b647d486e2914f165c6588db31ede0bc4855826b1bd607b46fd8ef3242a18cc4d940cda45618642718d831186154481281f9019a07f42cb92971ee615a43af870d21ca39bc4535297a5220e242179293878a0f5a948c3a308ba30fe1b783d6918748ac30c8d830b2e138c9488c3f065a15a43af87290e1a41f4461529180d2182c02683a1074e00a41b7820307ae10bc2e548d1804e007409148c3918639bc4684a3d9cde28f2855c2df00160d3402589288dc748a40238439121242ac7b880af0dc54a2605780b503810cde19b8e0aa4e7478c22e43379ab237641898336a29b453416e856aa4df280c936c63713e52cc61408b30a4bb080c01481d12281496652c8637149d49568858900a473182c91c4ee59dca0dc40fa83a69e1700c401780009c13012c026830a993348ac8568e08992f3b5414944c7893a47621ecc8ed098e235a1e8c3d919320f4464b43d987b23c2a928d07f025e0c2a704c4e5241224147004e058b7e3dda700c3d708ba10c47bb4c9d9c02327470483d51c09492e2ff85370a72491e5078306a473494c0798e98a467273c1fe89e8a45748ac19f8901067e442a916c4df1c9548ae26f922b1c96442a915ce4b120148862ca8910a43b093c51c521988922e5275bc2db1d6d393606f84628ad70c1418380491c990c9e2b58326a3f70abc2ea51f7a15a45566078fb38c6e2ffa61fd15506152d067d98c3f168147c676d8e3d0fed2f964b1814b17c947be23891db06e214027a2cf451f9912362f8848c8e573f8c5fb42cd8b76145c2e682cd0e5602da374c52708d61ba2718c5c11c6102261668089016d47b6199890ea3d734245e34b098716)) (q (ReplayFast.packedGroup 6 0x182c17f9081246d09460668067067200cc305928d0c5e048c2a78250885f03a466b81751289094601983390c5e048c17e86508247154c6188122819b019c12887ef009a0b2c066425180ce0d7c19f8339006610bc184800b05c241dc0348c33074201747e6804701fa094423985871aee247c6c68d431df632c2239c2cf06ed09461ec825108e503be0778d77123e363477d8d42885f019c30583a11e9e127c507836f251a21e2128ca5f0cb105ce9198a0081df315c6518cad1876321c6378c61180605cc128406781de019c17e833f067200cc30583650cde07f40fa81f907320e2424b8f352306139c46283c7085e3e1c1eb903b196237ec6ec822b09f510be2178fd68cdf0cfc07780670066182c33784e7009a3ddc28485c323be3cd2337c0ef00ce0c0c17e80330c161e0c3374671809a1b8a337c04d1eb5194630586031752365a298cf5107ad0f7641d918f108503be03382fd0066182c07783dd06ca4a243b683a103fa07d47eb84970ba912860fa84978a5a09da1eec06707ba00cc17e846f115511ce40b882487bb019c17e860b24fe3d3c77640ef81de019c17e860b074207f47b8427787ba26dc01540ef80ce0bf4019860b08de03bc297860281df019c17e8a530fdd02ee29a87f680cf0cfc019806701760e642738c950b7e0e241ce8e7d00560c2407786f30aa5048e2fe85ff0a620c241e384ac81770ce4019812306120cfc03390d109ce41dc8c182e1082a23144c0805d008e11cc2c38d05196237ec6d98dd9017609dc39b82a11db911ce2dd9025085e17a2091c04b08e6048c01383a688e7012c19f8f1305fe019c0199071070e3ddc78e843108670f1c43c4067867e0ce430584330612002c17182e100ce139c584806906ca4a2478a8f010eda23142308695093206247ee826523de062424b85c90ae511862c38793089f112c6578e111bf2355c62a8dd68897112c224844f1399112e4f8844b1395019e219830905c2002c19f833900ce460c1d08365251223144c081ab16ea265413289b280cf0ce40198433061241dc17085ff0c02002c19f860b1f9a1284733862f00ce01741b788c5008e0a6c65c826b078e17242c387930f3910ce19f8f13246e0d9419c8ebd023e41c4019846f05fe3c7463543d99086134c41c40cd88ba0f62019c033000601cc0df80d906c900ce85684e52516000c01980cd08660e247574433886601340018033019a118408e91d8819b10cc1818003006603345a98c41009a1b8c034804d0a1a0e1c2508e850bfa072c8a083cb1c0111861d3806906de0f5c21887908867000c01984330b7e4172219c0031aca360c1918f6f019a161c48f82ab9a02210a019c003086611d40668033009a4a4470d4033800610cc23a8d83019a3dbc86a80331c124a441554033800610cc23a8e6d1ede050c6c180cd02de0bc422e8e1b2522046c0194433828a0e847a7811d1aca3dfc25041b5908218dc41c403388ca32b46aa8daf1a7e00cc073810f0cde19c43458651036a37b46c4835f1bed0aae45a85971ee6382a0b4cb77166a11345b240cd90224a2c48280cc828b142c28683a0819b000c066905b028a04746b287e50941051682d81b70741033600190550006267c001850b0a1a39b428381450606171c0668eb907ae3c649038c2e819b1434317835f01990516001850b0a1a0e8490185ff153503360df8dee80074824001833f09ca10cc0268003060611840668145094211cc7a3905b074905160018433019a118419f8509123a0e2c1e28fa9019a1254001843305fa0ce423083031f9a142448e862f07162bf40fc81f5240e051408081690b8e0aac3d1491d8fde17860a8876d1f61125e3c9800712ea25ec4bf8e49130510ce066800308c20cfc2728497123a10cc250905b204a283c1b785e110f123166d38c32886703340018461067e139424b891d0672182c3178503093e019c184800b00d2333c03485ff025e139421992871c8206246688cb924d215cc90a89788fcb11cc0268f470749125e7a3801b00523d3c71f849f20b511862308003067e3ae2230c0cd1a9a00a4305846103ea07440e58f4f0a121f948a083cb118a0f5a230c0cd1a9a00a400d860b1c7e127c24b84611e9e2316218863088c3125c21980cd1a9a00a400d8e3f093a3f541cc90d508c232646e58d5b0c6623126adcd051bf636cc658827722da209a24bcd4d05c20334014801b1c7e12741eb83cb0c16125c89a4d4d9a9a01a406680031a9a356c0268a6305fa22ae305854f0c05228e45988a3089a22aa6adc0cd20e240340344d4d819a000c6e08d4d009a0c0c53187e50942142478d8e009a9b033483887e51a9a0f2c1eb8d5b00560e6c22e4d5b8fca03346ad8d4d819a000c19c8d4d003a047c18483c519a135363f280cd20e200ac1b78d4c94bf28341128a5e9b8303341cf838b0732283c71f85511b8211749494dcb8b2e32626e0c0cd0932409264dcc53062a320a48ec60108e6283c18447e580060cfc2724003a4a2000a3bbd089240a0ca22b6cae507a318dc579420987a20822232c7e511d6112c45b400388ca03343058003061615b4336c49f1fb915b606680030616047c18282e10bfe180472d907108ca182c86a80691d7612742b68cb900ba16d41eb846106c115b6185811f060a15b46e045e79ee622d2271cee70cd9) (q (ReplayFast.packedGroup 6 0x46e02e804f000a182c82883a122ba0a347ba405d809e001401982eb000a189c02e40c597ee27bc1058ae080bb013c002805d1d5e009c0198afb23c6009c939801d009e00148ca80332306139c0628531036d031601391a880bb0174062804f000a04d4183811b0dc504fe7a183d6826b017408ac30109690316027800519750176002804f060a0c2c08a915d0066189c300805d234d013e0028627018a0b74002804f0ad60c92027c135009e182c09cc5090b9504d601980c5026a494c7b7800505ba182c09f81390ad6067c21a413f8c1611bc08c831082730b7479f40c582723d0c09c800503da00cc09c80c5027e01241808f090c16128209fc005027d067e27386f2827300cc0628005033e0c1c1828049068a04e20cfd1a1006504e613984e7095903160278005018a00cc09c8387078d04fe02e830482730f0c92590cb0fed0316027800523b200140278119006611bc2638a96809f031485780c505ba182c027837b078e00cc00280c51ede494c09a804f02720b7430584350ad60c9a09cc2dd0c160dec23781190d19013e062813524a600140198139009e11740628f6f0066494c09f81191f8601a2062c0050c4e031209fc66f07ad0316062804f000a04fc0cf81d5061647fc18382e320160e840fe8ee51eae47ea0eac13f246d06de81d85e71c15067e09f8005033e0c2c0ea8306833f00cc305819f0a5a06dc024830103ea09da0dbc13f000a00cc18281452461067e1d0813f800a04fc183805d000a04fc185830705c60744062803308de182c3f78a97051a431209fc0050066047c08c813f1db63d7c3288304827f00cc09f82e1033d04fe09f860b036e0dec1e341b7809e11743378878827f001409f81b683db0174183413f8066047c08c813f06023c7209fc00500660c141708145141d0316062804f000a04fc18581ed21b208a41d081fd04050946319898484071174273853109f507b6002813f060e0c2c06281d585c60b84300803309ce2a5c1d083c303fa00aa09fd237018b013c22e8005006604fc185830705c2075413781f9196a07dc0348815028a4364114844b1bf2375c6578d41054203147688c7c83ab001418382e306161fbc0e8c38b15f906de183805d19a104fe09f82e10066067e507836f023211bc24e8a96828b0f0c668413f8232047c027845d000a00cc182813f03f232d478e90d9045201a422583d9093a388209fc005060a0464019846f0c160c4209cc2dd0c16139c512405d9c120172027c04f059e0ddc019404f800a0d82017cebd245e04fa002c005005e3104002802f0a1a06dc19f860b009e0d7c31880690ef210ec864811d02363c4c074cc3f074d013e0178005067e00cc30580e909ce013c1cd8b5303a6477c3e740e9867e0014017850d036e161c01990b1230637ec65880e916a619c430582f11b66002c18481ed0c0232dc6f540e9a162182c17f82b0800b00bc0748067067e139c00240679cca15447ba4005806600bc074800500ce0d7c19c90b11cda1964005830920ee01740239227213206bc0b640678c16045408e8066824707e476040e9800a0d7c017860b028a0e84318811d16b9001600280330cb20014017833f067200cc73284e701d20c2483b836f078e00bc077cab306c903a67328e6d0c16019e08d82ff0af248c2002c02f067e0ce43058145074249fc7a7806701d203bc09181391e023a2c03483a1023a0c2423087c5000a3344047805c8273048c0748069005e05141d0803300ce04747a7860b032e064404783a506de0dd409c82fd175104e619c87ad067e00bc08e830919a2086c2304123824603a401783a10b8a3dd2091c02f0742048c2db8f74824703bc0178145074249fc019811d0c3e048c288865a824749fc80d80ad0a2205b2077c02f074249fc08e8f4f0c160b7c776800a81d300bc019914906ed033631a8a4a80cf047422e8cd91e321db40cb402f80ce0d7c19f83390066182c17880cd04a21a2c017839923c60e242df8dff073a40ac8c182e30c62139c24b843902460c0c0fc8f4307ae03bc805845f1eae335c074842f0a3a250a077c47b0f4604e49278e610ef900be066833f005e03bc2e18f7709cd03be305803301de0bf402682030dc6074484040ef805e033419f804f9e26139c8688308805f182c03380cd0d1609441af833f067203bc13785c305921d2c65a8f771212460c0ea8e211b1a384c6588d051bb2387c601819f009e00bc154867481df033401980ef060601343c186e281df019c066860b04a200cc2198309001603bc170920a81df03340198783067e460c18482e30672180454b805d008e182c033800b05c209441af84730b0e03bc28889408d17109c861443385fe012c4bb9071070e3c742194251886242a2066c0cd04a20cfc305868b0aa24044318468b819a19bc128833f1612139a337c49d246d09460668067074212648128251051a1fba128c60b00ce03341d08499251a40941af849d067e01a433782cb196a0a3c128466f819a00cc25780cd07421274033906906720cfc03483090c1600cc24c928d06be33442b9847304a349f42328d031b1605dc6a040cd80660334128865985fa153c328425184a20334033835f067e0ce401990d5024615342dc85c120d21964184800b16120b8c170920b23064a0c0778cd70b2e2514910896c8cb3) (ReplayFast.packedGroup 6 0x3a848b743c386ea196a004c9c3198219d4199884710ee221c0048884868b07d460e42658b66321208fc5bf0c160992035c05d0ab2001403584050dda047c1e18345014e0e0c89243458606040c25a834509c209ac42188f50b6228e452a8a3f14ae15dc67545b183ca22846cf824f11fd12d630584b48abb079447f85251142093c2d18d8f0e821d1c37d86b1210641321e1c4050dda047c1968103159e165c1e180a70c461d7c394870d0f7a16c427dc55d09f516c65b3863523d644aa1e1c4050dda047c1e183712249147e22f84fb8c6a214a22fc5970c461d7c39481e521c2413482c411f8b624a9408f4405800a0c0c196810308be3d1c22b84e1014e171c202885b108623d40f28daf11da147c7298d7a880b029c56785970c461d7c394870d09f610142ae863514823a4c519455d83ca438482688f6880b2d9c2028635225513ee56785970c461d7c386863513aa34244f0445f82d60c0c19684fb09c2029c2e387f508bd13ee305884f0cda06da22fc85b09f615740f2845e909f0c0c0b5832d0c162b3c24e866d08661fd40ba87b103ca214c264884e8feb0cb456784330b2e0512219c4330fdf20e4264883483fb18d40fe44338b2e188c3af873f0f1231dc31a89ef139626c481e89e480d701742ac830302d6285403584e1014e324c0a2cdd91b66485411086a71bf501ae035811b871a0012035c55900ba0c0c0b5806b0236047e46883a8823741c408f83c3254a171408d8ddf086501ae2ac806b014e051424b416ba1be1b8c10e406b80ba156450a830302d601ac42187f510b501ae455805d0ab2177450a830319820dd43f7806b0a3122ae24e805c8cb7285432d48a386be4a2410e879290f307942324817921e28c240ac95500fe2e02408cfd9207905162ac81448feb23d441288a111c607940a58d668fdf485486f8d5a8ab3001432c874b20b619941c785588fcb18dc5fd4531887214c429380630c6e257c5e78b2308aa2f8a33ac3750ce91f3e2608ae48abb15744c347bf954a27cc4f184c113b91ef631a879d93d627548eb890e8abb27a4500891113c626b44da89b9139d017602e83090e961bb42ae879117a231d23c8c0050cca1e0e28a8eca8e97067c92a468b8c6e1a2c52746e3a5120d9235ec1f50c1614bc23e455d800a0e4c2cc430792da04d631b895e80c71af45c5405d860e0c240ef813500ba018c37180a70b8e23fc47188cb218e1fd43858b251d12157239bc1df0b8e117a395cc0b0aee2802031c1df065a2b3c37180a70b8e165c311875f0e521c342cb8063218e152c31a8ba48dc70014346d1e920b5018e4668063117d19be508820b1485017618481df033e240402e8309026a067c337838f000919be42d890103be182c28786310b6647dc31b868a892f125c47a41d1914e23841fe88b8826b0c1c18481df065a19bc09a8f4703a2117c0ba81b68ce3052c6b5417582ea1ec42a2c63511d241343938733112e214c45b903d11b1117e0db8acf02ea188c3af86350e521c6c0fe904d0e5507f65c18bc717e22f6c58d867112ad07460fa81fd14c615140e84135860e0c240ef832d08be285409a83750cb5117e940830900b2117c0fa81fd14c604040e8468b93e62fec59180098572002233acacf0b2e188c3af871b0c6618d493d88a70dc22e245f08b210ce3052c816466f8b8e0c2418381df0cb219bc1ba81348cdf285419681350cb72b3c31986230ebe18d439489f117e62fe48708a4c8cb30e4c00246518566402202cc1f503fa298c1c9805886f7196c1bd861e8bcf41c488b45a785b6185c8e3457991f624043de88d68ad725a45ea924317d115764b28be724862f4a2a2d2810e760402146c3b3051914c6593896917aa2fa45778b911372295228ecbd5176e08e45fd43018602301a27dcb8f180e2c944b28aed17ce29444dc8bd2898f16bc2e89008896b44941bf8f8c864b4b0419244ad88f63a0224bc497111512865518aed14322b6c81e8af0892f228416d846088f3093c1fe90e288cb152480185231815118644588fb11ae232c30a8d12889f22ec47d88d711c623fc23689368873303c5ca8af317b229644b68bed13722caa21acf4f0ee214fa219c5a703b910be23288a28423377c108802a880b3424835411b8236283a132cddf04ca180c0148e5484cb377c015837f0b5e174413243d988d61f9a1e1c4710a0604747c043bd88de182c17f8119023e37821bdc04705d502ee26a83c120ee02ea1bac63314b50c9e1c18a0e86032c941278a5085d7196c04b80ad02d90ac61a6834b030a1694318428d8a4615747ef854484e72ee490e8b0e8453139c1eb4211842200ca101c4690fcd07de6528e1107aa383a0f8d1b7052907b61078f6883ab332436741699c4605a20dbc8ff104a235c47188a111ea22ec3df885a828b18cc0a2419f8c66270a0a2c8d511f223242ce88f2826b240402ec637179e2c8c5728bf517c62fec16d805c823710247c6405d88da1ef2027cb89099e2df2019c4051ed100be31b8be2801f0c141858f6f000a0ef426a8f64800b48243b4804f000a00cc02e82eb1b2200143138005009e0174017811b001e04d2017d07503e207dc6d0400f800a013c0de802f00d201740198029004e00740a2906d1db2003a0a2c4790b0e182c22e83a1023a0c1c0a286550452113a09ac00506d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc4234857720bd13ee16d84fb0a4a14742bb8bd5228e2eda28ed23d0a621c4428e44fb97722f5c605872b08d213ea276c3c313f226b44da82db09d913ee10585231e45125e27d8b24884b00241018cd9059611542de800300ba10940538acf0b2e147c3b1849709c648f471c451f81e6188a271c63515c1125e2cb8acf0666188c3b18739092e48f48d288ee892f2b3c2cb8333118e243c47844258012080c66c8455000603f42128c7688ab0b2c002866512122652101c003092e11541018ac715a62bbc5728af30ae22bb2101c003092e11542198a15078612d410184e2895741bc49184aa89830b6c252c20b0a4e3c8a24bc0031b7e46bc0018c9300ba165c22a90e5159e0ccc24b44559926000c02e80090b8207e427080a702d640ac9148ebf13020f9e16185d483fb149c1f386330ebe2e6c2b4406b88d2130482f400380ba002400181fd094a33642de8f470a060b2c47a806b09f6156428f8ad315de24cc5788abb15b61bdc22a45598e5615dc292896917aa2e4422a8be88a3f13ec47f8531247a1c7c2b544fb964e2a8c59485770a6101ae03589b4894b49540fec009000601745678ff3094a16f412982cb09e213ec0fe851f0c6a2b545708acb1256353c55b451f85b618d42cb851f11d214943a7853117ba11b45e445318a4a48fc39a451f8e7248f42d48bf683fb2b3c0fe8ae915ae2ae44968ae7200a2b320fec7b10b2e0ccc311875f0e3607f227dc83b0c6a27944f7890d1396353c4f044a580ba000c1ba91af159e13c42298cc102d64a0431a84a50c662fe2252c5970666188c3b187390ebe148c10583e70ac2351c25286e089e318d444b405d8b8e0172276c9fd13c627743df8d12894318d456044618c6a2692212c63513c216744f640fd8c6a275202ec00900ba03f450a84250786128427684f104061184563420385b62244872863717f6080c5e744f1a1e22ed2276c4a1084a0f0c004805d01fa15b4271c2db21ca12d42718c0d1a262f62271c63717f6344c5e744b597ea18dc60444a18866109602e8dbf235e1094567800900ba03f450a90e5092f188c3af8fcb08a511863e78ad2887341845f1443399662c8a212c3331981102631983478c6a2c82171c635126909ce3198b0c81fb07e486a405d8b8e495402e80090c16180432a80030b6e4a942e38a1501fa18d46628c2b200e225c139814b103509ce6b8820b11cd01ae1e189ad00d627a202ec0090b6e4a9402e81ed8b8e495208fc637164501ae4fe89e31222148c7c9405d8012000c30585b700ba18c42e3816b142a46bc7f9863500d50456264889280d73314803837500922b3c00886230ebe1ca436a806b05b6206c0a58633068e2fe41268fe303be07c2035cb1d1dd6082c0ef8dd909360c2202ec0030b8e114a001c39300050026004860105c60174035811f21a209cc0f6811487870f0c569861315dd0f0e30a861717a90456170826b0c16180432a84e1014e23d447f884310b6079408a8d991b3e093c1a2cb2704162a8a139c5052166109c36741ed80120174035811f159e434430586010caa0b4c27080a703da34041e484330872165c5678dc50c4619bc3af86d10ea246e43ec41ed814e165c567832d0c461d7c3948d0109f60f2208fc2e10bfe182c0f684251e7901ae02e806b023e07560538496823f0024170811f03aa09ac02e806b0c16180432a82e30b32140c36783fb108623d42ae885a836f09cc522411f80d6047c02e81b6823f01ac02e80090b8e0f0c08f406b8012017403581d5068a029c0798acf0f7a147c1e4c63511c90d16848800483ab001402e800905c60b842ff86010c16171c0ea8a1524e21024015909109c2029c83490ed18ea1e9480a8d5a80d7017400482d3068a0f0c56780a7079203cc03544398666211a219c0f308bd0f2656780f308650f0e002909100110d1672285c700ba0cb41e14273947228b452a8a5702eb15dc324411f85a6238c47a84ed08c2496c42181e50af101ae2cb86230ebe1d74394806b023e205c36886470a4a1f6208fc1e5209a0f22035c11f00d628d208fc8db08d6191c478852711dd01ae5cf8b7b12962e6458584f11761017600482e305c23074002400980d60014004805d1e8e0e3c79f405d801201ac02e8305023e05d45e883a8847b28e413990ff16fd05d682d87910a1d047e004806b00ba0c140028119068a2f442e39125023e06da0b2c4a11fb2438208fc06b060a001402e800902320d145e885c7224a077c0ba806b060a002402e800502320d142e38bd1224a1cdc079c635009320e41998880801301ac25a8f3f001212d402e806b060a077c0818dff009203cc08f88910d1614c208fd0e522aa449c345848917da2cac5ec896d1aea1c2a079cacf0c6a18cc45390e5235e16c45908bf910163ada024cdff060a0124305852f01e6047a004c4b500d63cfc25a806b00ba0c14271804903be059400484390ab2480411e926e8a632f5c5ff84c1177108f603191550d1629645958c0d15e608f44b644398a1e40942d984390a623eca004c4b500ba01ac1828049020600242ac8acf132e28bc2cb86230ebe1c342d8c6e11a1243922acc6bd0609002625a806b060a077c28790250b66002225ac005071a01740358305080a1c6425a8bd1079a423a25ac06b00ba0c1408c80490c1607d45318310880b) (ReplayFast.packedGroup 6 0x8f430580030092143479e817f0236229c17185970ad21d7c394907c847b000c0248c4102fe114a0e8c045051505d644183331075012631a8279009104d6002860b023a426c2858f750b9e171448982911ca6065a044c5bd01110126001823d00920ddc1679148809304d411e8d01060205d456780a70a3e1d7c38681d10666012443e823910f5074656783010c6a074447243118c6a01243ce43018b8e165a11ec175026a330407991af047a0b8e3198564847b18444fa851f0ec61ce422985a90c6a07e64878ba683a3243c4604175826a000c08e850b1eea05d42de820d036e05b430f41b783a641c20bac0051eea142c08e87b902ea16dc1ba417593ea2b3c3198a5b0a3e1d7c3948cc110b218d4229902717f104d600280030c1604d420c852d00ce052c2e783bf0b2e180c1bc8eaf065a18cc2b285690ebe1cfc44f816582d618d44538b8920862f8209ac00500062a3c09a800300b218cc2ac814b99e6001209ac00300b2171c09a814b0c6615940b2416b8c6a29320b2c58d0c6a2f8457183330b0215a43af870d218d052e00180590b8e4392032c52f000a364403281f923ba0bfc3a98c1c826b171c6604059800a0474732850b08ea135402c412b8a4611ac65340cf960e2c9c5878b19164a05d459440a98a4e11ac1fe86151cb9003e28b879b1c6d000e0018511001e1724002800f00060ddc16787d3001e000c1bb82cf000a116c79b81350cca05ac207850f19b2033c054856b11f623d429181b710f2079439387310e661ac4095814b128e40f44b5414b847a222c23582db223504ae5f5881523e502a6007800306ee0b3c002845b1e6e199409a85970152206431a8049129225644ab860d121d02a631a8003001e05ac00283770cca0b3c22d8f37081e04d40a5850f19b2033c27d83ad0e7601241a383110a3a184416d812b097e02a4852855d0a4643842338eb48257165c22f88171456292c3248a32819f033c31a812b1269052e85c8d14826b000c288800f0b92003c001873b08de182c32a800506ee19641c684d508b6171c207805d03a215741d68135019e052c4888969126625ac49089650a4e15820a5c2e3077a052c5778abb15da059450c414b85c60c040a58a2d14ae29542768a448297146c292824f0ac22e445f4814b205d158630a820b0aee4904870451b98162fac105814b1ade146c6b64301971e30145f38c070602082c1fe8db6877b2b945fd8b8b17c62ffc527820b07fa093c6db42e382e627a450082e3130d033e5838b27136a2a8c49c8b1916522c940678a1c826b103c09a84fb0c6a243448d83bd12ad13ee39d863506220d1c27d851c8abb182c83b84ad152d147655b8ad515c240c450944fb877a29245158c6d148113b610583fd0ce10ef62cb81e5077a093c1eccf5920990ef60628bf70ac23f7c870434797062f6c5238bf107fa052c62d8d728623272c4f289ef206225f2171c14b1d1907461bb82cf19b24a840688364826b0b8c207863502572c744d88b05162e2c6c5508a1b163e033e03f83fd0416079467691051b29017680c8d14805f033c480400f80060014017800f0ba60e3c0cf890111ea173c28b917d23ee04ac02e88428257170c76a8fef011a3c3468a402f801e0014017838f142900be095800302d6144439d8633114223ec09a88431116082c0178d708257270c48040bb88d60b6c831400f801e02ec48040cf91ea162493640bba216003e00780bb0b9e165a05dc4fb017618cc2b285ed08a902ee001800f000a0f0427d84d50176423488b85e70a2e18bc01281d31a2a3b5414b80cf1fe9003e0078901000613ec095816b001e285493684330a221cec47d888b05b618541058d71005e25544a783d912c904ae00784fb142a000c305846f0a22195439d812b181a2fb45798b2b12da280c10584ec8257000c288873b001e182c237865509f6210c21985990fca28541058d71026a00be0a5802e801f13ec50a8003001e18cc2b291af142a184422a400f88de1444319800f235e33042c6840f0c16195410581d11ba9003e28880050e7618cc6608cbd0c1611bc32a800f06220ef484883951666377c080812b068e46bc308858d05b6082c6b8831917ca1b343948d068623001424f9094801f40942db800509aa11bc30587b914d604641de90910622003a27dc005000614746ae821b0cb213ec2888d150a1e1cec8f0855d0ad615e46068c0f17da29645798b2b12da082c0a58d688af315e42ccc63715c915e62b585718c6e2ffc5fd8b8b17c612ae1fe84aa8ad727f44d689b5140227744f48173130e1854293846b1cb9157600180050a3a357432c84fb0a22143c8f086330ab333f43088635114e43945268bf916422f843748b888a3b07d432c8c9489f7001430585b30a5e409428784772146180a276c14b1ae1000e00185c909f501ae58a8b23161e2c94276806b165113ee0cf80030aaa240431b89d889db26d459585891649125e3198ad108ab18d466091af21ca47b45f94327864e3f3208ac115112d0dd61ba859708a618cc568851f0c6a229c8d786e10ebe2c845f085252199017602e885a884b49bc47a885b1202017447f43bf872e0efa101c60f134101762c481e5057227dc08f40098c662c82001c00900ba000c1018cd90b7a0b2c22a8425014e13b424b88f5078613ec5638ad315de)) (q (ReplayFast.packedGroup 6 0x47dc2cf87410df615245f39187176900f62cb85690ebe1ca42a383c88023000c16f80110f921f8428c401599363292008c00300224084356806305be0d2c356800b0502394c1b2401180060b7c1a5804900220a2414083650c1618c416f834d0c3a06ac952851880230124001800b00223ec402181888023000c72d832d00160b7c1a5804904b6097c1a69275000a018c6328011064e24a4053803d002a3b544c088430b2e029c4c0820307b9005600582df002a4782008c0030092002c0318e5b05be0d2c12d84e1254a004414283651d42228c649406385be0d34956824680b31b8c13340539222273c03f898680934084001401185be182c00881190f8100be31a891a805b44ec3114015843e0d32001c02f0a22012401786ad002a000c024802f005a014c17e8e4480a737fc0e9860b00a6396477640538ba6014a016c003005e005400280490702174c3059075005a0b0417f860300a7145427e8b6c805b001418483911cf90056024802f0d5a0164001804902fe00bc1788dff25022854031920121b2005408e830309c2029c2028e0b1bb232c41178336802b05fc6ff8a1500a62f440028507204a1054274860b1e8a13840538d43084e37ac6ec8d591c3e299c0e480e7079a386400a8067005a13f47a640679cea065421b8a7280cb39647bc40638c16000c017804902fe01646ff8a152502141c81282f100c6047427080a71b66109c71980650c020bfc32a8e0b1bb2088c19b406580060c14024817f005e37fc50a860b00b24a04031811d09c2029c6ac841509d205bc70f8e331bd6168470c83ff0dea19fc03284fd1aee06840a74065865a36cc08e860b1f3a19540c181451a0a09d44b8406382fe37fc50a8507204a1054274816f06160c247a282e10f8a345427080a700a637646f58db300f207240318e1f085a13fc0ca40639a8600e46ac80e705e2005470c83cd06d618ec335810e802b0db400a83fe80b30124017860b1b9d01562e880b6809300bc288804900b20154001802f0a0e45dc0028063014e019c66c806b0176019408d80c7181e302457985a717b1031e2c488f480cb019c001802f0a0e012402c9177000a018c053805519b2019205dc9ad13f2278c4ee85a71401019e02480590b2e000c017850722ee001403180a700aa336424b406593ae0192031c11d072a0e0c0a3802a80b3000c017860b0b6e429a02ac003005e141c8f08049805e1444024802f0006015402c8507204a17242e240598b9e012202ac003005e141c82d92550092173c00180670a5a00bc283905b0c16165c00283bf072e38cc23e8603005207d42338eaf06120cb408184e1014e37ac2b4875f0e1a122c13988c7049e1dba024c003005e0014024805900c602ec288805503a901965d68bf517fe390c5e740558a0e05bc178811d24be11c430f805521220e541c183f502923ee40ef90d911ea119439386d300ca0a2c2bb8b2715de3f9c52a406580ca0d140638a1915e2093c7c140c785b6082c52a8187181502ee02481ec80cb375c6948c83018e044a031c049108501660248003005e141c812814b00b216cc288926f00c623ec2be890080c749bc219806507a2019487283c322aa18dc606806317b101961e18ae517f62eb45ff8bcf00c711a42604049805e012403185c70b2e144456780bb014e147c3af8729019e01940ba833309c6413c4234065959e165c28f875f0e5218d403240cf814e2b3c18840bb800600bc03185c70a222b3c2cb8049000a497c25f90910a3e3ee43af81df0e52152c1e440638092000c0178005142a14445678063014e18cc22a40a9a1be0d92032cacf10a6239487081f880c72b3c92f84bf2122147c7dc875f0e52436c2294049800601640178507204a16cc288814b081218cc65e8635159e165c5e68ae317562fe45fe846903f900be02480030c1600bc0bf850d1882414479e8424805f02ec2e480030152012403281230176033c0178062823727745da85891775018e09190e500c612d40958438819f1a0409a40bb8006012405480650246001408f80bb142a27fc0a840bb823602ec2de82cb019e06dc5c88abb171e14c45c941b791c623d4095c64911fd033e16585bd158e2ed45db8531177102ee08d80cf02562e4455d8b8116fe2e4c5c680ba825712d4471812b0c924552095cac717762edc2558bb8823f001408e850b0f72113a032c5cf0092000c05485b71eea01942e381b6823726b44da89dd13d227e409589fc80cb1064132806481530124001811b047a02a45168a39148a295c8528b5a815302a411e80030236012421285c90ad6047c067428b8e56301a08fc8ff023e2e4455d8b8116fe2e3c5c690e10c2a0b6c2358eb4823f23fc12788e307fa047c5768c05176a0b6c293861508d63b8208fc81110f102a602480030296496400180490296240400280490006046c11e814b0152182c1df919f051638cc93682b9023e18dc5c58be317fe0ff41278ddb0bb240546f2428b9c6649641a38c0f172a2cac1458bec868f10cc21c863717162ffc145c3fd049e37a2054c56d0ad6496421984390ae2303c5dd8c0d01522e5211ec5c70006046c024823d0b9e06da11ec00521aa0e1432890d6836f15b450a88a1087212d416d90e508d623ec30a87e6823704742858059036e0dea024c0030092046c0bf89968237) (ReplayFast.packedGroup 6 0xb407e814f00d6062449382cb14fa485c10d8113020901ae017802d03ce053c53e92170436043c07e806b129a245c10581e31b3501ae016802f02fe01ac0ac8b2d09a62de2035c17f03ce12fc0a78a7d005a043c30392030cca04242ff839706ee09ec7658bbd000e06bc0d581e30bca01ac5064159805a053c53e802f02fe079c087861917961d940f186c50c6a1a7c37f8b3923f2056412541e7822600b401790f482ff053c0bf8189124e29f4016802f242e044c31a89d50596086c082c619020905fe0bf814f14fa00b40178ac3021e188c3af86c103c21d9407e41e18c6a28ca0bfd0d5021e053c53e802d005e2b0c31187630e72044c4c7821f150504263328f98805f0424016802f029e186489f866506ee2af2084c109005e053c53e92170436044c087861902fe0b2c0c489270342041448341a1821606820bfc109005e053c53e810f02fd068683d8f910c4505fe0bf875f0c4617bc3069045125d05fe360870d0ace121c483871d1229042608990a1005f053c2e3802d029e29f490b821b005e042408981f5022621c4814810f0c22188c0bf8762821329f4089810f0c32133c542892514f6264c548866504163e640c48cef00fe282a017d0d50c22053c53e92170436043c0d086230ebe1b04386926702123fe4087802f059606248458792805f060c30886230ebe1b04933802e821319947cc90c703121e0c08441a1829e29f4016810f09a2133c26281a1178624fc5af89bf24ce05fc36241a194fa480c33285211f3206241bb89e11476177c5e4414f805a044c0878633029e2b145308931021617b473f86230ebe1b0438681a0829f00b430c814f21c9077629391d282eb1704618414f8c664354016811324f638a430c9267021618d436286c713e22e245fe86af0d0a1c4c2d8814f149a01fc0f18fb704fa052412791571641053e30385c10c62051e288850e821324643b2890a805b0e4c08981dd005903ce1a08368805b1864089802d01e6062484586a324ea0b2c680810586821ffa079c02d0b824a94319863516c63fa42e086070c6212645f08b89021e03cc2cd83fd0756387a079d0d517f900b608981dd01e60adc089810f005a041431a810914fa0b3c0a38175029e288c2658377147505d61bb8e24829f078c3b286c50d3e1abc8f3827f041649dc03f8b84828f0ddc0a341098c6618d48d7927b021229345c4876503c601fc32586c4821318cc0ba4105805a03cc66082cf0c6a26fc1bb84cb13c100b601681050c6a284a082c02d029e0424087861105aa188c3af86c10c6a18cc88a891b0f66288c52681e703c2041453e8203149100b60a7810901e60adc08781e3030618d48d78ab7125629f403f822f005a09fa0c1c6110ece1d920a7c461021e330453e8cc70c461d7c07982cf0b72042416a863513da0ddc4f085c713de149c3a8846d254a2792084c10901e618d4089810f14ba29c4308862322e61d8c53e82cf0e720ddc5488621150d042608981f481e703cc31a8853021e34040fe8a7d029e18d40848b5f155a43545b085270bbd04260a78d01021e07f453e863502122adc5c287650b8e1b145c3817f8e724692084c1090996053c68081e3021e07f453e86350c0e05fc712892b08de01fc2e3865515c21f1c2888ad507fa338c6ca86450fbd05fe0f18a7d0eca1b1434f86af0dfe05fc93b89510b8e092c4ad851107be45fc4a9417f94fa181c03f827d02b2092c1058bc90b8e2fdc1278b1d0306455a0acc3df1a1d053e089810903fa29f4680810f029e05640a381f90c6a2974492817f0dfa1c942e3821e82ff01fc0bf88710a222a2c1fe841c821307f453e8d010226043c111823d0c6a246c50987b31446292411782d50c461d7c36081051d86445408481e1040508f631a8a0a844707f453e8d01021e088c0f18635045e1f5c311875f0d561b043b29143156e24ac55082d300fe2dc41a5422f8c1a184456f4223822607f453e8d01021e18d452e892514f62a4430886230ebe1d8c373873902fe087e8d2887082ff05fc79b420384161d7436587630e72158c31083b11ea507f668081130c6a18cc93d91af16c62e2454a8a4d00fe1d9416a81e30d8a3a6c35786ff179a09f4288824d17c210741fd83fd1eae229a0fcca0709a6282a0fac635132507766e4833303ab0cd442e41d38b820a6a0e4c365036f06ac5ba41a1a0a60bd47c78ac4830f3fa466541838a223c7a0bfc4451a1d05d654a84d314ed056653d84d314d1053e53a84d31521051e0a384d322f1052e31a8633235e0cc454a413788f604da0a3ca87099629c209bcf6b0c0504d67ca834c825748a45b7826c824718cc5a0411fa1aa005a08ed01f0695046e8ad834a82271864001410fa1aa165a001c7690005033e25b9150818f3b6c23e40bb8a0a3d82035cf711fae1a9c320406380c6180a033c0b50ba9018e0ee8a62809304dc195404399f226043c4403d815a1462008cf070655002e47183fd1175000e00187a300060b7c01e87e10022002c12b917d1daa4522005c00b007a000c16f860b0562005a005c003007a0b7c305800b06960d340e681591dd900f6008851100061e8c01e800300220b7c28b8247069900f602480030016077c8ff832d05be3f2412f824d0022182c002834d0a2e05243d681671c5a12b430185c91e56148425f84d5007a))) (q (q (ReplayFast.packedGroup 6 0x47e09586190006171c63b81530c6a291c8e18b8312ae2c6c08f91e4825718640018fe521120d243048125103a306208fcc5b023d049e30c812180063fda08fc07f1e75045e8ad8ed6818f031c402410f8816004a066c8e90992234a063c25f167a0d3a060cc1f1842089460840bfa56a0dfa042caf5098a36e2021c03d0ef900be17289c1069900b60608084801f400401b400d805a044c86a800f005e0034296839718624adc00b862f070a14b43038ee31c7a03d4645861f05d630748748590801b003c1c9800d21aa010c04cc2c305961752021c00d0b8200bc303829b1cc60d92006c02f001e43540168113008647ec00b92030cca485c00691d10bfe406c1af832b024e1dfa021c02f02de003c087861906c24524196809909c2029c021819e81334354017810f0a220ddc040c2e3002e15a43af873f0c6a18cc0b28b208087199490b91d11bf637646d9901b0ed63412017c00f072600bc30c80a70a22143c82d82e2805f003c86a802d0226043c3038619005e14b495b9069008638cc02780c709c2454c60e402f801e43540168113021e00bc30c91fb0baa4a241b3832d00c718cc31a927b21ca068454a402fa406199490b85cd0bfe474454c400da406485c8e8800c801f00b430c800f097e00bc8c191690a163f1408b8036805f00b400790d50c3202048c1802f23f6018c1648f990131018e8fd852d0c0e010c031402f805e170414d869506c900be30c802d21aa003c8c184bf022600ba040ca7d005a003c25f8619230645a4237838b244600de1cf838b23e100be8b4802f017e11bc02c862f0aa60e2c1cf92231db500be17291cb0101003e86a802d005e0334157800f255e33a42ea8017017d003e86a802f055e003c1658a9f0ba9003e01690d5019a00bc15780170c0e044c08780370baa0b4429681bf01a6391419685690ebe047c01e800f22a6486c0c7411f8e1a18642889099020616c201bc0170c0e29f490b82cf23a200dc901835f20361a6c2ff877f06550426285835f0326065c08b865c819b00bc86a802d021203342e082c905863e6414c8099232e09b47cf8e568133170414c852d0c0e0e7c1c580992452406424a8630819b0424296802f21aa00b43038043241e013c4d7802f021200b486a8f0f0c0e14b4021920f0226043c30c80cc821300bc86a91fb005e00b42dc82cf24060ab42ff832b03623b2a07bd089065604d428880f6819b139c063c1251bd636cc6828d4304ea39aa062c1a9065100de15785d523a20034901402f806e03bc01740bf8a5a018e4d78e33009d00de016802f0a5a435430380370b820a5414d8f99008e018c1c58e3d165e420401e409984b62aba031d197074604ac1b990ee806f00b4017852d21aa181c0218e33009e26bc1b08607005a4354017852d008618641968e3309ce0d9414e8633006d013e173863c80870b947f2908916d2240c90680f7065500be017804319d2010c01792af0a1643540168607002e17543188e33056a0e2c1cf8e3d0c0e0e7c2a6806280874354016804f21aa043c02185d5015e0ad4159809900e6001c3c9825081030b94844811d1f2a058c04084e51f45020628182e500220162021c02d005e435430c85cd0b72181c0358e33254a0d9414e8e531c8e11bc06b92950102010a02cc46f1f8a29ac02c40818932416a035cf892111016689b9223024100be017810f0c32139c793845d085e3882017d0d5005a00bc027c5c1052a0a6c02780be805f00bc0168f6300b100be86a802d005e01ac2e08081052902fe2e080819faa04aa035c02d21aa00bc02cc113024a186427390d5021e0c8c6fd8d4320d209ac9088e6a806f044c092810f0a8233e473580011a3e34ac69a8037038e0a7c05f82bf0d6e1ad4348865703de02040d081e0805f00bc2e0829b009f3f9412d85c103360b943038481026a011c063402fa1123f94172890306563e9423b914b00b100b60168113005e36f4850402f822600b4198802e805b013c8d7802d20aa43540278607005a16e485383ab242e044c00b826b0c6a29745708ab7134a2b5450990411541013e016804f00d64154660406b809e00b403592af198101ae0278cc100d60b54062802d21aa005c027861114fa18d466189d513de272c4be89b113da11ac23c40c5809e00b4283905b1981013e062804f019a0e4c07ec633030d0336016804f018a01ac0878ce9030603f2027c63321aa03140668109009e170403582d5021e186461890e50c22133c5fe8be117f211ac25241098c66033408786110c461d7c38680c50c3218d487290c717c104160c7828306c903360278e310059013e319810521aa0334062806b021e05ac0c181e30c6a229c0278be116420ff41278e33212e3672082c0c500d6043c08281830c6614445cd4105818a03f6319816a819b047c01640c5805a4abc01690550c0e00b430c811321aa16e4853801714fa01ac08780c5019a03f40f183411b5503f630c8bcb1fda2ef2066c6110c46060c3af86351466292452080fd1435031690b90d514fa086c035810f019a078c31a80c51b3503f6235918080d7044c3d4802d255e044c30c806b150a19941bb909e80d7043c089802d0b72181c85386110c461d7c386863514fd00b601681131b9201ac016811303a901ae0168331022600be1998828805b00b401784a1005e) (ReplayFast.packedGroup 6 0x181c2e08fd516e626bc1878fc70542391202dca6d06060514296860707120e6410d839d22823b8c59b879900b60c1410a81b901fe2d148448af7115a042c71d893a860b14b41c48399073a45049328798860702c450f89bb0b922d3c1818b51000a29b40f18aa90eca1b14357918d049a189c1968e870572173c5a682fd15ee0d2c7cd8cd08607172479240b19faa02c45b942ffa25a003217ec1e325750bae0898b5085c307ec0f9802a85bf09141158dd285b700141a0422d9b9a08b412282331b7508b6646822d18f10a8615a92950cee0c6c6684221854208847e742c1838a13d4110878c857f28d48948a80856303ec09342ad809a011c91442a7802e09a214fcbe915b6082c4f4429da006077c0a886a303121114126807d23661be420f429986b60f12146c1eb0a4a052436b83168517216c12788a0806300c47cb425984b20a62144d2750f250a161f083d3193d09fe1e583d684f7209c416882b106220dc6a5883e84eb182c745427387320032136c63910b5096e12d804e84cb440c480407380e60f5a0b8c1711abe05c466a8d0a83fb07f41b142519faa00ac0fd8c228497403c7fa42478a0a2292120d1830dde139c0928d3e847b425c8b0423b826208541e0860721da105c60e41a985d206a211ac3351071024e53e8b73009a4992022c0450125088e2388222845f183c3068bc884471824026913c843f013401542198aa6013423f40c5818a0d8a0fac2191c5e4a520f0c1e103e9086e1c4839d1c79080e0e591d083fb3c841b041f998e24af46d441e5932244c40f28a0883eb34641208c4283c308d411d8c46818b03140f041ad835a209c0f4884483df0094173832483cf13541ca8fac83c343dc8bd41d58aea0a320e4c3e50eb1055e0f58156838f2dd414b416982d2300490c8b76836f40640f841ad83d646b2044c089062d06a623d8704833f12e46d1856e830f0e1c742416b8a1a170c2e585fb030602446a2819301e205ac1b241838fc2076c4ed416da0da198c66f416b835e0abc349816d09fe10f2074c4e701d1059601490ce82c7080404041598d4605ac0c44157835a4132087c01d021d054e0408145865a3912095c5770b5104160ec8d1481d7140c8f740cb8a06476a052c32f23a9025601387dc80930ba4024404f8a72013a019c53b006502260f58f8a810300342c280950112049c04080a50256032c2858f75051e03ac0de90e681d700342c28095024e020404480a51daa04aa065c127010200342c280950112029409582c9055e18640a284630b9e103c186816f13b63b248be81af036213840538e131c4235646bb8d8d1c3e032c02880eb087e3bd46698cb11bd61a9c08241458a2a395a095c5cf055e161430c800305a2171480b8017037e034c7ba812b02a6065c617818f0efe18b417480ff0cee0caa095cf750a22429c084c4e1014e30b2052c127010202240068585012a18648fd80a51d9216dc7ba82c9055e0c340b789db22fa06bc0d884e1014e35646bb8d8d01d63bd46588f110d4e063a052c127010202248fd8619001a0abc2c2809505a2405c0df80e101a60364722812b028a02940ab8f751c6a0422052c197031e1dfc31680a50f3645ac19541578006054e86983a8828b3f941729089033604742d280110afe0cac7ba84bb07f20e82095c127001a161404a808901020abc16880d901a603840df86190a22141c2af90990326056c3cd812b0c1245ac660849d0c8245a40a2412b8006486a040c00d0b0a0254093914906ca06f43be808900aa02dc15a808105263afc07940818b0a17147ba80810a2245dc85385fb0f6d047e30c8003068103ce3c98cc0811300342c280950b9a03cc7d881bd011103ce0068585012a03cc2e38755061a05bc30c8e331c56145c10681af03623dd405384e11ab246746bb8e131bd603ac1538f0281e718640018b97001a161404a85c70b92054c07985850256047a0a9c5c7001a161404a80170b9a09a430c800302a603ce30c800302ae03cc765412b802e04ac00b81e90a89054e20786352386291c5c18bdb17e2316c81f40f395fe06fc079412b829e0c4c31a91ab13dd047e30c80030b0a07d4850823d0c6a054c5484095812a047c66040f78fd23f9417290891f3e095c3ca8ed50392175414d862b0cee03da08fc163012a047c095818302b207a40b2412b812a04aa0c1c7e91fca0b948448f9f1daa095c3be879503920d942ea80d7053618ac33b879282c7025466080950256060c0ac81e90c6618d48d78f411ff6058a0acc09502b1060e08f80950256186400187c3235e1ea47a088a682ff13440d04095823e1a8c0c4816b0b8e345400d809501a23ec20b5c257036e3ec208fc6190006047c093816b02fe1ea466081e90c6618d45268b2105ae46ac0b1417f801a049c30c80031fca42241a48dc7183d05ae30c80030b8e17240b5817f03ea0c4c0f5863513620b5c0cf417f8b8e172430c800302fe07a431a8183033e17cc2fa82d7160a2c7c0c39199162d067e8d5835d17ed061e28885c90b8e2c44307811508bd060e50d8d7d149105fe438823d03ca0f6431a824f14c905ae2e482e521123e7c0cd811d02ce144439041658c6618d41be8b2082c7229c1ae85cf17f1056630c80030f51054e87087270e1216a20a7c2d505ae266a08fc00d024e047c095c00d08a5)) (q (ReplayFast.packedGroup 6 0x21b420a827706d621d40a2812701023f9406081df049a0f64438436b905221b4857837310b909de436827706d603d213bc86d0a961c9c3848375105242bc42e85a904ed0dae1b5827686eb105443a8145024e0204100814f0f510dce1b6827784ee21ba1b6c12b1fbe42d21b5c5230a861c9c384836b10be0db43f48fe50ff621c21b5c34306e6053c7228873067a0daa1b9c70906db2174095882886d718cc43a400b801623fa1b4c04d0aa5089e1138c3686a7339c6778225187904d6172813486a3149c3fe43499d463bf486b42ed91764a1441240319be237d4699803119210a1e47d89e30766272212bcdf31ba6354c6c38e0f0e9232aa0e6c1cd1ced0766502898912de07ac4d341ad8a0a16ec0ec85c7035a100c32982870c6106b60ec850505da095c2e68fbc81eb06b407a42578b8e16ec12b80170a0a1d82176c16106a60bb214ac38715610a1e2fd835083b30a1c27f8257050e101c73b81d906990a1e2dd85050c6216ec28285f905da0a1c14a90b6850f17e428282ed050e0a5622c877c850f17e43ed82570a0a16ec78b875a84af16ec282836919b60b2c12b829b052a02343be425786d216ec282863119b60dac12b828706910dae2fd834a86d316ec28284ff0c6217ec1a643679bce0d4207cd26b178a03e216fc62710850a163778d7e83ef07dc1428e0d07b63282163c257069d087643981d5843a3fdc0ea85bb0b921f4c2f48e8708b217a4430886f10ba20a49348f7d0416160c1bb8dc31906219c1e583b305bd07560ea821da15e440443a41d58b76172416582cf06ee219c72283411d0e07547bb886d071e137a0eac85d10de18542a081d5058e087441481ad040244620eac7d310c206b40ea43179f36198213bc86b0c6e08ee2e48872846f18dc4354215809a0e9426d8c7483c330c4330804d1ea1071e1f48660829f0b2c2de85cd0b8e3ec40d58317038d03d642a886d03c620ea06cc14f05e9015e8568002807f3fb4312838f001a49bc30380d9072e14b409882b5070a08ec23b80d9026230c41cb86070a5a18941c7800d056a0e1411d860104ee085423d90d500ae240c3178393007e0eac001917d01ea03845d1834b047a0dec377890111fe22ec88188e307fa34f207ac0ad08f608dc7e98ed301ea0d040cb86ef03c108de5d1823d06820784377801706f507860f08d1b1a5a08dc624423b9dc6424a09bc3ef0f25036686a803f01b210843c940d9a1aa47ea02bc625071e003486a803f1faa4adc2e0852d11f6120402b80d923f60a5206cc07d049a0a0c3c98a011406273c8b287450e02107c22689f280af4adc29690d507ce074a01fc0d907ea0fcc02b803f21aa189415e80af026e0d0411d85d4826f189400140d981b20af202bc397026d00fe02b803f026f19947274057826e00fc7278edb015e015c098838f070a30740e781cd0c0e483486b85d4826f0fac1fa86070a9e04da130c1af04c200aa1b1c1670e7600640138ed686bb12bc272435b83d620021abc1ab00a90d562b2890081b3036406b836686933ef485b43479e723a9a0b5c16b068b06fc0de8054867f0e44015433786ee137a19ac34103f90cce6908c4d044a34a2193c50d0c0e172a192c5490e261232191c201183508361068e2a862f368c2e681051a2a38cc19581b1039a3ec45ba81888303005c7d8818122710c4e288816683070b940c14311982a18c2168c31306220b42189c4db118e136446984bf1cde189c38a86c9067e42bc0a88871107e221c3b28856862306ac2f2836485a3116c76542618bfa17fc080423d893a486a110c46d2331047600d8f6c803f489c00f40cf802e03062e38fe505ca173c08e80c106720c440bc40c1819e33ec11e80fb019e1fa40a282010102030460f8f3c818308f40a287e9040202040678f3d047a03ec7f282e50b9e047413087e921120c346138c2106260aa416886df0d2e3f3c11080c1259a3092168c0fb184e0d0c1868356847b173c3f490af047a182c3038a15040209b460f423d9fca16940678630830b038421e40cf8c5a1fa4067855f00d5033e84487e9062e061492980cf0c5a0fb411e40cfa1120c5c0c083651fca09843f482d10c5e18b41f690151eea0e842e7908903020d9406c862d05ca42bc08e80cf13f50c5e3f4862d00d50c4e80b8f30862314bc19c8f6f08021dda187c38900190c262858422860b14b432f9140860718142e081b904971ebc33041b98616170402e91fb015e0acc1b282971cc6391a02ec30b0ba9016e02d800514d9016e02d8aa9215e092a02dc1b916920c145a785b900ba287c1818af7061a051402d8b4b0b8e173493490eb13762d341058527049e0bf490485df048a31ca182c05d143e051402d83051695017602e824b968e2d4202ec30300ba171c49e8b4e80bb06e45a4805d05960c3a02ec2d90b82181c1b281ab0a3238c412384f300ba092a181c1b91692016c1818309143e0c2c18783650baa2cec944430f80b60f9a185cd250f850c2602d8b4b028a0c0c5a78305937606ce2be82b9041606cc3b243038fe606e45a485b905d7086c16785c722b23b2a10dc5c70bd20d948ab85cd16a906e62a0806880b701a4181805b23760baa02dca6d060614b430385cf00b606e410d82e506aa15bc4818fe48437287c2e78b4d0b922d3c0a28af713760ae417e41b98606) (q (ReplayFast.packedGroup 6 0xd4e0b28c7485fb38646e88233195108fe11f82fd109a40d4429423f918e40d4474422786a6089c61a823319c1089e11f8226872306ac95843679102239c47581b310a50c963a188968613389c3e2834a85ef154410042df83d20bdc36286c70e5a0c92158c2930b890456904827e81d710c422e40cd931a21c2051c0cd014645a41c987b0819b033409380eb0b2e015c84f81450086045416b906703d21fba021d0891fca06bc02140eb8146186409783930f6212fc7e682b101d603c408180cd0b2e41f40a287310d92015c343909f02ba3bbc08a42b18c32028c1c6812e85573bbc44b427b8f26044a0bcd00b02f22cc20e0c5d506ca02bc59d81c0848f05741b34237846e1392052c247022642b4052889b112e18dc2e4889e814b09ec44c8577043a07a47f187310d920294857887684f713c44508391113e17242e390af113642b4089889d10ee0874293827b0c4a0e3c3328893111e1e0c8e0889484f742bc43b889b036a07242c185df1091091e27888a08437148c05281e90aee415a0dacea9036a171c45841b59d5201a40da884b03933eec2f041b59d72172445785270c4e0cb42dc81130b3609bc002821d0ffa223410d898b22ad06b631b88c082270aac88f82ab048e044c0d68c691bc6072441a41ad855606d418b81ad039220d4312882f061220cc13d831710761d6439787130a22164a0e4c4a3056206d415581ad10620c5c41d85c7039220fc7218832856306d41558247035a20c4089831710760ac441a85c7107e07244198c691cde2dac38888370e5a141c80192b301e9072641a831710763a740e4883885630aac0da831710761894417857504f5091e18b8113043a091c419848f0e2a1b241588843028a3694777863303be03d4416815910810ac688382471066123c38a86c90226087482983c0848f091c41a88390c6a378c4214247848e0cb40d68113043a0b7c421860f0562020431181df0f090b7e0d6883110720c5c41d863710823a740e4c82f039209ee2e4883c848f091c30c82de848f091c42181451a7618cc1808840848f05141238843035a044c13d8125077e3a1c302849b107218dc89c8840877f044c09283170eae203c418882701ea177403f849d19c909ee089821d062e09ec07a82fb0d8a1cf44138317107620e431b88411e520f0c416427b848e210c089821d04f620cc81b82d5078109ee28592b30369091e18b81ad022618cc4208081040243747fe86810ead06b608983bf1a02210c0d68827215e091c7f9882b106e20cc6348e4502260874196911f207106b641c8d0110860f14416860504de0efc13d85cd035a171c1d88e82878b044c10e8317107607ac680884305ae20e431b884122121d041e1d0470b8e20fa1e0d0af10550efe28688390c6a18dc42191b51081044e856811310850c5e41c8637055621042e3883f077e20e418b81e1106a1894417883306ee0b3c7eb84591062468c2888836877f0aac41c831709ae20d431b81e0862f3a1c155427b8c6e21020f0c1e1108108862348e6f0a4e1c4c8e641e1894608840f0883c844342bc2dc831683c307842aa86650f0607841c785c70f8e16e4857926903c219941c784a3077217340e190eb1d9606ac7d8827a83c3128c26f90af0946078441e8005073208742e385b9215e18141df899d1356149c11092a313450efe16a85c70b7220bc302883f0a4e129c9518836865f33048578a02847708ec20641b3865e06ca12cc5b704b107262ba81c8877b2b3c1e143b19e3e1cea1bdc601096d0c16289815d058e276a0f0c5b9060a0dec1c581e0875b0cf4314418d82a2027c7dd85e107e23a1c1a0415f80320b2c7d8815f031a33da0bfc17f1181071e0f081c71d0d0c1653e8389060908361068f74875707ac16b87d087530cbc17e40c98b9e0b9406491330a2200ba1c8c637112d09461c48250801300248578b2286ff163c0f48e1501490df60a7820086f70c14618437386e6259c4b043738aea15ec4b1431f993a01a211bc4d509b608dc46b8277063e0dcc47f82530b923fcc47d83798a4e0dd21b9c5c704ed0c7e13b823709b60c7c2e388fe863f136c11b8373072609b447a885b063e209426a88d70b3614941c682ed06ea03ac2a4918902921cbc15b86851f6a0d921bac8bb0442238a18fc2770d0208dc26d8277072623d41b984d511ae216c285860903763f7445088ff06ea0c7c47143758a1618247b0895d11750dce26d8002863f0874450852508e2150442d828b04da0a3489785010e82133213bc23709b6495212bc14505f508de31a8236847706b420942378c6623ac2e382370726239211bc14509aa233c30784bf0b2e188c3af872911d2049c82681df1ede45c410ec21d03ab075411d886c83ab21ac6b1823710e6172443785c703aa3a7443082570b0620a212bc23710e6171c0ea8de30b720e2c43885c910de149c431886b10ce088443480cb240a145474e8861076611241e58e870b9a385c2f283f71da63f6c12b41ef8c4e47443e29269063e319c2d9901c83ab2194438886b03aa218c11d886d0b9221bc29381ef10d2468c11088610c4a219a0f7ce870f06199428884de818b03140f791d084771504414823b10de15dc1b9423b9052150410e886304ee162411d421d90d618dc10e4373846e21cc0ea827710c50dae060812684ef) (ReplayFast.packedGroup 6 0x7b447f817903be0114145816a808b07b40018017050a0114773836482d707b447f88ed04fa1aa439985a30c6e149c0b5890082f3000c10e885b03da23fc0bc8017051605ec7568c4111e905ee0f688ff02f223b400188bb02f605f420885070c6e240482d88f504da43e20bec1ed11fe005c052885b11da000c10e801d21a6103c283919b029218dc044890120b623d20bdc1ed11fe05e400b828b000605ec6718cf104da0a9c135921704ca271c67f417b83da23fc0bc8017051605f40bd8d9c82fb005c153826b015e457a0bcc85b03da000c3778125050a05f40bc809b1e1e00742068d1d04e234c20bcc003024a1bbc0bc842d08560c44888826c82fb000c377885b043a05ec79d825682f7216c0018171043905e600181250dde216c10e8d1d02e3078c421416b8b9223ea09ec57721e504ee1c791828217144405340f190b60a2c8d8900281434a24581407b887640cc0cb80f1047900ee01d86350f1d01e67f290890672494c0bc817d06c901de1b8823a80eb181c84480c1030216e41658fb1034e3b3c2f4403b80ea1e7c02b8e870f1600ec03b878709323d2a03bc07b00ee1eac743407580ee01d402b878f027a1f2c08587d501421b6c34280790f423edc01d92a50fd501e602b87cb02161f5405086d90e7a1bfc357807500f204ec40187b51f561eec404816b0b8e1f8c20d880c8277015c303813a8217015c33d85110fda042c3d0815d0fb614541a7877d167616b491a410b8f9601dc03a803b254a1fac0858e8f1f6d04f609e815780ae087209ec057007618148538775027a140c7a5413d80ee01d40ab817b027a1a0a0abc10b0f0d04f638786c31d0e12fc0a2905305ea17d424490af0f9904ee01d90a6827318d4076c1270a8209bc0768057028a087407d81eb07c61d7c09781390b8e028c28b8e2b103504e631980570c3208041aa8fe923920202076c6350a8209bc02b91c3043a18cc0a2813901da0dac2e788971afa2fe2076c63302de049c09c832f0c6a015c10e854104de470c0a280fb07c61d7c0978bfd014614940ab84a30462225c076806a8273049c31a8057043a150413791c3028a03ec1f1875f025e08040a985c70146145c2dd85cd144d04be07d81450c46473c2f5905680b312fc02c812e8253087477780a482330aac10e40c39bc60256032800f05b63912018c0311bf101960078e9d0241011e782829a804300a42db853d04ba04f2007c00f0c1200dc2378e59009a015c102400f808e13541c680370186003c2378609012a1fdc08c87b90706008431780648233003c04a803701861fdc7b78047071a11bc30483b50a16079c80c8fe50232144c8438129192d04660078095006e030c3fb80471ede0ed40f381d7065618240078047018611bc04a80370fee3dbc1da81e720321a8c7f2850b0d3a333425d838d09aa118c5394095808e13542378f2b0276030c3048ff10d320e5401540478232030c23786090cee04642aa8037075a05143049263027202041d28047031211742c38169012a375c6d88df90582340a08ccff3006e030c0078609086a1fda01bc119027600da08cc0c30fee00fc379849905b1019629f8065003606da061c11905d20b9c0c58ebb02e200ac01b838706de0e0c84583ad05ba051425181651f62020422e81d302d2161c18e831b195e38747088e171b16355c6eb80c300f6110c3bd41d3828a117418f417182e211bc0c582e705d200ac1b784bd063a0c8410c82dd03a60e0c22e8225028a084c0b280711a220824417421382e211bc0c582e705d200ac1b784bd063a0c8410c82dd03a60e0c22e8225028a059495e8209042620ba112c2e9006d0866174803705ce003c17282c505ba062c10241d388de142414a41718c1212640c584d509ae046424e819705ce0ba4172800f250605c431882e705ba412a0b8d229058a170c075815302e1062e08c82e905ce0b94007839b009601341ca8047055a062c162862f09ae03ac0cb8153250605c60b48171060d046617382e5001e046402680471a2a3b24149418b88de29ac31782ac8233391416e83ad02320b9c174802b1fe6051418d835f1ca20594040818b0b7a1e4c937418b85ce0b9416e800f08de18247ba88a925123aaa08cc2e905ce3ffa007c119001e0e542e78f428233003c026800f008e046209ec40b0b5d046600781190b6e096414d818b028a11bc1ca8041093206d425e813d063a1a4c104418b8c1243ea007c11905ce0ba40c5802b07060e1c00783ad0b9e051403891d10ae6025413d418b82320b9c1748057006e081208cc7f700ae046416483c2823314bc29e85b70b5622a204ac08105964af40b4845d1b6232bc6eb82250225009e013813b24ae0ba40128a930655009e01384d500ae0492013c027012a062c93f84b3023204ec174860924ae11ec284805925a20caa04ac0190276009c77f860702760ba404a8125103e0e6437990fc812b11ec17481d3232602520e9c33b1e2503861bd803f0b72171c1bb83c501c203540e9821901b6172430392030bfa04dc089421980ae01347518fa1006e0e8a0e9c60703a60b640f992a10a9e08641728d14878b11cc7eb437b8b9a145c58041cb85e6087201fc03f072e0e1471e86070aa2153c10c860303960dea1e1c5d122f90f060de8364877f0efc2bb857d11e50efe477858911f1))))) (q (q (q (ReplayFast.packedGroup 6 0x29207fc52d070a008c03c812f028a003c3af86c103be3a9c3038ee3034603fc84480a4825f1da410e40e1a26600ba03cc1fb073a003202cd08900f202d2007c6350c6603ec0a280590ad2296c2b28fe9001e22cc526803f02722fca05fc14502c5016631a80fb028a171c2e48059014608bc31140598a2e38ac0708189029e17240c484f10c6a015c10e82d70a2202fc07d8619028a058c5ce82f30d8e1c4c0c58509071a01643eb812f0c1a2fba0c5c057043a1864460846b1ce61d0c40c848883130b941a68f9f03121724797819b06263d8a0c4c2e503b6030431980fb0c3205142b485d506aa296c00780c883033b4c0a8417da2ae144400b91750a2e059c8918362807700ec7aa417b807618fa0bcc03b0c8505c601d866682d700ec774415f89ca003c273415583d2051416f85f30bea42ec2a4413d83c63a5209ac7a322c60d2a062c13501660f3c04880570a823a1c10081e502aa04f406281ab1fd60d941e785e51b5a36c495e83d518e103160488ecb012202bc16780f1018905562e48090818b031428c4135812204d416585cd1a7203c209ec58f0aea279a09ac0b3079e178404840f18b763efa062c0b31bc615041e783a08123024447040b3812223842e380910166031403480f1000504b682482388257024405980c500d203c45f385c911f604d42f4845b1d96015c54689e9028a07a409e87270e621c24364812b1d4e04b456d413b83560d9209ac2b715fe23ec02b8a8d13d205140f48577027a1cc435086c904923a9c14f812d9f3e2c62078c0570c4e189474e832d215e172446f821d025a04d45cf8ba1157e03c44e9413588d2237446d887f1a1a20da096cac9177e277c5e080f185aa07a43a640c5818a04b42e380f0825b19940968ecb0782015c15b80ed0b8e000c8578e87014a0c5c168887f043a0ea4428412d8d1a3a7400140ed8cca0ddc0e140c58c0e015c53781450b922d5c41785c703922d64510835115f23ca41d89156816702cc5a1407580ea053a059c0c501da19941c785c701e2054c0e6805703be172418083770146080c7d09163028a1edc1a580b3024318d43af86c100ed03c62dc866505b205447ea815f034503b607681270b9a172407882cb029e04d42de8bae81e318d405f40ed828a186409380fb1c563cbc106851701da13845ef8081185a3d9a076c05706f9031631a8be0817f2f6c0768a40816b43740b3409f825a054a04ac38f212d01ae067806a812318dc46c4089867a031203fc0bf081501f666e822b048a376203bc21d1ff6072a030c51515fd0116319858c80470e3c006400b816a05541b2819103264934809834e800723b44eb806111ea008c0f688ff0006087403e826d0016011411b8fcd0206471412b40458a22002e0f688ff00c223d4292804500160dd403b88d680fb07b447f806111ea1494022802304a602541ba88d680ef07b447f806111ea149402288bb0046000c04a837704da41cc42d806111ea07b447f80450046000c10e807d05da06ec28581bf014a0a340c94061808a07b447f8023255e018412985c9012a23ec1bc88d680c323b4412804505da000c10e885b1176008c1c58393073e06d42248d0f0e061ac4030817104f901860f688ff049a3b5c145404591da275c7a380238006087401186ef008a216c03087150d9205c412b406191da000c01186ef11963f8446b851100ed0116476800300461bbc465821d00fe077c12b86c70e263f8446b80610b8601141fd863712020ddc0468459216e01de8c288e280c301dc030885b00ff000c47686371202056404f814f068101de0f680450016000c10e80230dde232c47681df04ae1b1c3898fe10a22235a030c8bb0006008c412826f00fe41a41424023808a07b447f8003043a008c42d8017014a0b5c885890100c2002c283905b11ea09b404480f109de05246da4061a216240401181ed11fe005c14580030a1a38cc7b0905b04da0c8a011c04503da008c1938e310015008e47689d711ea01141fd81ed000608742de82cb00461cbc39887010d920184126906d24c20a5c45d800b03be01f48538247083e029422282f9153a3a9a030c8f500461cbc38987270da601141fd88cb11da07b4001821d00ee002c11c850711ae0c148118061014901de16585bd0122337c0238ef080470b2c0f688ff053a22ec0118cde808b23b40228637120241544768637120201dc1268045119607b447f8003043a2094377812111ea17240a288fb0a4e168c3a086c324ce04a403a888a824323b431b890100ee093402288cb03da23fc001821d1f4e1d0436186fb0e1e095c14e8fe103be22ec16688d680ef0114476807703be1a8c4eb4077808a232c4768003043a01dc09086ef04ae1b1c3898fe111ae170447680030c6e240416580e106ee0a5c1a08ecc824323b431b9055120101de02288f511da07b447f8003043a18dc48085bd0d460b2c0a288a91512073c16b834b014901160f688ff008a09341458fe50241011642d8003043a05c40b5804503da000c47680170dde049468e863700ee2402022c04503da23fc001821d1196077c0bc80170dde0bb412b86c50d8e1cf43898fa70b4623d42f8813b091105e60ef816b8006087405282d703da23fc42d88ed0c6e24042e488fb0a4e168c3a087470d861ac41799213065a0adc1b0404590b6) (ReplayFast.packedGroup 6 0x247a1861900d2051416d801a803b00740088ed506c9007600e8011004e006400480690096186405685d50a2e0f2c0108ff309ba01ca010c05702a600847784027855e0d9200ec0190ef2007200cc01102a20b2c2e68019029e049a00ccec706ca04ec76c4011824e0064008801d81420d92008c61900ae02fc008801d00d20e1c03880e880234824034814501f600241e386190036015c05f804b07ae30a427284a909ce01ac259873b05420e6c0d48e3d0021006e9048c9c8033051402b8163055e1ae400480690096186400c801b004a00a41e380270baa405c28c92cd0e4608a2013c0690b8e0b3c2dd8377082601bc3ad827f09320e9a00cc6b9001201a430c8059041e009c00c801d078e022c2fd85ff015e0b3c1bb84e5022902be15785d50b6a430c7b4408b855e022c80b92cd23a200441eb408b95fe47444e2405981820b9408d4027855e0024034804b0c321cec02c85d50422405c28c80270351016635c82cf06ee01bc272827e8013049c034804b0c3217242e7808b00b21cec00486a50656041485f835d009d0026025805900d2022c2e785c90ba6002202cc5c901923e7c02c80f6801301a485f923b01f6051430c873b033e013c27380af0c120a840998008809f03ec02740af89521392045c5cf0b9203ec2e9804b1f4a397c0d89089033e146425890bf009f4674004c6350011012e02b80d50a2a013c025825300c217344de80f102a5012e025815303be013c18085110252015c2e385c9014618d410e8897045e05143eb404b809e012c2e380570a22028c30c80bb024a13840768c16809f144430c804f024e03ec04585051fe604242e5408b809e012c09480d500ae054c86e8165250631d4304850321f6032a027c127009604a402b80d5028a058c2888619001e1d7c360804f015e3d12027c0570242003a025c057028a022c28a85110252035430c804b1daa0d940df80b70ff20ad40b6917701021edc0b2804d1c79012e02591490096015c06a82010a2a02dc15e85cd056a03ca025cec9011604a4907805700c2051406a81630402141c093922523f6034c73a804f032e056c025921b047a061a057c103015d022e28a80550116035402b81bf028a0d9416481628117141c28a84070b6a174405b914901160612095c13b0a22094c0e041298cf6144430c80571c8a0d0407d80c105ca3d8c01780a30cee18242708c2c8233046493d41218ebe048493d40cd80ae028c06641218e1a046630c86e121ca32fc3d4410ba35e18d431987a924f60cc40bf88b281ff165c02b80d98bda03fa06ac0d90c0e03542a890a681ab035402b80ed01aa186408580d903be015c31a821d118208d46d240ed8c6a036e10e8e7311810366303800d0a0a3cca06ac27308e2013428182d90c0e04ba066c14b00ae04842b440af8c6a046204bc21d11823fec7399036810b01e4020407d803a3a8c1c5838923e901e603a8057031901d603a817280db021429682e50c0e024c03c847e80b70514748404180ae16e40b9809b0b8e181c05780d50082189c743910d065a12fc1f8838f0cca0e5c8898fd7012e3b2c03081af1df20adc318805b0256143c0c7810300da036c2c984eb0e2a033436480d880db01b4052821d047e22f2036d0c70e2a1b2409440418082026c05784e080b7171c076816122ad010602d85b9028a02bc02b838f0b8e17247a48173077a01047e081370136190403687bf00fa165c00681df039a0d2c07f407d91f6278c4d689dd140208844cc406d828a015c036859711f6029c17e855b1902179403e406d814e0d04705405b8136015c06a80af008204dc2e481730b8e0f2c02d882f1b0613740a282fd00da0b6c705406d828a165c47d8a7914522ad42ad855703c601b206ac0af0b9205cc04d85c700ae0f3c1e5910d1b0613741e781450682382c7018597050e165c2c188fa815f015c2dc8fc10136171c303877106ee02bc0568665059e17a407880d51cda48c42888c13214e06fc617418b9ca6162a036c61305aa445436286bf0e721b2c9224041808201b47348fd682e716e402b81371f8227141db85b90b9a02dc16785e901e21db41b241378b72319c2e491d081b723042eb81e113a1026e1cc85b91eea0e7c2e3818b032205f46f1914f1c6614442e48377059e17a406d809b0c0e04bc09b800d02e6273c4da8a01130e39e448841918b724a942dc818b07160e7c3038519036204bc901853304c2127c318418b892a416a097c057227903fe10e87d709e1008e049818b0045024e29680790046181c172808508fa010a042c1f304b5008e011861901fe360c0c8812f028a003c3af86c109e23a9c01182f1010a0c9c04980ff0e1a066c3198a3d146d066e0f18cc0832304bc0a2800f0ebe1b0400681df05e604bc0a2800f0ebe1b0400681df1d4e03fc011870d05a606443198b0d162639c445941918a5a181c2dc83691ee1021607f8023025e003c3af870d0d8205140c8800d03be3a9c04282f30bea121c242419181fe008c30c8d830c3206240ef8a7d032203fc87241918312077c1ce830f001e1d7c386852d0c0e121c2338ee2831303fc0978145001e1d7c3608ea705e20bec31985c90dc903fe097818904e5008e097800f0ebe1b040a280ff0046077c75384f081ff03fc0c5c2e5018203820c4c145001e1d7c36081df1d4e)) (q (ReplayFast.packedGroup 6 0xacc944916700321e4c18b40198c0a015c2a8854f00323f1c14b91630c05006602b84d719d2088c28c400f800e00040078e870c0a015c7a783a124fe135c24980890851004631390af00220d7c9348c8f0f25003e74380070356015c26c808924d21464089801b1d9206ac30280010f26035c75f92b10efa3b2c15890a6800f174c00390af042e3b24014860521261e6c74384a9000212fc0d580570b9203bc28c81450196025c0ea86371112235446487812491001e7438007067a0ca487b8f06800f3a1c2e981ab0002015c2e48145154e3b2407780d70772001c74e800f049617041348113024a08b46228781104239ac40982b91a92093c052400f80ae04940898793188a077c3c08821103a162482687310d92003a003c60500ae001c2b787170a6e207c1d08499237e00f426f80cb24fe3c52003c057000d00062e78000800f12bc14c40018032171c72685d100ae06ac5ba835f0002001c100816521ba16dc023821e800f174402b802103562dd400085c7142a0d7c004805f04da01546738db101ae06fc02980ab0f26407c0034023840209ea010d0af03563a1c00092691d92015406b827b00ae006e0b282148003008c76481ab000214bc2d980570ba22dd4010801b21aa0da477e81348037000401181ab1d9217445ba8055037e00842d986070c623a1c29785b30c0e006c26b814680373a1c26f80890a06124400d8cb8804316cc743860705b20c2c14d90af03f6126401040238002171c22e800902d24354842802305b20d1400480570482030c24c827f0369008e29785b306d2435430380571f8201f41a481ff241a0e8c853811d1ef500061ab80df01a203740df80d70cca02e41e785b300ae008c0238edf23a21dcc0128e87215e3a7431283b9103e3e6c000822d062d0006347826f00021e0440982a5062e30e4105857d006a370c6a38dd71baa0a8c0d28706800309bc6228841000234a469185db1a4d000600082a9004e311c69b8d331a6234bc7858669088e00b2013c2bb0d6e193c1218c4b0bb63132012c0090005008e2d986070c6214bc2d9860700ae3f048b0860309f20252010c0571b25006e02b807e801f18dc03b40098012049a006c035033a42f2004c01b001201e400682e503b601b402e400d8012006c03c804b001a003c0118042801f002400d8025001a051403c803700410036012800900360b6402585d1001a00dc28b8972801b00242e78025001a080c0ef800f0ebe1b040a2804b00ae14644e282d303950096004801b00f2181c0258e05004a024c28c8e530dd6019c1b281f521aa0a04024803305c10096025800918821cec00d8e0500ae04940d482508037002402b80251882009c022801b02e600fc0a283990b2e4644031401b8012010400480251882009c1cc804f0012009400d804b18820f3c1c680b3028a015c30c863524f6439419287a880c71864031404f80ae165c08540458012011417f80090a5a019400485ff0bfa013c02580251882011400d873b18464a040804065804e002402581730085013e00480251882015c0228273024901160ef801b004e165c004804500820332022c01b004e00240128c410096062403a804380ce1462013c009004a3104303804b00ae009c1d8834d0b7e3f02013c00921aa009400486070a5e16fc86184c6804b0024020804b008a006c004800d0ca2015c75190d70b2e077c02180cd132e009c1e780b3009e00942358484809f174c3d38130808b012c00d8009001a194402b8ea321ae077c303809b008601140a580fe808b015c7d080a308de3964103404380960024006801b0ca2015c75190d703be051407f80a3007e03f2010c009001a077c0104027824603fa012c00d03be18643d488c3235e077402240218b2e015c17180d880373914004860700d6047a004c009024d006676483608013006c0048021037a06fc3be8019028a015c764906d06a60202010c01b003200240a2804b00ae0d9401389db0a2e06bc2fb808121ba3ff40e8818a8037003c3af86c10012051402b801a8033003c3af86c1028a002402b80190037033c01240198a1618240a2804b0186186c28c8e53010206bc14881928013002400c8127008616d400d804b0e76171c02b804f07020e3428b8125035200841e18ed5011a011c19f404f8032049c2e380430036008402585190362394c20a873b01f60c3430c80571fe60d9409284e1014e013c6ac8d431b1a0a0c0418d048087049c00780190ebe171c2e780fb02a6077c39484531fc6011200cc019008601668fd86e30ba9010e00d8057028a049c007814f0ebe1b04012c6352386087475388968033172400c80218c6a18cc22981391499006600c8517014617242cb8057028a15a43af870d0042054c7f98118804300642e485d300363b1409385170146006c025873b00121864027827709c100662e9801b0096002402b8019154e3b541b2851901a2019404f8ec502ca3fbc63a401980ae05140b185c90b2e00241c68633004200645f984cf1765008609c88588037006c025836b22ae00841b18167004a39da010c01b06d6456200dc01b0a2e3b541b2804b22ea45f4068809f00ae391430c801d816a47f200dc04b0086049a00cc9630f5206845d9401180ae05940a04009803a00647c38011003a002403486190036323c0af813e8037) (ReplayFast.packedGroup 6 0xdc6688047004e00cc1af8043202e00b491280730226171406990c1004610542138227001203940884037804a3a1c03b8f9a803f009474384db1c8a482419e8493000200fc01c8003003e1de413d401f804a3a1c2498e450072000c19e803f09b6482400f827a80070134001401f804a00e47438e450002136c24c8005056e0d7c01682af022600dc17b80690baa16d400f4039804a3a1c2498e45067a00fc26d92090932095402982d90096044c04c8792805300a40758f4a806f009474384db000a12647a582f700ee0f2c2498037056e044c01c80f500ea00041df403987160e7c86a914b022d00de0128e8709b6001472284991e960bdc19e8309004a3a1c26d8033a41209ea00fc0251d0e136c722920900ee0f2c039833d000a0114249803f001e1264834849d040249fc7a780f50046089c00f807502ee013c0334029804a3a1c24c803c802b00dc619400f9eea0094743849d0926142c26d800500ee42bc00a800f0b8214b462085b316e601c430f8017005200dc02482ee801f009400a8e8709b6142c002800f156601ea007c025002a3a1c857849309b601dc007853500522414668400f804a3a1c26d8001000a124c0178039215e17140078f4f00c6023c68a8292802b009474384db002a03ac218808500650056012803906ca00546208006802b009400a8e87092642bc01f803909b6001401786bb022500e60128e451d0e127428584db000a0d7c0404033804a3a1c26d8f4f24fe42bc249850b000a013c0dd8045003d00560128e87092642bc03b84db0796142c8c580f9093a001400a8085188216cc00391fb06c90056347803f00ee020c035806f0066320c6268c53002a32bc6528ef101ce1fc422081a5055231c403c816b0072071403f817a80d71a3c041806f190631346298015195e329464480e70fe211040d282a900f205c40b58eb300d63582037c06f00fa31fc650831518a1020e6558c4f18f6327c18a806e8103065c03d8b3e80b719e41a3400980b64a0c00440779bc60092015c02b04c633d42d7407583f236c403b8dac80e701d46c28d8b00e6317a03ac07500ee01f4631407598ba01d46c340718a5a33448a2802880df02040378071134d02064d4806d15cd01fe1d781b480fb0f4c0da407988a206d203bc3d5036901d61f081b480e70f6c0da40718b0606d2036c58f036901ae1d981b480cb16540da40098a020022030c15d00110176283800880b7140c00440278b9e009a02ac61500b5002e0de800a80a3051483c403b80a200ea010c5b704be2014063806d021e07c2008cf7d1d0d00060008021002100063f982eb0b7618bc0008054803f0bbc29f8028802300942e48e87003e3a740da80110225007e00f80251d0e017422b8459066d01760128e87003e3ac403585c924d2021402b8151024a044c0118813103a0a942bb836c8047080419980f5188608cc68b401f810a0e8401280071d0e008c02e80ad035e34e403885e3005a143c00f85c7010a172402b80650479017601280230b8e3a1c2e68007010a172402b8aff155602dc0a885e91d62038c834862f010e19cc73d909d00b9008e012802300c201c6003836480471414011402f805e3bc2037c575036901b676a8161069d006600c8008809701347a7927f04ea0812008c3cf002212640254011810a3d1c008836480d714340114069a1aa1752033c3730369000e001812e80cb000c7d740638006130a02fc003037101760018c8a80ab000c40340538006172a027c0031fb9012e00183ba8093000c0cc4047800644d2022c00324f1010e001928e8083000c828403f8006195201ec003227100de0018e9e806b000c849403380064062018c0030ee100be0018e58805b000c31840298006180a013c34b0ba6099a011c0031ec1006e1ad82be8033000c8534009803200240894019804a008456a80c50c6e006a004c019001206d4002821d06fe236a010d0af00490076001867c80372b5c0428ad8803302140484009879e02ca001c0090c0a000a007c3650003000400780191676000400780190c1206ac00380571e4207f400d85c90a3204ac0358340803706ac0fe92890002003c00c80071ca619ec30480570baa0d041728677005d0066061817c801f001c0d58001001e05f42888e450032143c16c874b00ae00740ac4019801e0004764817d000e015c0c187f8801f06ac0008057001e0b947f2908901c2146459d8ed909ee054407b82d906a5003e0038b3b0356015c19a40078002181474381ab000e42bc722835f001e136426d8519167619ec1c89289212600640e08057024a044c62287810c6e09e200cc6050356146433d90af1c8a2cec944909307220d7c02b80850302008a007c0071d0e42bc722835f03561814000876d191e003c26b8519167619ec7239289120a1f1c05c9093003202142e48011022500660078e8709ae146495290af07720d0c0e085550ade1c5c29b80690b8a12cc10a81f704de1e4c225803105460aec35986dd06b206946a8400f9d0e42bc886817d02a20c0c1d04007800e06ac302800100ae003c04280190c4a42bc31381ef065a0d7c2ea8519251238c48538507062e006c2a88792803702147508ebf032a052400d821d014a23f409e8858803718dc1b3821c8033323c313800f010a3a1c00381ab00020d7c19e85d524d2))) (q (q (ReplayFast.packedGroup 4 0xda47d0802a801f000c00781ac802b055c02b80030035003e0128e450c6e0cf444080250006391431b8057001e036c743832d02ae12fc890400f804a18dc722833d02ae05bc007826f0082001c00a81131102276445b82790afa086c10580a911ca360416c809d00ba1a24255865711d202f486a8cef03a20d9200ac0250bae18dc00781571d0e12fc00a8023003e0b5402888e480470094722833d065a055c74384bf2242269200fc0251c8a0cf40ab815515b9005601280411d0e39141968157097e0b642e0805d001a1bc402f8896801f009431b8e45067a055c4298113110206cc4ec400d804a391419e8003038d002e02e806100160b1c66680b68013391419681571af2443c88e4005804a3a1c25f80570006123c86380190f01000e01280051d0e391419e807709b6007c00180b100120544089806500da23ca002c0251d0e391419e807709b6007c00180b11fe649fc0a180050932124c0178f4b001205441379209093a003c01a801504f60a3c0064015800e0092006c113085e31641138333001a355a007c0251d0e391419e807709b6007c00180b1000a124c0179209001e0b0c944801504f5002601280031d0e136c24c80288007009400f8e8709b63914904833d09321274249800f000a01dc24180010ba600d40018b730b9e) (ReplayFast.packedGroup 3 0x94089800f1c8a0cf4196815700ae000c464888911d6001447981e90032189446a8469025a08e468688fd0e2a23e429a86c90eca3a9c42c80a50042004c005816519e90016012800f1c8a000c4648113065a055c00486c70e26003442c801703c60294003805b11fa16cc002400d801e000c46485c10009002601281571c8a0cf400788890f2e000c464816f02261d9442c82d90b82017400688f900121c2c00240098c2a044c105846b0b82055c16a8e45065a3a243658009223a015418c8107021a1484294852b034a05e495b803b0cfe077c77b8ea70299006600183a0802f015c00b85b30a5e435400c8fc10062)) (q (ReplayFast.packedGroup 2 0x22001c0251c8a0cf400280570006204c19681571d0e12fc6d280010017000c00788c8801300940028e45067a0cb40ab8e87097e015c0ec80151bba1932002c025000a010472291bd001e3a5c00e8c41065a055c47980a511fa0eac42c400580020012003c025059639140a8801102260cf414486a2800b) (q (ReplayFast.packedGroup 1 0xb54002800f1c8a0cb474384bf001641144114003804a0014089800f1c8a0cf40ab800303be07a40f1800715d6285c86a817500b1001e0ef8085000e) (ReplayFast.packedGroup 0 0x401281570006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30313 : (runProg 6 (evenMask 217) (s30313,get4 s30313 0) p30313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h64 h69 h76 h84 h94 h95 h96 h98 h112 h116 h123 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s30313 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4686,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z912 u84 84),(R Z5188 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1897,(R Z5850 u112 112),Z1897,Z1897⟩,⟨(R u121 Z2963 121),Z7749,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z268,(R (R (R Z4806 u12 12) u76 76) u112 112),Z268,Z268⟩,⟨Z1103,Z5376,Z1103,Z1103⟩,⟨Z2131,Z6814,Z2131,Z2131⟩,Z3447⟩,⟨⟨Z436,(R (R Z4901 u12 12) u76 76),Z436,Z436⟩,⟨Z1322,Z5529,Z1322,Z1322⟩,⟨(R Z2346 u125 125),(R Z7025 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3677⟩,⟨⟨Z682,(R Z5068 u84 84),Z682,Z682⟩,⟨(R u98 Z1739 98),Z5730,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2675,(R Z7421 u116 116),Z2675,Z2675⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4747 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,Z5250,Z971,Z971⟩,⟨(R u98 Z1951 98),(R Z6442 u116 116),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3091,(R Z7844 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4824 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z5424 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,(R Z6851 u95 95),Z2185,Z2185⟩,Z3515⟩,⟨⟨(R Z487 u76 76),Z4935,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1381,(R Z5569 u112 112),Z1381,Z1381⟩,⟨Z2507,(R Z7093 u116 116),Z2507,Z2507⟩,Z3739⟩,⟨⟨(R u7 Z716 7),(R Z5093 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1759 98),Z5763,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z7510 u116 116),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,Z4115⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z4765 u12 12) u76 76) u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z987,(R Z5285 u112 112),Z987,Z987⟩,⟨(R u7 Z1984 7),Z6733,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3322⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4861 u12 12) u76 76) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u32 32),(R Z5466 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2243,Z6891,Z2243,Z2243⟩,Z3564⟩,⟨⟨(R Z541 u76 76),Z4997,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5669,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2560,(R Z7165 u116 116),Z2560,Z2560⟩,Z3805⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5132 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1799,Z5791,Z1799,Z1799⟩,⟨(R u126 Z2816 126),Z7584,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4787 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1064,Z5324,Z1064,Z1064⟩,⟨(R Z2079 u103 103),Z6789,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3384⟩,⟨⟨(R u71 Z370 71),(R (R Z4880 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R Z5490 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6946,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3610⟩,⟨⟨Z641,Z5042,Z641,Z641⟩,⟨(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R Z5689 u112 112),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128)⟩,⟨Z2637,Z7303,Z2637,Z2637⟩,Z3861⟩,⟨⟨Z866,(R (R Z5158 u84 84) u112 112),Z866,Z866⟩,⟨Z1837,(R Z5820 u112 112),Z1837,Z1837⟩,⟨(R u119 Z2907 119),(R Z7650 u116 116),(R u119 Z2907 119),(R u119 Z2907 119)⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4715,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u84 84),Z5200,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1914,Z5860,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7761 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z287,(R (R Z4810 u12 12) u76 76),Z287,Z287⟩,⟨Z1109,Z5388,Z1109,Z1109⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6827 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3470⟩,⟨⟨Z457,(R Z4909 u84 84),Z457,Z457⟩,⟨(R Z1339 u94 94),Z5542,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2391 126),Z7055,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3696⟩,⟨⟨Z689,(R Z5073 u84 84),Z689,Z689⟩,⟨(R u98 Z1744 98),(R Z5735 u112 112),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2679,Z7479,Z2679,Z2679⟩,(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z975,Z5256,Z975,Z975⟩,⟨(R u98 Z1957 98),(R Z6646 u116 116),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u7 Z317 7),(R (R Z4841 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5445,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u111 Z2216 111),Z6865,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3527⟩,⟨⟨(R Z492 u76 76),Z4954,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1392 u95 95) u123 123),Z5582,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u57 Z2521 57),(R Z7105 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3776⟩,⟨⟨(R u71 Z736 71),(R Z5097 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1763 98),(R Z5770 u112 112),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u119 Z2757 119),(R Z7520 u116 116),(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4770 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z992,(R Z5293 u112 112),Z992,Z992⟩,⟨Z2041,Z6738,Z2041,Z2041⟩,Z3341⟩,⟨⟨(R u7 Z342 7),(R (R Z4865 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1222 96),Z5473,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2248,Z6896,Z2248,Z2248⟩,Z3570⟩,⟨⟨Z599,(R Z5014 u112 112),Z599,Z599⟩,⟨Z1490,Z5674,Z1490,Z1490⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z7227,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R Z5136 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1815,(R Z5797 u112 112),Z1815,Z1815⟩,⟨(R u127 (R u119 Z2856 119) 127),(R Z7599 u95 95),(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩,Z4306⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4791 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1073 u69 69),Z5352,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u57 Z2086 57),Z6796,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3390⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4885 u12 12) u76 76) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5495,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z6959,Z2295,Z2295⟩,Z3642⟩,⟨⟨(R Z649 u69 69),Z5049,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5694,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u119 Z2652 119),Z7320,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3866⟩,⟨⟨Z879,(R Z5170 u84 84),Z879,Z879⟩,⟨(R u98 Z1846 98),Z5830,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7676 u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4734 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,Z5214,Z942,Z942⟩,⟨(R Z1922 u69 69),(R Z6022 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z3022 57),(R (R Z7789 u95 95) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z293,(R (R Z4816 u12 12) u76 76),Z293,Z293⟩,⟨Z1121,(R Z5398 u112 112),Z1121,Z1121⟩,⟨Z2163,Z6834,Z2163,Z2163⟩,Z3491⟩,⟨⟨(R Z462 u12 12),(R Z4919 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1347,(R Z5552 u112 112),Z1347,Z1347⟩,⟨(R u127 (R u111 Z2439 111) 127),Z7069,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3712⟩,⟨⟨(R Z701 u94 94),(R Z5080 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u98 Z1751 98),Z5745,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2683,Z7490,Z2683,Z2683⟩,(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,Z5269,Z979,Z979⟩,⟨(R u98 Z1962 98),Z6715,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z327 71),(R (R Z4845 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z5450,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 Z2222 111),(R Z6879 u116 116),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3534⟩,⟨⟨(R Z517 u12 12),Z4963,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1398,(R Z5656 u112 112),Z1398,Z1398⟩,⟨(R u121 Z2541 121),Z7122,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5108 u84 84) u112 112),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1768,Z5775,Z1768,Z1768⟩,⟨(R u126 Z2800 126),(R Z7559 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4776 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z5301,Z1044,Z1044⟩,⟨Z2048,Z6759,Z2048,Z2048⟩,Z3355⟩,⟨⟨(R u71 Z362 71),(R (R Z4870 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1231 u84 84),Z5478,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2256,Z6919,Z2256,Z2256⟩,Z3585⟩,⟨⟨Z625,(R Z5022 u112 112),Z625,Z625⟩,⟨(R (R Z1498 u94 94) u125 125),Z5678,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u98 Z2605 98),Z7273,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3835⟩,⟨⟨(R u65 Z847 65),(R Z5148 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,Z5802,Z1823,Z1823⟩,⟨(R u127 (R u119 Z2866 119) 127),Z7614,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩,Z4362⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4795 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1077,(R Z5356 u112 112),Z1077,Z1077⟩,⟨(R u121 Z2115 121),(R Z6804 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3417⟩,⟨⟨(R u65 Z418 65),(R (R Z4890 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5504,Z1288,Z1288⟩,⟨(R (R Z2320 u46 46) u61 61),Z6976,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3658⟩,⟨⟨Z653,(R Z5059 u84 84),Z653,Z653⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5700,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2667,(R Z7330 u116 116),Z2667,Z2667⟩,Z3887⟩,⟨⟨Z895,(R (R Z5175 u84 84) u112 112),Z895,Z895⟩,⟨(R u98 Z1855 98),(R Z5839 u112 112),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u57 Z2945 57),Z7713,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4741 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z5220,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z6162 u116 116),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z3071,(R Z7828 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4820 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1127 u94 94),Z5409,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u98 Z2173 98),Z6843,(R u98 Z2173 98),(R u98 Z2173 98)⟩,Z3503⟩,⟨⟨Z476,Z4929,Z476,Z476⟩,⟨Z1365,Z5564,Z1365,Z1365⟩,⟨(R (R u111 (R Z2449 u103 103) 111) u112 112),Z7084,(R (R u111 (R Z2449 u103 103) 111) u112 112),(R (R u111 (R Z2449 u103 103) 111) u112 112)⟩,Z3733⟩,⟨⟨Z705,(R Z5086 u84 84),Z705,Z705⟩,⟨(R u98 Z1755 98),Z5755,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2691,Z7497,Z2691,Z2691⟩,(R (R Z4038 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,Z5275,Z983,Z983⟩,⟨(R u98 Z1968 98),Z6720,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u64 (R (R Z3289 u32 32) u63 63) 64)⟩,⟨⟨Z334,(R (R Z4856 u12 12) u76 76),Z334,Z334⟩,⟨Z1195,Z5458,Z1195,Z1195⟩,⟨Z2230,Z6887,Z2230,Z2230⟩,Z3548⟩,⟨⟨Z532,Z4977,Z532,Z532⟩,⟨(R u96 Z1421 96),(R Z5665 u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u121 Z2548 121),Z7133,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5128 u84 84),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1790,Z5784,Z1790,Z1790⟩,⟨(R u126 Z2809 126),Z7578,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4246⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4781 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,Z5310,Z1053,Z1053⟩,⟨Z2072,Z6779,Z2072,Z2072⟩,Z3375⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4876 u12 12) u76 76) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),Z5485,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2276,Z6932,Z2276,Z2276⟩,Z3594⟩,⟨⟨Z631,(R Z5037 u112 112),Z631,Z631⟩,⟨(R (R Z1577 u32 32) u63 63),Z5683,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2617,(R Z7288 u116 116),Z2617,Z2617⟩,Z3841⟩,⟨⟨(R u65 Z854 65),(R Z5152 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z5814,Z1827,Z1827⟩,⟨(R u64 Z2895 64),(R Z7628 u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩,(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4801 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5361,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R Z6809 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3428⟩,⟨⟨(R u65 Z427 65),(R (R Z4895 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5524,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2326,Z6988,Z2326,Z2326⟩,Z3671⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5064 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5710 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z7398,Z2671,Z2671⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨Z908,(R Z5181 u84 84),Z908,Z908⟩,⟨(R Z1869 u116 116),(R Z5844 u112 112),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2952 121),(R Z7725 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4654 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4687,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z5190 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1902,Z5854,Z1902,Z1902⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7750,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z269,(R (R Z4807 u12 12) u76 76),Z269,Z269⟩,⟨Z1105,Z5377,Z1105,Z1105⟩,⟨Z2136,(R Z6816 u116 116),Z2136,Z2136⟩,Z3454⟩,⟨⟨Z440,(R Z4904 u84 84),Z440,Z440⟩,⟨Z1328,Z5530,Z1328,Z1328⟩,⟨(R u126 Z2380 126),(R Z7029 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3679⟩,⟨⟨Z683,(R Z5069 u84 84),Z683,Z683⟩,⟨(R u98 Z1740 98),(R Z5732 u112 112),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2676,Z7428,Z2676,Z2676⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4748 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,(R Z5251 u112 112),Z972,Z972⟩,⟨Z1952,Z6478,Z1952,Z1952⟩,(R Z3095 u58 58)⟩,⟨⟨(R u7 Z314 7),(R (R Z4838 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),Z5429,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,(R Z6852 u95 95),Z2189,Z2189⟩,Z3517⟩,⟨⟨(R Z488 u76 76),Z4940,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z5570 u112 112),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u57 Z2509 57),Z7096,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨(R u7 Z719 7),(R Z5094 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1760 98),Z5766,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7512,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z988,Z5287,Z988,Z988⟩,⟨(R u7 Z1990 7),Z6734,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3323⟩,⟨⟨(R u7 Z339 7),(R (R Z4862 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1210 96),Z5468,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2244,(R Z6892 u95 95),Z2244,Z2244⟩,Z3566⟩,⟨⟨(R Z543 u76 76),Z4999,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1447,Z5670,Z1447,Z1447⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z7168 u116 116),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3806⟩,⟨⟨Z811,(R Z5133 u84 84),Z811,Z811⟩,⟨Z1805,Z5793,Z1805,Z1805⟩,⟨(R u126 Z2818 126),(R Z7586 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4291⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4788 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1067,Z5328,Z1067,Z1067⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6791 u116 116),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,Z3385⟩,⟨⟨Z386,(R (R Z4881 u12 12) u76 76),Z386,Z386⟩,⟨(R u121 Z1271 121),(R Z5491 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2292 u76 76),Z6953,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3611⟩,⟨⟨Z644,Z5044,Z644,Z644⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R Z5690 u112 112),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨(R Z2638 u55 55),Z7308,(R Z2638 u55 55),(R Z2638 u55 55)⟩,Z3862⟩,⟨⟨Z875,(R Z5163 u84 84),Z875,Z875⟩,⟨Z1838,(R Z5821 u112 112),Z1838,Z1838⟩,⟨(R u119 Z2908 119),(R Z7654 u95 95),(R u119 Z2908 119),(R u119 Z2908 119)⟩,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4722,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,(R Z5201 u112 112),Z926,Z926⟩,⟨(R (R Z1919 u69 69) u103 103),Z5864,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7764 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z288,(R (R Z4811 u12 12) u76 76),Z288,Z288⟩,⟨Z1114,(R Z5390 u112 112),Z1114,Z1114⟩,⟨(R (R Z2160 u34 34) u58 58),Z6829,(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,Z3471⟩,⟨⟨Z459,(R Z4913 u84 84),Z459,Z459⟩,⟨(R Z1340 u94 94),Z5545,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2393 126),Z7063,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3707⟩,⟨⟨Z691,(R Z5076 u84 84),Z691,Z691⟩,⟨(R u98 Z1746 98),(R Z5736 u112 112),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2680,(R Z7481 u116 116),Z2680,Z2680⟩,(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z976,(R Z5261 u112 112),Z976,Z976⟩,⟨Z1959,(R Z6682 u116 116),Z1959,Z1959⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4842 u12 12) u76 76) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5446,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2217,(R Z6867 u116 116),Z2217,Z2217⟩,Z3528⟩,⟨⟨Z493,(R Z4959 u112 112),Z493,Z493⟩,⟨(R (R Z1393 u95 95) u123 123),Z5584,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u57 Z2522 57),Z7114,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3778⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5098 u84 84),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u98 Z1764 98),(R Z5771 u112 112),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R u119 Z2758 119),(R Z7529 u116 116),(R u119 Z2758 119),(R u119 Z2758 119)⟩,(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4772 u12 12) u76 76),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z994,(R Z5294 u112 112),Z994,Z994⟩,⟨Z2042,Z6743,Z2042,Z2042⟩,Z3351⟩,⟨⟨(R u7 Z343 7),(R (R Z4866 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1223 96),(R Z5474 u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2250,Z6897,Z2250,Z2250⟩,Z3572⟩,⟨⟨Z609,Z5015,Z609,Z609⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5675,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z7232,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3827⟩,⟨⟨(R u65 Z840 65),(R (R Z5141 u84 84) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u103 103),(R Z5798 u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u119 Z2858 119),(R Z7601 u95 95),(R u119 Z2858 119),(R u119 Z2858 119)⟩,Z4307⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4792 u12 12) u76 76) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1074 u69 69),Z5353,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2089 57),Z6800,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3412⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4886 u12 12) u76 76) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5496,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6960,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3645⟩,⟨⟨(R Z650 u69 69),Z5052,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1659,Z5695,Z1659,Z1659⟩,⟨Z2655,Z7326,Z2655,Z2655⟩,Z3868⟩,⟨⟨Z882,(R (R Z5172 u84 84) u112 112),Z882,Z882⟩,⟨(R u98 Z1848 98),Z5833,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2939 57),(R Z7683 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4736 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R Z5215 u112 112),Z943,Z943⟩,⟨(R (R Z1923 u69 69) u103 103),Z6030,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z3032 57),(R (R Z7792 u95 95) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4817 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1123 u94 94),(R Z5399 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u98 Z2164 98),Z6835,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3498⟩,⟨⟨(R Z466 u12 12),Z4921,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1349,Z5556,Z1349,Z1349⟩,⟨(R u111 Z2440 111),Z7077,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3713⟩,⟨⟨(R Z702 u94 94),(R (R Z5081 u84 84) u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u98 Z1752 98),Z5748,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2684,Z7491,Z2684,Z2684⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R Z5270 u112 112),Z980,Z980⟩,⟨(R u98 Z1963 98),Z6716,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u71 Z328 71),(R (R Z4846 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5451,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2224,Z6884,Z2224,Z2224⟩,Z3545⟩,⟨⟨(R Z518 u12 12),Z4964,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1403,Z5657,Z1403,Z1403⟩,⟨(R u121 Z2542 121),Z7123,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3784⟩,⟨⟨Z758,(R Z5112 u84 84),Z758,Z758⟩,⟨Z1773,Z5776,Z1773,Z1773⟩,⟨(R u126 Z2803 126),(R Z7562 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4777 u12 12) u76 76) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,Z5303,Z1046,Z1046⟩,⟨Z2052,(R Z6762 u116 116),Z2052,Z2052⟩,Z3357⟩,⟨⟨(R u71 Z363 71),(R (R Z4872 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z5479,Z1235,Z1235⟩,⟨Z2259,Z6920,Z2259,Z2259⟩,Z3589⟩,⟨⟨Z626,(R Z5029 u112 112),Z626,Z626⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5680 u112 112),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2608 u116 116),(R Z7276 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3837⟩,⟨⟨(R u65 Z849 65),(R Z5149 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z5805,Z1824,Z1824⟩,⟨(R u127 (R u119 Z2869 119) 127),(R Z7616 u116 116),(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩,Z4411⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4796 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1079,Z5357,Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6806,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422⟩,⟨⟨(R u65 Z421 65),(R (R Z4891 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5506,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u111 Z2322 111),Z6978,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3663⟩,⟨⟨Z654,(R Z5061 u84 84),Z654,Z654⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5702,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2668,Z7337,Z2668,Z2668⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z897,(R (R Z5176 u84 84) u112 112),Z897,Z897⟩,⟨(R u98 Z1857 98),(R Z5840 u112 112),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u57 Z2946 57),(R Z7716 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4744 u12 12) u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z5228 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6354,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u64 Z3088 64),Z7833,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4821 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1128 u94 94),Z5413,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2175,Z6844,Z2175,Z2175⟩,Z3505⟩,⟨⟨Z483,(R Z4930 u112 112),Z483,Z483⟩,⟨Z1369,(R Z5566 u112 112),Z1369,Z1369⟩,⟨(R u64 Z2471 64),Z7085,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3735⟩,⟨⟨(R u7 Z707 7),(R Z5088 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1756 98),Z5758,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2719,(R Z7499 u116 116),Z2719,Z2719⟩,(R (R Z4039 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z984,(R Z5278 u112 112),Z984,Z984⟩,⟨(R u98 Z1969 98),Z6727,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z3317⟩,⟨⟨(R u7 Z335 7),(R (R Z4857 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u32 32),Z5462,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2233 111),Z6888,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3550⟩,⟨⟨Z535,Z4993,Z535,Z535⟩,⟨Z1424,Z5666,Z1424,Z1424⟩,⟨(R u121 Z2550 121),(R Z7135 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3793⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5129 u84 84),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1791,Z5786,Z1791,Z1791⟩,⟨(R u126 Z2812 126),(R Z7579 u95 95),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4247⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4782 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,Z5315,Z1054,Z1054⟩,⟨Z2075,Z6780,Z2075,Z2075⟩,Z3378⟩,⟨⟨(R u71 Z367 71),(R (R Z4877 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),Z5486,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2282,Z6933,Z2282,Z2282⟩,Z3595⟩,⟨⟨Z632,(R Z5038 u112 112),Z632,Z632⟩,⟨(R (R Z1578 u32 32) u63 63),Z5685,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2623,Z7293,Z2623,Z2623⟩,Z3854⟩,⟨⟨(R u65 Z856 65),(R Z5154 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R Z5817 u112 112),Z1828,Z1828⟩,⟨Z2897,Z7637,Z2897,Z2897⟩,Z4531⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4803 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5366 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),Z6811,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3430⟩,⟨⟨(R u65 Z428 65),(R (R Z4896 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5525 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u111 Z2332 111),(R Z6990 u116 116),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3672⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5065 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5711,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2672,Z7407,Z2672,Z2672⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨Z909,(R Z5184 u84 84),Z909,Z909⟩,⟨Z1871,(R Z5845 u112 112),Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z7728 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4658 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4711,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z914 u84 84),Z5193,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1903,Z5855,Z1903,Z1903⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7752 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z270,(R (R Z4808 u12 12) u76 76),Z270,Z270⟩,⟨Z1106,Z5380,Z1106,Z1106⟩,⟨Z2140,Z6823,Z2140,Z2140⟩,Z3456⟩,⟨⟨Z446,(R Z4905 u84 84),Z446,Z446⟩,⟨(R Z1336 u94 94),(R Z5535 u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2382 126),(R Z7032 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3691⟩,⟨⟨Z685,(R Z5070 u84 84),Z685,Z685⟩,⟨(R u98 Z1741 98),(R Z5733 u112 112),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2677,Z7469,Z2677,Z2677⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4749 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z5252,Z973,Z973⟩,⟨(R u98 Z1955 98),(R Z6526 u116 116),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R (R (R Z3118 u116 116) u123 123) u128 128)⟩,⟨⟨(R u7 Z315 7),(R (R Z4839 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5443,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,(R (R Z6854 u95 95) u116 116),Z2204,Z2204⟩,Z3519⟩,⟨⟨(R Z489 u76 76),(R Z4945 u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1390 u95 95) u123 123),Z5575,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u57 Z2512 57),Z7101,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨(R u7 Z722 7),(R (R Z5095 u84 84) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1761 98),(R Z5768 u112 112),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u119 Z2749 119),Z7516,(R u119 Z2749 119),(R u119 Z2749 119)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4768 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z5290,Z989,Z989⟩,⟨Z2030,Z6735,Z2030,Z2030⟩,Z3326⟩,⟨⟨(R u7 Z340 7),(R (R Z4863 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,Z5470,Z1212,Z1212⟩,⟨Z2245,Z6894,Z2245,Z2245⟩,Z3568⟩,⟨⟨(R Z544 u76 76),Z5000,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1461,Z5672,Z1461,Z1461⟩,⟨(R (R Z2582 u54 54) u58 58),Z7223,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3808⟩,⟨⟨(R u1 Z814 1),(R Z5134 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u103 103),Z5794,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2821,Z7593,Z2821,Z2821⟩,Z4299⟩⟩,⟨⟨⟨Z164,(R (R Z4789 u12 12) u76 76),Z164,Z164⟩,⟨(R Z1070 u69 69),(R Z5333 u112 112),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6793,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,Z3386⟩,⟨⟨Z387,(R (R (R Z4883 u12 12) u76 76) u112 112),Z387,Z387⟩,⟨(R u121 Z1274 121),(R Z5492 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6955,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3613⟩,⟨⟨(R Z646 u69 69),Z5045,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R Z5691 u112 112),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128)⟩,⟨(R Z2639 u55 55),Z7314,(R Z2639 u55 55),(R Z2639 u55 55)⟩,Z3863⟩,⟨⟨Z877,(R (R Z5165 u84 84) u112 112),Z877,Z877⟩,⟨(R Z1839 u34 34),Z5825,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u119 Z2914 119),Z7673,(R u119 Z2914 119),(R u119 Z2914 119)⟩,(R Z4562 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4723,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,Z5206,Z938,Z938⟩,⟨(R (R Z1920 u69 69) u103 103),Z5866,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z3020 57),(R Z7777 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z289,(R (R Z4814 u12 12) u76 76),Z289,Z289⟩,⟨Z1115,Z5395,Z1115,Z1115⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z6830 u95 95),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3472⟩,⟨⟨Z460,(R (R Z4914 u84 84) u112 112),Z460,Z460⟩,⟨Z1341,Z5548,Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z7064,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3708⟩,⟨⟨Z693,(R Z5077 u84 84),Z693,Z693⟩,⟨(R u98 Z1749 98),Z5738,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2681,(R Z7484 u116 116),Z2681,Z2681⟩,(R (R (R Z4022 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4754 u12 12) u76 76) u84 84),Z35,Z35⟩,⟨Z977,Z5266,Z977,Z977⟩,⟨Z1960,(R Z6694 u116 116),Z1960,Z1960⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z4843 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5447 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2219,Z6874,Z2219,Z2219⟩,Z3530⟩,⟨⟨(R Z514 u12 12),Z4960,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1394,Z5653,Z1394,Z1394⟩,⟨(R u121 Z2535 121),Z7118,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨(R u71 Z742 71),(R Z5100 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z5772 u112 112),Z1765,Z1765⟩,⟨(R u119 Z2761 119),(R Z7550 u116 116),(R u119 Z2761 119),(R u119 Z2761 119)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4774 u12 12) u76 76),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1023,(R Z5295 u112 112),Z1023,Z1023⟩,⟨Z2044,(R Z6746 u116 116),Z2044,Z2044⟩,Z3352⟩,⟨⟨(R u7 Z344 7),(R (R Z4868 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,Z5475,Z1224,Z1224⟩,⟨Z2253,(R Z6899 u116 116),Z2253,Z2253⟩,Z3574⟩,⟨⟨Z620,Z5016,Z620,Z620⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5676,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u98 Z2592 98),Z7253,(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3830⟩,⟨⟨(R u65 Z843 65),(R Z5145 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u103 103),(R Z5799 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u127 (R u119 Z2860 119) 127),(R (R Z7603 u95 95) u116 116),(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩,Z4331⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4793 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1075 u69 69),Z5354,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u57 Z2095 57),Z6801,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3413⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4887 u12 12) u76 76) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),Z5497,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6965,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3649⟩,⟨⟨(R Z651 u69 69),Z5054,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1672 1),Z5696,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u119 Z2658 119),Z7327,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3875⟩,⟨⟨Z885,(R (R Z5173 u84 84) u112 112),Z885,Z885⟩,⟨Z1851,Z5835,Z1851,Z1851⟩,⟨(R u57 Z2940 57),(R Z7695 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4737 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5216,Z958,Z958⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z7823,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4818 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1124 u94 94),(R Z5400 u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u98 Z2167 98),(R Z6837 u116 116),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3500⟩,⟨⟨Z472,Z4922,Z472,Z472⟩,⟨Z1358,Z5557,Z1358,Z1358⟩,⟨(R u127 (R u111 Z2443 111) 127),Z7078,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3715⟩,⟨⟨(R Z703 u94 94),(R Z5083 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u98 Z1753 98),Z5750,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2685,Z7495,Z2685,Z2685⟩,(R (R Z4035 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z981,Z5271,Z981,Z981⟩,⟨Z1965,Z6717,Z1965,Z1965⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 Z330 71),(R (R Z4847 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5452,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u111 Z2226 111),Z6885,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3546⟩,⟨⟨Z519,(R Z4972 u112 112),Z519,Z519⟩,⟨Z1409,Z5661,Z1409,Z1409⟩,⟨(R u121 Z2544 121),Z7124,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3786⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5113 u84 84),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1788,Z5777,Z1788,Z1788⟩,⟨(R u126 Z2806 126),Z7567,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4778 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5305,Z1049,Z1049⟩,⟨Z2055,Z6764,Z2055,Z2055⟩,Z3372⟩,⟨⟨(R u71 Z364 71),(R (R Z4873 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5481 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2270,Z6927,Z2270,Z2270⟩,Z3591⟩,⟨⟨Z628,Z5034,Z628,Z628⟩,⟨(R Z1574 u32 32),Z5681,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2613,Z7283,Z2613,Z2613⟩,Z3839⟩,⟨⟨(R u65 Z851 65),(R (R Z5150 u84 84) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z5809,Z1825,Z1825⟩,⟨(R u119 (R Z2874 u103 103) 119),(R Z7621 u116 116),(R u119 (R Z2874 u103 103) 119),(R u119 (R Z2874 u103 103) 119)⟩,Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4797 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5358,Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z6807,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3425⟩,⟨⟨(R u65 Z422 65),(R (R Z4892 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5522,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u111 Z2323 111),(R Z6980 u116 116),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3666⟩,⟨⟨Z657,(R Z5062 u84 84),Z657,Z657⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5703,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2669,(R Z7360 u116 116),Z2669,Z2669⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z899,(R Z5178 u84 84),Z899,Z899⟩,⟨(R u98 Z1859 98),(R Z5841 u112 112),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u57 Z2947 57),Z7718,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4745 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),Z5233,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z6386,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u64 Z3089 64),(R Z7835 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4822 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z5415,Z1129,Z1129⟩,⟨(R u98 Z2177 98),(R Z6846 u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3506⟩,⟨⟨Z485,Z4931,Z485,Z485⟩,⟨Z1370,(R Z5567 u112 112),Z1370,Z1370⟩,⟨Z2472,Z7089,Z2472,Z2472⟩,Z3737⟩,⟨⟨(R u7 Z710 7),(R Z5091 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1757 98),Z5759,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7506,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,Z5282,Z985,Z985⟩,⟨Z1974,(R Z6729 u116 116),Z1974,Z1974⟩,Z3318⟩,⟨⟨(R u7 Z336 7),(R (R Z4859 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,Z5464,Z1205,Z1205⟩,⟨(R Z2239 u123 123),Z6889,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3551⟩,⟨⟨Z538,Z4994,Z538,Z538⟩,⟨(R u96 Z1427 96),Z5667,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2551 121),Z7158,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩,⟨⟨(R u96 Z787 96),(R Z5130 u84 84),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1793,(R Z5789 u112 112),Z1793,Z1793⟩,⟨(R u126 Z2813 126),Z7582,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4271⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4784 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R Z5320 u112 112),Z1056,Z1056⟩,⟨(R (R Z2077 u103 103) u112 112),Z6786,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,Z3380⟩,⟨⟨(R u71 Z368 71),(R (R Z4878 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1265 121),(R Z5488 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2289 u112 112),Z6941,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3606⟩,⟨⟨Z635,(R Z5039 u112 112),Z635,Z635⟩,⟨(R Z1579 u63 63),(R Z5687 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2634 u55 55),Z7294,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3858⟩,⟨⟨Z859,(R Z5155 u84 84),Z859,Z859⟩,⟨Z1835,(R Z5818 u112 112),Z1835,Z1835⟩,⟨(R u64 Z2898 64),Z7639,(R u64 Z2898 64),(R u64 Z2898 64)⟩,Z4539⟩⟩,⟨⟨⟨Z247,(R (R Z4804 u12 12) u76 76),Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),Z5371,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z6812,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3443⟩,⟨⟨(R u65 Z430 65),(R (R Z4898 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1316,Z5526,Z1316,Z1316⟩,⟨(R u111 Z2334 111),Z6997,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3674⟩,⟨⟨Z679,(R (R Z5066 u84 84) u112 112),Z679,Z679⟩,⟨(R u65 Z1703 65),Z5714,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2673,(R Z7409 u116 116),Z2673,Z2673⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z910,(R Z5185 u84 84),Z910,Z910⟩,⟨Z1879,(R Z5847 u112 112),Z1879,Z1879⟩,⟨(R u121 Z2961 121),(R Z7737 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4662 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4714,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,Z5196,Z915,Z915⟩,⟨Z1905,Z5858,Z1905,Z1905⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7759,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z284,(R (R Z4809 u12 12) u76 76),Z284,Z284⟩,⟨Z1108,(R Z5383 u112 112),Z1108,Z1108⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),Z6825,(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,Z3469⟩,⟨⟨Z450,(R Z4906 u84 84),Z450,Z450⟩,⟨(R Z1337 u94 94),Z5540,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2384 126),Z7054,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3694⟩,⟨⟨Z687,(R Z5071 u84 84),Z687,Z687⟩,⟨(R u98 Z1743 98),(R Z5734 u112 112),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2678,(R Z7472 u116 116),Z2678,Z2678⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,Z5255,Z974,Z974⟩,⟨(R u98 Z1956 98),(R (R Z6594 u95 95) u116 116),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R (R (R Z3119 u116 116) u123 123) u128 128)⟩,⟨⟨(R u7 Z316 7),(R (R Z4840 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z5444,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2210 u47 47),Z6864,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3524⟩,⟨⟨(R Z490 u76 76),Z4946,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1391 u123 123),Z5579,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u57 Z2518 57),Z7102,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨(R u71 Z733 71),(R Z5096 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1762 98),(R Z5769 u112 112),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2755,Z7518,Z2755,Z2755⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4769 u12 12) u76 76),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z990,(R Z5292 u112 112),Z990,Z990⟩,⟨Z2038,Z6737,Z2038,Z2038⟩,Z3327⟩,⟨⟨(R u7 Z341 7),(R (R Z4864 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1217 96),Z5471,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2247,Z6895,Z2247,Z2247⟩,Z3569⟩,⟨⟨Z545,Z5010,Z545,Z545⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5673 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z7225 u116 116),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3809⟩,⟨⟨(R u1 Z817 1),(R Z5135 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u103 103),(R Z5796 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u127 (R u119 Z2853 119) 127),(R Z7595 u116 116),(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩,Z4303⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4790 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1072 u69 69),Z5337,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2083,Z6795,Z2083,Z2083⟩,Z3388⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4884 u12 12) u76 76) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5494,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6957 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3620⟩,⟨⟨(R Z647 u69 69),Z5048,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5693,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u119 Z2651 119),(R Z7318 u116 116),(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3864⟩,⟨⟨Z878,(R Z5167 u84 84),Z878,Z878⟩,⟨(R u98 Z1845 98),Z5826,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2920,Z7674,Z2920,Z2920⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,Z5210,Z940,Z940⟩,⟨(R (R Z1921 u69 69) u103 103),Z5869,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z3021 57),(R (R Z7780 u95 95) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z290,(R (R Z4815 u12 12) u76 76),Z290,Z290⟩,⟨Z1118,(R Z5397 u112 112),Z1118,Z1118⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),Z6833,(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,Z3489⟩,⟨⟨(R Z461 u12 12),(R Z4915 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1346,Z5549,Z1346,Z1346⟩,⟨(R Z2396 u112 112),Z7068,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3710⟩,⟨⟨(R Z699 u94 94),(R Z5078 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u98 Z1750 98),Z5741,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2682,Z7489,Z2682,Z2682⟩,(R (R (R Z4023 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z978,Z5268,Z978,Z978⟩,⟨(R u98 Z1961 98),Z6713,(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z4844 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5448,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u111 Z2220 111),(R Z6876 u116 116),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3531⟩,⟨⟨(R Z515 u12 12),Z4961,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1396,Z5654,Z1396,Z1396⟩,⟨(R u121 Z2538 121),Z7121,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3782⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5103 u84 84),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1767,Z5774,Z1767,Z1767⟩,⟨(R Z2770 u125 125),Z7557,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4775 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z5296 u112 112),Z1032,Z1032⟩,⟨Z2047,Z6757,Z2047,Z2047⟩,Z3353⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4869 u12 12) u76 76) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1228 96),Z5476,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2254,Z6918,Z2254,Z2254⟩,Z3575⟩,⟨⟨Z621,Z5019,Z621,Z621⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5677,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u98 Z2596 98),(R Z7261 u95 95),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3833⟩,⟨⟨(R u65 Z845 65),(R Z5146 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5800 u112 112),Z1818,Z1818⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7613,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4794 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1076,Z5355,Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6802,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3415⟩,⟨⟨(R u65 Z415 65),(R (R Z4889 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1282,Z5501,Z1282,Z1282⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6969 u116 116),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3651⟩,⟨⟨Z652,(R Z5058 u84 84),Z652,Z652⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5699,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2663 u116 116) u123 123),Z7328,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3881⟩,⟨⟨Z889,(R (R Z5174 u84 84) u112 112),Z889,Z889⟩,⟨Z1853,(R Z5838 u112 112),Z1853,Z1853⟩,⟨(R u57 Z2941 57),(R (R Z7703 u95 95) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4622 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4739 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z5219,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,Z6154,Z1928,Z1928⟩,⟨(R u57 Z3034 57),(R Z7825 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z4819 u12 12) u76 76) u112 112),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1126 u94 94),(R Z5401 u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u98 Z2171 98),Z6841,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3501⟩,⟨⟨Z473,Z4927,Z473,Z473⟩,⟨Z1363,(R Z5559 u112 112),Z1363,Z1363⟩,⟨(R u127 (R u111 Z2446 111) 127),Z7082,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3722⟩,⟨⟨(R Z704 u94 94),(R Z5085 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u98 Z1754 98),(R Z5754 u112 112),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2686,Z7496,Z2686,Z2686⟩,(R (R Z4037 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,Z5274,Z982,Z982⟩,⟨Z1966,Z6718,Z1966,Z1966⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R (R Z4852 u12 12) u76 76) u112 112),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1182,(R Z5457 u112 112),Z1182,Z1182⟩,⟨(R u111 Z2228 111),Z6886,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3547⟩,⟨⟨Z531,Z4976,Z531,Z531⟩,⟨(R (R Z1415 u12 12) u32 32),Z5663,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u121 Z2547 121),(R Z7126 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3787⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z5127 u84 84),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1789,Z5781,Z1789,Z1789⟩,⟨(R u126 Z2807 126),Z7572,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4243⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4780 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z5308,Z1051,Z1051⟩,⟨Z2068,Z6775,Z2068,Z2068⟩,Z3373⟩,⟨⟨(R u71 Z365 71),(R (R Z4874 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),Z5482,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2271,Z6928,Z2271,Z2271⟩,Z3593⟩,⟨⟨Z629,(R Z5036 u112 112),Z629,Z629⟩,⟨(R (R Z1575 u32 32) u63 63),Z5682,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨Z2616,(R Z7285 u116 116),Z2616,Z2616⟩,Z3840⟩,⟨⟨(R u65 Z853 65),(R Z5151 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,Z5812,Z1826,Z1826⟩,⟨Z2878,(R Z7625 u116 116),Z2878,Z2878⟩,Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4799 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5360,Z1088,Z1088⟩,⟨(R u121 Z2121 121),Z6808,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3427⟩,⟨⟨(R u65 Z424 65),(R (R Z4894 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1312 u58 58),Z5523,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u111 Z2325 111),Z6986,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3670⟩,⟨⟨Z663,(R Z5063 u84 84),Z663,Z663⟩,⟨(R u65 Z1698 65),Z5705,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,(R Z7393 u116 116),Z2670,Z2670⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨Z907,(R Z5180 u84 84),Z907,Z907⟩,⟨Z1862,(R Z5843 u112 112),Z1862,Z1862⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7723,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4651 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4746 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z5249,Z969,Z969⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z6394 u116 116),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R u64 Z3090 64),(R Z7838 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4823 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5419,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u98 Z2180 98),(R Z6849 u95 95),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3512⟩,⟨⟨Z486,Z4934,Z486,Z486⟩,⟨Z1375,(R Z5568 u112 112),Z1375,Z1375⟩,⟨(R u64 Z2474 64),Z7091,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3738⟩,⟨⟨(R u7 Z713 7),(R Z5092 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1758 98),Z5762,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7508,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,Z5283,Z986,Z986⟩,⟨(R u7 Z1981 7),Z6732,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3319⟩,⟨⟨(R u7 Z337 7),(R (R Z4860 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u32 32),Z5465,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2242,Z6890,Z2242,Z2242⟩,Z3563⟩,⟨⟨(R Z540 u76 76),(R Z4995 u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1433 96),Z5668,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2556,Z7163,Z2556,Z2556⟩,Z3803⟩,⟨⟨(R u96 Z798 96),(R (R Z5131 u84 84) u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1794,Z5790,Z1794,Z1794⟩,⟨(R u126 Z2815 126),Z7583,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z4785 u12 12) u76 76),Z141,Z141⟩,⟨Z1058,Z5321,Z1058,Z1058⟩,⟨(R (R Z2078 u103 103) u112 112),Z6788,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,Z3382⟩,⟨⟨(R u71 Z369 71),(R (R Z4879 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1268 121),(R Z5489 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6942,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3609⟩,⟨⟨Z637,(R Z5040 u112 112),Z637,Z637⟩,⟨(R u96 Z1649 96),(R Z5688 u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2635 u55 55),Z7302,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3859⟩,⟨⟨Z864,(R Z5157 u84 84),Z864,Z864⟩,⟨Z1836,(R Z5819 u112 112),Z1836,Z1836⟩,⟨(R (R Z2901 u54 54) u55 55),(R Z7641 u116 116),(R (R Z2901 u54 54) u55 55),(R (R Z2901 u54 54) u55 55)⟩,Z4543⟩⟩,⟨⟨⟨Z267,(R (R Z4805 u12 12) u76 76),Z267,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5375 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z6813,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3446⟩,⟨⟨(R u65 Z431 65),(R (R Z4899 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1317,Z5527,Z1317,Z1317⟩,⟨(R u111 Z2336 111),Z7022,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3675⟩,⟨⟨Z680,(R Z5067 u84 84),Z680,Z680⟩,⟨(R u65 Z1704 65),Z5715,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,Z7417,Z2674,Z2674⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R Z911 u84 84),(R Z5187 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1893,(R Z5848 u112 112),Z1893,Z1893⟩,⟨(R u121 Z2962 121),(R (R Z7739 u95 95) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30313 ok30313)
