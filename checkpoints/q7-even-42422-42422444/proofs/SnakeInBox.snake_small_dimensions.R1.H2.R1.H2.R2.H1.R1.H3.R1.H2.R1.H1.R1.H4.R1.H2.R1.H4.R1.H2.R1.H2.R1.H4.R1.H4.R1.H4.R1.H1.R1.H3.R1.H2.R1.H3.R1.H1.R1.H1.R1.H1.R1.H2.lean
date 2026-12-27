import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29529 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125357211287616) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 1035940071326974010) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430150867) (lf 1130494776941264932) (lf 14430150867) (lf 14430150867)) (node (lf 3195163) (lf 7382630470) (lf 3195163) (lf 3195163))) (node (node (lf 106507) (lf 7527091322972686172188) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 1035937873914544200) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 138001863196740) (lf 50033349713947) (lf 50033349713947)) (lf 3391835)) (node (node (lf 12013723795) (lf 116556688949288) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956087) (lf 1117021358905032810) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400238163494748198) (lf 882780299124572168) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 810733704162213916)) (node (node (lf 2214846491) (lf 900818889976905780) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 1103486372243030036) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798647) (lf 882786896194338836) (lf 7986798647) (lf 7986798647)) (lf 12885426216))) (node (node (node (lf 1204363) (lf 123158993305676) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 1053967664244621370) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307530389) (lf 1103503965503078436) (lf 119311307530389) (lf 119311307530389)) (lf 3195179)) (node (node (lf 112711552835717) (lf 981870489130188828) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 9150566961834990714964) (lf 31339772698647) (lf 31339772698647)) (node (lf 105785658223678075989245982) (lf 134703731294282) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3359083)) (node (node (lf 810733704834072708) (lf 1053968763756265512) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953575609) (lf 137997836664840) (lf 12953575609) (lf 12953575609)) (node (lf 1630363545429098570) (lf 7969660049559096819724) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 98964502642699)) (node (node (lf 999903581552459926) (lf 900819985864540214) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 58829979607107) (lf 1130493676490096662) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523735135) (lf 828746999200677914) (lf 8523735135) (lf 8523735135)) (lf 116559775957036))) (node (node (node (lf 4630683653) (lf 126458199326806) (lf 4630683653) (lf 4630683653)) (node (lf 11611234445) (lf 9150548936441364922432) (lf 11611234445) (lf 11611234445)) (node (lf 9076798002144061571222) (lf 1130525563401519142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391803)) (node (node (lf 1695889) (lf 1035922479140667432) (lf 1695889) (lf 1695889)) (node (lf 1515577) (lf 1008923972731666518) (lf 1515577) (lf 1515577)) (node (lf 1843422) (lf 7231790284410349322248) (lf 1843422) (lf 1843422)) (lf 3449251)) (node (node (lf 963857191810515078) (lf 864785694911365164) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926090784102505085681668) (lf 1130493675819008012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811091) (lf 972854491231813644) (lf 811091) (lf 811091)) (lf 1035947770391609434)) (node (node (lf 12013854883) (lf 8633977046484216512566) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 137998776516630) (lf 1679437) (lf 1679437)) (node (lf 3285391) (lf 8191327236412815376420) (lf 3285391) (lf 3285391)) (lf 126455917625396))) (node (node (node (lf 581639) (lf 128658162139236) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 8265096218100487585864) (lf 12819226791) (lf 12819226791)) (node (lf 136903762043093) (lf 1103492971728814136) (lf 136903762043093) (lf 136903762043093)) (lf 3342663)) (node (node (lf 5435957257) (lf 8456192040) (lf 5435957257) (lf 5435957257)) (node (lf 136902151184565) (lf 1117012562812010586) (lf 136902151184565) (lf 136902151184565)) (node (lf 8634112179769926238370) (lf 7231871349203642138632) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 14227767307)) (node (node (lf 8043492070650799079562) (lf 1026915281496997932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7822338331541218279556) (lf 1103500665357533196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859795) (lf 828743699054985236) (lf 1859795) (lf 1859795)) (lf 10469457948)) (node (node (lf 125906229436549) (lf 8634112154473037873206) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731147) (lf 134701180551200) (lf 7449731147) (lf 7449731147)) (node (lf 3162383) (lf 972878680487936056) (lf 3162383) (lf 3162383)) (lf 12885426234)))) (node (node (node (node (lf 286739) (lf 12885934144) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 1117009263874179130) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698602707) (lf 1130504672546062372) (lf 14698602707) (lf 14698602707)) (lf 3211553)) (node (node (lf 1155211) (lf 9150449837458353291292) (lf 1155211) (lf 1155211)) (node (lf 1387139475112869924) (lf 8634085144969901506636) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610245066907) (lf 134703328641092) (lf 122610245066907) (lf 122610245066907)) (lf 3539291)) (node (node (lf 1220629) (lf 1117010363385823272) (lf 1220629) (lf 1220629)) (node (lf 96114251527134608856825886) (lf 1130485978969063432) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16711999717) (lf 999873890375745544) (lf 16711999717) (lf 16711999717)) (lf 116553870016523)) (node (node (lf 2080595991) (lf 963869284760207412) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 134700107087892) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781975) (lf 972858889278717972) (lf 16577781975) (lf 16577781975)) (lf 14630469672))) (node (node (node (lf 1597587) (lf 13691240524) (lf 1597587) (lf 1597587)) (node (lf 96218878664867) (lf 126452293746746) (lf 96218878664867) (lf 96218878664867)) (node (lf 1098997070630109332) (lf 1130496976098770982) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3457325)) (node (node (lf 7527046280383705464964) (lf 9150611967044938924060) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407855654) (lf 1026937271729553492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008928926708973774) (lf 138003608223824) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3539307)) (node (node (lf 7822230220957683957892) (lf 7379508371979579588652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 5033730115) (lf 1103500665089097736) (lf 5033730115) (lf 5033730115)) (node (lf 137454725906602) (lf 7010456379322219577356) (lf 137454725906602) (lf 137454725906602)) (lf 128652189450298)) (node (node (lf 87046201075363972919820304) (lf 1035927976698921014) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99740291233317385788735498) (lf 1103483073842315286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1040505) (lf 5369282592) (lf 1040505) (lf 1040505)) (lf 126455380754476))) (node (node (node (lf 11074084997) (lf 123159932829786) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 8412724209487914467392) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 1130507971483648042) (lf 53332287348821) (lf 53332287348821)) (lf 3522875)) (node (node (lf 1302663) (lf 963869282075574312) (lf 1302663) (lf 1302663)) (node (lf 35737953558569) (lf 9150639020528540401750) (lf 35737953558569) (lf 35737953558569)) (node (lf 7181475939) (lf 5682272789415183171592) (lf 7181475939) (lf 7181475939)) (lf 3219847)) (node (node (lf 1269787) (lf 8043735273822407524396) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 1130496974353940492) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023669) (lf 7010591487311040937996) (lf 2023669) (lf 2023669)) (lf 125352782102539)) (node (node (lf 1351717) (lf 918834387998048310) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 1130493676758532122) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178761) (lf 972868784883286054) (lf 3178761) (lf 3178761)) (lf 12214288438))) (node (node (node (lf 1122313) (lf 136354877866086) (lf 1122313) (lf 1122313)) (node (lf 1581229) (lf 8412679177889687191624) (lf 1581229) (lf 1581229)) (node (lf 123709622493385) (lf 1103500668310323256) (lf 123709622493385) (lf 123709622493385)) (lf 3244369)) (node (node (lf 1187977) (lf 105561572507688) (lf 1187977) (lf 1187977)) (node (lf 136352328261814) (lf 8634112177562782056544) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603336999258325028) (lf 7010591485112017682440) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 15033171979)) (node (node (lf 1286173) (lf 9150404814656219037748) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167501956) (lf 137998105427980) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040053) (lf 81369229426708) (lf 2040053) (lf 2040053)) (lf 117658213859356)) (node (node (lf 1026919682161262724) (lf 1116992771602710582) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14966972619) (lf 134702522892320) (lf 14966972619) (lf 14966972619)) (node (lf 3293455) (lf 972878680488017976) (lf 3293455) (lf 3293455)) (lf 15033172026)))) (node (node (node (node (lf 1106053) (lf 123158724870216) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 1053959967663112250) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698569875) (lf 1130511269615927332) (lf 14698569875) (lf 14698569875)) (lf 3195173)) (node (node (lf 1155085) (lf 8486421093999130017820) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 1035940072937799756) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126020317460381850) (lf 16844980294) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375461)) (node (node (lf 10182981059645553156100) (lf 1117012562409111592) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 106115691372703) (lf 1130493675550572552) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711999689) (lf 74774173319176) (lf 16711999689) (lf 16711999689)) (lf 810742494416699399)) (node (node (lf 6375596055) (lf 8412724202890844700724) (lf 6375596055) (lf 6375596055)) (node (lf 13490495625) (lf 134700107169812) (lf 13490495625) (lf 13490495625)) (node (lf 2039929) (lf 747682203089240090) (lf 2039929) (lf 2039929)) (lf 15704342568))) (node (node (node (lf 872488965) (lf 125358553464916) (lf 872488965) (lf 872488965)) (node (lf 1053936882281627786) (lf 7896107289032050409536) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1761367) (lf 1103489671985922086) (lf 1761367) (lf 1761367)) (lf 3424565)) (node (node (lf 385035) (lf 1053928083168247836) (lf 385035) (lf 385035)) (node (lf 101717107859607) (lf 1117009264277127252) (lf 101717107859607) (lf 101717107859607)) (node (lf 1004422578034032798) (lf 138003608354910) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3482023)) (node (node (lf 10256777031044682629126) (lf 8264952087519248678956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235326147) (lf 1103463281961631756) (lf 15235326147) (lf 15235326147)) (node (lf 61030076833871) (lf 7969687071156861091852) (lf 61030076833871) (lf 61030076833871)) (lf 1008911876090232843)) (node (node (lf 2617548835) (lf 7379562420672666271798) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 1130511268676403222) (lf 129206375243971) (lf 129206375243971)) (node (lf 991297) (lf 828752496087728164) (lf 991297) (lf 991297)) (lf 105565196386356))) (node (node (node (lf 13221601413) (lf 136354072559706) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 9150611986836148224064) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 138000118448170) (lf 66526963769431) (lf 66526963769431)) (lf 3350935)) (node (node (lf 1695903) (lf 981884780365135912) (lf 1695903) (lf 1695903)) (node (lf 66524816023605) (lf 8634085152666482901082) (lf 66524816023605) (lf 66524816023605)) (node (lf 15772459235) (lf 6789095448238279049224) (lf 15772459235) (lf 15772459235)) (lf 10470088732)) (node (node (lf 50031738740763) (lf 8265105209906579554348) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 1103489670241091596) (lf 125907840344261) (lf 125907840344261)) (node (lf 2007219) (lf 6789095454835348815892) (lf 2007219) (lf 2007219)) (lf 1117021359777448042)) (node (node (lf 55528894341157) (lf 963870384271835190) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758922892) (lf 1130504671874973722) (lf 13758922892) (lf 13758922892)) (node (lf 3293449) (lf 855785088968278072) (lf 3293449) (lf 3293449)) (lf 117659958689846))) (node (node (node (lf 9740205152083120300038) (lf 16644030584) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1466419) (lf 8265123239698251857992) (lf 1466419) (lf 1466419)) (node (lf 9150593986187843240136) (lf 1130511271360757822) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3391829)) (node (node (lf 3422724115) (lf 1117002666804314152) (lf 3422724115) (lf 3422724115)) (node (lf 1414164371814629418) (lf 1117015861346893920) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369543845) (lf 828737103596027912) (lf 15369543845) (lf 15369543845)) (lf 15704342539)) (node (node (lf 18143888187405) (lf 8633941016587685855284) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 134700106776596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523817079) (lf 738671707447132180) (lf 8523817079) (lf 8523817079)) (lf 126454307012636)) (node (node (lf 30239724216359) (lf 1116998268757737530) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396644407632502292496) (lf 138001863180320) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3227925) (lf 104458973921342) (lf 3227925) (lf 3227925)) (lf 16643981370)))) (node (node (node (node (lf 1597573) (lf 136352864600136) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 1053962166686400570) (lf 32438747504683) (lf 32438747504683)) (node (lf 1531272257522515988) (lf 1130514568150859812) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3309863)) (node (node (lf 81000834017446539126980612) (lf 8412670146501176623132) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 8412679184486756958292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701911) (lf 16442572870) (lf 69825498701911) (lf 69825498701911)) (lf 3506533)) (node (node (lf 99516339626117) (lf 123153758814248) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565935485086) (lf 1130504670667014152) (lf 105565935485086) (lf 105565935485086)) (node (lf 2040009) (lf 6124985642184786214924) (lf 2040009) (lf 2040009)) (lf 1116987273641295883)) (node (node (lf 14966579355) (lf 8634112153373526245428) (lf 14966579355) (lf 14966579355)) (node (lf 50032947060803) (lf 137998642298900) (lf 50032947060803) (lf 50032947060803)) (node (lf 1121531563521802424) (lf 84667093221402) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 100067101294636))) (node (node (node (lf 1409392645) (lf 14228111444) (lf 1409392645) (lf 1409392645)) (node (lf 164929764409380) (lf 918839885556187200) (lf 164929764409380) (lf 164929764409380)) (node (lf 119311441748119) (lf 1103492970520854566) (lf 119311441748119) (lf 119311441748119)) (lf 3359031)) (node (node (lf 1187979) (lf 918828887084204072) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925142) (lf 9150566962934502342742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287299617) (lf 5682263782215928414216) (lf 53332287299617) (lf 53332287299617)) (lf 3506547)) (node (node (lf 100615985488019) (lf 819749698637578284) (lf 100615985488019) (lf 100615985488019)) (node (lf 55530505150531) (lf 1130488178260787212) (lf 55530505150531) (lf 55530505150531)) (node (lf 13503584176538181550126) (lf 855760899175350284) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1008923970718318603)) (node (node (lf 11476967587) (lf 9150449851752004452406) (lf 11476967587) (lf 11476967587)) (node (lf 8634004080183119200394) (lf 134700241387542) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3195139) (lf 855774093852000292) (lf 3195139) (lf 3195139)) (lf 117659824472116))) (node (node (node (lf 1105927) (lf 128657893703776) (lf 1105927) (lf 1105927)) (node (lf 1433767) (lf 9150639008433912496192) (lf 1433767) (lf 1433767)) (node (lf 66526426865737) (lf 1130507972423172152) (lf 66526426865737) (lf 66526426865737)) (lf 3211591)) (node (node (lf 1140957193) (lf 109955995090984) (lf 1140957193) (lf 1140957193)) (node (lf 11511308769138242404392) (lf 8634112174264247173210) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15504007363) (lf 972852292208558088) (lf 15504007363) (lf 15504007363)) (lf 1138728)) (node (node (lf 85232590957989897477251082) (lf 8412724198492798189612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289221) (lf 1103492968776024076) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023603) (lf 693635711844433940) (lf 2023603) (lf 2023603)) (lf 10469310492)) (node (node (lf 125906229436579) (lf 981884782781349942) (lf 125906229436579) (lf 125906229436579)) (node (lf 6376005711) (lf 1130514567479771162) (lf 6376005711) (lf 6376005711)) (node (lf 3244301) (lf 882806687403638840) (lf 3244301) (lf 3244301)) (lf 126456051843126))) (node (node (node (lf 109960357789828) (lf 1116978477548240924) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282405043) (lf 1008916276150272072) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867454570696) (lf 1130522266477199422) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3539285)) (node (node (lf 10403094675) (lf 1053954470104891432) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 1117018060370149476) (lf 35738356244535) (lf 35738356244535)) (node (lf 65428391780423) (lf 855758700689211400) (lf 65428391780423) (lf 65428391780423)) (lf 1106046)) (node (node (lf 10537353356) (lf 7896107282434980642868) (lf 10537353356) (lf 10537353356)) (node (lf 44535120453701) (lf 1130494775867523092) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800679) (lf 7231952420594004721684) (lf 8523800679) (lf 8523800679)) (lf 11543085096)) (node (node (lf 88859811120685952419553286) (lf 1035937872303685690) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5839167571) (lf 16844980256) (lf 5839167571) (lf 5839167571)) (node (lf 3227927) (lf 972885277557702724) (lf 3227927) (lf 3227927)) (lf 116561118134336))))) (node (node (node (node (node (lf 286725) (lf 126456722931776) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 1053954470104891450) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 1103475378200330276) (lf 14698586323) (lf 14698586323)) (node (lf 3244315) (lf 999917870841004102) (lf 3244315) (lf 3244315))) (node (node (lf 221195) (lf 1008892084880883740) (lf 221195) (lf 221195)) (node (lf 1482805) (lf 1117002667207360584) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275530) (lf 134703328395332) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440987)) (node (node (lf 14161207443) (lf 981902372551442472) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705591) (lf 1130480481410842632) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007335) (lf 7969876220142187741192) (lf 15504007335) (lf 15504007335)) (lf 85771235573788)) (node (node (lf 2214846487) (lf 7896161325630509187124) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964745) (lf 1130507970007253012) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986667575) (lf 7969876226739257507860) (lf 7986667575) (lf 7986667575)) (lf 13422362664))) (node (node (node (lf 1335435) (lf 125358016593996) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1117018059967332410) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 1130525563267301412) (lf 117112149942421) (lf 117112149942421)) (lf 3244331)) (node (node (lf 112711552966797) (lf 8412724189696705167388) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680295) (lf 9150593983432754987092) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025195679) (lf 138002266177610) (lf 123710025195679) (lf 123710025195679)) (lf 3391851)) (node (node (lf 954848892909928580) (lf 1117021358502264872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953567416) (lf 1130514566271811592) (lf 12953567416) (lf 12953567416)) (node (lf 1630363545429098538) (lf 6051225687487578062860) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 126452897726522)) (node (node (lf 53330676293661) (lf 918834384642457654) (lf 53330676293661) (lf 53330676293661)) (node (lf 99739700883462732043010058) (lf 1103473178237517846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735103) (lf 8191327230915257237530) (lf 8523735103) (lf 8523735103)) (lf 117659287601196))) (node (node (node (lf 4630814725) (lf 128657222615126) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 963875881829974080) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108004270019068054) (lf 137999850258470) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3440955)) (node (node (lf 1302667) (lf 1053936877918584872) (lf 1302667) (lf 1302667)) (node (lf 35737953558581) (lf 9150611998930776129622) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843416) (lf 666607516339306504) (lf 1843416) (lf 1843416)) (lf 3473785)) (node (node (lf 963870385950048390) (lf 9150485875051465343020) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681079912863791333380) (lf 1103473177566429196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811059) (lf 6125057699778824273932) (lf 811059) (lf 811059)) (lf 1053962168901124186)) (node (node (lf 15235080355) (lf 900819989488533558) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 134700509429786) (lf 44535388921925) (lf 44535388921925)) (node (lf 3318163) (lf 882796791798988838) (lf 3318163) (lf 3318163)) (lf 128654940913716))) (node (node (node (lf 1122439) (lf 136354743648356) (lf 1122439) (lf 1122439)) (node (lf 1433773) (lf 954873080621727816) (lf 1433773) (lf 1433773)) (node (lf 123709622509769) (lf 1130514569493037112) (lf 123709622509769) (lf 123709622509769)) (lf 3195211)) (node (node (lf 5436088337) (lf 1008911876090232872) (lf 5436088337) (lf 5436088337)) (node (lf 105565532897460) (lf 8634103170363527299168) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876069) (lf 747672309632122888) (lf 1876069) (lf 1876069)) (lf 14228217940)) (node (node (lf 981871590655615114) (lf 8634112148975479734316) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8412634141899923931268) (lf 1103503963892465676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859763) (lf 855765297221861396) (lf 1859763) (lf 1859763)) (lf 105563585773596)) (node (node (lf 810742502000967812) (lf 9150620988537844842550) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6375989319) (lf 137999715434528) (lf 6375989319) (lf 6375989319)) (node (lf 3211535) (lf 999900278654812216) (lf 3211535) (lf 3211535)) (lf 13422362682)))) (node (node (node (node (lf 548883) (lf 112163608428616) (lf 548883) (lf 548883)) (node (lf 31338833174565) (lf 116556688949306) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430134467) (lf 1103486373316771876) (lf 14430134467) (lf 14430134467)) (lf 3244321)) (node (node (lf 1269899) (lf 864776898818342940) (lf 1269899) (lf 1269899)) (node (lf 1387139475112869908) (lf 9150593979034708475980) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610245001371) (lf 138001863524420) (lf 122610245001371) (lf 122610245001371)) (lf 3277151)) (node (node (lf 46732801187861) (lf 117656200593448) (lf 46732801187861) (lf 46732801187861)) (node (lf 96114251527134608588390430) (lf 1130488177992351752) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504023753) (lf 74774173237256) (lf 15504023753) (lf 15504023753)) (lf 119856096297000)) (node (node (lf 4228112411) (lf 8412697181293080428596) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852041) (lf 137998641971220) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781943) (lf 8191093041535610290198) (lf 16577781943) (lf 16577781943)) (lf 15033172008))) (node (node (node (lf 1597603) (lf 117661971955796) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 1117021358502264890) (lf 129204227498147) (lf 129204227498147)) (node (lf 9002984002601856041108) (lf 1103483074916057126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3522861)) (node (node (lf 7527046286980976582794) (lf 1026906485403975708) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101717107957911) (lf 9150621005030519259220) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008928926708973726) (lf 16845226064) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3162479)) (node (node (lf 954862087519248516) (lf 7822230229749414133804) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 5033746499) (lf 1130522262853320712) (lf 5033746499) (lf 5033746499)) (node (lf 137454725709994) (lf 7231817308207136849932) (lf 137454725709994) (lf 137454725709994)) (lf 136347495383051)) (node (node (lf 10625756967207516225552) (lf 1053942375476838454) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 113813212455107) (lf 1130504671606538262) (lf 113813212455107) (lf 113813212455107)) (node (lf 1040481) (lf 118753161953312) (lf 1040481) (lf 1040481)) (lf 136350985551916))) (node (node (node (lf 13221568645) (lf 125358956118106) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 8634085138372831739968) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 1130511270018580522) (lf 48934106603593) (lf 48934106603593)) (lf 3211583)) (node (node (lf 1433735) (lf 981883680853491752) (lf 1433735) (lf 1433735)) (node (lf 66524816023607) (lf 1117010363788755030) (lf 66524816023607) (lf 66524816023607)) (node (lf 6778806339) (lf 6789077433839769534472) (lf 6778806339) (lf 6778806339)) (lf 3416479)) (node (node (lf 32437539397651) (lf 8412670155297269645356) (lf 32437539397651) (lf 32437539397651)) (node (lf 125907840311491) (lf 1103483073171226636) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056437) (lf 8191264172823892541452) (lf 2056437) (lf 2056437)) (lf 1117019160754192486)) (node (node (lf 29140078370853) (lf 954863185017077814) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758972100) (lf 1130494776270176282) (lf 13758972100) (lf 13758972100)) (node (lf 3211529) (lf 999890383050162214) (lf 3211529) (lf 3211529)) (lf 105565330604086))) (node (node (node (lf 9740061023700435124228) (lf 15436071014) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417361) (lf 8486466154184659615816) (lf 1417361) (lf 1417361)) (node (lf 136904298930389) (lf 1103503966845255736) (lf 136904298930389) (lf 136904298930389)) (lf 3260753)) (node (node (lf 1204243) (lf 963880277192015912) (lf 1204243) (lf 1204243)) (node (lf 136352328261812) (lf 1035951068054077536) (lf 136352328261812) (lf 136352328261812)) (node (lf 1603336999258325028) (lf 7231952413996934955016) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 15301959780)) (node (node (lf 18143888236565) (lf 98964502691892) (lf 18143888236565) (lf 18143888236565)) (node (lf 47834058006599) (lf 1130485979774369812) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007269) (lf 972858889278324756) (lf 2007269) (lf 2007269)) (lf 119857237147676)) (node (node (lf 1026919682631049348) (lf 900825483422728250) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14899863754) (lf 138001057775648) (lf 14899863754) (lf 14899863754)) (node (lf 3326223) (lf 999900278654894136) (lf 3326223) (lf 3326223)) (lf 15301640250)))) (node (node (node (node (lf 1138821) (lf 125357748158536) (lf 1138821) (lf 1138821)) (node (lf 1333096278779019300) (lf 117656200593466) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8043744303020015894674) (lf 134701180829732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162407)) (node (node (lf 42334217805837) (lf 8633995046589074866204) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 1053954471447314508) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 134704670638150) (lf 1826911) (lf 1826911)) (lf 3391845)) (node (node (lf 99516339626131) (lf 119855223881768) (lf 99516339626131) (lf 99516339626131)) (node (lf 864796144030826654) (lf 1130494775062216712) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2040037) (lf 8191327221019652587528) (lf 2040037) (lf 2040037)) (lf 810742499986800684)) (node (node (lf 6375858207) (lf 9150593965840568942644) (lf 6375858207) (lf 6375858207)) (node (lf 14564270217) (lf 137998642053140) (lf 14564270217) (lf 14564270217)) (node (lf 1693419988264353848) (lf 828746997589868570) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 16643981352))) (node (node (node (lf 1409359877) (lf 126458065109076) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981793255562) (lf 9150485886046581620800) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48934106488855) (lf 1130511269750145062) (lf 48934106488855) (lf 48934106488855)) (lf 3473717)) (node (node (lf 385055) (lf 1116978477951549468) (lf 385055) (lf 385055)) (node (lf 105015642742935) (lf 8265123247394833252438) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 5460866824533992112136) (lf 1843297) (lf 1843297)) (lf 3359091)) (node (node (lf 10256777044238822162438) (lf 8486313016404165951532) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14161633475) (lf 1130484879725854732) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324303) (lf 738667307118886924) (lf 69826438324303) (lf 69826438324303)) (lf 1116998268757737483)) (node (node (lf 2885984291) (lf 7896071254737473241142) (lf 2885984291) (lf 2885984291)) (node (lf 129207314784459) (lf 134700241305622) (lf 129207314784459) (lf 129207314784459)) (node (lf 794689) (lf 828752496758816804) (lf 794689) (lf 794689)) (lf 109963242962996))) (node (node (node (lf 11074183301) (lf 14630764634) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 1026926276613275712) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 1130525563669954602) (lf 66526426882121) (lf 66526426882121)) (lf 3547567)) (node (node (lf 1695919) (lf 1026920777309929512) (lf 1695919) (lf 1695919)) (node (lf 66524279119913) (lf 9150593986731289870426) (lf 66524279119913) (lf 66524279119913)) (node (lf 15369789635) (lf 828737101985218568) (lf 15369789635) (lf 15369789635)) (lf 10469212171)) (node (node (lf 50031738707987) (lf 963864886713696300) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377215173) (lf 1130511268005314572) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056439) (lf 7010456383720266088468) (lf 2056439) (lf 2056439)) (lf 128651317035019)) (node (node (lf 88255274378863047984037892) (lf 8486484158687564480566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 1130507970409906202) (lf 1695823) (lf 1695823)) (node (lf 3326217) (lf 855785089639366712) (lf 3326217) (lf 3326217)) (lf 119858981978166))) (node (node (node (lf 79174032212100) (lf 810733698323644444) (lf 79174032212100) (lf 79174032212100)) (node (lf 3691421747) (lf 9150566955237920948296) (lf 3691421747) (lf 3691421747)) (node (lf 1008925627905638600) (lf 138001460543550) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3424597)) (node (node (lf 1812127763) (lf 109959619084328) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629402) (lf 8634112179761805312100) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1099004218327990436) (lf 7969822176946659196936) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 15704612970)) (node (node (lf 86322065875085) (lf 9150449850652492824628) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848774) (lf 137998641659924) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121147495) (lf 738671710131486740) (lf 8121147495) (lf 8121147495)) (lf 128653330300956)) (node (node (lf 56628540153895) (lf 105561572507706) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396644407632502259728) (lf 16442245152) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3277077) (lf 972881979022819390) (lf 3277077) (lf 3277077)) (lf 1032250)))) (node (node (node (node (lf 1204359) (lf 13422805064) (lf 1204359) (lf 1204359)) (node (lf 58827026571307) (lf 119855223881786) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531270608053633044) (lf 134701180911652) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3408169)) (node (node (lf 95118293082253) (lf 9150539909450900865052) (lf 95118293082253) (lf 95118293082253)) (node (lf 1098977826827436180) (lf 8486466160781729382484) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909938767) (lf 16845226054) (lf 52232909938767) (lf 52232909938767)) (lf 3539301)) (node (node (lf 117108525670533) (lf 1035953265466703912) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015575691422) (lf 1130507969201946632) (lf 105015575691422) (lf 105015575691422)) (node (lf 136354878750920) (lf 6789068428839538032652) (lf 136354878750920) (lf 136354878750920)) (lf 94567329153068)) (node (node (lf 12819095703) (lf 1035926878798266420) (lf 12819095703) (lf 12819095703)) (node (lf 58829040083011) (lf 1130488178931875862) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056427) (lf 84667764310042) (lf 2056427) (lf 2056427)) (lf 11543199788))) (node (node (node (lf 2483134469) (lf 119861129461846) (lf 2483134469) (lf 2483134469)) (node (lf 164929764409356) (lf 8265096213702441074752) (lf 164929764409356) (lf 164929764409356)) (node (lf 122610110881943) (lf 1130514568285077542) (lf 122610110881943) (lf 122610110881943)) (lf 3424567)) (node (node (lf 1187975) (lf 963864884028997672) (lf 1187975) (lf 1187975)) (node (lf 9076626847213796245654) (lf 981902374967394390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510223393) (lf 666607513789169672) (lf 6510223393) (lf 6510223393)) (lf 3252619)) (node (node (lf 118209782145171) (lf 94566456180780) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530505183301) (lf 134699569905676) (lf 55530505183301) (lf 55530505183301)) (node (lf 974947) (lf 882782497342226444) (lf 974947) (lf 974947)) (lf 117656200593419)) (node (node (lf 12013838499) (lf 864791192469504054) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478226456714) (lf 137998776270870) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3219847) (lf 8191237164420267802660) (lf 3219847) (lf 3219847)) (lf 119858847760436))) (node (node (node (lf 73735) (lf 136354475212896) (lf 73735) (lf 73735)) (node (lf 1564847) (lf 1053947874377547840) (lf 1564847) (lf 1564847)) (node (lf 66526963769417) (lf 1103489673193881656) (lf 66526963769417) (lf 66526963769417)) (lf 3227975)) (node (node (lf 2214731789) (lf 123151745237032) (lf 2214731789) (lf 2214731789)) (node (lf 106115288719541) (lf 1035947769519194202) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504007331) (lf 6789140484234552836104) (lf 15504007331) (lf 15504007331)) (lf 12080734260)) (node (node (lf 85232590957989897410068490) (lf 9150593961442522431532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311429) (lf 1130514566540247052) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056419) (lf 7969687075554907602964) (lf 2056419) (lf 2056419)) (lf 94568469331996)) (node (node (lf 99517413499013) (lf 1008906380545622070) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449747535) (lf 137999044706330) (lf 7449747535) (lf 7449747535)) (node (lf 3260685) (lf 7969876246530466807864) (lf 3260685) (lf 3260685)) (lf 128655075131446))) (node (node (node (lf 109960827576454) (lf 85770363011100) (lf 109960827576454) (lf 109960827576454)) (node (lf 12148170915) (lf 8486529204579442917448) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454554312) (lf 1130525565012131902) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3359063)) (node (node (lf 12013707411) (lf 1117004865827602472) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244527) (lf 9150639029324633423974) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029808136231) (lf 855758701360300040) (lf 61029808136231) (lf 61029808136231)) (lf 1032203)) (node (node (lf 86321998758028) (lf 8043681235024925491252) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933166964805) (lf 1130496974890811412) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523800663) (lf 828743699994705940) (lf 8523800663) (lf 8523800663)) (lf 12080021544)) (node (node (lf 88859811120685952352403462) (lf 1053952271081603130) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107603027) (lf 138003608223776) (lf 6107603027) (lf 6107603027)) (node (lf 3277079) (lf 972885277557784644) (lf 3277079) (lf 3277079)) (lf 117660629778496))))) (node (node (node (node (node (lf 548869) (lf 128655746220096) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 112158642372666) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916739) (lf 1130496975964553252) (lf 14295916739) (lf 14295916739)) (node (lf 3277083) (lf 999917870841004112) (lf 3277083) (lf 3277083))) (node (node (lf 352267) (lf 8043645193033766928412) (lf 352267) (lf 352267)) (node (lf 31339638579237) (lf 8412670172889455689804) (lf 31339638579237) (lf 31339638579237)) (node (lf 1558297154224275482) (lf 138001863278660) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3473755)) (node (node (lf 14161240211) (lf 1035945568885194792) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705583) (lf 1103463281693196296) (lf 69823216705583) (lf 69823216705583)) (node (lf 135255434215590) (lf 74772159971336) (lf 135255434215590) (lf 135255434215590)) (lf 918820090991050759)) (node (node (lf 4228128799) (lf 8486457135990288580660) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852101) (lf 1103489670777962516) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712130775) (lf 81369229738004) (lf 16712130775) (lf 16712130775)) (lf 14227767336))) (node (node (node (lf 1597579) (lf 128656551526476) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 1053968763756265530) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307415701) (lf 134701181157412) (lf 119311307415701) (lf 119311307415701)) (lf 3260715)) (node (node (lf 6346382602072256233604) (lf 9150593952646429409308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 1008922873220038740) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025162959) (lf 134704670638160) (lf 123710025162959) (lf 123710025162959)) (lf 3441003)) (node (node (lf 954862087519248530) (lf 136347898544168) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1597507) (lf 134699301863432) (lf 1597507) (lf 1597507)) (node (lf 1630361895557480490) (lf 6125012663782550487052) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126453166161978)) (node (node (lf 10625612834976808796176) (lf 963870381587251254) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99740291179273090748661770) (lf 1130494776001740822) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523604031) (lf 999889283538255904) (lf 8523604031) (lf 8523604031)) (lf 123156845821996))) (node (node (node (lf 9463472261) (lf 136353804124246) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 8486484164185122619456) (lf 11611185293) (lf 11611185293)) (node (lf 1108007568553951382) (lf 1103483075184492586) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3473723)) (node (node (lf 1433739) (lf 1116987273641295912) (lf 1433739) (lf 1433739)) (node (lf 31339772813353) (lf 9150621006130030886998) (lf 31339772813353) (lf 31339772813353)) (node (lf 1859683) (lf 666607517010395144) (lf 1859683) (lf 1859683)) (lf 3539321)) (node (node (lf 963870386419851398) (lf 8043699245025388494892) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 112713432342723) (lf 1130494775330652172) (lf 112713432342723) (lf 112713432342723)) (node (lf 679987) (lf 7010501415318493364236) (lf 679987) (lf 679987)) (lf 123153758814219)) (node (node (lf 12013887651) (lf 8486421108292781178934) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 137999044313114) (lf 44535388921869) (lf 44535388921869)) (node (lf 3350935) (lf 7969876236634862157862) (lf 3350935) (lf 3350935)) (lf 136351522422836))) (node (node (node (lf 1237127) (lf 15301853284) (lf 1237127) (lf 1237127)) (node (lf 1581231) (lf 8043744296414825070664) (lf 1581231) (lf 1581231)) (node (lf 136904298930391) (lf 134702523088952) (lf 136904298930391) (lf 136904298930391)) (lf 3178833)) (node (node (lf 9731940489) (lf 1053947873035026472) (lf 9731940489) (lf 9731940489)) (node (lf 1116998273120780468) (lf 9150612004428334268512) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 195719848542276) (lf 747672310303211528) (lf 195719848542276) (lf 195719848542276)) (lf 14630469643)) (node (node (lf 981870491076804746) (lf 1053936879261270060) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8412670170696942895236) (lf 1130525561656688652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1728691) (lf 882786895388737556) (lf 1728691) (lf 1728691)) (lf 109961632350236)) (node (node (lf 1026919682631049378) (lf 1035927978309894198) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7449731143) (lf 137999849668640) (lf 7449731143) (lf 7449731143)) (node (lf 3244303) (lf 101162452303928) (lf 3244303) (lf 3244303)) (lf 14227767354)))) (node (node (node (node (lf 548899) (lf 116561655005256) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 981902372551442490) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 1130507971080994852) (lf 14430134419) (lf 14430134419)) (lf 3277089)) (node (node (lf 1400971) (lf 9150485866255372320796) (lf 1400971) (lf 1400971)) (node (lf 1387137825643986964) (lf 9150611993433217990732) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1126021967331868874) (lf 138002265882694) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3318163)) (node (node (lf 10182836931262867980292) (lf 1008926169741606952) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 96114251522628260181950494) (lf 137997836353544) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 2040039) (lf 972852292208951304) (lf 2040039) (lf 2040039)) (lf 136347495235595)) (node (node (lf 6375596059) (lf 8486484157588052852788) (lf 6375596059) (lf 6375596059)) (node (lf 14564270277) (lf 1103492969312894996) (lf 14564270277) (lf 14564270277)) (node (lf 16577650871) (lf 8191327228716233981974) (lf 16577650871) (lf 16577650871)) (lf 15301640232))) (node (node (node (lf 7158066364012550996100) (lf 119860995244116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 128651317035066) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1098995421161226388) (lf 1130504672680280102) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3375413)) (node (node (lf 7527046286980775231620) (lf 8634112140179386712092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091751) (lf 1035944470984310868) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926708908190) (lf 138003205701720) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3285391)) (node (node (lf 1237015) (lf 7896017206044386557996) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 1130525561388253192) (lf 13624713411) (lf 13624713411)) (node (lf 1126029114627145898) (lf 693631313126834188) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 8456192011)) (node (node (lf 10625756967207516209168) (lf 1116992771199549494) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 120410416455883) (lf 1130507970141470742) (lf 120410416455883) (lf 120410416455883)) (node (lf 1040449) (lf 118753162035232) (lf 1040449) (lf 1040449)) (lf 11543756844))) (node (node (node (lf 10000375941) (lf 126458467762266) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 9150593972437638709312) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 138000118366250) (lf 66526426882133) (lf 66526426882133)) (lf 3244351)) (node (node (lf 1695879) (lf 1008905279020367912) (lf 1695879) (lf 1695879)) (node (lf 66524279136297) (lf 8412724223781565628506) (lf 66524279136297) (lf 66524279136297)) (node (lf 7181492323) (lf 675614715594063880) (lf 7181492323) (lf 7181492323)) (lf 3383707)) (node (node (lf 50029725442067) (lf 954857687458938924) (lf 50029725442067) (lf 50029725442067)) (node (lf 125908377182403) (lf 1130504670935449612) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007267) (lf 6051225691885624573972) (lf 2007267) (lf 2007267)) (lf 126452293746699)) (node (node (lf 55528357437477) (lf 8486466144289054965814) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758972044) (lf 1130496975293464602) (lf 13758972044) (lf 13758972044)) (node (lf 3227913) (lf 972868784883367974) (lf 3227913) (lf 3227913)) (lf 109963377180726))) (node (node (node (lf 9740205138888510980100) (lf 136355146301546) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581201) (lf 9150548940839411433544) (lf 1581201) (lf 1581201)) (node (lf 136903762026697) (lf 1130525564609478712) (lf 136903762026697) (lf 136903762026697)) (lf 3342673)) (node (node (lf 1543675923) (lf 1035937872303685672) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 9150639026026098540640) (lf 34638576050203) (lf 34638576050203)) (node (lf 195719848296484) (lf 828737102924939272) (lf 195719848296484) (lf 195719848296484)) (lf 15435874315)) (node (node (lf 18143888236557) (lf 8265006135112823734324) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687899719) (lf 1103466581033435156) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007253) (lf 6125057704176870785044) (lf 2007253) (lf 2007253)) (lf 123155772080156)) (node (node (lf 1368103) (lf 963875879145439290) (lf 1368103) (lf 1368103)) (node (lf 101553310987325458780586000) (lf 138001460477984) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178773) (lf 101162452385848) (lf 3178773) (lf 3178773)) (lf 15435874362)))) (node (node (node (node (lf 1204357) (lf 126457259802696) (lf 1204357) (lf 1204357)) (node (lf 10920724715757726105608) (lf 1008926169741606970) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1744981) (lf 137999715713060) (lf 1744981) (lf 1744981)) (lf 3227943)) (node (node (lf 80999653353768227677749252) (lf 9150503880653881835548) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1098979476296319140) (lf 1117004866230616140) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690034775) (lf 138003205521478) (lf 53332690034775) (lf 53332690034775)) (lf 3424613)) (node (node (lf 117108525670547) (lf 1026943867054456872) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935550638) (lf 1130496974085505032) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876169) (lf 972852293685411848) (lf 1876169) (lf 1876169)) (lf 810742500255236140)) (node (node (lf 10671579287) (lf 1008905281033994292) (lf 10671579287) (lf 10671579287)) (node (lf 118760746287240) (lf 1103500665894404116) (lf 118760746287240) (lf 118760746287240)) (node (lf 16712130777) (lf 855768595756744730) (lf 16712130777) (lf 16712130777)) (lf 1032232))) (node (node (node (lf 2483101701) (lf 128657088397396) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 900825487046672448) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 134701315047462) (lf 52232641372183) (lf 52232641372183)) (lf 3506485)) (node (node (lf 647199) (lf 864785690750451752) (lf 647199) (lf 647199)) (node (lf 7010591510958326464662) (lf 8412697199984778100822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338129) (lf 5682227753418909384712) (lf 6510338129) (lf 6510338129)) (lf 3391859)) (node (node (lf 10256777044239291965446) (lf 8633886968994110799916) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15235375299) (lf 1130485979237498892) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324271) (lf 747674506507845644) (lf 69826438324271) (lf 69826438324271)) (lf 1116998270033264704)) (node (node (lf 2886000675) (lf 8486367065097252634678) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478226456770) (lf 137998776188950) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 3162371) (lf 8191183121224739258404) (lf 3162371) (lf 3162371)) (lf 112162266251316))) (node (node (node (lf 13221666949) (lf 125359358771296) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 9150620994035402981440) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332425) (lf 138000118693930) (lf 53332287332425) (lf 53332287332425)) (lf 3178821)) (node (node (lf 7600842271574581133446) (lf 1116992771199516712) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 66524816023593) (lf 1008926171754922074) (lf 66524816023593) (lf 66524816023593)) (node (lf 15369789603) (lf 74771488571400) (lf 15369789603) (lf 15369789603)) (lf 10470121500)) (node (node (lf 85231410240267290920763402) (lf 8486484153190006341676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111478853765) (lf 134699570216972) (lf 117111478853765) (lf 117111478853765)) (node (lf 2023651) (lf 7231817312605183361044) (lf 2023651) (lf 2023651)) (lf 136347898544139)) (node (node (lf 99517413499043) (lf 8634058111277509328950) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436465227) (lf 1130511268944838682) (lf 5436465227) (lf 5436465227)) (node (lf 3178765) (lf 7969849224932702535736) (lf 3178765) (lf 3178765)) (lf 123157516910646))) (node (node (node (lf 900799099506311300) (lf 981870486713860124) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959857203) (lf 981894678385999944) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454570708) (lf 1130514569895690302) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3473749)) (node (node (lf 5570224147) (lf 981896874993221672) (lf 5570224147) (lf 5570224147)) (node (lf 1414162721943142426) (lf 9150621013826612281444) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892455) (lf 8191183105831576469512) (lf 1892455) (lf 1892455)) (lf 16644104312)) (node (node (lf 86321998758028) (lf 864790092957876276) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768159698950) (lf 1103472078591655956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147479) (lf 747678906701889556) (lf 8121147479) (lf 8121147479)) (lf 136349911810076)) (node (node (lf 88858040197222780681601030) (lf 963880277192015930) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396644407632368042000) (lf 16844898336) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3162391) (lf 972881979022901310) (lf 3162391) (lf 3162391)) (lf 109964048269376)))) (node (node (node (node (lf 1335431) (lf 116561923440716) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 1026943867054456890) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522401300) (lf 137999715794980) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3457321)) (node (node (lf 112710479126669) (lf 8486484144393913319452) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098979476296204436) (lf 9150548947436481200212) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825364451415) (lf 138002265931850) (lf 69825364451415) (lf 69825364451415)) (lf 3359079)) (node (node (lf 117110136348821) (lf 1053967664244621352) (lf 117110136348821) (lf 117110136348821)) (node (lf 1581121) (lf 1130511267736879112) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 7010429357724455305228) (lf 1925227) (lf 1925227)) (lf 981883684142137396)) (node (node (lf 14966579351) (lf 9150639001836842729524) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 137998775877654) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056411) (lf 972862187813208090) (lf 2056411) (lf 2056411)) (lf 105564659515436))) (node (node (node (lf 4630618117) (lf 123159664394326) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 9150539929242110165056) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804250415255) (lf 137999850012710) (lf 135804250415255) (lf 135804250415255)) (lf 3178809)) (node (node (lf 1302673) (lf 981879282806915112) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651826838) (lf 8412724221582542372950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101313240) (lf 6124985639985762959368) (lf 15101313240) (lf 15101313240)) (lf 3375481)) (node (node (lf 118209782210711) (lf 7379562415175108132908) (lf 118209782210711) (lf 118209782210711)) (node (lf 55531042054213) (lf 137998104789004) (lf 55531042054213) (lf 55531042054213)) (node (lf 974931) (lf 76970511826956) (lf 974931) (lf 974931)) (lf 1008926172627337306)) (node (node (lf 15235063971) (lf 7896107283534492270646) (lf 15235063971) (lf 15235063971)) (node (lf 8634058123378647646346) (lf 1130525562327777302) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3252619) (lf 90165322760228) (lf 3252619) (lf 3252619)) (lf 123157382692916))) (node (node (node (lf 188423) (lf 15033417824) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 1116998269160849472) (lf 11745452199) (lf 11745452199)) (node (lf 123709622509781) (lf 134702523007032) (lf 123709622509781) (lf 123709622509781)) (lf 3260743)) (node (node (lf 5435957261) (lf 128649974464552) (lf 5435957261) (lf 5435957261)) (node (lf 136901614297269) (lf 9150639022727563657306) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772442819) (lf 8191093033839028895752) (lf 15772442819) (lf 15772442819)) (lf 12214951990)) (node (node (lf 87421711769747) (lf 1008900882987483180) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377182341) (lf 134699570298892) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056403) (lf 738671705165398036) (lf 2056403) (lf 2056403)) (lf 98966515908636)) (node (node (lf 125906229502117) (lf 9150611981338590085174) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302214727) (lf 1130525562596212762) (lf 5302214727) (lf 5302214727)) (node (lf 3293453) (lf 909828284765225016) (lf 3293453) (lf 3293453)) (lf 136351656640566))) (node (node (node (lf 109960827576452) (lf 6715389547731715719196) (lf 109960827576452) (lf 109960827576452)) (node (lf 12148170899) (lf 9150611991234194735176) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 138001460871230) (lf 1794139) (lf 1794139)) (lf 3408215)) (node (node (lf 14161191059) (lf 112158642372648) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956091) (lf 1053968765098475622) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400242012121219142) (lf 7969849198544423469064) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 1138814)) (node (node (lf 10537304204) (lf 8486403092794760036404) (lf 10537304204) (lf 10537304204)) (node (lf 40136939708425) (lf 1103483073708097556) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800631) (lf 828743700665794580) (lf 8523800631) (lf 8523800631)) (lf 12214255656)) (node (node (lf 127005875298467) (lf 1117002666804314170) (lf 127005875298467) (lf 127005875298467)) (node (lf 5704933395) (lf 16845226016) (lf 5704933395) (lf 5704933395)) (node (lf 3293463) (lf 118753162035270) (lf 3293463) (lf 3293463)) (lf 119859653066816))))) (node (node (node (node (node (lf 286731) (lf 136352327729216) (lf 286731) (lf 286731)) (node (lf 1035927981531652230) (lf 1026937269984591930) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916691) (lf 1103483074781839396) (lf 14295916691) (lf 14295916691)) (node (lf 3178785) (lf 118754638495824) (lf 3178785) (lf 3178785))) (node (node (lf 614411) (lf 8265006121918684200988) (lf 614411) (lf 614411)) (node (lf 31339638464533) (lf 8412724216084984234060) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558295504352788506) (lf 1130525565414785092) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490139)) (node (node (lf 7748434236364146507923) (lf 1053959967663112232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96111964126363120197550110) (lf 1130484879457419272) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892581) (lf 972852292208869384) (lf 1892581) (lf 1892581)) (lf 1053928084040663068)) (node (node (lf 6375612447) (lf 954862085505450036) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 1130511268542185492) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130743) (lf 972858889278636052) (lf 16712130743) (lf 16712130743)) (lf 14362001448))) (node (node (node (lf 1335443) (lf 136353133035596) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 1117019159478976570) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1098997070630109380) (lf 137999716040740) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3391789)) (node (node (lf 7526974222789667537028) (lf 1008892086894460956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65425170161703) (lf 8634103163766457532500) (lf 65425170161703) (lf 65425170161703)) (node (lf 123710025162911) (lf 138003205521488) (lf 123710025162911) (lf 123710025162911)) (lf 3457387)) (node (node (lf 954862087049461892) (lf 810742494819418156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4765294659) (lf 137997836746760) (lf 4765294659) (lf 4765294659)) (node (lf 137454725906634) (lf 6789095450437302304780) (lf 137454725906634) (lf 137454725906634)) (lf 128649974464519)) (node (node (lf 10625756950164884652048) (lf 981884780365168694) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291233317385855918090) (lf 1130496975025029142) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438225983) (lf 101159767834656) (lf 69826438225983) (lf 69826438225983)) (lf 125355869110316))) (node (node (node (lf 10000343173) (lf 14362329174) (lf 10000343173) (lf 10000343173)) (node (lf 95119165653132) (lf 8634058116775067467840) (lf 95119165653132) (lf 95119165653132)) (node (lf 1777753) (lf 1130504672948715562) (lf 1777753) (lf 1777753)) (lf 3506491)) (node (node (lf 1695883) (lf 94566456066088) (lf 1695883) (lf 1695883)) (node (lf 66524279136309) (lf 1035945570495938646) (lf 66524279136309) (lf 66524279136309)) (node (lf 6913040483) (lf 7969660047360073564168) (lf 6913040483) (lf 6913040483)) (lf 3187075)) (node (node (lf 7896026205551422750854) (lf 7896161321232462676012) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111478853827) (lf 1103475376589717516) (lf 117111478853827) (lf 117111478853827)) (node (lf 1666396739890462770) (lf 7231871351402665394188) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1117018059967332363)) (node (node (lf 15235113123) (lf 8633995060882726027318) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 1103472078994309146) (lf 44535388872717) (lf 44535388872717)) (node (lf 3383707) (lf 91264834388006) (lf 3383707) (lf 3383707)) (lf 12080627764))) (node (node (node (lf 1368199) (lf 128658296356966) (lf 1368199) (lf 1368199)) (node (lf 12953428113) (lf 8265105225299742343240) (lf 12953428113) (lf 12953428113)) (node (lf 136903762043081) (lf 138001057972280) (lf 136903762043081) (lf 136903762043081)) (lf 3211601)) (node (node (lf 1187981) (lf 1116998268757737512) (lf 1187981) (lf 1187981)) (node (lf 136351858475188) (lf 1026943868799320160) (lf 136351858475188) (lf 136351858475188)) (node (lf 195719848542244) (lf 7969741112153366380552) (lf 195719848542244) (lf 195719848542244)) (lf 15033491552)) (node (node (lf 981871590588432522) (lf 1116987274044571692) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172895966150788) (lf 134699570544652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224480056518695862450) (lf 81368558338068) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 116558702215196)) (node (node (lf 1026915284114751620) (lf 1053942376819408950) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 138000118136864) (lf 7449862223) (lf 7449862223)) (node (lf 3260687) (lf 909828285167910968) (lf 3260687) (lf 3260687)) (lf 14362001466)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117661166649416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 1008923970718318650) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698569923) (lf 1103489671851704356) (lf 14698569923) (lf 14698569923)) (lf 3326241)) (node (node (lf 1663115) (lf 8265060165114212745244) (lf 1663115) (lf 1663115)) (node (lf 1387139475112755220) (lf 9150621000632472748108) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1126021967331868826) (lf 16442327110) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3514795)) (node (node (lf 10182981046450943836164) (lf 1053962166686400552) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691372719) (lf 1103472077786349576) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892553) (lf 999873890375827464) (lf 1892553) (lf 1892553)) (lf 8456044555)) (node (node (lf 4228112407) (lf 9150566944242804670516) (lf 4228112407) (lf 4228112407)) (node (lf 119310502109321) (lf 1130514567077117972) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117028512710705334) (lf 738675003700281370) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 15435874344))) (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (node (lf 1053937981860438154) (lf 136347898544186) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1098997070629994644) (lf 1130507971215212582) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3391797)) (node (node (lf 253969) (lf 9150638988642703196188) (lf 253969) (lf 253969)) (node (lf 105015777091735) (lf 1053958869493825620) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008928926440472734) (lf 134705073471582) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309935)) (node (node (lf 10256632915856606773254) (lf 8043591158634331406380) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161584323) (lf 137997836992520) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324327) (lf 693631313797922828) (lf 69826438324327) (lf 69826438324327)) (lf 9329164346)) (node (node (lf 1335331) (lf 100064014319670) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 1103489670912180246) (lf 129206509478091) (lf 129206509478091)) (node (lf 991329) (lf 7010591500505180471332) (lf 991329) (lf 991329)) (lf 100067638165556))) (node (node (node (lf 11074117765) (lf 128657491050586) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 1008911878103760960) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348809) (lf 1130514568553513002) (lf 53332287348809) (lf 53332287348809)) (lf 3277119)) (node (node (lf 1433759) (lf 98964502642728) (lf 1433759) (lf 1433759)) (node (lf 35737953542185) (lf 8486511200076538052698) (lf 35737953542185) (lf 35737953542185)) (node (lf 15504023779) (lf 693629111553441800) (lf 15504023779) (lf 15504023779)) (lf 1105931)) (node (node (lf 50031738724379) (lf 8043744281021662281772) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747322053) (lf 1130507969470382092) (lf 117111747322053) (lf 117111747322053)) (node (lf 2007251) (lf 6125012668180596998164) (lf 2007251) (lf 2007251)) (lf 1117021358502264843)) (node (node (lf 55528894308389) (lf 9150548930943806783542) (lf 55528894308389) (lf 55528894308389)) (node (lf 112713499443340) (lf 1103483074110750746) (lf 112713499443340) (lf 112713499443340)) (node (lf 3260681) (lf 8191327237512327004198) (lf 3260681) (lf 3260681)) (lf 116560447045686))) (node (node (node (lf 79791760605864921497911300) (lf 15704506474) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105564794618000) (lf 963880279876485192) (lf 105564794618000) (lf 105564794618000)) (node (lf 136904298930377) (lf 138001058218040) (lf 136904298930377) (lf 136904298930377)) (lf 3375445)) (node (node (lf 1812111379) (lf 1053952271081603112) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 1053965466563592288) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789637) (lf 7453313342881852227592) (lf 15369789637) (lf 15369789637)) (lf 15704580202)) (node (node (lf 15944730714125) (lf 8486367063997741006900) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 1130488178797658132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007221) (lf 7231862348601457147924) (lf 2007221) (lf 2007221)) (lf 125354795368476)) (node (node (lf 30239321546787) (lf 1035933474257109050) (lf 30239321546787) (lf 30239321546787)) (node (lf 12396576851988690042896) (lf 134703328296992) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195157) (lf 882809985267433534) (lf 3195157) (lf 3195157)) (lf 15704342586)))) (node (node (node (node (lf 1335429) (lf 128656283091016) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1035947767908483130) (lf 1400875) (lf 1400875)) (node (lf 1531272257522516036) (lf 1103492970386636836) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260711)) (node (node (lf 81000833945388945089052676) (lf 918820094346887196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1098979476296319124) (lf 8265105231896812109908) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701915) (lf 138003608223814) (lf 69825498701915) (lf 69825498701915)) (lf 3457381)) (node (node (lf 117110136283283) (lf 1053965465221333032) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565935550622) (lf 1103483072902791176) (lf 105565935550622) (lf 105565935550622)) (node (lf 16711983305) (lf 6051198665889813790732) (lf 16711983305) (lf 16711983305)) (lf 981879286095626284)) (node (node (lf 12819095707) (lf 1026919679543509044) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 1130525562193559572) (lf 1663051) (lf 1663051)) (node (lf 16711884985) (lf 882790193923620890) (lf 16711884985) (lf 16711884985)) (lf 98967589650476))) (node (node (node (lf 4630585349) (lf 136353669906516) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 9150503900445091135552) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 137999849930790) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522869)) (node (node (lf 81605370723245044590002182) (lf 900814488306286632) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925158) (lf 8634058128869695373398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332689952801) (lf 630578716770140168) (lf 53332689952801) (lf 53332689952801)) (lf 3424627)) (node (node (lf 84023517546408279781031942) (lf 810742499382820908) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1613893) (lf 1103466580496564236) (lf 1613893) (lf 1613893)) (node (lf 69826438291535) (lf 828739301008474124) (lf 69826438291535) (lf 69826438291535)) (lf 105561572507659)) (node (node (lf 11208532131) (lf 8633941017687197483062) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 1130514567211335702) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3187075) (lf 7231979450987862016036) (lf 3187075) (lf 3187075)) (lf 116560312827956))) (node (node (node (lf 13221798021) (lf 126458870415456) (lf 13221798021) (lf 13221798021)) (node (lf 1433771) (lf 1035933475868033088) (lf 1433771) (lf 1433771)) (node (lf 66526963769429) (lf 1103486374658949176) (lf 66526963769429) (lf 66526963769429)) (lf 3162439)) (node (node (lf 1187857) (lf 100064014286888) (lf 1187857) (lf 1187857)) (node (lf 11511308769138242404404) (lf 9150612001129799385178) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 15772475619) (lf 74772159660040) (lf 15772475619) (lf 15772475619)) (lf 1105960)) (node (node (lf 85232590831888008332066826) (lf 9150566939844758159404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377247941) (lf 137998105100300) (lf 125908377247941) (lf 125908377247941)) (node (lf 2023635) (lf 693635711173345300) (lf 2023635) (lf 2023635)) (lf 136348771008632)) (node (node (lf 125905692565667) (lf 9150566945342316298294) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 137999044624410) (lf 5436465223) (lf 5436465223)) (node (lf 3195149) (lf 882806686732550200) (lf 3195149) (lf 3195149)) (lf 125356540198966))) (node (node (node (lf 900799099506311300) (lf 1008892084880736284) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959873587) (lf 9150593976835685220424) (lf 3959873587) (lf 3959873587)) (node (lf 1117012018962530504) (lf 138001460625470) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3490133)) (node (node (lf 10134659219) (lf 1008918473160097832) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 9150639028225121796196) (lf 1564735) (lf 1564735)) (node (lf 61029808365639) (lf 828737105609293832) (lf 61029808365639) (lf 61029808365639)) (lf 16644137080)) (node (node (lf 10537353364) (lf 7822320306140008218676) (lf 10537353364) (lf 10537353364)) (node (lf 1646665) (lf 1130493676355878932) (lf 1646665) (lf 1646665)) (node (lf 8121147447) (lf 7969741118750436147220) (lf 8121147447) (lf 8121147447)) (lf 10470015004)) (node (node (lf 88859811084653856798556166) (lf 981894675969933370) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 138002265882656) (lf 1728595) (lf 1728595)) (node (lf 3211543) (lf 107757508804676) (lf 3211543) (lf 3211543)) (lf 112163071557696)))) (node (node (node (node (lf 1597575) (lf 117661435084876) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 123153758814266) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311307530437) (lf 1103500666968145956) (lf 119311307530437) (lf 119311307530437)) (lf 3162411)) (node (node (lf 112710479093893) (lf 9150566931048665137180) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 8412697198885266473044) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424664121374) (lf 1130525565817438282) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408231)) (node (node (lf 117110136283269) (lf 125352782102568) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592289) (lf 134699301781512) (lf 4362592289) (lf 4362592289)) (node (lf 61030076604459) (lf 666609715362562060) (lf 61030076604459) (lf 61030076604459)) (lf 1116991671687872523)) (node (node (lf 14966841503) (lf 1116991672091082804) (lf 14966841503) (lf 14966841503)) (node (lf 58829979639883) (lf 1103472078725873686) (lf 58829979639883) (lf 58829979639883)) (node (lf 2048244) (lf 828746998529589274) (lf 2048244) (lf 2048244)) (lf 109962706092076))) (node (node (node (lf 2483200005) (lf 125358687682646) (lf 2483200005) (lf 2483200005)) (node (lf 11611234469) (lf 954868682575216704) (lf 11611234469) (lf 11611234469)) (node (lf 1108007568621101266) (lf 1103503965637296166) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3359035)) (node (node (lf 1433745) (lf 1008900880973791272) (lf 1433745) (lf 1433745)) (node (lf 9076653868811560468630) (lf 9150593984532266614870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101313240) (lf 6789068426640514777096) (lf 15101313240) (lf 15101313240)) (lf 3408249)) (node (node (lf 819742003734659206) (lf 9150449846254446313516) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042086981) (lf 1103472078054785036) (lf 55531042086981) (lf 55531042086981)) (node (lf 974899) (lf 76971182915596) (lf 974899) (lf 974899)) (lf 1035947770123173978)) (node (node (lf 11476983971) (lf 8486403093894271664182) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478159274122) (lf 134700241633302) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3260675) (lf 999889283538616356) (lf 3260675) (lf 3260675)) (lf 125356405981236))) (node (node (node (lf 319495) (lf 126459138850916) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 9150503904843137646664) (lf 12819226795) (lf 12819226795)) (node (lf 119311441764553) (lf 138001057890360) (lf 119311441764553) (lf 119311441764553)) (lf 3293511)) (node (node (lf 2214731785) (lf 136347495383080) (lf 2214731785) (lf 2214731785)) (node (lf 136902151184567) (lf 1053962168028708954) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772442787) (lf 6789149491433807593480) (lf 15772442787) (lf 15772442787)) (lf 1138746)) (node (node (lf 711654513434574986) (lf 9150611975841031946284) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8412670172896167502018) (lf 137998105182220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2056371) (lf 747678904554356756) (lf 2056371) (lf 2056371)) (lf 100066027552796)) (node (node (lf 125905692565637) (lf 1026920779055136822) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 137999044952090) (lf 6375989323) (lf 6375989323)) (node (lf 3326221) (lf 101160439038008) (lf 3326221) (lf 3326221)) (lf 12214845494))) (node (node (node (lf 1138699) (lf 810733703289798684) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 8634112164368642523208) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 134703328313412) (lf 52232909840411) (lf 52232909840411)) (lf 3359067)) (node (node (lf 10403111059) (lf 1053958868151468072) (lf 10403111059) (lf 10403111059)) (node (lf 35738356211759) (lf 1117019159881777254) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400242012121219110) (lf 882780298453483528) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 85771235426332)) (node (node (lf 1302559) (lf 9150485879449511854132) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 1130504671472320532) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798679) (lf 882786895523250196) (lf 7986798679) (lf 7986798679)) (lf 475176)) (node (node (lf 127005875364007) (lf 109959619084346) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107619411) (lf 1103473179177041956) (lf 6107619411) (lf 6107619411)) (node (lf 3162395) (lf 122052099571782) (lf 3162395) (lf 3162395)) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p29529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ff40718c6f1782157c2a582951cce309c021805d010a16742cd877b0f221dfc3c48275050e087c5cc804d00e62cbc03585c90b6e17842fa80b7025e395c07a80f30d0d3a6674a8e691d2e31bc0338c27005e099c1088e71165d3a5e19082ad062939a674a8c27005e099c6218e69041a3a5a734ce691d2a309c62181b100be00bc044826701ae096c1208c55010a092c74c8e9b06360c6414f832103ea185435d8e830bca03541e980b69d37035c017824118aa092c042805f033e066c6588bc11cae02dc2f285bd0c2a398c14f82a1062a0c846374e99805e2ff413380df1d2f2cbc0228e1c9d2b00bc12280d69d270c7414f83149cf7080414f812e9cbb0624097487384c20aea2ddc6c70c2500be2dd80c3005d16ee5b48bfd01b6096c040887318aa397401780c9033e066c0cb8cb117822f7c0bc816d01e6017472b8e670b36391c05b824b1886080414f812f0bea17dc2db85bb0c0e18040d3815702aa125c10f88b0805f035c5fe825b16d208d418c831d005e05a40b68e8717bd00be06d8e670102069430485bb0bae025401780311cf5397606b8873048e31545b48bfd01b6399c12d808104ce007401381b712a6310c5ef805f049605b47478b6901ae2ff4013895317be05b44398c55048e06dc621824b00be00ac06d8e67010216742cd80d1033e066c1df8cb11782328c72b80f308fe3972748c6c90c0121ce5b480d717fa036c733825b010208d42ce859b047e08cc6138017004e00ac0df803b1886254c5ef816d012a17542db85ff10e60c64068819f03360efc6588bc1194603cc23f815690e7254c613855f0a960c84637829504162da45fe8bdf02f205b4439828702422e62133c0d7017a02fc13383189d130f546554e818b6e19941f74e11878216741e48c9b191632ac03083d7064e0de47398cb107d212b425884b30862384273cc6c70cad39ce1eb8061031a02dc2f085e50b6e16f4332865b07da12541b74e5d82ae02dc30082d78d92178a06bc2d71cea31545fe8e6701ae02f40cf819b032e32c45e08bdf1cae396c72e80f300ba02142ce859b1c8e02dc10c821b145a055450c85ff092e16dc30381a69c8f03cc02e8e7881af2ff474480d68e0739cc2f440d79cea315474087111c8e0acc621824b036a017c14f8bfd1cce31bc38180bf01ae0c6418e81a501d2181c59785b7041e184c0fa47039cea315416b87031d021c4472382b31886092c02f8bfd1cce3a0c0428e8b04b63a3a381c59b0112022c0bc8707043a1c0a747c31901aa0c741e981a5016e3a3672f86069d1739745fe4e479d021c4414f8bfd1cce157c2a98bc100ba0aec1308319063a391c09785f50b6e181c7448e5d03493a260b48e8717be396c0b680e716d13a1e2ce8e858116058a72dce5b02da02245b44e838abe154c032806705763952740c25b06420c6473fc0bd04dd39f607980b71cf317842f185e50b6e16ec2de86070c0217e40d38157092a04c2725c0e500e5254e0cb8e44929f17ec49ac6ad0c2d249e097806b0e2b17d436385c88e2718242f7c6c90bdd1c4612d831a85af254c1908e7912a60c744a787791cd2392c3d38e7518aa02142cd8c6f1cfa079461381cf04221c4c49389350e2a1c44597825b043e03a418d80d517fa0a7c1e98cab01c602dc2f085b70c7a16a416b4e7d98de1de4725855f0a9639f273cc953129e1de472587a70abe152c12d831b1cf20b6c6378e7d852a0a5c02981e7036e310c1078e7b9c562cba73cc1e5126e073c6134953929e254612d8318929f253c4a88952929f16742ae8553033e066c6588bc11936111421a894e9cef1b3435949538aba154c0cf819b19622f0464d8445086a254a73ac59b03d702340f54e4781d603cc7234e23811e388a739c1f50b8618624a8c55d0aa6067c0cd8cb1093a125c22284c112a139c602280728d471b2c3514e6f855e04fa736c619016e170c2f44e618b3a39820f5c25f045d07960f2801703d539ae1c78e169cd32ff4733c17f0b3a06040c18bdf178239960458e609cc706d40fa4e6181fe059a72fc6c70bc139760718caa9cb705a40b5816d17322da472cc04d0149395e1f18c9a9cab0324065831a9ca702f405f831a9ca3019c1308e4f836e0802725c5131c9539360338261036e080a725c7ab0b521eb2724c0190056078a723cbdf1c8b167418bc08b02cd0c5618b80cf0629390e2b6834f084d38ee71d863e838715b42308598838307040e185669c831afc317c6cb0c5d38fe2b78e3e886f15fc1b684369c7f09e414b44af833e0c6406984ae9c7b161c2b482df0b3118e636686389c771b3431646b787f6106233fc6b70a8d19ce36086728907171c33f84828d0f121417986478d0e1a3c323467b8d9a19ea318c6c10c6138e6136826501a938de1ff8484813b02740bc4e358ab615342cf4e3386ae0f2a718c44b1c5f0fe420b4e2d802a00a41b04e2b80c603a4039407980c60e4c03c4e29817a03042564e278d5a17ea0ddc1bb037a159a712c08f0b362cb4711c3e9077d388607e84129c3f0f541f84e1d80c601ca70dc0f7024538662cd8a2c9c2f018c07480769c2b018c709c39100ed38461b783ed0cae383e363866489572c8c23f8b2c895312ac06884a88d271b2c3494e0d8aba153c2cf4161873a121a082c10502c1382e20284070059382624a83ff0905) (ReplayFast.packedGroup 6 0x16742cd886f0de2213c37980d7179a093c05b85e10bca1b1c35d86070bf206ac09a84b3092e3cb621884a917b93c563f7863b0abe154c2cd8f1505720b7c7964f158fde18ec78a82b106453c562cd886f0c76157c2a982b705be3c523f7cf350fdd3cde33686510bbd3cd679b805b0c760a7c12d8bc506323cd406f817f0336067c5cd8bdd00da172436385f5026a10d45eb4f3797b60e045eb47ef97a6166c3f74f35806200d459c8f3397923cc6073824504dd3b4604480e7048a3b42377c6ef100b166c43785ad10093b9617e8ee48fdf21bc3f782fd10093cbe0df825d04651bbe31d86ef0d030b7c3404f2d9e2a21ba3b9c7c3106a042c3b946ef8c7604247968f1b0b362f4479782d3050e1bbc4368bc91c7a01e4585820f179609640db82030a1214440f48bd7102e015c1be8bd49e5f166c3e14f2d8a96157c16d82969e572ef42d38bc09e530964100461d8d621872577caef160131be05b8c6f00d93c9e0be81648c772bcc31d859b0fb60c0c4374f25817a03247544e4f84b2393a4ccc0cf017a26641374af38b361fba421c321062918ee2cd87ef0b361f6c793863b0b36201231dc63b10860c8c72a871104b6065c0cd8bd117360a847278bca90870c84421863b1e462f4c4ce8af305cd2676045859d02ce26740b14af3825a06647928c7a933b009c00a80f903c62666122817c90870b84340cf290b363c5231dcf291e4e152c2af863b052a1a04190855f0a960a6c2ce85530b3615747918bd3025a03e4722819918f6213c24e844510851a06174859b05c2201231dc63b1e36166c16287c28c7f1b2c340463b9e5215f413b8f1b0b3616a44cc82f30c7e190c36686c10c5a18ec14482a9039e07cc4ce8af70a0e2bea4cec59b0a1a144c57949999e5216a42cd899d0afa09dc78d859b05e6190c360863b055207cc28689989e53166c4374f25892616742a9859b0aba21bc4278497093a216479288429e4f166c2d6886e9e4b11942204f2397a639845d64f21975639845e846718d9619c278fc27505153c7613a82f29e37166c3c84f1981d23aa270cc3bf18e9296e1198c48936f0c742cd89b71e3238624f3c05f0b36398c0fa8ec7179926de2cd89b705f20c0c52d49b78b36279c17e89b69e330c044d54f1784ea0a22788c08b0b363c4278ac5a910d93c4e0cb831a9e2308c41178027019e3912577c5af15dd3c3e2d88b009cc306547304f0b811616747854f0d811616740188033169e2e0c785c0f902e60592784c27706060bca783cbcd0a3e2f62255c4ab16153c160798ee6982301746298c4d1d6e06446084f0387c630da780c19b055e0c6a77fc0f912a53bf605e80c31cb13bee77d8efd166605ac59c4efd82e205b45b74efb96e62f140b78b3c9cdf01940cd8e6e9df30a4c0f14ef797ee060c5db4ee584ea3b9276ecedd173606045ce4ef582fe2f9c0c08183179a39845d34e279c4e14de02f85e70c2e02dc29b81fa9de7088c16bc0b705ae188230fc6c70c3d01e602480789de306d427d81fa9ddf017c73181f909f63132776c6bb0c293bae3058ebd8d76173203fc59b00fe020c0428bcb1852065c75e4ee19dc201742ce812f02620a7c2188315063a06ac25984a9188210d461b4ee987b630f2773c05d016e3a8409b4ee181d603cc7704ee5851238ec1794ee3865a0f42770c95317953b7e068831a94b329642d48a5a9dbb060c0c48bc49db730ec27d8c8c9db31b242eb4ed79796171e27d8bd685df166c27386910b8e1acc2a382ef1dab16a45154ed389ce39de2a38e770d2116862d08ade9da3013c0524e9f9d3e1852767c18102da02dc04b8ec38bc21b1c2ea407580ca01d4330c045008e05ea2dbc0311d2a01bc0fb85c9001a16dc32b83708bd70f841f28c8c8b8717ac76286191d2a170c591865f1d8517ae2ce859b179630ec28f832b144a2b641b881510b8b198405b85c50bd53a5630986190b6e170c2e4865f1d2916f62de8ecd8bca02da765c0b70bc217942db85bd0b92196c74ace9500dd3b2602f8061186d3b1e0d782329d8b06d40fb4ec386560dc2760c32b086a0dd275fc4fb06e13af6722825f1d77009c1194eb98a3e0cac23f83a89cc3022c7304eb781d603cc4a98bcc9d6b0f9c759c0f31d393ac60358eaf800204ba756c5bd1d5717e40974ea9808e01ca753c05d025d3a9675080b69d3b3a7405b4ea38d7617e2750c5f91d3f1aec2f24e9d8bce389e713812e9d333a645ee819117353a660c4818d17793a5600283709cfb147c5db4e69810602145e6463d8c7a399e36385f49cbf017473e4cad80ba00d406f806b016e31be72f85c8982310d409b460584c2019c15682008b831ab4302426798222c441be8c1481af166c0df8232805f035c01780f584d20c52017ccab053e39a41598bc100ba2ff47338c6f025e17e42de85e51d32035c017824118aa0214130859b01c603d418e8319033e32c42608e57096e02dc48b821f11b503d6734826117fa399c74b82b317820a7c02e8c6f025e17d42db860701c63a745ef802f05ee099c74a806701ae090462a8e9901ea322c02885fb0b8219742af854b052a16740d581a5096612e425b816902d632b46588b99084a067c25684a907d204a41e984311936328c013832b040613d41ba4e9d832e3a1c18c81691d370c740d24c6f81d603cc4a98bde81eb)) (q (ReplayFast.packedGroup 6 0x2ec427a88d186fa0dc21cdc4f5040507be7308199177a0f8c0cb8bad000e2e947a68ba7049a2e7406f817f00b6021405b85e90d1a1abc06780c903de2e840db820309ea0e6c5e04805896e0fca1cdc5a70a7107be7308199177a0f8c0cb8bad000e2e947a68ba7049a2e7406f817f00b6021405b85e70d5a193c0a4868101a202f406780c30b3a166c0e48bc10b4e147c1858bb7063a0eec1df826f0052091c0518164800f05243408199032e39840bf80cf0186016c2ce855f0aa607b415f81ef000e2e745d68bbd01be09441f18f7d133202dc59a85e10bc6179401886c70d921aec2ea85b90c2a20141068ba11e922e9c0da839b02ca05a404a8bc1043a169c4d74805819e030c2cd8e6303ea3b1c5d346ef819e030c2cd8e6303ea3b1c5f345d180b61744346861903ea00240018926800f07bc0cc817f019e030c02d859b100a26ec12886ef000e174434686191cc607d47638c528ba3016c2e885fd1d611bbe40289bb04a207bc0bf80cf00b6037c06c8b3d1e163d645b98be701da398c4a7812e800f20144dd825103de05fc02d86ef0d5a179c30b81f5000e3dd2377c805137607bc73081970abe154c0f682bf11a23dec37788d69ecb3a7c0fc48d1900a07bc73081970abe154c0f682bf0b3a23424ddc1ef1cc2065c2af855303da0afc0cc817f0186016c2ce8f0d17da31ec06f806b0b9217342e786c70d761ab42fa860b1ef604bc09a89d901d612647b2480582921a040cb820d1f2620147c28c0c900b20140678f93041a3e240f78e61032e157c2a981ed057e0524340819902fe016c4dd8085036a3db43568f911f2a3e3c7c68f3118453e560cc8bfd1ef632c27c8c59d13b20bf44d34f8f80b608347c481490d0203440bf819903de39840cb855f0aa607b415f89bb1eda1ab40da8085018616742cd851f1f1a3e0c64f4f8d84a207bc73081970abe154c0f682bf02fe016c2ce83e70b4e02dc4ec85e50d7618540fd84fb17ea3dee30685fb02fe030c02d859d025e04d407584951ecb05940b481a693773e2c7c78c23184e3e3460e48059f2608347c481ef1cc2065c2af855303da0afc0cc89bb1ef620147c58f911eca308a7c9c20d1f1207bc73081970abe154c0f682bf063a3dec4028f8b1f2230141348f109f2306647c7cf4918a631546288f8d8982169c25b89da9f172f9c7a48be29f13037c0708bf8900b09440f781490d0206640bf805b1eda1ab42fd860d0c9e0c2c4028f7982fe030c02d859d1ef13dee0f781490d0206640cb817f0186016c2ce8bed181a037c7a48c491eda1ab42fd860d1ef304bc0d280eb1ef107be0a486810332065c0bf805b03de0a947bd8bed18f608340f880df181a3d2462480851f0a0c7463e8c7707ce3e1e25b8e8d816e3a340d54f859e92312406880cf018616742cd8f3118fa147c63a8f8387763b8c1df41ef9cc2266459a803103322ef41f18197175a09445ce80df02fe016c0678f7d016e178c36485b90bc21b1c30385c90baa052434080bd0186167403581ef073605940b481a5012a3e0618e8f7f846a09ba1cdce61173a0344061859d0b3600a407580f9077e003c5b58bb7073605c404b49999cc206645de83e3032e2eb41288b9d01be05fc02d80cf1efa02dc2f086c70c0e17247858b6b006601ac1068ba113323b427bec08501022e9c7ac8b3487c70f8c5da4f7b832e033c061805b0b3a166c1528f0d17da037c03585c90b961b1c36485e10bea175c7bb80b1049631247888f59046608d45a78027012a3de60b481649eef065c0cc8c7b02fe016c7bb8b8301da04c421a8c729eef065c5f680df033231ec0bf805b1e162d3c0408f75816e3dce1ec83e3192126660b48e6102fe2e845ce8e9b13313dc60bf80bd019e091c5f18e9b04dd3db612581b5010a179c30b80b703f614c47b64f6f83063a1c2ce808b02ce03ac0b4824b036a021409785f50bf61b1c35686070bce185c0d380b703f612cc2ce83d30a6212b47b6ce5719613c4e12d8f129ed703cc0c4808505da0a940aa8f3b1ed33a8c3014f67855e210a7afcf5f17bd3d260dc8f489ecb169c6134f53896e3d4a7b1c6c70cca0fca7b0c065033a10ec0a04f5f85da31527aec0f71cdd3d6e1248f591852093c6214f598112166c120822e9dd33ba46214f579c823c5a761cec3016d3d5602782430372078a7a9c3d9016e383e1f98e0f0bc13d4606f8be49e9f03bc0768bcb1cc22e927a6c08d16dd3d2e0b4816d1da22d327a4c59b011a08fc1184f479dd606927a0c05b17ca2d1406f81a500623d043064605836e18127a2c59105cd3d0e17681549e7f016c06c8f3e96ef00c40198b771da22cca7a0c06d0d5a173a79fc09500da3cf675e85d89e7703cc0974f3985da088279ac3ff092a1212797c0671c9d1b0e0cb89508c3b084c30e86c282c7022c2ce825904de02f407381631c8a03e40be4f1b8116167400a8053009e3c9a78cc59b048e3c5612b823296df166c797480597f61bbe2d38bfc8d0318ec40286810ddd190636586408fdf016c06f8183034a04bc751860a8ddf157c2a980d71cc218ec15c8e8304b60aec4a980270406166c43785a90a1a21b206bc6ef16de035c379c0631e31035e31d8f1b1616016c3f7831d1e2a0c841878bd1178a083c06f8bcb05662e6c76e8bd717be0f9406b46f18cb60dc206bc63b053e) (ReplayFast.packedGroup 6 0x69c30586bb0b9a235a619c007053e0c541528bd301e604b40d0817f00b6167425984a9086204c42fa86c70b92235e46b8b7398e60e0463b48d7800e05e40b4829f062a0a945e9812d0342124c06f805b00da00d446b4ac18b3a180c30086bb0d9217e43048131141f069c4dbc431096612a230bc31d03de0a7c18a8c2f05f20c043f941ef863a037c003817f017a033c02d81ef04ce2f2c0418f3b0bea17ec36386ad0baa179c77480b7136e300401a826f1eb608d430b8b44936f001c5e58083063a037c05e80cf1da209bc5a2823505f700c430b4267800e0344061859d0b36099c17d8681124e2f247a48bdf1f063c1a493c0df000e05fc10685d10a63094c5ef42fb80b605fc79d85fb0d5a17d436385c90baa099c06f82fb0a6217440358253006a1892298c0df017a033c02d820d04de08d4493853104a61892493c083019e030c2cd81af000608cc5a4861782da0252298c5e7010605fc05b86170b3a166c0fd86250a6214dc56f8a2d029e22c2312cc551e92309a17dc05b02fe3cec2fd86ad0c4a185c2f3808301be02f406781b5049602dc0fd826f046a088c1108f6d0a620bb40cf8c7c84cf037c0bf80bd019e016c17d80831e7617ec35685e70c2e189417f820d1eb209bc7988235180a06d41258223016e07ec2988c2683df0c74003817903de0bec041800702f2016c0bf82fb1e760bfc10685f90d76180c079816904ce055c23f88d7819e3d647988c23180a067c7b58c0c85ff037c0bf80cf0ba2092c1298f5918a90bee06f800702fe033c17d85d104963d645e642fb800e033c1068f3284cf05a406f800702fe016c2ce82670d5a17ec3068f3b026a069c21884b309522f5c21a8bdc84cf037c2e782670bce001c0bc80df02fe034406780c300b616742cd803705f60eec1e480a31902321411783d71896092c05b42fb806a033c17d4267800e05e4067805b00d201ac036820d04ce0bee7988c1884cf034406780c30b3a166c1dd83c91e62099a0f7c00702f205a406f812d02fe0344061805b0b3a166c5e5808301e63cec2fa85fb0bf21b1c35686bb0b92179c301815502ae07bc61d83bb079230dc61e8c33070200dc03641ef810605fc2af855308fe31040cf82bf185e26dc17d839f016d001e0bf80d1019e030c2ce855f0aa6166c73081970332001c0f782ff11ae0afc7a88c2f18822f94763892718523c441198235004e00ac0b283bf02d230ec0438a0f1f223dec7ac86ad168a176c04a4a0f9d8e3d440d287ef0c1a3d3c3568b790bb63c2c04a8b4491af07bc0cc8e611e9a235c39c8f73141d1ce62a9855d010a2f9c6268435088a130462884b70e71283e46b8f4d05fe07bc0cc81971cc205fc02d8f1b18922f9c06f8a0f016e17945b986bb00023aaa507cf4d17ce154c2ae84c118a2111462684b7086a2b041828a0e96e707bc7a68be701be0bfc0bf80bd019e030c02d859d0bc2179436386bb0baa181c2fc812f1ef203ac18e816502d209bc5b9823501293c6e7c482ff03de065c0bf805b1e360004786812f049a3a9278dcf8911ae0bfc0f7819702fe034406780c90186016c2ce859b1e360594013802901d60efc09785fb0d5a179c32e80b7049a080c63a84f51d8231ca78dc16911ae07bc0a486810332065c730817f00b6154c2ae8f1b1f122dcc05b824d043e2fb42608c77088a31cc25b8435141d2dce17f81ef02fe016c2f085e50d8e1aec30385f9025e03b45b98f790b66069a5b9cb3d1e162dca78dc1691e9a0524340819702fe016c04880d902fa3e3411a821b046e02dc2f086c70c0e058c7b88323036e3c6c77c4f8d81b2235c17f81ef032e05fc02d80950bb2175c35d86c90bf2178c09a80b7086a3df61268c7291af3d3417f81ef0332065c0bf80bd019e030c02d859d18f62fec62980df010a093446b80b70bc2179436386bb0baa181c2fc8f79025e0c74075800101da05945cb826f02d23c2c11a809516c9235e0cc8c9707ae32a217fc2ff03320a7c0038c411e9a314c0a4868101a2033c06480c30b3a166c100802b077e32c428f8c9e85ff001c0cb817f01a2033c061805b0b3a166c46b8f51185e2f947818ec7124e30a47888233046a009c0158165077e05a461d808705fe1b242eb80951eb22d1217fc5e30c1202dc17f81a4924f001c7818197185e3d440a4868102fe016c042824d016e179435d865b124e3dde61d851f18853b1e0188033168a3c2c5bc4927800e3c0c0f780d10186016c2ce859b077e30dc192832d086a0dbc1be8c3291af3dcc7a681ef032e235c32d865d0d761ab42f285fb124e31247bb89bb849e31f2493c8d70cb61aec2f28f4d02fe016c4dd8be701be249c04380b71d63095462a49bb91ae196c35d85e502fe016c042824d13333e2405b48d791ae249e7a6829f03de06640cb8e6102fe034406780c90186016c2ce85530b3615741008027005605941df816917ee31d462780df010a093405b85e10d8e181c0d28c8d088a0c0417c84351425235e7a6829f03de052434080cf0192016c46b851f040e13d47608c4c91af0a7c0f780cf0192016c10384f51d82326a0f7c00702921a040cc81971cc205fc02d8ba5173a2eb45de8f4d01be0f8c5d38085049a02dc2f286bb0cb607bc14f88d7176e147c5e048d781a2033c06480c300b616742cd83bf176a00ac192832d0412))) (q (q (ReplayFast.packedGroup 6 0x193c2d083bb0782178436386650c46169c1768a29143e12dc378cc910c9b13ec61e462398ee31cc25b838107d916860bf859d0b360f8c18485a118e90c262d382ed063e0c221f1c59d0b362fb45fb82ed0a3e11fc50c407f80fe001c5cd81ef177a030c068859d0b36033c1f18ba7046600ac1df8bb708fe2e940dc8ba1041a2e745dd84c1096e24322eece6d03ed0f8e03f8bc100fe2e9412581ef177a0f8c0038b9b0b3a166c2ee8bb70b4311fc28f85a08bbb001c5cd808302fe0344061805b0b3a166c1df8bb5064a0cb427d8bb106fa0dc432d86bb0bca02dc06f8b9c83df01fc003855f0aa6166c0cf819d057e2eb45cd8ba503de08345d08f49174e0bb45e085dd03e626bc29789aa8bbb01fc0ce8ba503de001c5cd819f175a08345d08f49174e0bb42fe85370bba28a22fec55b0aa6166c2828a248bbb067403f8ba503de2f040038b9b033e2eb41068ba11e922e9c0418251173a037c0bf80d10186016c2ce859b0a3e14cc5db80b7077e17945dd8bb5064a1aec1c086f08a6f156c133c5530a0907be03f819d174a067c5d68b9d03de2f0413380071736020c12880df02fe016c29b86190d1a17a405b83db0ba30f94648453784a207d417c830111c107be03f819d174a099c0cf8bad04a2016c0f781f7178213ec5da4267819e030c2cd81af036a08cc5d341ef833a01fc5ce80df000e2e6c0418ba5033e2eb4128817f00b6186434685e9016e185435d864d0c4617740f78ba7036a0bb418482270a662f020f7c007033a2e6c0418b9d01be033c061859b045e3d6411a82fb166901fe0bf80cf00b6157c2a9812d00fe07bc13385fd05ee094415282bf0a6e23d42e880d90dde2cf430a8f590d762f9c32686168ba30a9429b825102fe174247ac007178914de0038bc5041a0a94128817f01063e247c581b505da26bc183864f0d5a14dc5fe45fd80fe2fb403f893517f607bc0038bc511ea249c2fe824b17ce2d361348e748bfb001c5e285fd05420c845f548f5800e2f14041817f00b6083c1068beb1f162d34421426780fe001c133893511ea2f1249ac19f17d923d60418267063a07bc03f817f00b62fec47a820d126a0c547c58b4d853e3e241258eb517f924d60bf80bd019e016c52d8c0d04de3d247988f85046a31245a78c7d049603641f38ef291eb033c03f826717f60c740f780d1018616742cd8927126a092c62482331eb200ac5a783bf18ee0f3463a83c508fe23d249aca5b010605fc02d8c7701c20f6405b85e50d7618540fb8c7d09f631ca35ac6cb0d6a151a493c0f303de01fc067805b0b3a0c5414f892717ee11fc2fe824b17ce3d6459e8bf9079a0f1447a45fd80b605fc37786190d1a17f479d492782fe034406780c30b3a166c1df8bf5005610d4119813717ce17ec12589351cc5099e0f7812d0abe154c17b82bf04cd235e0da82ed10eb08d4110436b89660fca133c2a50f920bf43ef41ef97ca01fe003817f01a2033c061805b0b3a166c06f81ef06d6067c1338bcb18823c0c46b829f108630b4621807f185208cc7ac8f4900562d140bc8c01077e05b41088c3b08fe21d203fc07f049e02dc2f085e50d8e1aec30385f91dc1235e0f7836b04ce067c62080071796037c0bf805b1e7617d43638607035612dc61e45cd87b2324217fc2351df9099e13382a1053e067c06f817f108631b417f8c090cd6173435d860b035612dc63342ff800e2f4404180df02fe016c7a48f4b188e391c1258f7484cf067c06f800702fe016c17f8681124e2f247a48bcd04963db42e886ad041e18345e881a5064205a413342ff82fe037c02d80f31e761fbc2fa816902da1b1c13385c90cd60c8417f466b80b6083401a806a85ff037c0bf82ff16822d347a4820f1692092c2e842ff9da20bfc1078c0886d707bc06f800702fe016c1b5866b17a603cc79d87ef0bea05a40b686c716e62d3c2e4806d1da200d4606466b82fe0dac33581ef01be033c061805b0b3609442e8820d11ae08bc5bc80f31e761fbc2fc816902da1aec326830705da2d247688c0496f3001c2cd80cf018608bc734817f00b62f340da8bdb17be0f6c05b8ed70bca3bb40fd48d78cd605fc1b580df04a2174410681ef000e2de45e4824502f2235a5bcc0f30fde05a446bc26904cd19ae1b5812d000e06840f7817f019e016c5e58c2f1e7619ac2fc8b450d7619347ac8c29049a185e176830686d704b400381a103de037c067805b06d62f2c617866b168a235c0b48f5918520bb430b87e091af19ac5a280071796037c0bf80cf00b616d41768f59185119ae0038bcb010607bc06f817f019e030c02d859b02da06942da860d05da1ab461485db045e08d401880948c2f05fc0678f5918520bb42da816b16f209a477e45b581e6020c560815486d704b400381a101be05fc067805b0b3a0a945e9808301e616d40b4817702f20694026860b0c1a3d6435d86ad189217342fc85e70cd6092c09880b7086212a4259861700da0dac6394617817a030c01a8037181a31c412280a907820f2463b8e1f18e916d615285b483df0c740f7829f062a185c15288d70b6b2dcc52d85b5006200d45a78ed1181916d60038bd301e6020c06f80d10186016c2ce859b00da172436385b5001e0c941df8c75065631ca52dc0cf0186166c0d781b514b5235e14f8315054a037c0bf81691866) (ReplayFast.packedGroup 6 0x1a2c2f286bb0bf21784363860702720f8c62a8c5117ce0bfc7238c530b4e12dc24f43e38272001c03f8f4d1cd230cc0bf805b1c3202dc2f386ad0c9e178c36486210c0202f406780c905da3ac40aa800b001203cc11082351d7e0ddc1c18381194e2eec6428307033a1434260831f01de2e4a18fc42508f50bfe09c800700fe3d347348c3302fe016c70c80b70bca1aec2fc85e10d8e199430380d1018616742cd8c5117ce0e047238c5308fe12dc62783ed07820eea09cc00700fe3d347348c3302fe016c70c80b70bc61b243108601017a033c06480c302d20bfc09c8efb046e0bb4758815b001203bc1108b87046a0144052423797ce05ac5bd413985fe05a4003807f1e9a39a4619817f00b6386405b85e50d76196c2f186c90c42180405e80c3063e0bb409c815b046e002c0048b53044208d40528ebf07022d7a18fc169000e01fc7a68e69186605fc02d8e19016e178436385c918a22f9c1c0816d16923b44602803500d90bfe0b4800700fe3d347348c3302fe016c70c80b70bca1aec32d85e30d9218840a78139046e0c7c001803516ee30145a082ff04410c7e003807f1e9a39a4619817f00b6386405b85e10d8e17241f184b3063e2fe41c0806c96d70f041f6431f800e01fc7a68e69186605fc02d8e19016e17843638607063e06aa1f1c07f1e9a001c7348e19186605fc02d80b70bc61b24310814f0bca1aec32d8139046e05340b485f90b3a0f8c0ce84a908622dcc5b5813117392dae0b5854b16d52dce003807f1e9a39a40bf854b174e2cd45d08efd10eb06cc43a454b80b604c211bc16d17ce2f8c0d9823704410f8e619800700fe3d34734817f00b6386405b85e50d76196c0a78139029a05a42f186c90c4216e417b80d10192030c2a5859d0b3615740d083e302d605b45cb80f716a62dcc5f88e1b084e0d241df802d079a06bc77e800f046a0cac1108c4e972f2e4c5cc8b97096e169c50f4b7380fe034406780c90186152c2ce855f0b3603dc5a9812102460a542128bf105622dcc1e54bf181a202f4061859d0b360eec0538b5b08fe2d925a9c07f1e9a386461980071cd205fc05e80cf019201540268b491d622d4a1f1c07f1e9a386417b8c33000e39a40bf80d1017a033c06480c30b3a166c5fe8be717f63ac41f18bf1065a0efa09cc16900fe0bdc00380cf0192030c02d855f0aa606dc768820304023bec27a80530a1e141c28681e905260ae40ce813d0272130423c802d064a0dc41c18381194d3afe003807f1e9a39a4619817f00b6386405b85e70d5a193c2f286bb0cb602f406780c906e23ad627a8307840e09bc14f831d060d3ac602d80b70bce1ab432785e50d76196c2f186c90c420df4193837109ea080c10381af053e08847c083069d57005c1014e6d80fe3d340038e578d023c1c5ef43a98a3e0ea2723c00700fe3d345e6817f00b606745d38f3b0b6a0be40d24e1f8b3a169c23f88a09c3309347584c878bca1aec32d83250056016c1be839b06e130ce1f283d719552f4649a8bfa96f3147c2d18a2c87430934176800b001a056c1d0822696e70efc015820095bf016c76548f58b5a2b7a468c07f1e9a31240038e6901a2030c02d859d0b3600d40d9800f04460c9428f8e1890ef17ac64d83dd19451bbe63d819d1759171e2f080b68b430e041f943e785da28520f7c16d096e21da03fc07f033607bc17dc2fb04a6095461742fb9886094463e41ef9f1201fc0cd81ef000e05fc06780c300b6166c17d8c4317be2ff463e8cb11cae020c05b85e10d8e17241f38c55046606e43358c2687cf001c5ef808302fe016c72b80b70bc61b24310860101a202f4061859d0b360bb40da8221046a396c0aa8159001611fc65183bb077e326c1e0832d19160df47398caa85f73e2403f819b03de001c17d8c4118f62f741f38c5305da16841f28c968b430f9c62981b5000e2f74041817f01a2030c02d859d0b3602dc2f185e50d921aec310865b044e147c64f83bf192e0c9419684fb11a2321a1f3c00717ba020c0bf80d1019e030c02d859d0b3608cc01581af03720efc6118c9f041a0f842ee84fb192d0bee1f38f89000e05fc06880c300b616742cd82fb0d022f2c2d08e691e0e02dc1df85e51dae2f5c192832d0d762f5432d88d08b43001c0bf80cf0186016c2cd82331eb23d240d78b391792020410685c70bb90bee1f38f8900fe066c0bf80cf0192030c02d859b010602dc2f285e70d761ab432d86150d16168447a82fb17ca2fb45fb8be71f16169c23f8233041a128401386ef08620a7c0a142fb87ce3e240bf805b010602dc2f286bb0cb6168447a85e70d5a1a2c2f086c70b92175403f819b000e033c061859b16e62f442d38b7908fe313c1178f59046a0bec5ad4bd18106033c061859b189208bc7ac823505f62d3a5bccf8902fe127c25b8c51000e033c2ce8f591e9205e4450816d0cd62d025b9c59d185e30ec61485a708fe3d640bc8b4502da2282493c59d1892313c2d3847f15b523d606880cf0186016c2ce859b077e00ac192832d0466312c6148623189916867c4855b0aa614142d0462389f623422d0c0c301a216742cd807f03360f9c0bf805b010602dc2f386ad0c9e16841df83250bca1aec32d862317ca2fe45fa83811d7d188e0f7807f0982166c061859d01a2066c1f3817f00b6020c05b85e70d5a)) (q (ReplayFast.packedGroup 6 0x2da25bccca30ab6154c5bc430988fe3dcc0c6808300b632740708309049202dc2f386ad0c9e095c6278b9304b631d25bcc5051db628a2184c47f193a03846518f73031a020c003805b1762313c12780b70bca179c35d86ad0bf21854327830917e231d418d829f16f12fc665182ed0b4e32742608bf7175712dc50f4309849e001c61d830918ea0c6c18c829f17550c26127818d06112ec602d859b011a2dbc1198c3b035e06e41298c19041a3b6c2ee4bab80b6398c5cbc20f0642318a5c9c47f19460634127847f06130c245fb4b8787aa016c1958b869717016c5c3c38106e12dee0c08bfa96f30acc79d85b48943016c2cd8b6f046631040dc82510942308a5bbc18d0106016c07083d90a9602dc64085e1070e3a025b9c37d19092b0671c83211d0524d61ec80e100b60e041f9849506e5234621881408737016c0d7800d036a0dc41cd8c3a8e0705a406080c702d605b45c78e5916b5180e0da820f0e0602da2a5c08301c20e0473944a1816e083401a85e51d7a01ba17fcf4d18a104e66588435178101fe2ae8553088a16746248ba718a6315421a85a71575001e7c48007027201fc5eb40f585da056a03fc0f511a204e443a82ff00fe04e407a819f126a001c7a68e6902fe016c05b85e30d9218842a541a1800a01b207ac1a10272001c03f8f4d1cd205fc02d84a1126a066c017824f17ce2e9c75b80f502ae180c30086bb0d9217e43048baa81eb01fc7a684a1027224d4017824f17ce066c5d38e97188e05fc02d8169046e05b45a48ed11dfa301401a821100d6172436385f51e760a7c07a44a180fe04e425081a1000e3d34734817f00b602dc2f186c90c022b0474b819b16e6055c0798bb496e705a409c800700fe3d34734817f17ea2ed462f816d16ae3b445b98c149583178c36486210c0239a40bf8ac102b22ddc1768c7296ef179c356868b18922f9c6298c550b4e127c25b8c5095832b042a5cc7305da152a5a9cbfd18fa396c176823502b600241104ac18b3a31246298c550b4e214a507c5a7061a0a7c10384f50a7126ee176859b16f116d65de847f176d06860d085b511a306740cf8139000e01fc7a68e6902fe016c5fa8bb511a203cc56049359efa3d3462648d1976a313463980f31e8516d62da813910eb326c1ed8c908b6b06840cf807f1e9a16d42e6ce19137516d60a78139000e01fc7a68e6902fe016c05b85e30d92188417f854b82d22fd40b5816d17162d5c7688efd10ea305217fc07f1e9a04e462641a18272001c03f8f4d1cd205fc02d8c4d09420bfc0d0802f049e02dc2f085e50d8e1aec30385f90a9616d45de8bab17f516d62a5807f1e9a04e4626800705fe0684017824f094204e4003807f1e9a39a40bf8bf51cbe2ed22a5c139192e001c03f8f4d1cd204e4250817f00b6313417f81a1005e093c05b85e50d7617e40a6814f02fe2ed42a58495093a130450f44a18b9a325a17fc07f1e9a04e4626819b192e31cc1768c9b0297169c3f94139800e01fc7a68e6902fe016c619813917be2f3417f824f016d04e609c807f1e9a16742cd814b094228642da819f189231f45c3851f18e916d62ce814b0b36128450c8a1b172630cc003807f1e9a39a40bf805b03422ddc01780b70a5e321c50b8b7b0a1e03cc4fb8381177512860a58b93027205fc02d84a111a2067c49a85b5175923465c98c33000e01fc7a68e6902fe016c0d0802f11a202dc1278a0f01e62e9a468c4a111a203cc5cb44a1972630cc0a684a1033e283c5a9414b82962e4c09c8c33000e01fc7a68e6902fe016c5f88c87016e2ec45bbc59d0aa6166c2ae844503422ddc0174c87972604e4003807f1e9a39a40bf85e10bc61b1c36486070c02055c0798bad173a067c5de81a7096e2eea5f8c14b172604e4619800700fe3d34734817f00b6054c46880b7141e2ec60cf89bb93763122507c07f1e9a001c0bf80d10186016c2ce859b034200bc1278ba718a610d423f854b189e17ec1df86ad064a0cb432e836f06fa312a468c13902fe16742f085e50d8e1aec30385f911a2124c0cf89350dde283c2a548d18bca1aec2fc85e10d8e181c5c98139000e05fc02d81a111a22e5c5d5c1a51d263cea5cbcb93186601fc06880cf0192030c2ce859b177a11fc5db83bf190e0cb45d84b93827230cc003807f1e9a39a40bf805b025a066c3778c4918fa093c05b85e30d92198c5c38eb918e92e1e003807f1e9a39a4619817f00b604e463e8c49049e02dc06880cf0192030c2ce859b17070efc643832d18e1052e0a7814b16f712840cf84a1005e066c03f8f4d0b3a154c2cd855d088a2d4c5bbc24f174e314c21a8ab70a6a2aea5a9c4a1033601fc74b8169027230cc0038f4d1cd205fc02d80b70bc2179436386bb0b9217e4468816d16a6152c21a8c6d16ca3b446118b73842232b25a9c05b17562cd47688ba1006a084403548d182fe016c5e88b9d086a04c2250c169027230cc003807f1e9a39a40bf805b189231f45f6824f02d605b405b8b83169e178c7688efd0d92303411a85b90c42234209ccc33000e01fc7a68e6902fe016c70c80b702720bfa1f1ce690b3a0f8c50d815b01e63caa1f1cf5f05da2e9c62985a7086a128217fcc3300fe001c06880cf0192030c2ce859b1cda0efc643832d17a904e6003807f1e9a39a4619817f00b6386405b85e70d5a) (ReplayFast.packedGroup 6 0x20c02d80b716cb179435d861518aa02345b78c4305ee0bec003805b0b36189412b820d036208cc0fa801d004e0a7c152813f17812d7e1ee83d719390c2607982a51dcd052e0a58309192e2d7c5b2830d18f62dec5b5ccb1049e0f94041800700b602dc2f286bb0bf22dac620826106360a7c1598b779e762ef25b5c24f07ca17a2186cb650106062c1768b6b1962325c1f2824f00b602dc2f086c70bca1aec32d861516ee019c2f386ad0c9e178c36486210cca09646548b93171613d41018207035e0a7c113852f06192e4e047859d0b360c945f84b779962093c64b83e5000e016c2ad8553188214140da84fb03f61c8c1b9829f054a10c40a28bbc96bf052c6588309192e0f940418c5316be0e6463d818b16ed2d7e0a58c5304ae2d7a5b5cb6b192d2dde64b808f04ae12845b5c38119510c260a5830916cb03846544a11988232c42ad85530b36325c507c5050c4713ec512460384ae3d62184c14b1962327c1f080830292001c02d830918f60e64629824f0c063104130831b053e0acc74c8eb30b69180e0a58cb10732314c12785e98106001c02d825b06360c645fd829f064206043018c6c8733020c003805b0b3602345b7825f188208cc18d8253035e06e414f8c23041a07d430c868d0bd22dec05b4309829632c41848f4d1376314a184c14b19620f84041818b00b6095405b85e30d921884620830918a6147c17681b5044d0c260a58cb107c2020c0c5805b04aa02dc04685e30d9216e42f086c70baa052c041805b0b36095c7ac822f04662d9411a81af006207be6438095073205360a6800e82973e247b98083031a07bc1848623029616f4127805b016e179435d85f90cb6178436386650c0e001c12c8a0f142231dc18d829f05663cec5dd4a119cb22eac2a5c08f00b6152a357c381011e016c2ce859b0d5d283e003825901060634127805b016e17843638607029e283c63b83191d362fe2507c25900b602dc2f086c70c0e001c508805b126b02dc2f086c70cca179435d865b011e152e2ce859b07020fcc1f7849507820dbc19283bc8297063404182ed04b2152c070814b1955152e126854a8d5f2e2c1b98325092a2dac1de454b9ee6016c05b85e90d1a1abc2f386ad0c9e019c5078f7300b602dc2f386ad0c9e179435d865b0bc21b1c3328067193632ac2a5830d053e1bc427a82068de3016c05b85e50d76196c2f086c70cca24d2311c1ef06121bc45bb862301c2096c63b4623861207bc3788b77011e16742cd80d3077e0cb419282491ee60634041805b016e179435d865b04b616f402d8c73185e188c6384b77811e16742cd80d3077e0cb419283bb078209242a9855b0a0a3dcc0c6808300b60bb45bb80b701c2324465585a70c9a28a25bbc2490aa6156c282818d0bce1ab43278b930b4e0c345148b7711c207cc61e4b938bce1ab432785e50d76196c2a9855b0a0a3dcc02d8c431936322c5c9837d093a0dba378cf891ee6020c0c681ef0de216f4127805b016e179435d86150cb6178436386650c0e154c184855b0a0a300472c8bb1145231f45d5cbf509822eaa5d8c083031a093c02d80b70bc21b1c303814f1762391a72cc007092e152c6398319063a06ac5fa4c01980232425d8c5e10d8e181c0038bb11423284425b8bf49c8f001c6178319063a06945f24bb18bd21a34357824f1761384614f831a9803093c003805b187a31dc0da84fb06360a7c0fd4a1198e60c6418e81a917e91bc62a983090ab614140f7818d01060bb41268c010b4e28a450880e10de128462d38f7300b602dc2f085e70d8e1ab4332864f14220c32656c0e707a128462d385530ab614145148f73142213ec63e8c3c9423284461b4c7d89f60e04631c80517c930066008c1181c232aa600cc43049a154c2ad85051ee6016c05b85e10bca179c36386bb0d5a199432d864f19363dcc5c98cab0a97016c1c0854a972728a41868a1183e623822a5c08f0b3a166c24e849706de0fb419283c1077907be2cd8f73031a020c00385530aba2e4c2de81ef1e9a3134624826106360c645af829f05660c745d3844517ce03cc21a87ef1dce053c5088535142507be2a582570a962e4c2de8309011e0524003859b16be08cc0dc8c1105f6094c18c8c01187a0c847ac8c2d168a13040bc8be5042207ba608c59d0b36023c119802b077a0f040dc822f046a3dcc0c6808300b602dc2f086c70baa318a2dec02f18f9152e5c98f73031a020c02d8c5518523124129854b16be16f4608454b98aa30a41298c4d0612023c2ce859b01a60eec1df83c1064a152a608c6150bf2094c003831b053e3bbc608820f174e3c046234b939726095c184808f0b3a166c5c980d3077e0c941dd83c1049231342a5c54b18a12e4e1848b5f17263d346268ca79e9a31441c08f730106063402d8e19016e17a434686af0bc21b1c3328c550b4e14e427a8067011e16742cd820300562fc61de83c107dd2d7e06c80e118a23d645af4b9385ee0bec2cd859d0612023c7b9818d0106016c05b85e10d8e17545c98bf1045e08cc11a802b03720ef41e08c639eb2318c643c0310131318e5af8b4516ae2d041c084fb041a2b7a5f8c5a71ee6020c0c682f705f6016c05b85e90d1a1abc6268c29176313ec29c4b93811e020c003859d0b3631541178233046a00ac0dc83bd184e0f0470880350132)))) (q (q (q (ReplayFast.packedGroup 6 0x10c40f7808307ae16f40fd8c75189e0c6c1278bf7053e0acc0c08f05176d0bbe04b81ef0296020c02d85bd07ca0bbc24083b50cb61aec2f280b70b8706045fc43b587ca167400384b10862016c1da8325065613e476d870306e513e62ce859b09ef023c1df448184a630f21dac3e50b3a001c258843100b619341ba42ef83de025c2de83e50b3a052c00384ad096612c4218808300b60e040fd82ef076a13ec240824f016e06045f243b580b6025c0a5859d000e12c421884ad096607bc2de8381076912062ce859b1db613ec04783bf185200ac78a43b587ca05341b942ef87ca16742cd85e10bca1b1c35d86650cb60fb41b7837307820c941da8eda83f70e040f780970b7a0f942ce814b000e12b425984b10862016c195836f029b3d8c32b4097800e034c0f7809718e60c6c14f85bd07a6020c02d8bf5030205347a682b302a731340fd8bb4829b052c04b81ef18e62fd40c080d3000e0c641908c5f06360a7c2de83e907a6020c02d8c3704a6083c0a680b71d3e3bba04bc00701a607bc04b8c7706360a7c2de83d30106016c5fc818102a63d341598c51177607ee1278eb282a7025c0a581ef18ee2fe40c080d3000e0c641908c670b7a0fa41e9808300b630f412984fb041e05342ee81b518a1025e0f7814b0b7a025c12783e907a6034c0418149000e016c0fd815318ea0c6c159829f1dba3acc5db415382a607bc2de80970702166c28f8a2d13f6146476a415383f6052c1f480d303de001c0a7815305de31d418d8319053e0acc18e8bf70fde2eda177c3d3010607bc0a585bd012e093c02d8151016e179435d865b0bc21b1c33283810b3a0cac1b541fb83de052c2de8097049e0e041f483d301a6020c0a4800700b601a42ad85530a0a07ec1778c3b1db631d42e18b9706310bbe2a9855b0a0a07bc2de80d3000e166c240851f145a28944fd84fb09ee13e461783190a2a14641908a2111ba30b410882ee83f707bc0a585bd012e093c1f483d301a6020c003805b02a2053c05b85e10bca1b1c35d86070cb6185472381b509f62e1c0fd8e1118e9025e0a583e907a6030406980c703de001c02d80971e9a313c624832b06360c6414f82b3063a2f9c77a8ba701e61fbc097816902da08dc2fa85fb1692013436386ad014e199432e83c10bd5025e0f7814b0b7a0fa41e980d3018e020c003805b0ab6154c2828097140628042eb86031852094c5c98ef50b89175e2eb81811679280604883c5079a2802501c59b189e31d41178269063128062cd8a03140a14bc500409783de052c2de83d30182034c06680c70106001c02d8151029e283c04b85d70c06312461482531d1e2f9a2ebc1ef029616f41f483d31692175c5a24a0f83de052c2de83e907a6313c61d85d784a6053204bc03106560f1404b85d90bae1aec364865b0cce17aa4dbc2a510eb147c4d541ef9f1207ba1cdcc9d1956147c1cd472998aa180c5b4439b8ab6154c2cd8a0f187907be0f7839b10e90e7e1ed8c9a873730cc0f7c59d0296001c1cd83e9095a12cc2588431011e166c1df832d064a0eec1e081ef049a062c041805b016e17842f286c70d76199432d839f190232441c383ec8e4b023c2ce859b0e470efc196801f0776096465680d4873f016c2f58b7306dd0e6e1cd8b5f191a07bc1cd82ed073e2bca2d0ceeb03550e6e0f7839b0b4226ec64645a18736326a184c18b01060c221cdc1ef049a020c0c5805b016e178436386650296001c2ce872913760e6c2d04703870232721cdc1ef049a020c0c5805b016e178c36486210e5226ec39180670bca1aec32d82ed01a632741c0839b044208d406080d300ce020c0c5805b016e179c356864f0bca1aec32d85e30d9218043818eb517151c0e041800b02aa1c0c5fb47238e5207bc12680830316016c05b85e50d76185432d85e30d92188430082ed000e156c2a98505137630ec5bc8edb036a07ec391872504420c0411a89ef1c7232745fb8b8b0e06002c0aa4729936e09643948ca28b4312b464e84b30b411ca603381ef049a020c0c5805b016e179435d865b0bc61b2431086010bc21b1c33282ed0296001c2ce859b074232ac1c08b870bd60dbc27a83c1073a0f142188eab0e5208942588235018202a45b449b7994607bc12680830316016c05b85e50d76196c2f186c90c4218042f086c70cca0bb40a583a1195617ac1ce8227036a310a2f5c05b0b3a0e041b789b707d907be0a581ef0bd630cc43a4b6f9e7a02622f5c59d07d2023c2cd83bf00563c542ce800707d212b4259808f0b360efc196832507760f046268c4b17e20df432b86c70cca0fb462841ef96de17ac5b782550316052c041805b016e17842f286c70d76199432d81ef1e9a313c6268b419e9a016c2ce832b16812fc6003805b0b3a12c4218836f070231425a0cc5107020dae1b7843106d612a20f7cb6f04aa062c5d5814d811a020c02d80b70b36095c7a48603045e08cc11a81af029a32342f186c90b72178436385d50106016c60a8b57006a07ba0a6c08300b602dc2f186c90b72178436385d5168200d45d88c3b168a0cac0a64bb180b613ec10685dc9683178c36485b90bc21b1c2ea808300b630645a0832b006205360a6809497570954041818b00b602dc2f286bb0cb6313c6148c4d172713ec5c38c5096df328c7448c55011a2dbc17b82fb0316) (ReplayFast.packedGroup 6 0xdcc2978aba8943020c02d80b70bc61b24300849307d60e0406080c7000a096403380970b3a166c25082ed14363ac44fb815902b6169c645816901d603bc1968b99077a01541a781228943001412c8ca6828f096403382b11e52081c01384f5028e10c41b943058316063463d41f9896e13042ce859b142a2b54568821f060a3122002c007000a07e41ccc3990ba200ba1ccc3d307ae197450741f9873230f4002809703f20e6412d800706320c842ce8ac118ce083c385439983f2001412d80070632025c2ce865d09820e645f28c4107db12dc39e8ac087330fb417b83990b7907e60fc85c303f20014017825b000e0c64190808318ce30f4003825b06360a7c02d8253016e000e2f085e50d8e1aec2e4861500b6000a0fcc1f9094206045fa44a183f200140178c3704b6001c18c832106360a7c041805b04a602dc2f085e50d8e1aec2e4861518be000e107806b000607d21ccc2530106016c05b85e50d7618542f5800704b60c6418e84a10bd20e6462945eb800e096c18d829f06320c8402d8beb041e07d473181b11f151286041805b04a63e1a0fcc005005e001c12d831b053e0c64190805b07021284059818117ca2fac27d820f1d2a07e2250c5530ab614141c08005005e096c0038319063a025c2508be50b4a0fa461d832b0bd6093c6148603168a05b47a045eb800a2f9412d800706320c8401780c1018e3a0c04b808300b602dc74785e302da1b245a286630c060ea461445a597ca16742cd84c1188212dc56a8ad10a5e2b3a250c007000a096c18d829f06320c8418e808300b6094c27d80b709421784107820d0d8e2fac60486071e960692250cf65016d0fb60c68b7a876b12dc0d5414d8b7a30bc2ce855b0aa6166c27d85050e7e1d0456c8a1701aa095c6248263043a2552002c00518ee00140a68c9107ca32aa0a6c14d000a0fb40c5808300b60bec05b85e50d76196c65583b519210fb604b859d0ab6154c2cd80c701a60fa46558c91187a327428284fb15b2285c56d851f05fa2eac52283a784d208ba11bc16d1c3d05360c58005012e020c02d859d05f602dc2f086c70b9232a461e8cab0b4e286c1768c511e9219ac60e414b85da169450d4005846e0014617814b000e16741d384b1095a10c42598c73070205340fd43a7812e020c1f48c730b7a31d427d832b170e281432c839f8d92198a002c005046f0f5c1cf40058296001417d82368613023412b80d4846f167400384b10862020c0c5805b016e179435d865b03f6178c36486630c4218042f086c70cca172425684b30b3630dc64d8309176a10ec64a838b07da0f0411b8c8d0743023c1dd4237812e020c11b83c507522d5c3018c4c83f7016c1c081fa800b062c0a580970106016c1f482fb016e17842f185e50d8e1b2435d86650cc6196c0028c371876310c19584a10bd50016041818b00b602dc2f186c90cc618842f086c70baa0fa406980c7012e166c4688381193632341d083a70746147c002864c91a3020c0c5805b016e178c36486630c4218042f086c70b92154c2ad850507d2033404b88d1191a0e8411b83a291a3020c0c5805b016e179435d865b0bc61b243008097000e167451082ed02b6285c075800b01e613ec1b788d117812886041818b00b602dc2f286bb0cb62d945d584fb1e922b7c5c3820d1831283e1ec8c9691af09ac06a414b8296235c6394a0587520e8c62483c50c062d3a46bc14b11ad27ee2d384b5896a127a46bc0970b3a325c61b8c9b0b4e286c1768c4d1e92305410689128c9b3134301822f16ae08d404c43a184a20304063808307820f0c1e28c8116ae180c0288c4d11ae02a211bc18b0106016c00283a100de31341068f491829052e04b808300b616742ad855307ae0e040a582fb0a0a08dc63d8c2f0b7a063427d80b715b617842f286c70d76199432d83f3093207ea11bc2fb07ae020c02d818b046e02da250c3a9078a0f9e614860316890f8e2d38ada846f179435d865b0bc21b1c33285c905de0e041eb8237171613ec6318c4085df130404b859d19622ff45b284b707cd08de02d81a083f70dbc1b98325065613e476d8ca282970e041eb80970106016c2ce855b0aa6052c63d8c2f031a16f417d850509f602dc56d85e10bca1b1c35d86650cb60fcc24c837283df2d3c3018c4882970e041eb808300b6062c17d80b70bc61b2430081ef086207ec0668097000e052a0fdc0830316016c05b85e70d5a1a2c2f186c90c02034c06380970292166c1f1813909423d241198435174206bc5d88ba483df179435d865b0bc21b1c2e4838107ae016c177414b8282062c06980c70106166c01380eb01ee08cc0ad815705da08da04bcf89012e07ec648409783de025c0a5859d000e12c40fd89fb0b7a0f6c7a6843101060964326831b053e0acc2ee8a03989a2ed41278f0493f7052c00380970c9a19762ce84ad0962157c2a9825b06320c6c261832108760aea326c1fb03de31ca240c0b71d4204c2177c06d000a0dba0fdc59d0296001c04b84ad096207bc041805b05de1c9412c81fb0b7a21dc17f824f0bba02dc64e851f090117760a481811dba2fb42ebc2b306351206195825900ce10c402d85e30bca1b2435d86630cb60e941b7837507820ddc1be84f50406005c01584c3190a11741b041fb85de0964003859d0296025c3928f4d0962)) (q (ReplayFast.packedGroup 6 0x16c0a583eb077a0f0403f83eb000a052c069859b018e1674003825502ce009c1198e1901d6398407083d300b60f8c04280b70bc2179436386bb0cca196c2fc86af025e2ef21f1c0d30b36031c2ce800704aa059c01382331c3203841e98005029615747308553088a31546298ba70b4e10d439d86f086e7034c2cd80c70b3a001c0b38027046603ac73080050d02157c2a982bf06e60fa41f184b5831e2f045db84a18a3e2e9a1f1ce1901c20f4c002868100b60f8c1ee8085016e179435d85f91eee016c27d8bc1093f0a9409743e38aa6156c28280e107a6034c063805b01ea328c61d81a1176e06d404283e286e739842af8553057e034c2cd80c70b3a001c0b38027046638640758029070203841e9800500b6052c1f583bd07820fb41b9807f80fe02140a343ed800a052c2a9855b0a0a386402d8cb118a631045de808509f606d41f1c2a51c4e27921b9ce1901c2016c1b983dd010a24d21eecc5509f630a21b9c5530ab6141470c80e100b60ea40428372875331546148ba70b4e0a944f2425581c20f4c002868100b62f7c12a83a91e9a39a478383e902962f7405b85a70bc217942f386c70d761ab4332865b0d16152c25a43a9800a2f7c12a838101c20f4c340859d0ab6154c2828bcb09f60ed478383e917ba0ea41f143b5800a016c7a4860317922ce410685b6875300145ef8bcb09f6154c2ad850504aa03841e9805b02960fac5ee85a70e9a0dce05b85e10bca1b1c35d86650cb61aba1b7c25118510c360458e8702ce006c07c80d501ce05f217fce790b91056e00280070b3a166c5e98c490116056a177c005000e16742cd8bd702b631320d0c005000e16742cd8bd9189e056e75d81668297063c0c98bbd1cc22f720a3c0b71d02178207ac05b010e17145c340059f120012005cc2f0b7a16742ad85530b36141463984fb15b100262d384fb15b5001600380050012002c648806f80160f4c1ee87251939002e1e983d707aa1c946464009800a0964003806f0016002464840978b3a0bb42d38a1a8017002400282591e9a025c04180070b3a002c18d829f0566051c017814b01e603d41b984b105fe10c41278ee6828f002c002800704b20c6c159829f00123d3404b808300b600bc0a580f506e60fa46288c9d049e051a07ac5530aba124c22280f48297002c002800704b20c6c15980091775051e05b83a9073e178a07ac0830b3a166c0798435156e2aec29a8ee6801700240028f4d012e020c003805b0296173405b85e30d92198c63b80f50016056c39281470e060ea4655414b801200147a6808300b6052c2e680b718ee178c3648663001200147a68097010606840ad83e919560ea464e414b801231dc07ac0970b3a052c00482ff000900260028259000e01bc004800504b23d3404180070b3a03d418d829f05660bbc186802f06de12c42188a0286df020c02d8c530b86093c752430d85de03d4002800704b20c6400480970b3a124c26083ed17e90bbe07a80070012020c02d859d07020ed4177802f16d6093c25680b70966383a177c0f507020ed4002800704b20c6c15983190012025c2ce85530b36157424984c1088a128456082690e86087438b40f58012001407a8c731e9a025c003859d0b36326c3928c4d05da28640a9c51f191903d600480051e9a025c041800700b60e040a985cd016e178c3648663001631242de83a90e4a31d2005c5e50d76196c2f186c90cc618040028f4d012e020c003805b0b3a056c25884310e4a0dbc0a3800b01e9056e04b80831962314c18683a9193d054e004800504b23d3403380970106016c2ce859b0b9a02dc2f186c90cc6054c62485bd075231d40478b8282a7179c356868b092600147a680970b3a0bbc2d38a1b093e0bb425b8be68013001412c8f4d0106001c02d800905ee0c6c2ee829f0566056c0a9802e8b87016c5bb415b80120014003825906360acc14f8319063a0bdc2ee8f4d012e020c02d859d070200bc0ad837307d20ed412780b70bc2178c2f286c70d921aec30386630cb617e42e18431095212cc1d481ab17ed0ea619583a88b870dbc005832b026e2eda1dac005000e096418d82b3053e0c6418e82f70bba3a5c7a6805b17ce311c5d380f31e761fbc2fa816902da1b1c5a485c91da201c41088c0486e72dac629415b8702025c041805b0aa61574249815b088a093c05b85e10bca1b1c35d86070cb60dcc21a83b517390dce2ce859b06e512862ce8a1b142a1264506415b8aba154c22284c10b3a2f9c5d384b7086a2aca004c00902b6062c639415b801231cc0028f4d0b9a020c02d80b70bce1ab43458009012e16742cd8c9b13f631341768a190a3e325c1f48c8c8013001412c8007001201be0c585dc801300147a685cd012e020c02d80b700de178c3648663001231ec2de83e918ea0cac5024009800a3d342e6808300b602dc2f386ad0c9e179435d865b0bc61b24310860100de030412c8067012e0684176815b001600245c5822109ea08d418341a19e9a314c1f481478bca1aec32d85e10d8e19947a68b41189d01be1c0800504b2019c04b8083000e016c05b85e10bca1b1c35d85c90cb612842de85c3028e31640d084f5040606dc6068035042201ba0d0c05b016e179435d865b0bc21b1c2e4838103422e2a2e1c4930b3a154c2cd855d088a2eb421a8373956e) (ReplayFast.packedGroup 6 0x310c5fe81b501c602dc2f186c90c0218841108227046a0e7472d8155000203bc7678b9916d2013472541fb8b3a0bb404b8a15096e2ff20adc0030ab6154c2cd8b1316362c8c59782ed0a3e14143118b20827332740718bf6826b31dc0718bec818f000c58680e3164d02be62a855b0aa6313428283dd124d01f6734807c80ff036c7388b4880fb2f9c6278c5507c230a402f800500fa02dc0718c5080fb31541f08c2900be000c58a80e90bca1aec32d8c4d06560f74628837106ee0de4625806f809601f2003c0451c950016002824d049630ba002c36f1891000e003807f000601bc130831906360c7414f82b3000a3b7405783e90619001603f806f000e098418d82b31e9a001401740b18d5a17ca002c003000a1a0477a851f1ded02be2ce808b000e059c0758e8702d2398400180af0fde06445fd40af973a061c5de406f800602d405780b300fe0014003859d0abe154c12d80b106320c6c19082bb1cc22f2c5e2818717ba2f5c01780c7027213ec1da843107020f8c258400380fe000c7c4815b000e098418d82b3053e0c6418e8f4d011e16740378e8702ce04d40b480eb093e093c017406f800e01fc7c4815b04c20c6c159829f1e9a001402d8bd71cd22f345cd8bdb00de0e040fd80b7049e2f7a0fdc05b0bc2179436386bb0b9217e4757806c82b7000c058c08f00fe0014003805b0abe154c12d831906360c8414f82bb025a39847908bcb17ae2f6c107838100e2172436386130a62279a001cf8900fe000c003826106360acc7a680b10b3a031c045800702ce03ac743816900fe0c6c14f8319063a0014340849f043e086c134879a8163000c05881358b3a022c003816701d6009c743816900fe098418d82b3053e0c6418e8f4d00ce016c186849f01820f4c0428e8f016e056c5ce40b180fe000c003826106360acc7a6800517b239a45cd800700fe0c6c14f8319063a001402d859d178a2f6c1ea80b70bc2179436386bb0c0e17e40d58135096612dc796400380fe157c2a980030162068673086c303423c4a058c0df000a2f12001c07f000e157c2a9800304920c6418d80b11cc2068619082ba816301fc058800517b22f2c1258bcd1e92180c73a8bc9167208d45ed80350cd60f145b7400380fe0014003805b0abe154c12d831906360c8414f82bb025a39847908bd91796021c0018399016d056e02d85e50d7617e473d415387c23a2207ac4a1178101fe0028681000e016c2ce859b00fe2f4c79185bd0116059c786802901ea0214127851f18ea0efc63983d307d23e2463b8c7b0702064463740f580fe056c12b8c4880ff001c2ce859b00fe03d47a68259061a031c047872281eb01fc00280070b3a166c07a8153011e0efc5eb802902cd054e07a82fb00fe0014340800703420c3412b8c9b02a639846278ba7031e1674045800702ce03ac73080050d02016c04383e10a3e30a45d382a5025e17ec35685e7016e037c5f340f585f601fc002800700b616742cd80f5096210c40fd808f07760efc1e0802b00520c941968e4517aa2f7c5e58ed7006e0df41f283750cae196432f86c70d921a3432a85b90c320d0c1a08f15000a1a04264805b1cd22f340da8ec51de2003c10682a705460ff476941fb80fe167400380f5096210c425682fb000a1a042af85530aba04e4730830d057e110c12b84631f1207ec12a83810e06147c62842558f9a206c18187e283f7001c73080050d02016c5e08c5518862ff41528f6e827321dc002805b17be2f2c5ec80c709f60cac7a483751792197c0d8820d0d1a18640fb40f58aa6156c28282fb00fe0014003805b0b3a166c0a580f5011e0efc0148325065a39145ea8bdf17ba3b5c1be83e50b4e0dc43a6865b0d7617944cc40f58aa6156c28282fb00fe001434080070abe157443b80f507d6398418682bf088a095c17780850272147c76d8c9f176e169c1b941398b3a022c003816701d63984002814b178204e462182a518223b9a07ac877000a052c17d807f0d02001c02d859d0abe154c07080f5011639840b3830d057e03ac12b82ef07da021405b85e50d76196c2fc81fb04aa10d473e40f581c221dc0028bdf17962f6427d80f4861b167418640c7800a395a03fc00500fe0f8c0a583a91e9a386464880cd1e9a0fac730859d018e001c0b3802701d60f8c1e98f29053e3e246548bbb18a210d40428ee6893f2e9c3f78be687d700145ed43a980fe0f8c1d48c9087c7034c06380050d02001c2ce859b19560fa45ed8c9d02ce147c013823318a10ea62a9855b0a0a01fc002855d19562f6c61e8ca909f639842d38bbb088a0dce21a8ac685df154c2ad850518a60f741d4407f87a603340638005000e016c2ce80e100fe0bbc0a583731e9a38640d08e6102ce009c0758c4d176a021405b8f290bca0a7c7564373800a01fc177814b05f60dca177c0d3018e00143408c9b07d2054c177437381c20f4c06980c7000e016c2ce859b034239840b3802701d608cc6268c37176a02141528e9c84ab016c5e0849f188506860028bd680ff034c06680c7000a1a04003859d0b3609547308167004e03e41198e1906e6080c27a807f07d212d41c080e107a6034c063805b01ea06845c78085006631ba03fc2551cc20dcc066859d018e001c0b3802701a6080c794829f09ea166c1198e1900520e0407083d3000a))) (q (q (ReplayFast.packedGroup 6 0x6cc01f800e80fb166c78a400580020014001807d163500160008e610abe154c15f800500fb03a40318075811616740398e71002a011c7934005829218ec730808b000616742cd8b1316462c34584805f04a2021c0c282a5165e0f8428f8b151e223d243018257046608d45888b03004e036c01d814d1c8a0e740cc89d90b4e2cb2000c0011e9a001472b400b836e079a002c00518ea00047a68c490b7a147c0018b1b01d22fb4033859b18ee02bc022807707260e4463c84c3079631c425c83c315110016002807d00062c8c074800119463d34627818b0b9a09647348c9d02720f6c05b800b00e901f60308c8c80eb03a412c85e30bce1b2435686210c9e3ce403e8f7e80173d3462780031646019c0d781b304063064024815a800b0004005800500ea26ec745407581d23d34033807f17cd00160008f4d1cd20014005818b0b9a01d417681350b3621dc05b80610e4e147c64d413585da03a412c80670bc6179c36486ad0c42193c03e826f046a089479c81af0366080c0ad80490a3e309a03ec2ed01d2062c12c8067063a09a430b8307053e056c00b8f2880eb3d342e68c5518a20f8462680e90b3a018419580b70bc2179436386bb0cca196c1b58f4d00ce0ddc1bc80770096312a005cf4d00062cbc4dd8b14800b00047a68e69060a001463a8c7b08fe31ec1ef8003163603a45f68f4d00ce31dc09a8c7303f2018419580b70bc61b2433183a3078631c40258072800b00047a68005189e0bb40018b2301d2327c5fb80670982327425b8073008e01143308efb11050016000807d060a3d347348097000a01d45fd80e307aa002a002cca9000a3142005c4c11c32166c00580751962314c176851f03661c9c16b822680eb13042ce847f000a315403a8be6801716746028c2317c60bb423f800a82ff018c024807682b7143c03b41518bce02da004c04500c6392a000c59b0002030c067817f00122f4c5ec8bcb010e017c1288e5717be3d24301822f07c22f2459c8235007605440a680dd17b505461e28bda815f31dc63a859b169e0f340bc83c502da224a04bc0491c5501f60018b2f09562cb45868097162a180c0bc82371605001623f8097000901d62d384b715a9002e25b8a148013020c000817f1d9221dc17d800918ea30bc2de8c7314b60cac27d8075175a03cc005851f189207bc7a48c0d0076003c2dc86c90bc6196405b8ec101b62f42005c553185e16f463984fb00062c6c2ad85050b36002c512814f115a3c940bb4075985e16f463984fb0aa6156c282859d025a1bbc5f6847f0016147c62481ef0c0605b40bc889c8013154c000855b0a0a033c061855f0b36002461d8ca31db601d415f8bb7054a26a44f282ed05fa313c1d389b480eb32740ce8bf70982327c25b85a715d5002600082fb0aa6156c282817f0abe002415f80750122180c057807d02a226ec1f34151854a07ec1768ba680fb166c03e82ed10e902be2a9855b0a0a21dc04180030b3a166c5978c43178232ac64d8bfd1ebe0a9407980e31356269c4d48ee7073a0db44d189a107220f2a03ac5530ab6141443b8ec9079a05e403a80af187a2d145f283c5140205b44408303112d02be1e6821f043606d203acc43178232ac5b48151054a0f1417689a28013000406780c30b360674004807502b602bc6294151810632ac394862517fa0f1406e803b1d9d0006000800304422c2a000c0010006088458d4001810600042cd808d04ae08bc11a86031e92062c110800302a22c8a110c001011a166c12b815b82b608ca0a8c003165e0f84589805f02a1087e1e682a517762cd45da83c5140213ec1818a90836b16742cd81b513a5086e2cd84fb19222d5c1e289c70a5e27220dac9e1073a27120adc0e902b500262a9855b0a0a000c2ce8b13165e2c8425580091659056e00e8159802e01ca0a8c00316262c9c5888b0304a200ec1e280dd029b3b0c04c40018ab6154c2cd80011cae062c63a8c2f189216f428f850518e6002c27d8151144900060a68e570aa6000c2ad859b0a0a000458d8c75185e31cc2de806301d213ec28f81b5001500062a9855b0a0a053472b855f00020afc176815918762edc6518edb054a26a20acc14d1cae0bb42af855300020afc03a815902b603a4031859d0aa6157425684b10886118c03d41fb8b360a945da8bc101ea188a0adc2ed0b3a166c0ad8a19134e147c0fd8c4282b70bb40ac815b03f626ec62141fb854a2ed45e080f509f617f20adc0c1019a166c4d5839d13460f341e580451c250566001859b16262c244db8b2e829b157c2a98001057e31246148ba7054a01f662a855b0aa6313428283dd0b462792000c07d1cae00040a64005800a32c20a6c5530ab614140ad80e900ca166c0ac8c75185e31cc2de814d09f6147c0daca25029e22b4330807282b3167417681b519462de42d38159193d06d62ce807502b312b4258843b098501d6176859b00ea147c51685a7142101d6658847f000b13040fd8caa800301f40008c7519460bb42d18b788003154c2ad8e6900fa056c2828ec907a60304002859b000230bc63981350b7a0cac27d80b70a3e17940058a250d76053c32d88ad06e20ddc03a40019d920f4c060859d0b360bb40da80011432147c5fe80e3016e178c36486010c422d4c0ac41b587363242000c2ed1d9226ec1e980c100ca) (ReplayFast.packedGroup 6 0xa62306c35705ad17ae04180870bd60fec34186730831181e12f83188c07046c150460189aa134c01645ff84c6235a2fec11d053517ee1ee823c8bf309d417a45f5810e021426485248be7166c2cf45f1823a0caa2f5c3fb090d17a600a81e28bcf014405345e587423b8c27b45e38526014c0f445d58072017406d85e1000a399c2ea45e182e202522eec56f0ad607a21b8c4d7052d0bfe01b837d06e20bfc0364489891204122e8c05703ce0794015811d06cd14c604a8531034d173607485c7809638520c7c18f054a3a9a2e2c1e503ce09ec14a45c381ba00f41e3809881af137c06b45bf89c2159a2dcc56d0b3d07d6044817a80e70a94039894f03e916de12d826e8b6b09e412440b7816e08e22d2c19d027d16661e383ee8ab3004c70e454b87b6051a2a3c4d7060d14de22f84011c8514d6019806a8a633b64304452d865e0d92295c02b03d114a625c81a68a4f02fc05e831889e700ac1b144b58376079a1f3c5690b3d0b8e141829f05c500361f3800c895b13c41b24313863a0c4a255c18102d600cc07a432f86620cbc2b344a18c7218b224fc0471c390af60248e1c856b0ad42ac82bc829b02040a6449181b63b3a1ecc3d91009123e2498738891b0184778442f81023cfa002c183000910b60408c868857014c77c44298b3a3892035c05b00d501b602d806c80e3016c0384155810605520fac05f03e9026604080988447021411141578106055a1b8c06106e102560408094874b021c1d241f780be07da09bc05d026d04c602e813082670174099442780ca3aa21fec6c10cfd0fc6360869487db1b2c31343eb8d7617c21f3c6c70b8d0f8e36386aa87c3194c32443df8ca618da1eec6530c550efe3478676877b1ac435343bb8d621a5a1cdc6cd07350ee636686a0876f1b3434e43b58ca219b21d4c6ad0c190e663648398874f1b2430843a38d72151a1cdc6b30a8d003e2df800e873316e400740f581be016c07a437581e6017472e437380ce3ca20e1c58503850dbe04783b6815b022405640a9811202a214cc56f05310a6e2b7829a8403019c100436b811e0ee21a1c08f07790d062cd85288413019c104420580ce0812101c0670405081e033820684670234119422d811a08b2117c08d045d08c60468230865715b4214430d8b3a123a183c59b0a590c162ce849085df1674246413f80ca04fa0a2c065028901ee031807a814f022405340a581120292055c0890155050e0328142828301940a042d78ad613ca159c56d085d0a9e2b6842a854715b421342a18ada10b214ec59b0a550a5e2cd852680ef018c03b42958ade0a5a12ac56f053909262b78294831715a42cc4105811604120afc08b02bd05960458164800f0e5c003407d811a01f20a5c18b029508de0248e16844f000c597422580062cb2110c0031655087e0018b268437000c59141fb80062c820fcc003163907be0018b18836b000c58a41a180062c4a0b3c0031621058e0018b0c82b7000c584415980062c1a09cc003160504d60018b0a825f000c58d40f59e8e01aa06bc4dd005902de31980af8d6218a203ac04500ca392a039c18b00be0a9479d400d8cca0fc2003c0010abe154c0d08001000e0c545a68007001a01cc000825b063616742cd89d5033e243c017853715b207cc2d28c3c80e7003406b800104b6001c18d819b033e210c2cd85b508fe310463682a10fb500360008007015e01d40228e551c95001e000800d1d0601cc0748007011a056403e400780e600040068e83000e01d40bc80e90b363aa477d88b10b5222bc28c807a800f0004741800680eb00042a9859d0ab605e4282802f1cae147c6148be7169231340b684fb113a0e741e6889080e7000412d85530abe003415d819b06322d340018b1300be2c2c0008b0d0302096c2a9855f001a0aec0cd8e83053e021c58a824b015e01cc04480e701aa00bc1e980c7164202dc74f8ef080e7000c5868b0b0b3605e4581816d164e0f341e28892801b000412d808706423d9c18c8edd0186032405e819f001a01cc000825b06420c6405e80c900ea39c4000825b06420c6405e80f504dd01d6097800104b60c8418c819f000616742cd84ab00e904be006800104b60c8418c819f017a03240618f671dba021c09780739e92180c73a807d046a005c039800316162c342558b11160603cc01d816d01b602540ab85d50d8e17fa097c00104b60c8418c80bd015e09bc0648e7101eb025c12340af800602ba006c00104b60c8418c819f1ece16742cd8b9b0b6a003407a807591ea291a006c0011ece096c1908319033e2e6c2da8b9d0b3a180c0bc8b3502da22142d688a0800b03b40974001800a019c0008003001a01d458d400d800a3d3403380011cc205242af8553001a0c8c15c81630c76393c7948247026a005c725400d800a019c0008149001a18ec7948017004e391405e8073026b00147a68003164602be58a851f165d003600280670002003403ac0e900e901fe0148366801b0014000800316462cbc0018f4d162a147c1f0824d1cc22c2402e8b0d030a021c12c8b27018e02dc2f186c90c42198c03f8163046a088c00681b3074a2c441e28f31160501fe2f386ad0c9e178c36485b9049a000c7308b0900ba2c340c28087053e022c2ce831d05b60c2c2d38b2d0332059c4ce8b2101d603e4588832b160e)) (q (ReplayFast.packedGroup 6 0x4462e859e802321dc4e289c7019a037c0198059095a03b40c180110642069c30583eb1d460434171800480231b444e28a01070e27540668377095a03b44e380df0066042406580f5063a004420a810f02fa17b40588f311cce173c0c7866b1b7100461bb80cd138a271c50083870da2275425680ed01ea0c7403181fb0212032c05d801f002209bc3268361134512b603181fb00ca27da07ac0df0066060c3f781a501ea0a94305820d1bde0fac6dc810f082a12b2500cc8f110b018c44246d1938e1b424fbcbb30b3d2756033806303f630d42cf49c7819a05a40b8806303f6271c5aa859e938f27144e380bb0022029c03181fb0792268a4e3c0bb0022029c03181fb06ee27541e549c580c62c7c442c1fb0b3d220e2b082a0819b271c4e28063019a33b4675837919e103364e289c7110a27dc44180cd09260ddc032859708f611e421084450aa616e24fdc66319a127de4fb80cc910b018c4428cc49347268c2cf49f7892613024f3c4f1053527164f38883019a124c1bb806513ee10942cb8477138a15742a98444938b220c4e289f786ee018c0ac89d593aa167a4f3c37713aa018c4d3c1ef0b3d220e44189a713ce361c1c58d8493cf0e0c1c08d88934f018c4d38cc293a70e046f449c98716377a441c9e71105268e6478999870e31fa441c9e10b3d03360668883134626624dbc1d1051e267636584ec93330e0c1c08003194a167a441c9b71346033400e888313920e241c58df71bbe26644ce8dbc9393000c649859e819b268c4e480cd13a6018c58f859e93a7018c4e480cd13a62ca42cf49d3939203341bf806313a5033606680c900ca15742a9859d088612c24eac01f002215b42b583649393018c6898d0906fe343a4d1c9b7139227541bc89f7084a27844d149f793ce018c0fc859e93cf006c008856f0ada049a4f0c0cd00ce018c00f84f913b3001c10d49d5938e018c10f89d3964a167a4e4c063138e26ec67649c7936e000c2dc80031345271621289a29107019c6e488831b8d26de4db8063198636141c58d87137635ea4dbc9b707060e046be8d891377165c37c49b780c62c144d5c1590b3d269e663837f1989268e00d80110d3a049a4cec20d0dad12460418490933313c42f146f98dea16a437c494f8c5e0a3a49ac37d1bb112b600f80110959249e4938d9902de34f2493c17102d634b2487c56b0b3d0ece1d9829691eb028c1e844818312120246bc1cf1e2d23464688cbb196605b465c48d191a232dc0b78cce91a305c40b58cb4915b2244676467d8d2619f2450c3c106cd227626384e491230e041c38dd6910b22141c083871afd22160318cc306f2330217fc32705fd220e033806306fe0e2c67146258c4a1922440c273039e131c32485811ced21de2d586f890eb19e478f484384d2078a402c39300f507de12981f68e8301143a047db809639aa2ebc2610bad1e6e196836e8e9b07041004137831203cc09b4743866a159a3a0c0e500ed1cfe23184bc8d0b05e40be80f9062d0ef61de86848c5b0ee431646c587be1b142c9473d8f7e1dbc08588308e77100439cc58d0acd1cbe0238e168e5311b47214727867a1ac626484e48a7b14f429f86b08e4b0cec2724723867a188238ec17902ee0134054471b8b1a10fa38bc27d022e0a6a03fc01500fd1c2e02880ac8a8f023c04685468e0f132427386258c4a1a6a381c089011a07741234701839a13b2346c4670d191bfe28c84728dfb119434646f18bba0314061831b06451bbe19f83a387461b7e1df84168cff35846a8816d1a35177633f86f70bba09a42d4871a8dbb11a415146cd89ce1b2e1dd86328d8f09cc14545dd8cfe1bdc2ee86c68d93162422146c78b521cba360c45d0c251aee6ae816d1a2d156605c85588d2f023c04483cc8bbb1abc35d808f00260234011808b0b3e153c2b7854d0d2e177418283070d921b0438e87430d8e1c2a364c013004617742b7808d0e021bfc38386c78396087460146c18112022c0a78b3716da05c45e146bb818a030c047831b000119fe357867e8d5b023c04586ac8cff19fc36e46b98daa1b6c08586e28cff1b5436f802100260b8409080c501860c6c37e83030cfd1ace264821d073a1492358c419051619e61ef86788d5f022404581788d5b100c18246ab87fe0582353c5dd048d1a961dd84e48d43073432446818992139a33fc08901161a0433f8d6302de34e2340c6811b291a762b7859e8d2f0084009856f0ada04a234ac08f01161024182468f806201b479e842c8d1b16140c5468b82e205ac69746819aa605c4694467f82d605b468e467782de3502339c25d037e080a336c1c7036e141c0f341c784b219920e2c1c5038e159a332c1b70405120607984808cc7065c0af466184ae08fc0dc822c8cbf00a43288e0b024519762d485b114ad17c620085f08cb71324275465980ae14b232bc5ad0f9519560298126890301742404155831205547b481308ca7015c016465189b2162c2b3464f8b0e0b740c5464d814605f2324c4c709cd18ee1db86908c731a4c2734637898e3b4a095c0f902bd04960958015024918ae20182a28c530fc435243698b3a167a1afc35f00320da2313c05107920cb41b0462587be0a22311c40306551886338869309ca150420b461988060a8230bc58d088918562c682b88c271004195461184f2) (ReplayFast.packedGroup 6 0x13243924397842e0e5c2924521899214825efc5a917bb16c4404490387f2240a5edc6bf0b25297e19f8a5e97b311942614a33950616b45194bd788c6130a5eac1cd12492f4e2bd857d139d12c606084b094bf0cf452f4a9d86761c024a3c3fb128d0ef61fd83ff153905861de816091a7234c3df4bd188a220fa555cb87155513662c4856703e313640f84bcd869e0f2a5e5c5a910b92f265a6802c978b0d241504bc180ae0d8c5dec02b03cd183e1da860e960f2c1c52e4bbb88be184a5dbc5ab10e12ed620586509763113441e4bad90aa16ac4324b1583a22c525d5ca490cd52e962d585b31011120e2418690974311843094b15962a24da5b9c497093220ea161cb7305860b3c3be4b9d839a1dea5cdc1d10e0d2e660f984fe92c7131c4b14b97867e01945c9ca4909d92b5656a85a9169d2e3e0bb8179171701340934b6b96d620325b7cb6f10212e1e1f483a097070e5c19b83ca96df112c41e4b6b889e20aa58ec11903c20a6a55fc27303962c72552c3e906d52a8e00b802b06c108f610b80910479027e04f835b07a1116e552845b14c52a5e16882d30f0129de42d881908aa20da530c2cf0f250b2e55f87af0f620b2c3e249d594c227545bc883694c329845b58a7694c32a5c551845314c12dae226845914cd2b6640d85a910312afe5b58b6f15b129de53b844b157d2dee4ba82d5119d2de6228845b101d2dde4088453107907d604581f496e71f2c162878095570e84555844496df0b4416187dc95b32b644dc4b6d9e6a1f4a5b5c2c705a21f2a5b4c1cb05112d96200846105452d7e196834296af01340524b538b222b6a57fc1d115fd2d3e56985ab15c12d362c584db0acd2d160268b4181ce029259ec49d092e2afa59cc5610aae2ce2460c1cf1181234e16382d311a52ce60fe8504966b0cdc1504b2f8b12159a596c40300ae014c150494787fe251a595c1cf180d2c9e1dd86a08dbf0cf439386df0d312c961fc8ab8964716a43e24b2184021412573c5af15cd2c7e1fd83f910752c76162828896372a0c2d58a769327268c4c94aef80ae0d92310c33f0c412b6e57785a915b52c666b68d7309f635c256fcadf0d312c560e788c696270cfc2724b118c660eec3244b0d84e60a22585c58b057522964dd88a4961316b44384b07859e24924b7c96f12e92c0e02780ac8e870ccc3a1495b92ce16ac4ad4aff839e22fa579c0d3018209ba4d1c5af13452b962d48aae937716bc4dd4a8b951616ac54a488b95f216ac572488785ae14541b044a18b5e16c444342a9855212843634889911216c44454aed8d321a6c1ef83bf15da0a324b7c52f12dd2bb62a2841a95bf0efc20e4adb8b562bb256cc2c511cd28362d78a0c911322cc2d6888895a328dc2d68a94914b22cc2d588a49327267c2d58992959f073c3244ac1867e38ba55bc5b30b561cda2f5c10b0bd52ace2c485048c070d643014a3f81f2048217ac64705e9280e51f85ad140528fe51f85b115612aae068813e94b329642d68f0e949b2934527c5af0b6216a45274a4d949a16b42d98af0949b29742d58a4c952316ac404497392e614c62d8853092e7267c2d68972951f009c014823301a613da523c0cf01a2291a544c1970631296e0148019024d294e00c81e886a30d4447a4a4b881600b219ac33509ed29261df8698829b00e40a64a47846600ac27b4a458d7e18bc338828b0a8a106251ec59719a528ee70e8394944b03740a64a2182161dda50dce210acd286625b800c942f10342b3488b8b52222a30bc40d0276185a50ac10b0ec5032e00e80cb0465284650885ad0b662b9a508ca530b562922500c5f91c763c5a4cac9950b5a16cc5524995947616ac51f496d940226542d6896c941f0cf471843fd8c8609dc1fe41df83be0b5a506c5b114951db6085876c940b0b1c169877c940716a451e4a018b6616ac4ba49fb837e097411949f785ce0c8a4eac45508ae112453649c788aa112440749c588a220aa4ddc5a9114d268e2d48994910b1f1439dc5a90f8d14c62d48974886b036c298425181c210d2039c25100e517862b6873a82ab03cc0aa448f807217821ecc0e307b104b6096848e891b093c246442f806210ba2ebc19b0bad001602e8004885b03642164429800610a2354c08317ae02145e68f4d17962f7c2ad85530d5121de2ce81650052166c74280d109ee065c000448983321222376c083010a17e2354c4fb0a0a1bb22fdc5fb0d511fbe22f82a28dcf09641034215839a085432486930c351b5e013801503d11b460db82048d9f159415d467780a604a2335c33f0cb5018e03186771b3917b62bf85750af62bfa256caab067e2a3a21ac38b09720fca189c1b903cd0b8e201830c83ef03741ed814c83e3136c016419181be01aa0c7c0ff1cdd054626e83b1052d03d607b82ab027d033612c82028193014405240bb81d2201202cc4fb03ed004602c89bb002101961fd841680c705c40b58d3080b321dc26186e6802302ec0318cf100220f5c0668065199603b40338cdf0196032402c8cd30d9e060c071887701ea3a8c0c7800519d20a7c0c8815107520c4c0d5419180c6019c66f81f10dad03d603180651996060c0338cdf00b2006c3058ecd034e09440b4816b13f633a205dc0110702018c0f780b198ca167a00fc191086a04c2008c01117e62212008c06303f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95e2b78256944b166c1f34a19881a110a4eac2db1c7d25be16d85b49283167434e46479c4610fa242c0570c4d0ca63238484801f0ca4021800e83c700cc077816b01be055c0f1806c834b037c0d28eeb00d91cd613a839a8c7718ec28043cf81460f3a247c0db091d197e015865e8263060c0984703870e00dc03646078f6e0b4c3c244d18112023c1e7442b8276110a1adc13b0575039607280a885f716b439a41e39d22172a065c2fd0f9102de0cf83188083010421580b713aa077428382470ce609ac06584d106b601dc0ee8bf90782091c11a862d079a009c4a080d107a60eb41f4869d062e181c112816705f63b2409c821f026a063401d8a248197010405b89d503ba091c38184d117f2078c065835d12dd285e70b81ee93e30d0c00049e9868627624eac42b14c202dc21582eb0ad609ac03d89a68cab05f40bc80f90ca925ce02a8126924b2cf455c8ad289df27a452e41e389a2091c046856b09de078c78c859e89a3091c16b826309aa134411945ed8bda2b1a316c24704c608ca05bc041085602dc160862d0ad6167c2cd855f0b3a278458e82950492044c0ec85270002275431383d08c5b10ac53080b684af09e432840b7816e111c21580410ad6095c526859f0b361674291c5e50979116e10e8238816f141c215804117f2095c1e883cd06962bcc27c869d0a4602da12bcbf90ad610ac2cf859d13aa116a05bc25712ce24944cf8a2f1832072c05b8c228a4716a45fb8a5912e616b452a89f111ce1334297821d184618b429147138e26043a4eacaf30741116e2b5845a84af16c452b82570ae61b124bac34d080a0a8222dc52708b516262c48a168c4f023c31347398b3a10f439c426f8172031413749418ad6167c2ce84f907420d2c1e8425792ea23a44a081cb16f108be12b822e8e73102439c49538096385a49ec195028116de0678e7e8a4f149c2db442b808209a42b5859f0ab6221c21582d6837306e4118442b82f205f40b98eff08560c8a269c5a909a517a601385e8910f27840bc817d011605cc07c8eff00aa0004313c32d005917be2d5885a89a7189c3e341eb8686134c19682d683c7005c0158886826303b409840418ad6022402081e30bde07ac2cf89e10982130c23b84a7094a38e22f7c56b023a167c2ae855f13ce0a820f5c1e30e8207ac0ec81dd0ad6167c2cd8231036a11ec1108a77152e2fd410e87e908ae1f9210cc4250985078e10c81e3008215ac2cf855b05ae014430685ee83c701042b5859f0e82039c7aa81b5010a013c2ce859b02c609a40f180a9005606dc0b983c10342276409a805f049613dc2148181043e031c1e98a18916f16a4333c5af10b9189e1698794843308640f5c50700821d042b5859f0b36156c16b80510c4e000410d80e7010e199c2598269015207ac13289d9043e031c1e081b5044e054c10185d7049e05cc0ad8edd00ba0032333c6270002154c2ae874108f608844ea89d90bae110a2f7c0e704d202a2240c25f04650fce22a85a914ed0d8619080008433010402782190caa009c4214219809e15ac2cf884302ee05ce01580270b3a0c5c4a980d102ab13e400040418ad60d840208c2f023a0a842ae859e821b0aec15b819b028101061b0874102d215ac49e8a4d185e0a0c2cf859b0ab607e416b81d90462087c0da80850082044c0b98293026a130c26080c703de11dc7b0843103f6056c1eb8379116e055410c8480808307e40ac8041043e12cc0b480c702ee39840fd815b07ae0de407683f3021a17bc3334c2f94c230ba258c0bd096130be3a0856b0b3e0bac0f74c2984c2080a0aec15d02ed306660c896693d328bc17c89e8964b0b543ca493d86c215ac2cf855b1279250e5528304877b0ef45928aa0927b091416b43618a0e0d8245bc93d116e0b544a149b98b1610f42b349ad935a26e2613c2fd13412de64ba8f1713e52dde5bc8b769847072c78b4c1d8576040e081856692272404032891298332c0410e8a2e86c31d041b0805101ce02a41e4826f04b227644874c15822600b2602c2e9049109f613d827d005925be1a68c14887b09fc4b74439887a10e42b34a61950616a45304bf78b5a24fa54bcbf714ed0d86278836092df0a040164361814615ac5fc8361065a0da41a1436197f201443a080890ad60d841a6859f13c2089c60a82eb03de298454b8c0512dd305608e8970937327c418189b886c3014405187410ad60d840158263040627642cf4ab989322ae25bdc255053609e41744b0783360c624b8c717053609ec016496f92de25c2513ca2b0a5e289a22dc0010b3d10de1ff849d086d115622a8c1508b52ac605183cc950720245418b07133d2a0e1688b7a934b0bf418089a488ab2a0c558845515e1305622c845714f12dce17c87f296d72dcc424849d1079271e4e38b6a9823214c606c495108d29863e28a61100d301616a877a9807201c3ee82c90f2526b618082fd135930062c38c0081f703ec07e856697a715c45e94c0185020ada5fec2cf1011026e06a809b0d092fee253813d08892b1e2b98ac697f315ac2f9444b889620da2f2c3cd0bca0eac7114bf78f4211643cf4bf5906a116440b4bf388b220aa5f8c7a308a61e7a5f6c7a1089a1e8a225c819089621125f5c45d098526764ce828897cf16a43ef4be58fba2f8e16287928b4b110c2d2843e8a4b) (ReplayFast.packedGroup 6 0x1b2075c0370ada15bc036842f0b9605a40b88ed90cee170c5c840738ad215bc02cc2eb14c22fa200fc56b0ade09ac2ff830901121aec123401b92e62dd2007c5690ade09a4175856f0ad209a4530800f003603dc07c8bcf171a15bc2b586d7180e009c13182690632007a007c0d1003603dc5d480f9179e06242b7856b0dae301c5c6805b01d600a400a80270ada153c131801f033e31ac1868125179e020c2b5856d02d205e412080a3188a0d9c1b781b318b63184007847f0b82055a00fcba90a92154415c8c57040230ac10681b100e5006e00d8021004e15242a885690ade153c135826304d20bac5308c4701fe041c5d4801f01aa05740cb82b918ae080457f82a51855007e07f8b8d04d215bc2b48a6105d615ac36b8c0718ca03840758029002a009c2b68263003e0d9402c40ff8ade15a413482eb0ad61b5c5308c07188e03fc059cbcf0ad615b42b78be902ee05ac39e875d039e1d6202cc3d30ad615a428d805901661724077870303a70e0463f40b38ad215ac28d83d31cce0f8c0e984f50a9a1524590829f1d4e02cc29c85a905fe0e044cc42ff8ad615a42b78a7d11e2073c4bf41d389ea322417f8c9880b313d44c8401f971a00d41e980eb00520054013856b0ada098c11a837700da17242e585d31cce16ec1da83ef07820d9c2878203003e2efc5d98ba309f6264200fc059186a30c400f83c3187e0fa461c4059874e00d402d856d041a06c40e9805918fe0cfc19c87090731016600f8059191232bc1e183e9194131262b4856f05ca0b2c6344c478ad215bc1758a6116f9309e3bd878502161d625c6c01504d609a41e24b178ad215bc17282cb162d0f1670e8c1881332e245988b7517222e341eb803b01ba0f1404c8f3707dd30662b4856f05d6298458b46a7805600643534c138ad615b41af8057079a0cb41b240cb81961f2a510ca210f8d2fb62d6891894870c046134a139426274417c8a428d0f053c3434be38b5a1fd25cfc2c50f05249e074807a9107005c01583648f031e042d6879483eb04740fa421987f2113420c406380c608623bec469098513461ab84d08deb0d4c305408d8112023412346bb8026008c0f446b988d20caa321c6bb1a99181e6998d8f02de357226ac16f1a69044649381108957023c0468306875f10941b242ef86ae220c30642d1860a2fb417741df86ba077a163c247050f039c05341d789aa075c306425b8ad615bc62341918b522602099c25b0ade1cec12d813305a60a1c084856b0ada15bc303810b0eb205f400483ae8267096c16981090ad615b42b781330c0e0794085824502fa1d62099c03300d2096c16982d1058e0a1c61d8be1183e306c25580df03222f1c09985cf127a10ec1d48c21096e061c0d543af988e2c3a12dc56f0ad21f141438109173e05f4073817702921bd42b588630d720b045308be30efa0c8c18882f704b61fc406a8f1d0c860fc4340886d09da15a42b588630ada20dc19b833f104e0ebc1e54b9f8ad23064085877482672c3c0998b9e975f0e046094aff8ada15bc3d787158f9e042c3af45358b5e1e2a099c53501da1c54099499197722ecc5d780e105fd1df62b4856f0f5e1df416987dc926316a448048cd919a26440e689308a57015c295836492b32bfc4ac81cb1229311e12281e49887150c1444c41839a24aa61dc4470ad230ec62084c310b531062b48bb6987730ec2b685a9107130f62d4881a9877115c5e58c37888e130a44dc5ad100d22561e48366890715ac2b4856d115e22a444f889b09062252619cbb710b530be3e281d110c530662b4856d106d1ae6084856d0ade1ae2608c5ad15951ae60fa86b896d72dac608885c97eb162c15f4b998b022e625e1c1cf058a09cc38344f3802e13ca5bdc04d01592de613d824896d30d5c1514b3d87d20dc252bcb7b05d528262b782ea80c3016c02e80611999178e0db85e293df15b41b440e5808a03924dac155065a0002241c3fb09920cfc272839d090526ae02a82a285e30c0c13b82f08c13135c1a040f18c1203c40b78d928fdf03e407e830c8c1710043f7460982e203c2294c17102d6349220aca5713de0c0c4da42ed85da28221f5c3eb178605c459b43eb82de05ac59d425d84ba05bc0b58d3a84bb34ac0b88d968223044468f410f821e346210ccd211ab605b46b541ad9aaa05b46b241119ace05b46ab410f9a9e05b46af40f19a6e05ac69340ef806a01b204ac5e9024102462d488648063086406d8b3d17ea02440be89ab00721054259831d0a5200c407786c10ed206b43ba860b0c120fac76c810f0222025407884c308d21d945b4875881df1b0418e84b3082a11ac71e84bf18322de4664818101de0972018c41509660c7406d89ab007202440be86c117ea1da40d6860b0c123af41f58ed9006201ac0878111012a03c45b48775184711ac2614b6988a615d416985931c822da24d5c56d167a26aa60cc4bf09120caa5fbc877026900c6018806c97eb2cf40b884c3084a05642dc4713802a1c4a179c27705e52fb60cc815e96f306740a24b3d8096130c2348e168a5303b4294471380520d8a294c18302e200e412ec7130355038e0718528837f06fc12e8200963b02fc70e493d81fe24f2569c047024d2b1e0f2800b157309e416d805305292a5e07b814294ef0f541f74a5d823a38fa52acbed0f55)) (q (ReplayFast.packedGroup 6 0xf5e08c811303e10f5602a852c878b1dc4419810b0f810f0e17c830314690ed607e8a4a874f09e412b8bc8814f0134053438f934a26ca1c3c92515e10dbe2a482318aa6167a0a8c02b02a208c2172c1cf05ca0a3a1b3c027002a079a19cc98b119624bc350898c864f18e430d430984fa0a6a180c35905410bfe55c896e85fb09e4124861503b604ec01642e58d9613a2165c27912de0b6c4ea82b700a619b2152c32d09ed09ae135885b106e1124422426b84d62ec4417426b88ae2712128c5570aca0ae211fc0cf040503b606583871a0d019e03380ec8447042c43a841c84230d3c1594201829217e20e9c33709d906fe0ed811f053506be2b18555056d01661e48b5e8097012c02c830106061f82076c1b701d9069e0e38f2f0a0e2b1a0c3cb331662167a0abc1c1040504c623e84b08207061c7a9410184fe2ce45a640f181be01b2077c101020503b6197865281c706740a040cb8196340c1c08dfa81970de41be8d0c816b092471f80b380a6048a04cc0f10cfd01ce20a8a2905f22792035c41506020bf44d4405980962dcc404404b81961f7a022c9ad09dd00fe2d480398b5e257201aca211071007e21e8614802304f42c68440801f1e843ad810b0f2d00162b4856f04d20bac00280b517d10016008800f0ada15bc1348005053e2c5c56982690ade15a4002829f05960b945be8235003e2d2c0088b17001e319401a81a7175100d624785df076a176c1d485d91d4605c401c80db0ade15a416582e50ada060c098843501c610c42598c4908e20e3c1bb8c5d18b60f5c2cc401f84d2001414f801100b1001600882691832003c2b6856f15a600d40e9826902ae03bc03985690ade007c16581bf06e62ea46038b7d048e31140d7805d01da001401f8741010a17dc1c7839918ba0c9c62d401f806a074c134815701de01cc0338011001e15ac2a485510ad215bc2a7826b04c608d415c83c5002e01140258203016601ac0be83d10cc60e4c1008493033e007c1f48b3d060a02641f584830b522a0c43d887f165622aa04ccb8506f20262100c5690ada078e260847a83a701240e9407382ae0044007826b04d23064213807282af09a40ab41d38ad615bc0db81e8806b00441348c19006a003c1358269084e069e0398156832f12b457a41578ad215bc1758a61025330ec63440738ad215bc7b080ef14c200243ed8c4700e631ac2608b4b18ca05f41e88171078e12dc44740ef8ad22822035cb55176617545c44035806a15a42b7826905d601aa059cb5d172217545dc406b8022003c2a485510ad215b42b78269046a0aec1658b1716962ea42ea8ad316f900d600885490aa209a401a82bb00b3002458b40358ade15a400dc26905d500462b4856f04d20bac01a84c30ade15b4007806b171609a42b48a6117d2311c00d80b3006a12cc120826b18ca13040cc8f611752060c02c8377002211dc252801e80b3037c07785cf0ba60ea41da81a707ea05a41e08058806b01ac00d800f0ad215b42b78269016a2fa406f8b8b188e30ec634847b06ee319407780350ba6399c1da812907b231aa094c5690ada11d47b0843102622ea201ac0df006a17240948c69071603ba094c5c901be15a42b6847b06ee01b202cc54d0a9e179c0538c5b003231941a0838700b2055c63040b58ad215bc038c26914c101ae13480b500d609a411a842f02d215a42b6856f05d629840928071188d03662d7891480e305c45f4406b803600d42b585690ada15bc134823506ee04a45ae80d9191e0df4641835f078210b42ec8ebd00d608440384129803609a40708381016a04a42b480350ade01ac10882eb18b904a61c0838706ee15ac2b682350b963b6421683c106be31fa07fc05706cd01ce2b4856f00e502d62b4856f05d629845a5407385d6298462d407185d6319202cc36b154a0d0c068815f061900762b4856f05d62984603401b84c609a400d80df01b22f847988b3a803701cc00d801d048a016200ec01d00b32ebc60d401d86ee304c0e98c82803701cc2b5856d04c609a411a801b1836320c798823f00ae2d7435388a10d1d006e039800f0ada15bc11a801b01fe00745f78b51085e05a40b886771709007611f86a70ad615a42b6856f04d2015c1b383cd00b215ac2b7805703d206dc0d7801d0ada08fc35383670782003c11a80710cee1a3c5a38b431662092c019806d0b92174c30f83b504460f641f781290a3a2d8c05a8b371c4611f40f140718ad615b43538367078215a42b78269046a05a40bc842f168e2d0c09486691d7a3bb4038820f16960b945b38b55053e1232094c3d907de2d8c1e98199003d03fe2b6856f17c2303c59f842f02d205c45ba80eb80aa04a200dc0730ad615b41228c0f00a2006c1968894803701cc1228c0f17c2003c2b6856f182e03ac0368033003503ae1ea856b0ada174c1da825107de307c1e0838d06bd01ce134803700e603ac1228c1b070e01b475e85d30cd203fc0ab8c1681ff091460d8241001e0ed41ec8c2107d203fc0cb83c107de0f6c61241978a9a0d041d040ff88fa122c5e381810ada15bc0f18b8b16e903ae1348073006e0cdc1e880eb16ba2cfc1c3823f0d4e01b42e983b507b203fc5b14157878629da07fc54d16ce0d041ed8aa507de0f0c5ac40eb801e08d4075838706fa323a075c03701d6306c2e185d91d7a) (ReplayFast.packedGroup 6 0xa5240fc40312860b8a405c81f08a6202a3b2c76908a61d9250ac1cf16190d461a8804093730a2429f859291171d04397817c869b0d3413e4607942a1fe20aec8f50c4e2ac20a2c5a91471050e0a1815d02890c062b28300834f09a40d345298c0e222a256c1f50a5110162028bc480fb01f412340f58b0a03d21d3c56f074d02d613c80b4889b15b425643cf889a21a21cbc6f9072e0f3a095c9b306d6034409589b8903b0cf419d881c8d731ae436e4a7588b220e2353c5a912b11a560fa86a714ea17f2331c0c50cc513662ce869508121362552c1c905262cd42764a8380020a94222430184f62454180827c94fb111c261826a8d730d541a389150eba1ae235bc6b71569292e5e888548a53047435382a103c2292a26ac1ef0b7101ce35b8219157501ae0358072821f043c29484d51b2127362b989cc93ff15844ff860094ef04745dd4a7586aa0d1c13e4a05940a1dea0cdc19b0646067c2224a718492095408c827c94cf1b2c13e829494cb0b343ef40b384920a541b380b28d0f09ec34349cd8aea15dc4e64a5b8b5e2ba2525c1d90eb9290e4d98622946b16b453749db8b5216bc4ed4a298b5e2462510c0fb02451286206842a8133026425044cf869a133a4cec5a90f29133e267835d133928262c88a6088b7116c05786748947128c26040118802117400849ff822a0a82215c58d085527ae17582ba93cb050415c48f191e220fa411c76f1046024c3d3444d9066113442049e1805600640f349d1802a02a24e3c5a90b5e2baa128c25102ad2716200844493730b8c1f489b388060b4407c830493632b1c4c5c98b057526b628e88ce935715b42ce84030acd26a602382a0933b15b43ae8874933300241234599803216624c8c295119a02d24c6c5a90b6223a24c5c279055e050407b8294922b047c48a497193560caa4acc847089a20e2497c84708a2217246bc2b711ae0aea194c59b0651245608b802c91e3113441848d786220502466c0f7057514e629c810c8b870fe408585c30831232e20584d8915b03e409145d588ba1752455c32311431c440cf84c08bb3126424b849d14cd0f0e2d489fe85f30be44d882f9078627aa17cc5d905f2290c4e1489584ee0bd610e82f4911f0b3c3d9488187fe22023f7c5af102105860a783ff02c11896139862485eb0e741ff814f05ea121a0b0c1610d6513fe3f784fe880f0a8433f8407080a076c0ea802c90f709d45cd468787b20a6a208c6870821103e343840e86671a1c19943298d0e0ca200fc687003d13d634384f486131a1c18442fd8d0e0bf21dac687076907c634381f089b31a1c26c43d78d0e0f5a1d3c687074d1216343848490eb1a1c4dc46018d0e1802313c6870c4d1ce6343873884fb1a1c13e48738d0e25c221ec6870879026e343809a8b331a1c2cc47a18d0e38e206ac68701a900b6343802c8ebb1a1c7054679898e19e23adc2771ced1d6607380aa8e4b15bc2f9441d89921072310c62117b51c2600c8e228e0700142cf43dd87ba1a0237cc0a3048d0f761ee869a8d9f159c06bc68701ad1b2e343811918291aee07b814081df03bc0a046b584ea189233fc67f05351a9e08e867f0bf91a966e08d13041a373a343c6870df11a3e2378e3c8d0f27841f3467f8aca0a8233cc3bb162519de08e866d8542159414a44ef867e13ba334c4030209190e1ff86868c0f16a4573417192b223320b7c1710c8505ae0b5816f02da35a20b5c18702d634fa0b8c60702e205ac69143dd87ba116a0dbc1b7046d198e0618318836f06dc024850f0cc515c62ba85708823382c150440f8b3a159c199c411081e00b212bc33304ad198e58e82028cbf109409244df89be08ae11583408ca7131c0e784e88c73125c24a8a6e8c3f3d5c2c9461b8a3a233c2ffc1cd039e24da2dbc7cf0fba11343e8419b83360c8c2db40b198ce02c22f6cb771031179e19f8adf162513e60cc83e91c8a00a427c40c9879a03241e545db839e2c442ed45df898e1c922edc2cf11ad176652189fe865310f401684df0bc10046253801085e70ca4179401f818a10f400f40eb9c5a03aa00fc58d10e6007a2eac4010545174e41b877502161f1221ac5630869172e2d6885c8b9309d438342ab8556110a111c33d044517062e088008b8719e414645c18f1a0b3c3df45718aee15c44e845bb924a2b82247c579091d142e2c8850a832b06547324599804a197a29cc281183914761418b148a1715c42f644838b1a2fea225c483089512665328a75093229c227fc121024a015431543c980a20cb41e483628917122c71140ed8aae1b3a065c0ed01960e0c1bf837b1a0103b607684ff07120e1468244ff9bee0e2c67f40ed81da37e227dc8ad1bbd13d608d811503e10986130820689df131c22684ee81eb118407a81c289df38bc352867481db03b46fe44ad8b3a100c59684b4891f133429784fe891b145402044838906114c5f94483901a11344074471938e2dbc4174457810a3bca1d7c055075d11262678b2e8883110c07b85a4886b0ae415d826102ad08261308208827f0fa414b40f58802184c151805506c600a4198832d087e110c0ce8e6f027e03d400085e0885b142c332441d84ee1ad220ac1d10d2618bc62184e687df0b243d843eb84ea2672152c3e905490f8e02a8a5b06c90f6e3e682c90fe90f6600b80270245))) (q (q (ReplayFast.packedGroup 6 0x14ce568833b146513765468af7144622a44ee8ad712be2254561425d82561d0c4d941ad84ba06b40c342778fba1fc413b84dc89d713ac32d84c715f513763ee882710d2211441b8581098e0fe4377433587a2013405283cb01820cd2104c2090da912462708a1a8433086435b439187220a8a23dc0b70c29116e1a783d0878f0d1c48a41a383461dd21d8ca7916250d76358889d10cd0d361ae834c82db289c517415189ba05440b6438f94260e3c18189a513d90e1e1c3837f0716342a1c3cd11070638021bec8890b5a24fc0498a3686c31d7435c41a390b6068c40343079bea33f41c08df28373166c2dc41a7889e1f520b0c86d0eea211442887f110c6209c0b087aa82db0ec41834103924a0e1c2dd8495159501462d4892e807b157c11b872f0535000e57f8051007a0d84028816d007a000c52e82ff12de1a740dc8661036a021413481a70a26278457882270342276410f825300be10a406381631122040a1b0c6af03c506e623d8360833729c40ea81db14cd00f6134816d00061a7401e805082db09a4001869d0aa61574028832303361c4201ec55f0492166c0dc81b51da2058c1be84f102722fdc0b6859b03f200f410f83d1044e0f1c3828897112614cc127849086fb157c1248ed10b3a154c2cd855d13c20df456389d90686191c55c83d087e716742cd8001136a2ba212ac54704a90df613c80b2860313c428d42cb962e262a001c0510bba078c00141818302060c09a8e6102b5000e165869d00060b84028836108f604742ae82a10c060b84020830086c317c41f9822085971a7416d80510b3a15742cd855308b60d820f1c37d0981000e17082db00a20c8434e855d0b36154c2ce800108b6129c00182cb054a0d5c0f142cb8ab60b5c76883d0800700042cd859d025e058c43b800315b22244152832d0792089426083af043e089c2d388d10595129e2d280290c8d116e555802906850df625384a50f410b2e25b88a6821f043c46842558b36135c12a426783e61dc2104c11111a20df412e8187041205b46aa42558b12232c01642099aca0df46b3416f80520d92028c051111605ba0f0c5350f2501460f0826700a2144c0f0816f04ce014417082550a1a0b2c1b2832307ce00ac19689d915760822165c2e1023a0a542af83e680a305bc23b811d02fa010402882cb060304740bb81f50b720d24180864d02e6079c43942cb80820b2c1348bc0859717f4148c55f0b71099e13382e10899099e0b7880f023a10420f0c1e102de099c170850d0cee11cc1918abb1141099e0b78477023a0a842ae869c83c307840b78677098611c440641e18196116a0b7c2910cfe0b2c2ee829102de0a4c0f082668823165419541e183b213c40f0841084cf09a414882cb05c217740b785ed00ae146c1b3800b03e2099c2dc45ed85220b2c0b782930b8b0a842cac55d0b7105be0b782cb08b70b8456c416f85220b2c170856f02de116c2f685f3088e16e42ce8361065a388c25e445b82de0a44406842508b60a6a0b7c56f1122167a087c16f041a043a165cadf059510864e489d285971c9458882690522108416584c3084a2ae414a855f121d0b2e21084c3084209a414882cb08d62b64768859513c22244487459587a216544f783428b2b3cbc4ec85b885970a44210826913aa3b4416584250b2a13c45e0459593de148a165c29113aa045c13c82cb121e141c2a981c711ad0b2e13482910b2a0a8c2ab89b105951656148842108d609a456386390a3512664228851093a21c2210cb110522108423c85ed044216e2210c421089b062c2a983e6884309a428982910b2a113421084a9093208941f344218a262ae42ca856f112219b400b81bb08421712336c5131572079c08f866c8bdb2b9c2f64ab980ae10942e2427d84fa2ae2573cb7715cd2c5e58b8ce50712370a58bc38b070a3382148c72505210a76189829c93a737844e98cf2853b0d0414e808f01ad0a461488aff84da01ea148caff05212c564ce8792962701541b2429185222c4622d8248852308dc1488aff85c211dc407c44b101b088434e429185220a5422dc55f0d390a46084829300a60a4413480b303922bfc28984770196205c407880d0f3e206422d87e2961b1fbc58d445b88b6086257fc4f115e1036e06d8e8c95eb2bd4672837f19c52bd61c1838b1b8d262e4c58ce6909f339c6e483811b99209641a8861109e2e5c4124af1977a0d92574c3d1074129e601480190245262e6e2837d1b9118e613c858b056e0c4413c858b13151766242832d03b20d9224cc5d9093218e453c493581f602d212ac05500ae09522eec2db0bb919fe397823712a619fa448c21f03f20de40fd44fb89f6224449a8cf0860310941a4830095cf216c227884490e70b6c2ee887293932724678837f19d927261c189c895bf1cbc11b8254936325bc13c831113612aee170896f04f2161c18783110cca262a55cc91505291c9e19e8adf0e4d2246448837919d52ad60698ede947b092414a80531c3527fe19e8b93141d180651e8cd8887b180421e85e089a313441ab89fe92eb388c26041d785de13441ab897507a2013c20881d7014a030427b8e328a431a4c35186b117061482182c403103e0cb418246518ca207c443a45418a82106a558c64915d128e6266852f17310c260ea830892870d5c30c43018602) (ReplayFast.packedGroup 6 0x106627f8622882716a401a8b94881f16a401a42e988b20ba213dc1cf0b2209ec13a870715b50d362c881cf140216bc4dd814f15a909ee2d78a1e832f09a42d48829069a104c2d4851d032e00e42d78a2904f61a6c1ef8f17143d09ee2d7851d0c922a74575850f0fdd065e2d48413069a1474037827b12de065c3d684150d7e103c34d83df051214fc1c7440f89da139c19b853b0baa164c1fcc77d04e10e3e61b8592869b16a413d896f0f8d065e41486670f8e14743d684150d7e065c34d83df051214fc2c9834d0159065e2768197067e24020cbc70107f20cfc287819681571c2c5bd80ab0c320e3a13dc8b7133a103c30a827a882716a40378864881f01bc2d4827b10ca1eb40e680030e4a2f5c2b889590b261afc34986810e022a4c19f8aae84f701bc2d4859104f617fc1738c071812167a13dc99713be258461b827a87f30cfc19d8a6287ef118c36443cf867e13b21dcc5910b5e276c4c98aeb07371474312437d8efa146a1a6cbd712b10a5e07184be814f0134053406f8b5201bc5ee4271908e114c40d426587fe1cd212ec5610ab610d2037c5150b220104134806e81af290c311862b065a04aa037c0d7124e01fc138875900de111c2b5834d0eca2fc412e880a81af035c037c591008201ba075c9d10d0901be2838269116e01bc136807b0eb215ac2cf855b0272058c018c03105ad01be134806f0ad60df2037ce2d154601fc075826d04ca01bc101833700fe1d642b5836902ca16a4269807f052d0e3e26084c308ba12c21a6c4010c2625c41a6437d85ae156c2cf434d8856048214bc2970ae6164c35f867106990a5e1e28aad052e266a1a6c913021e1dda17cc38d09850ba608582978a7a29142c9427b8aee1b1455f42718a2a09c403f8277940a0b3416987ae84e3249c03f856b0b220b9c4d3425d812604e42cf406b871e0be41b6806a83ef094c0fb42198b1a159c22182af000108560018bde814f0b1c05380bf0465035e2d480ad94ea206a023cb251011011622c8064807f16a406c803f00fe16a4022882917be267404880030b521f7c33384630d0e16a4287820510d61ddc3d681f3039a024c10a8d4300d21c2c1ca404597be16a42d7861510b900fe01f8271015a035c02280470b562f4c431883710b621142b783f904ba19bc10c425d873613242f9886c8433209c61b8ac0808f035c056803f04f6159402380030d7217ba023c04501ae02b401f827b0aca011c1be85ad149a086452886b90a650116056825d0b4e0c541748c03008a145423b844b1ba9097601f8563069a0b5a10cc315008a35143858db681af21c4056c07f17be02b42ee80d702c316a406cca650f29035e2b880910b5225642c986bf0d26065c3108828815b00fc5ef80030aca09ec35c88b680ff169c5ef403f807e058406b829b015a000c2d3807f0de6143c1ca844704ed02b660182e9062a01144388015015a0df46a440d7980a000c2878161007e0054014829b180a09242d38109004e163c16085710ade1c9406b80d909c2151420785a912b216220cbcaad1552086448041618e2e00fe01f81610bba0c541748bdf008a300c3d588631b5e07343c941618a0e00fa023c0470b5a239c26e893e808f2be45ea8966807f15bc2c7803f0b3a0a6c084804708261c94124868714f20b04270856707ee03643c9827710c613ac1e78a550b6e131c3f8875b032d03662d4857112b2164c35f86710832282c5548aaf083a272a06bc4ef0b5216ec4ac8901123e179c47e40478b3a15bc08f89ab01ae097201fc413008e15bc12482c10be600fc2a383b902c100fe2288571007e0362039c59b0d9d011e14d81090b1e15bc2098c050cda1a1c0918a79040a011c02a807313d21242039c00304920b042c7856f0b360a5c1ca844700e609da10cc6a1129901ce2b885930d7e19c434984c50b52086403984e7120207344a6466d8c2a3012209c5a718090a5e2b384130e860a5a330c78d05aa200232dc31702ed0e9e19781ba86670ccc1d3463b8a06288231cc0890c59180e011802509c112d62b784b48b7f09e414d45478a8e1e4a26ec1cd14a106ee0dd85be86130c2401640d98a8e137435f863f0d46036446188bf117222f41ce86028c2b1df400146039176382445e45f18b0207cc31d86a08bdb1ab431583c70c451776287800289bb13742c945bb8992133448d44ef91fe247447c892109de241a2c1c3fb120515fe10286d116f109f60df824903aa09f2275c4eb139e15fc4f144eb8b02160c562403f8b261afc31f803f09d516262c986bf0d7a1a4c2c485bb0bba251c1cd84c912c516ee0e68681104916262dd8589129516ee42583fb07362184266885e8b132a7c54288991532281c17a8aa683af250c0eb44dd8b5e1e2c16687d4807f00fc2c986bf0d260734350868114b511463d584dd0b7607342c443b98772292c0e687a508a21e8a2a3c78b08a21e1a275c5af0a8d036606c85af122e23dc46d86b31219065e0e6819709d517764a286211291086610c8830832f1a840cb45bb918a244449188791212235446f889511f50a761b3829c82bf03440af45a78a2a000a13bc27710c50ee652585af10b21a0434883b90fd21e9441086b3109116260b089cd0b261afc2d786930c7e151c3408ab08a8f2a1c55e8ae3159a2874451814f0d55124653c83d90921)) (q (ReplayFast.packedGroup 6 0x822076c073059e12441608587031611ac37186fd018600840a080c5011e008c35782690a1a0ce410180ed05a10b3e36c8072850b16b43d8407380e616741f340738582161c039818b08d611bc37e84e30a1a0f64142848f06720b3c13482fd911e1fd2167cb1f088e0cf420b86750cde0eec33d826905fa13ac16787b9086e1f02167c2cf0ca6200a19cc2c10dfa138c2c3818b08d614341ec846f088e2c7c2518339067a13744bd433989c6105c33a83bb0e020ce432989548947128c3d984dd8f3e205440d87e3098e1a842bc82751ced128e19e84170cea19bc1dd867b0e02128c27484c70f51128e30d81cf09ba10dc496448f8582138c2c380730dfa062c235850d07b20a1423784470a4620b4134851d091e128c4bb448f891e0ffc41544a39256260c4c289870d4219f421b448f90661f9441c8275091e18da1ecc27907b238fc11f81d50b690a1616080730dfa161c28685350b06062c237844709460bf43c1878f09de0cf426384ff082e0a1433788c90cf610da251c587031609a437e858308de111c2b484e303ca1e0c36f80bb0be60f9c25181668a6b0b042c3818b08d61e12291c7b7059e1fe228ec1cf18810bf63c487bb059e1ff2105c1cf13fd01ce16080730922082c2c38e3f0b6a075413c852280e7143428e82c10922082c71f85b503aa14d441781db021209e42c38569047e0ed417e8113031601cc22388110e4e216229ac2c1041614742488e3f0b6a075429981db04f2161c2b48535076a14340c582fd088e044c0398995021216ac40d872710dd14d6160858708e6062a299c2790b0e000c291c68d0a2208fa28ec20b0582124413c8e3f04fa00ac13c85870386143411f4491841609a424844ff8af215ec48244ef8f2a13ae5fe87c689bb230449944bf8f86073c25143d984f212dc1ec829906ce033e0868e4d0cca0ae40678140896f09e42da8e3f0232044c005810c8417082c25b85cb0ffd12de2d9820b152112465d2878b0ffe0b3c3de43d987b208fe11f8c29119a043211fc2b9056e08fc35d448f8af215ec54d420b8b0e138c160820b04f225bc0018367158e1a34086420b9c7a111c2b484e305820794512850d0a3202ec1b4848f0386124410584b68923138c71e80bb03ca124425bc16707cd123e0f28473095216e418dc163043e059c18d8224841717fc0e6820b039e24cc3e189291256123c391869e8923138c24844a38f86074446142518b0e15a412882b4892305c42d589ac86230c4409e82b48897112c3bc81cf0f2d0d6e140835a86eb16ac01a42d985b218f41ba447b82360d54150445d88d638f222cc31106450e8e2b085650a710a161fd83a300ca0a1433a83bb09d1106e5d5841a88ab304452041c5838a0b1a229c88d14e611460a789fc8313191c4ec4047808e062427184d312de2b1c1b3800304f215bc45b82c10986118c118810c889707445ce43e5961603dc08643338b36112a122c59d06650626134804681f70c8c34e82451dfe05e206dc58b058216d40ed8e3f04f215bc51e88ad016a2c2c15c850305ee018407d85bd17ee056c3548f4d03f60f941228189036a04e40b1824f01b510be2c685b504f20fd60e382bb056e04f44a8437184f20084061866313c9095e2cd825706e10bf62c682790492075471f8a79147a0bf472682ba835f198c28181ae878f117c2f6840104f2092402983c70e3638a451d415d822605721dcc48113f60ada1d9c13b08f6185a0d4cbdf0073058412f80030b2200e40b488b70c2a2f5c3928571098229f42c986bf0d2606a40cb81c90d0225041d941a9800612cc1bb856f063a0f044a0859f0bca002410f8163018e06040d4860f07e90ece2718824875b028c34e888707a1097e13b826904bd0c9e1c688f484f72ca42178b6084bf0c9c12f85910b5228a413d8992871f03dc5c7425f8b2238d41c7825f13ed0e3e271832703ca17cc7a28c6b17d2301c0b884b718c90c6e25b817084bf067c18d825f06810c9e2c882e71155084e0158a52831f3d740c7817681d71c74075831681b307940cb40398b52036401c40ff8b361c0a01ccbdf04d203fc01c80030b5216bc4ed850f12ba246457581cd098e07cc193821281ff00e407f8725000615bc4a0859f071e0f441c68522871f157c5a0804d009e0a6a01cc269075a00e42d4838f127221ec4d743ad807216a449b896b119e17fc1ee439b88ee130a1c7c27317862e6c463434d86d215341d9403984d20e3c01c8b530b5203fc1dc85af09ae182450f8a290766085c1a6403980720e3c2d484c3088e11742b885930d7e10543d6438f807206e43e14039871e0e6c2d489db007215dc20a86bf0b2616441dc850f08a90e6e4d1838f871e16a43e3883905d230f4287886b07361f7a1c7c5a910fe0eb435f875f0aee0e3a1d6c62f082a003c363887c867f128c34b826d01920eb43d040ff89c603fc45b4045867a011207fc0ff0b5220a207fcbdf0b52036407f861508a103fe1348451000600fc4f080ff0b522f9c0e4850f10d6131c193833f120207cc109433f867e00fc3688b030f5a1e544358777012607cc6a3445197be00fc13481e4814f029c31640478b52011a20dc33f0835112e26b8874807f00fc5ef443593460b4c29a403f807e065c4b784d2807f09a40cb82770b221bc401f442b898e17c220ec2c51429) (ReplayFast.packedGroup 6 0x4fe3d780ad87de1dea049c5130a2a024c0378818812714542898093078627f2049c13f09e2072428985150a0e024c28a85131031024e2d48093150215cc30f8b0d04e21754056413f8a2614540c8897e8257053c772411f801a0b0a08cc87106061fc2088c515046e173416b40f982fa05e407c8ad2820736cc66d83811b6103ee2ca82a281d70ab44ec40db99de33d423f8cd081af0d4c25640cf8f5608743f840c58b6623a2061ccf906fe33ea05cc2670ebd02d600a816e81670bbc03740ab87260e4204ecc2f0f5501c62ab83a2804b01dc2e389a8801b003406180c5013a023c000831900e2000c16085b50172004c0128e1d085a276204ec69d00e3003403886d90dee0b4c36d40718a26009600680250dd5003600685070139003604e82c1001a01c413c858d0b4e0fd42da409d80e2003401282c1013a02ac37e8a10813b25bc00180d5028e0272038c0710a0e009405980710a1a02aa059c00d13aa000c4b7807104f20b0406a80d680e30b0400680710b6a09e471f8113019e154c34e40718582003403880b3016a076413c836f047d02d600682c10b6902ce095800c80e3003403880250582022c055c66110c5022e13c858707b238fc08b80cf0b6901c600682790582040c0068615058200344b7807103aa0094045852880e3000c13c8025058202cc0558528801b00340388513001a009413485c0815711b471e4073835a04441bc816b1b3605ac3458d5880c706b4031837b0221011e20785d2806304ec017801f040500be2c6835a801b134c017800d0a262982017c02f008e1234006402f805e141c006402f80e6078c0238073001a00bc28a839a805f01cc006856b05821df41368927016a02ac2cf836f0ab6157c0b18139005e00c205ac35707a23b445ab82ee808f144c006402f8bd2033a006c073004a0b0400686fd10c5003600680250a1a218a006c073005e003401780250d1e218a017c0250b810036012800d10c615a4160802f08b20da413680ea805f01cc22e80250e7a04943ac8823030d003628d8073078212cc16085691c7a02d4191845906d228941f387a1017608bc023802f02c6031c10f8181036a0f4c030824f010a003205ac073144a130419f84b10bca03243848b40812723cc169898080e710d4049807310b5024e5db8073804a144c5d64047832a1aec0bb402580e6138c049802300260b0402380250b6a079c3ab826905f5024e049807304f200942b7804709c60b0409f858b01b602d452e85b51c7e044c08c83d709b2047c0cd81d504aa102c5da848301f60ee418b8097036a04d40ae81ff0a09057618c809b000204bc25283ab065a0bb439f8a5f03f1047e71f81190b6a162c13c800b056e051c29340b581b604fc04980730582047c5f585b503b638fc0ea83b504f228f41fb800314f2007c1d980b4823f036c049807304f2138c1608beb0165036e09f858b00e6009402384e3058205d406d8a5d0b6a38fc0898119096e07240ea8109048a0ef4436815d031620da06dc13f0b1601cc13c8025008e0b0406d811f1c7e035c2da81ff036e071c51e82b90312167405b849904490626160807304f2162c71f85b503b6062406b41c780e6047c16085b503b609e409f8e3f01ae06dc0fe81ff01b6009402380930ade09f408b83610b3209145fb81c7104e08240fc833b08a508262128297044207ec22a843302b5071e1a48f3107a1047e039827909c60b0408f80b28317106c41341898ade18ea08fc13f00e609e427182c11c7e16d406b811f0015036e09f8093096601cc13c84e305820c744b782ff0006275404b80d703fa2b1c1b080da82eb04fc2c5807304f215bc160859b09ae14e40fe81751c7e095c3654175827e166c16080730ade09e42c584d70a7207f40ff8175126a38fa0bac56f0b36135c2b3875d037e08b4304413f812601cc160813f085e051e5eb8002827f01cc2b784e3058204fc52e823107b104fe049813f00e609e42b782c1028e16d40ea8231047d051e012807304f2138c160837d016504fe039812b84f20b0414a410384d202ca049c0250126293206bc58b07c9024e03984e3058225bc00180d5013a024a06ac50f038d027606b82690622000c13c858d056e0c3c15d813b12de025c4ea82ff0ade079c18989e1037a1ce418b809d0ba20d041a189d904f215bc21c8394813b000c1bb83c1013a1a7406a81b50d52068410f83d300be092c0b180c70302051a06bc2790b1a0aec4b7809713aa000c17f856f147a17cc22f84010a6e0f1c13480d7096a00ac0c4409380e6000c28782c100e625bc04b89d5063a00942b78047053e071c0498a5d0226116423a826b02820da42548103062e344c6e78d8d1b46083c16c409384d225bc4ea800304f215bc27189e101663b4422d88a512b62a2c04985f315b604ac5a784a902060d0c1ce8d4a80e7009402386f700e5049e57684ec81db28ac4578ac915ba09d4321407380e6011c01287c480e70094530826900e600945308047058203b40e781270b3611642cf87a10a9a04fc26041278f5621b41ee87f081db011c012879280e700940238c32804b01cc160802501da00840098e3f0d5e048a076c1c30046022c2c38370811714cc4ea402580e602e40098e1d01120094010808b0b0e138c16082cf0922062c237846b06ca049c07682fd02ea)))) (q (q (q (ReplayFast.packedGroup 6 0x254c39782b2831f032c0ae40198a32063c2268e3d064200641f3418f8ad20f9c512822f06d23834133818f028e089c1bf821e831f113471e8553094e00040c7844284cf222c110425f9b6a083467a425d86d60b4212bc6e70301014602885a907f21a9a12acf1f0fd1093e14587c2849701e4397861083eb1004220418983ea0622123c273055104fe123813f0fc216b43f9413f83c2146412587eb0a1a1fb43f985ab0fd2057400180ad027e073c3f2864913fe1a6c3f383df0dfa107416f87c8827f04fc3f5824b8496144c3f8424b8b5e004c3f4413f827e091e3f885a90fe504fe05687f30b5616b43f487e108ba14343e487ed03c2131c20e81cf0d9903f607e82b28257057409582830a1a1ea40f0844b027e091c5ec87a2848f0a0c27181e506da130c2cb8db0827f0034162879882570a0c0958269027d04ae611856909c60a0c095859f048e028c47a83e302f9091e271815d103a0d7c44581f8825707840ae81cf09c6092c095835f103a0a0c09282471af235bc2cb82371b0633041c58d80848f092c14186070b5a00d2095c1e1039e091c13a8707049e1d9c41a87f9069a20e4095882c849f073c19e83ea848f1f943b0833d048d092e1418125124e07840e78a2507ce07bc0ac82df0ee62f0c38382750f91091e0858187839e0a3c17281870c6905760ae88170b3630f41f3881882bb206c5f187e3048e204c0f08003015a073c0ae85c8848f144c56c41e18f0207845128b1483c307843c682690efe09143bc879102a602b202fc00d0d3a0b6c17f805e848b09140018780848b146458a41e18026144c0f0418b8b3a062a120c5550481090e00683da82c7058c50442418a9a097211fc0570bb100662cd859d003227c2118c2e9105d08be3a0895307a108b66be85971b11089e44581fa841f0b742c38279001a15bc4a981ef07aa196414c42018b2e07ba0edc63307760d745d641d98a1e21a20cfc46d033e11a461941c78c1a01ba0cfc5af08d22f2a056c7c7033e02b40e387be815b1cec3e285190f661cec3e2856909c602b20cfc19f0f6e1f1c3da8885038e1efc11387c1041e1ee40ec8a0f1492177a0e3c01303b5067e3e381c70f6a08b40cf41c78f8e2c8c28c87b3040215b4009873b0f8a02b628680ad0f81067e3d987c70782071c3de80130f7e089c39d87c10f8a15e426385df01ea1a443dc819f076e0db422e85010f5e07cc3bd40ad8be602b2116c5191645089e39d850d0f89083e0ed87bf0e761f1428c87b30bbe1a441db856908ca1dec2d687b11c7a1ebc51c85f30f85067e14287c6802715ac1b4801282db144c246401380261302076c7f90b5a20e204ac05301290326000869c8027004c0648227121d032628a8926802703b428385130a2a004c01180c917f205b40378bdf0006210a0b6c74b0eae14bc3a840ed845a15ac2cf851501922fe45c384930002067c28989510a0e1e84434804102da000c13484a501da083a116c51501922fe45c3806f121e08dc02c40ed84ea03b454a8b0115962b8445982f512cd03b629785a301d9083e3e1852f133d0326289848d09822fe42b5820f06d2167c2ad803b05ae0a94064420f8ad6167c01d820e844b0d5c1a7851a843b15ac224420f89e20f440278b408323186c48f89610396265a073c44b032103261e680e70191082617582b682872a5c0a142058b561f7a0b0c00d02c104fe006813e83ef003413b8be50f89039607280f882231d0407c40ad8f7e1f0c26687c70a5e0ddc2bc80ad0a421a7c27e85a90f8a249c1c381110b2e34541c08e06815b00343d780ad03ee08060e387bc83ef00340fb82770f8907de00682c10a1a1bf43dc826903ee144c3df41f78f2e1ebc3e0877b08560db40ec41db8b561ef20ecc5190f65071e2d587c6836f144c39e40c78146031c37c413f858604fa0d6c5b915dd065628c800283231e9c3df81cb0f19063643a874c81fb049409080fd054503c625c85a101e106066158c2d0b3d05ee23e879a82c7003412f88d282a707441ee40c782f6085c100405f9c5607ba02cc00113b23944302800d03dd00ee02c803b09e2090c1e8403b8b3601644fd81910ab60f0411a82d7069617345fb81670342017c120813913b200ec214821f044e06340fb40598ab616742cd82350302091c16b80590b9a00044ec81b50436059c063816305ee175c0d981530b7a056c28f824f00ba115a0c0c4f107a2064476841638302058a0c8c51306a1062e5238e44831304742034187877e15020b7c00d0fb9030e183816f0185049e085812682f310944b9417582ea05e466b837f19b105e61c083831b5905d66d48cd5071636aa0b7c38b070637c20b5caf5109d04466f68cf70702379203bc47d0951006600c802b00ee04441b989d9003200a401586271121044661e801900ee166c0888ad90a1a05ac4e089c3137e14bc113416b803201dc0158205034205ac2cd816f14f623b45408a7f060604bc18a8003178625f20b7c16b0b3607cc47788f30a5e0c0c2de416b934223640f989f880ef1d0403b80c11ca60fca088c59d0a2629cc020888d08a2156c0888bf682bb2e7c00687cc828f051c4bc8003146a28c20a3ca6f028e05742898a6882bb05740e788ea82bb05744fa816b0d6a29aa0aec15d11d505ae53785a90a1a29b20aec00d058a26f20a3c5a914d9) (ReplayFast.packedGroup 6 0x17451283e7010e0204042859d0d5202245a4809316b5022635481730b3a028c04484810466000406983a081131aa47308087010a2e9c627812d09f2314a02ec087010a0f9c3548f11189e13e4260404d809a017400c846f08d6000c0448111010e021451283e70b3a1aa40da821b01272a3c0c54089809a017400c846f000602240568019088e024a053c8770d51024e2b483690da617ac3724089809a017400c846b0dc101e6009804c80bb013402e871f0ade09a438c80790be61d3a03cc70d00f2004c3a34079810202140e685fb0be901763958081010a1bb432280af04d208ec38c404d8dd216ac37d4043808621a402680030cb901363be8043138e21a2010c021005209f41b34043801a193c28c824b03de0f9a01dc00d0b2626e429d86cc805709543de40238842057200fc1e9037a08aa00dc4010372006c00f845f004600ac2c6844300ae1634006813b1c5601e2015c01b0ada06e4148803b003e008c2c684010a1e0e9a011c45f0b1a10042ea862b087e38a415e8394803f00ac2dc801b007606e42c6800d0802156c11b81ef0046141400f85e30541008e006801b080200ec11b81ef0046178c15689b50541008e2ad858d0a09007e2ce855b0b1a0034060817f03de141415682b11505006e01d829103721634200856d0086006c01180890c0601f42b3401b8086006c00f860b068e100423d8bbb022a29dc134810f0b1a00342b6802d009a19cc0e082eb133207ba026c01b003e29dc134810f052216344f5801b003e29dc134810f052204f42c689510411010e287801a803f006c5dd826908be14dc14881b908020a8c4b88347028616d402685e10086007c26d8638809b16342ce80a7058e2d7c1148001016e0abc2224043837214dc01d82910b1a10042b681050bc1006e00d810f04d21b04526402b8076043c28d401b8036005c026807d0b71006e2dc801b1c2e024c0dc829f0862059c0fc815b00860174075802b064a18b478586a9026a04dc07985f7073206c40d981a11e9a06d2075c00d03de167407c8e2301d5024e2c68401084a110a00fc4010ada178432884f5003d006e046803b021e0a440dc858d001a10042b6813b0036109402a8e1700f20cbc328822506c501e62ce8079065a191a03cc1ef1cde000200dc0790236385c0c4810f0036003426a4079837201e400b804d0c5901e609d808d0076043c2c681210b6a146c15881f10a0900ee48786f50ab6077c01d8e1702a500ee0a4803b0b3a06e40f58b5f03ba01e4448809282a700340f780eb81d600020a4c6f50ab6077c01d859d052206e420082a316be0034200856d142e156c10c410f97421184200897116ca0a440dc810f02860f9c2ad859d038605240518886829310042b68b5f0431050e00f8120821f1184327410589c206ec00b81c481fb0e540ae40fb89f6057207cc58d138903c614487bc8187140c0c6402f871a128200fc13b0b1a28641c6813b0052163400f83af1431007e00a8e17081a04ec14080290b1a00342b580c3003e00bc0f7821d02ad030e09d858d0186197c50c40c38276163450c82dd00260c7a031cf170fd101265be8b7f0b3d006628c89270a26012400c806301e1012607d80491c7a003c21881430ad21734082859e8093113417080c301f201242e680fc81f3030c22682e1003203c402b84f1042614641b140f18a32063a061c44d05c2054c20c84c303c2003c2188e3d063a030c5b582b3152e03e40788513021d03c66c58dc11b76369466e80df030600dc1c480f11b7d043e05681cf175903e628c872e8187130c22682e105820cdc28680c30a2e03e40848569015a04fc78f85f303b503e62e68e3d089a00640d381e101860d54143800f05c2054c20c850d0a2e130c05680f9021e05242188b6b066e07ec3418221036e18cc1dd8e371096194c42642218986003c71e8b6d0fa907ee056863107e206dc3eb86530fb106de0568abf083a09a43d340f98ede1dac3b888810ebd030e2868e3d089a00640d385cd05c2054c20c84c303c2003c2188e3d01f22dac0ae80c3089e215c1b681f31b95069e37383730a1214442794153801e10c42618153080612a20a9c44d05c2054c00c82a3034e289418241a7801e10c426184a882a712244b88a3f0655006622682e1015a130c00c414782a604fa082c22102b610cc0fd40198a32003c218801908e2249c08240f983c2003c2188b6b0d4901ce00480f8803310440078019144a14640f08073028e05742278855178621620a3c519044e041611083e680e714640078e3d00e6030e0d3815c80e716e42ae82210e521cba031c51906bd0066487855d16d1003e0f0850d0a320064039806304d2113408482e11c7a184c00780ad018618cc55f871481870eec1e286a1036d018e71e86e700e600640a38e3d089a0b842c280c300c605641f340b989e21962031c9530e8201ec70b80bd002a1694204810502ba018c05c414780e600641178146848f0e2c0ae422f889a254c2c282e11c7a030c65e8d771aea05ae1c1815c828f249c165815c818707d40924073889a0b0417080ad1c7a1f4403988410b0207cc1238e3d0fa208bc4234073908238f422687d103e600643b482e1015a051c084810b105601cc71e87d1028e05ac1308847018608be181813e80e7254c3a0807b054e02f43348072844f)) (q (ReplayFast.packedGroup 6 0x65c0e781cb064e028c478827a80fb00842b585690ade017405681e1180e073c048406d8ada15bc12d8654806f00dc2b6856f024a15a4023801d0ad215b458280e9100a29f45ca40378ada15bc092802106ee15a402e807d09660be40428b7100922e1406f803700da0bac2e7831d06420ea40d58185170102162b6856f081d01f62b6856900ba15bc092801d08ea09ac209405b8ada15bc49e838e803b0074010c56f0ad615a40b1805c803b0074010854d1565007602d81ed0ad2007403ac05d03c2187401d401d803a15ac2b7826901cd016e2b4856f05ce15ac2b7800503ca15a405b4021804203a403e8005086215ac2a485690ada15bc2a785cd0a3607941c98443084e016c094807514ae0f4404280e510d202742e98b1880b715ac2b781e50ad2058c099809d16e90086010801d800a15ac2b781e501ce0072010c56900ba001403e85690ade07dc2b581e5010a0f0405c8b0f17fe306c603805b0a3603841908c2506ee2f846058253004102e6002856b0ade0102010c185004102de6038041013901f605b8259040e01f405c40c381ce2c3a03ec463001a0014061803b0d7e18bc2b5856f00f9030e2b4805c817315ac2b4851a816f09642a4854f040e02dc1588442816f003409440b59e2e04fa057c43b01dd025631785af01e1022e0eb8095038e02cc1ab8334810b058c06c407d8b5e05c4031c0630f7900ae084802a80f3100c72485e900f2057c40f402b8b5e00aa033c09f03c101862d687fc809b146400540418b52064201ec5a9141500ee5ef8269116e004c01d800d007a118c00580d90d2e078a01ec4c3116d00ee2d785a910ba0144006803d0b52164c2ba850b0bba262401d81cf121500f60098090804301342a5400b82ba1a7401e88910016141c020400b8082162c4a9800b04f2000c2b7800d004201840f7861100aa03dc1ea84230ace06bc3284061801601042c582b101921a72010c58b00420ac4064858b04f215bc19781ac8043015c2c5895304f215bc00681ef065e02e40108101016e00b2020c00300ce01f42898013008201fc0d1806080cf019c03ec51b05ba083c0e1808a80cf09e44f3400b80ce0b7400580ae80c3254c18f81748017002c03382dd04f2000c2c5806114ae02d45fa81fd0a0e0234042807d07920002042c56f065e021205ac2dd0006295c2c58279055a000c33185070a0a15bc2ad84db0662021648a83d480c3162c005806704f2000c2b7806100aa02142fe811315e609bc0f885070a5a141415689b4810b01542c58279000615bc579826f0a0e0ec408b842303e219442828e97136901862df800b80ce0b74005858b0601002e03382dd0602015c4a982790ade13c400580b50a5a08fc02c400b89e2019c02b829312a6018413c856f016e002c11a81d5010a031c24283c9065a1c4c08383330782122c0678bf503fe030c0ac8155025e04e410f8f4d07a6052c70c80dd0299033e00186c28017015c00581e709b61412063c067018e0ab42dc80c98ab61412063c0010b7102de001808f0cc60322033c279000602dc2c58b0b0572198c12481fd0b1600344a981ef04f215bc03380b904f2133c01040b784f202dc15c85870602092205bc00d12a607bc0018663016e02be057851a816f090413c856f0b0e0aec1978c291c9a29c400b82990c9e109451040af80fe017204fc0cf015e000c28c809f059a0172057c09f059a0174067809f05920b0428688030a3207cc56f800d0afe068434e409f813e05bc057800d0026276a057c09f02de0b5400687cb001a027c0b780390fad027e28c80cf013e000c12140a785a602ba04fc0d3016e12cc04f80a70159027e06980c7001a027c2d4896881a70ddc0638003001a195a067c4d3015e02b205bc0b7018f00343ef40b78b5602da04fc2d3013d02de00687d4815f027c05382c5001a0812053c11f058a00343ea8019058a003416086fd08d611bc3e887cf0f9a144c10587d6813f0b140b7409b90a611bc049c5ab109102262358018810f02fc060809a810b06fc3ae408380de027c26881c680f339242f4825c80bb30cc584880700f221b402e80ad04d21eac009814710c501e6619805d015a004c431807903c207dc09f8f170c660eec057808301fe1eaa041c6a110d2182410b823880f3004c431805d015a073c3c9405f8212031a02ec8711136020c431805d04d201e202ec003027e21c42b7894110a21454431808500ba0eb441b85f307f621b402f84c9019e1f742be83fd05e10216001894110a21dd4042853701121f74043896e811314dc41b83fb027e053c43881190b560bcc42d84930e7d021e001827905b6163406a8990810b2504428813f0eea053c438856f108a126471b868907c23c243ee896f012e2fdc2cf408390e2004c2f74081833e084203cc003048a1eac41381cd0e4a21b4619805d106e19ac34c83bf17ae211453e8ac080bb21c461985ad0c2a201a026c04d0b6202040268083010a017400685a90e421c3c2d787450026021c0e78a010e59017603c804d01120172040c05d0102169c043408180ba01342d4804d007225bc0e480810e4a1d4a043c0870099022601c80878b521d22040c6810c5217d202ec04d0b521cda026c04d00ba029c1f3404d809a020202ec04d00ba020639985ad0ea90176026805d156e1cc42d6874480bb) (ReplayFast.packedGroup 6 0x172004c4030065001e049816100b6001c0168009013a020c0e4801300761afc317801e80132f7c1348031005a00bc02d803b0d7e18bc009800702c2002401580b2801300b4356859d00b6004c00385e91c922cb403c843d001100be018801300b600ec35f862f000e0584017806f0392007a017c02f005a022c003403180fe001a017c26917bd00a60138015005200c2016c00700fe001c009816102da1454036401f8b5e018a009c013000d002603e840316d2164423c40078122001c00681a8800f00242ae85b9000d00260d4801f000e00ec35f8693042a00bc0168009007e072427683370dba293a017c695154a297200fc03b0d7e18bc349800700720114084801f05460cdc358804109c9007e01c802d008600bc00380390012007c01f8045005a04540bc803b0d7e1a4c01e87c30a4a057436e896c808b00e40218007005a00ec35f869305420cdc35887c3039e16c447240398372001a00fc02d00761afc349803d000e00e4271859103921b5c27683370676057436e8043003e137c0f4804f165a014c17581650131007e23d801e808700f401d86bf0d2613b419b80070676057436e8681141a00b601d86bf0d2600240cb8007005a00240038197007a00ec35f8693039213b419b833b02ba1b742738543012901062a1824e807b16c4004803904d20512016c1c905b617743248042800f06a40168591140600ec35f8693000e072401683cf0b6200240a24007807200240168591007a09e414d85b5149a00fc046869d12820104022800104363a5c003404581262e1c260404180ea3c94043403d801200fc016859101020bac06081ee805b09a401c4009810a010400481a900761afc31f86410c5e1af414f83c1007200cc01e805f005a030c1ff84c9099616a42d888b1029e38dc2fc8f1d090e126c0c9824d06160e941cf864a805b00b42d481a90072006c423402d835200ec35f862f001200f478b81cf0ce200b40ae8033008a24c201ec03d021206a4004803b0d7e253c0e785a911c100f60d4803b0d7e0024020869300b2073c02885c5007901660d4803b0d7e010434986810b5228b2028c3370d62237201ec1a900761afc338802d02ba00cc022803c808303fc01c402f839e2632016c039005a00240d4803b0d7e1904317805f0b5216c413489f2805b01f400481a900761afc016894f039e2672016c283081d00260d4803b0d7e1a8c34980390b22010410a827900fa024c0048345005a00bc53c89d514b100be1a288f4805b132434081c905360e5c53c4009808206a401c803b0d7e1a4c017868103921a8c26486b1066e0e5c10a807d0d0e024c02c862d014200b40048591079625044ba80c8805f01044a08041042a032c01c807d0b2206a40498059011e0294050802f12ea0f2a017c033042a00ec35f867100720cdc017805100ca2b92065c59101262b6a064c07d1c460e5430b8474814b024c0208039042a01f42c881a900b2023c052862d07a2072401d86bf0d26074a047c19b05b6296202cc039011e02342ac80590d3900be01781230611010601c82690a6100e62d48bdf007200ec35f862f001a138c064893b0082064478b8936808301045ef80c912ca00e4271896f05fe0a72064c04117be00e401d86bf0d26032410a896f03921924049850f15f903265ef80390082003401d86bf082a0fb434984e3032203643e1864909da266c19b83d1047a1822020cbdf007200ec35f869309c61a040e4896f008101c62ae8070818f0b8c01940c38aea0992036c06d02b9030600486f302f902e62378018816f07bc04040af88ce0062052c1d50d0d028e06580fc80bf3c5c78f81c900bd027606b8214800b00140574071800a01c204dc00502ad024e00285f2810b00141b44081800a167a03ec34f00fa116c004839508d211b41348a4c80fb27bc29b81b90efa01f4049845b179a13dc28a80c101a2026c0408b570d2a021204dc36703ca013c052811d0cb5024e202845b00fa1df429b851513c2021408e8b44810b0014254831b0b3d01f6004845a80eb164424f82bd032e295a039c0050b1a0aac2b3406d8b2216bc4c982311375016e02d8013116d016e5ef85a900722192019c05b00e6019c036801900660f9c445820080e7146403640338066016a030c33d02b900de0e781e0806701b403980330d1e057400c846b088e00340308513015a212c09f882d04461daa019c03700fa01d4042803315ae01d444f8aa10216275c139826912ae074414681270c660cf41dd815d0c920762042c033006e01f403a89d715ae24440dc8bc315b900de0198075006d01f603080750066263a03ac061015a00640398465107600640398075088e01f43b587d304e6144c2e1884b03a204aa03ec01900e611ac416407581360062039c09310a50186036851900c101b6019805c80c3000c02dc06110a500de0098b4e806716a44294021905e1db43de401d870a0572002c021000a249c2b5856f03ca030c019802102ba00742b4856d191e0e0c23b8ca4806700840ae801d0ad215b41c0838b08ee324a010c56d0ade00dc039803700da05a40108377003a15242a885690ade01f417582e7063a0c840428be1161e302c0c28075034a07b401982bf00b62dd2042c037003a01b42b4856f00fa0bac0b4802106ee15ac2b4856d0ade017405681e101ce))) (q (q (ReplayFast.packedGroup 5 0x17e2cb800680b700043ce405588d6001a01dc0070a32001c02682c1045a00ec6c2816b0b9a331201dc007009a0b041168d8100763612026c0670161012600380010502009c2c3820305762c1c6004045819a0602017c24719d90086000800f0089006600080ec800701340034001800e00642cb8007000600640108431005e000437f402f80b6019c001802f024a0122028c0511af9008600180551056001c057802080ab001c28c800703c2000c02a801900c611cc000805f0a2620fa031c0070043016c001802f0032119403183750041018e003801900b6019c0178003024a111c116802f00b6000c092806700a201864a98d791afa01046bd405f813e01840c3405d80ee0784029825e805f001c023802f07cd015602d80ac80a332fc01e8d7a8007001c00c859704d2001c00c846d0006019c02a89530a260794073805080ab001c00c80bb000e0064236859700a900be033888b03dd002e003804d001600bc02d85ab013e0312005c02f013e016c00588e300162fb202dc195000d00be0038519005e01646e88059005e249c674803d1ba50166001831480a7014c606885c80a71274029402f800e0654003804d0095002e02c802f0016012a02cc02f00160c545888097008e019c67480b1007a3742005c0070c9e11bc005405580ce03ea029c4971079013e2868006808f146400340319bfe38140b58d0e805b180466b803f19a900ae023801b81b600f46f18d9f08fe3772007c00708c2003c2c281f51741003e00780118a26001a007c00f0016117c3278006801f2fac0038461001e28440038b65009e004426284c90062006c3e184ab00a5006e0088543009e0424006800708c2006c20084c5051618cc1dd84c916ca0cdc0e1802b0b3601ca015c4bf09d900460038b65066e1184007804f0212006c0068011005a26dc01588b48023001c230800f002225b2029c11500aa006c1948151068e03d2008c00708c22d94008800f097a25441f384a51369013e5d08006808f013c6f3402f80b2000a000c08100b200e400080530006011c017801908ca01ec09884c080b302e4003402f8006011c61380190b2e00ba000c109098205dc0cc82690d5e05f413687a107d202047228001002a0c8455a80a9001a0f2c17c8a1680a7022400340519b62336c01e8db2809f37ac23f8da0808b16b43fd400980120caa021c5ad10d501061bc815c807f0dfc0ae403d8702057201dc37b02b900ce1868032807316740194005833a0012018c0550285003e218800e805f027c0f7402d814e0b92012c0ab004900ae2d688c6803f369c2cb8daa80270794033815d0b9a039c0814007800e) (ReplayFast.packedGroup 4 0x7423980250046138c0058203000a07a401680010406001400e8473002e012449e8001001a038c06380fb0c4e00aa002c01d08e600940268001002e01f40068015021a158c07d835900ae00b449e8141000a031c00d80d102f500b60008071001a060400b808d00ba02140448032802f000403d8e17017e02f400b80150406050403c82b4804b0004006855d03de03a4012402380222eb2000c04f0002008c01685ab00c900b600085b3004707843ea806710ae07cc12b400180ce007402a800b0002008c01a80ad0b5a022a011c00b003a0154000812501060184005801d00aa0004092808300a1000600e80831116019c026804f00ea021c00e8083004633b40008ce8804701d400e8083007a012c6e8401d80ce011c016804d004600fc00e8dd680471734011402d808e013401689531bb601046f0402d805a00bc6f0402d807e00f46794007805a091c01e8006806300c40358d09007e344a035c247007a380a01dc495093a217200fc04700761cbc10f8080800f007c003402d805a001a000c00100d50236128800681170004303404b8002012a044c0011511021e37e8006810b0004257408388de001a03fc467000d01f62c3800680f3000418c407580020c52039c0010fed01be000880080db00043b1406580022022031c0011005)) (q (ReplayFast.packedGroup 3 0x89c00b82270012042400f84bb000d005e00784b300ee014c018401580aa130a003c067000d004e033828e801b130401d80308017000c02c400580ce02d4056400180be00040068005010e0074041804f002e02da002c04f00160014000801d00fe003449380fa8017001400080290022005400e807f001e003400587db02f20d7c2958cbf19b6004c073864d0e79005600e800500fe003c000800d001601a40f0804d007a004407d852b110636c41068044800b011c0024013806e02b2002c001002e0074239807d001a00940098005004e09fc08680fb083e026a009c0170046002c2718001001a03ec1318012800b) (q (ReplayFast.packedGroup 2 0x176c09f4005800e02b40f081cf000a16b43198b2700b5001e00480070212193405681e1039e00142d686330cf201ca004c0ad000e042c2d6806c800f02b40f08acf015a07840e7869b07be004a000c019008e000401c80808003001c00082270145001e00a800710ba0084007807712a6000400640078002) (ReplayFast.packedGroup 1 0x11c0008003009600040058927025e1a72000c04f000a00040214005809e018c000c001000a004443240058b5a004403780018002001405681e100ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29529 : (runProg 6 (evenMask 217) (s29529,get4 s29529 0) p29529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h88 h93 h94 h99 h104 h110 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2917 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2922 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have good : Claims4 f s29529 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4832 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z5537 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2112 121),Z6352,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3443,(R (R (R Z7826 u99 99) u104 104) u119 119),Z3443,Z3443⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4955,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5701 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,(R Z6604 u99 99),Z2313,Z2313⟩,Z3735⟩,⟨⟨(R u65 Z427 65),(R (R Z5156 u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1560,(R Z5871 u127 127),Z1560,Z1560⟩,⟨(R Z2637 u52 52),(R Z6858 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4060⟩,⟨⟨(R u7 Z707 7),(R Z5362 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,Z6134,Z1825,Z1825⟩,⟨(R u57 Z3033 57),(R Z7147 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4852 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R Z5573 u93 93),Z1044,Z1044⟩,⟨Z2166,Z6390,Z2166,Z2166⟩,Z3519⟩,⟨⟨Z292,(R Z5035 u127 127),Z292,Z292⟩,⟨Z1349,Z5766,Z1349,Z1349⟩,⟨Z2427,(R Z6670 u119 119),Z2427,Z2427⟩,Z3801⟩,⟨⟨(R Z487 u76 76),(R Z5183 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u88 Z1637 88),(R Z6004 u99 99),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6897,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4311 u127 127)⟩,⟨⟨(R Z754 u80 80),(R Z5419 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1888,Z6180,Z1888,Z1888⟩,⟨(R u64 Z3219 64),(R Z7357 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4871 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1105 88),Z5623,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2238,Z6440,Z2238,Z2238⟩,Z3591⟩,⟨⟨(R u71 Z322 71),(R Z5068 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1394,(R Z5801 u127 127),Z1394,Z1394⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z6740,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3861⟩,⟨⟨(R Z541 u76 76),(R Z5246 u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1734,Z6048,Z1734,Z1734⟩,⟨(R u57 Z2945 57),(R Z6942 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4632⟩,⟨⟨(R u65 Z851 65),Z5450,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z6232 u119 119),Z1924,Z1924⟩,⟨Z3324,Z7561,Z3324,Z3324⟩,(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4890 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),Z5665,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2271,Z6546,Z2271,Z2271⟩,Z3651⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1433,(R Z5837 u127 127),Z1433,Z1433⟩,⟨Z2556,Z6810,Z2556,Z2556⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨Z647,(R Z5302 u127 127),Z647,Z647⟩,⟨Z1760,Z6086,Z1760,Z1760⟩,⟨(R u121 Z2961 121),(R Z7072 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4737 u12 12) u76 76) u93 93)⟩,⟨⟨Z910,Z5499,Z910,Z910⟩,⟨(R u7 Z1993 7),(R Z6294 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3382,(R Z7750 u99 99),Z3382,Z3382⟩,(R (R (R Z4813 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,(R Z5549 u93 93),Z969,Z969⟩,⟨(R u121 Z2121 121),Z6364,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3470⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4989,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5734,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2334,(R Z6626 u119 119),Z2334,Z2334⟩,Z3741⟩,⟨⟨Z440,(R Z5163 u84 84),Z440,Z440⟩,⟨Z1577,Z5964,Z1577,Z1577⟩,⟨(R u116 Z2694 116),(R Z6866 u99 99),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4151 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5389 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,(R Z6142 u99 99),Z1833,Z1833⟩,⟨(R u121 Z3058 121),(R Z7163 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R (R Z4760 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1050,(R (R Z5580 u93 93) u127 127),Z1050,Z1050⟩,⟨(R Z2185 u110 110),Z6404,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3531⟩,⟨⟨Z296,Z5045,Z296,Z296⟩,⟨Z1363,(R Z5778 u127 127),Z1363,Z1363⟩,⟨(R Z2448 u127 127),(R Z6680 u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3809⟩,⟨⟨Z491,Z5196,Z491,Z491⟩,⟨(R u1 Z1666 1),Z6014,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2767 u118 118) u119 119),Z6923,(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,(R Z4408 u93 93)⟩,⟨⟨Z782,(R Z5426 u93 93),Z782,Z782⟩,⟨Z1897,Z6194,Z1897,Z1897⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R (R Z7469 u80 80) u99 99) u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4876 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,Z5632,Z1129,Z1129⟩,⟨Z2243,Z6460,Z2243,Z2243⟩,Z3596⟩,⟨⟨(R u71 Z327 71),(R Z5079 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1399,Z5812,Z1399,Z1399⟩,⟨(R u57 Z2512 57),Z6748,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3868⟩,⟨⟨Z599,Z5269,Z599,Z599⟩,⟨Z1743,Z6056,Z1743,Z1743⟩,⟨(R u121 Z2949 121),Z6992,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4691 u127 127)⟩,⟨⟨Z864,(R Z5463 u127 127),Z864,Z864⟩,⟨Z1957,Z6240,Z1957,Z1957⟩,⟨Z3351,(R Z7614 u99 99),Z3351,Z3351⟩,(R (R (R Z4799 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z4896 u12 12) u76 76),Z141,Z141⟩,⟨(R u120 (R u88 Z1223 88) 120),Z5674,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2279,Z6554,Z2279,Z2279⟩,Z3691⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z5126 u84 84) u127 127),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5843,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6839,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z652,Z5325,Z652,Z652⟩,⟨Z1764,(R Z6100 u119 119),Z1764,Z1764⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7077 u80 80) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R Z914 u84 84),(R Z5508 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u71 Z2018 71),(R Z6310 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3388,(R Z7759 u104 104),Z3388,Z3388⟩,(R (R (R Z4819 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4842 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,(R Z5555 u93 93),Z984,Z984⟩,⟨(R u121 Z2128 121),Z6372,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3489⟩,⟨⟨Z247,Z5007,Z247,Z247⟩,⟨Z1322,(R Z5746 u127 127),Z1322,Z1322⟩,⟨(R Z2346 u110 110),(R (R Z6636 u99 99) u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3775⟩,⟨⟨(R Z466 u12 12),(R Z5170 u84 84),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1585,Z5976,Z1585,Z1585⟩,⟨(R u116 Z2700 116),(R (R Z6877 u104 104) u119 119),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4189⟩,⟨⟨(R u7 Z723 7),Z5397,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1860 116),(R Z6150 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3071,(R Z7294 u80 80),Z3071,Z3071⟩,(R (R (R Z4764 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4862 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u93 93),Z5589,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,Z3566⟩,⟨⟨(R u7 Z309 7),(R Z5053 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1375,(R Z5788 u127 127),Z1375,Z1375⟩,⟨(R Z2453 u127 127),(R Z6708 u119 119),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3830⟩,⟨⟨(R Z515 u12 12),Z5201,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1695 65),Z6030,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2837,Z6928,Z2837,Z2837⟩,Z4443⟩,⟨⟨(R u1 Z814 1),Z5431,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,Z6204,Z1903,Z1903⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7524 u99 99),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R (R Z4786 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4881 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),Z5641,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,(R Z6476 u104 104),Z2248,Z2248⟩,Z3613⟩,⟨⟨(R u71 Z331 71),(R Z5094 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1407,Z5819,Z1407,Z1407⟩,⟨(R u121 Z2538 121),Z6769,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z615,Z5278,Z615,Z615⟩,⟨Z1750,Z6070,Z1750,Z1750⟩,⟨(R u121 Z2953 121),Z7058,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4716⟩,⟨⟨Z882,(R Z5480 u127 127),Z882,Z882⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z6256,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3357,(R Z7734 u99 99),Z3357,Z3357⟩,(R (R Z4804 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4903 u12 12) u76 76) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1235,Z5680,Z1235,Z1235⟩,⟨Z2289,Z6572,Z2289,Z2289⟩,Z3708⟩,⟨⟨(R u1 Z395 1),(R Z5136 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5852 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2602 116),(R Z6843 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4035 u12 12) u76 76)⟩,⟨⟨Z663,Z5348,Z663,Z663⟩,⟨Z1788,(R Z6110 u80 80),Z1788,Z1788⟩,⟨(R u57 Z3019 57),(R Z7088 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z922,(R Z5519 u93 93),Z922,Z922⟩,⟨(R Z2054 u56 56),(R Z6320 u80 80),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3415,(R (R Z7777 u99 99) u104 104),Z3415,Z3415⟩,(R (R (R Z4824 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4847 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R Z5562 u93 93),Z1025,Z1025⟩,⟨(R (R Z2159 u46 46) u58 58),Z6380,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3505⟩,⟨⟨Z270,Z5015,Z270,Z270⟩,⟨Z1338,Z5755,Z1338,Z1338⟩,⟨Z2407,(R (R Z6650 u99 99) u119 119),Z2407,Z2407⟩,Z3782⟩,⟨⟨Z483,(R (R Z5177 u84 84) u127 127),Z483,Z483⟩,⟨(R (R Z1603 u93 93) u127 127),Z5992,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6888,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z4247⟩,⟨⟨(R u71 Z746 71),Z5408,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1876,(R Z6168 u119 119),Z1876,Z1876⟩,⟨(R Z3120 u128 128),(R (R Z7300 u80 80) u99 99),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5607 u127 127),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2219,Z6426,Z2219,Z2219⟩,Z3572⟩,⟨⟨(R u71 Z318 71),(R Z5062 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1390,Z5794,Z1390,Z1390⟩,⟨Z2472,Z6732,Z2472,Z2472⟩,Z3840⟩,⟨⟨Z531,(R Z5221 u127 127),Z531,Z531⟩,⟨Z1718,Z6040,Z1718,Z1718⟩,⟨(R Z2850 u56 56),(R Z6937 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4595⟩,⟨⟨(R u65 Z843 65),Z5441,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1920,(R Z6214 u104 104),Z1920,Z1920⟩,⟨Z3319,(R Z7532 u99 99),Z3319,Z3319⟩,(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4885 u12 12) u76 76),Z88,Z88⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5648,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2256,Z6536,Z2256,Z2256⟩,Z3644⟩,⟨⟨(R u7 Z335 7),(R (R Z5103 u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1419 u12 12),Z5828,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R u121 Z2547 121),(R Z6789 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨Z623,Z5292,Z623,Z623⟩,⟨Z1756,Z6078,Z1756,Z1756⟩,⟨(R u121 Z2957 121),(R Z7063 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4733 u12 12) u76 76) u84 84)⟩,⟨⟨Z899,(R Z5487 u127 127),Z899,Z899⟩,⟨(R u7 Z1986 7),Z6272,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3375,(R Z7743 u104 104),Z3375,Z3375⟩,(R (R Z4808 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4919 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 Z1265 121),(R Z5692 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2293 u76 76),Z6588,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3715⟩,⟨⟨(R u65 Z418 65),(R Z5144 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R Z5862 u127 127),Z1554,Z1554⟩,⟨Z2630,(R Z6849 u99 99),Z2630,Z2630⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5354,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1819,Z6120,Z1819,Z1819⟩,⟨(R u57 Z3029 57),Z7129,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨Z942,(R Z5527 u93 93),Z942,Z942⟩,⟨(R u57 Z2086 57),(R (R Z6332 u80 80) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3425,(R Z7799 u99 99),Z3425,Z3425⟩,(R (R Z4828 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4833 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R Z5538 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2115 121),Z6354,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3445,(R Z7827 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4972 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1288,(R Z5707 u127 127),Z1288,Z1288⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6610 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3737⟩,⟨⟨(R u65 Z428 65),(R Z5157 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1566,Z5956,Z1566,Z1566⟩,⟨(R u116 Z2643 116),Z6859,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u7 Z710 7),Z5373,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1827,Z6136,Z1827,Z1827⟩,⟨(R u57 Z3034 57),Z7148,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4853 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z5575 u93 93),Z1046,Z1046⟩,⟨Z2171,Z6392,Z2171,Z2171⟩,Z3521⟩,⟨⟨Z293,Z5036,Z293,Z293⟩,⟨Z1352,Z5772,Z1352,Z1352⟩,⟨Z2431,(R Z6672 u119 119),Z2431,Z2431⟩,Z3803⟩,⟨⟨(R Z488 u76 76),(R Z5188 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6008,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6918,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4402 u93 93)⟩,⟨⟨Z774,(R Z5420 u93 93),Z774,Z774⟩,⟨Z1893,Z6182,Z1893,Z1893⟩,⟨(R u64 Z3220 64),Z7392,(R u64 Z3220 64),(R u64 Z3220 64)⟩,(R (R Z4775 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4872 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R Z5624 u127 127),Z1108,Z1108⟩,⟨(R Z2239 u99 99),(R Z6448 u119 119),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3593⟩,⟨⟨(R u71 Z324 71),(R Z5069 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1395,Z5805,Z1395,Z1395⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z6741 u99 99),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3862⟩,⟨⟨(R Z543 u76 76),Z5256,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1735,Z6050,Z1735,Z1735⟩,⟨(R u57 Z2946 57),Z6946,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4636⟩,⟨⟨(R u65 Z853 65),(R Z5453 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R Z6234 u80 80),Z1925,Z1925⟩,⟨Z3326,(R Z7607 u104 104),Z3326,Z3326⟩,(R (R Z4795 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4892 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R Z5671 u127 127),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2273,Z6548,Z2273,Z2273⟩,Z3663⟩,⟨⟨(R u7 Z343 7),(R Z5120 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5839,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2560,(R Z6811 u99 99),Z2560,Z2560⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R Z649 u93 93),Z5303,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1761,Z6090,Z1761,Z1761⟩,⟨(R u121 Z2962 121),(R Z7073 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R Z911 u84 84),Z5501,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1995 7),(R Z6296 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3384,(R Z7751 u99 99),Z3384,Z3384⟩,(R (R (R Z4814 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4838 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z972,(R (R Z5550 u93 93) u127 127),Z972,Z972⟩,⟨(R u121 Z2123 121),Z6366,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3471⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4990 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5736,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2336,(R Z6628 u119 119),Z2336,Z2336⟩,Z3754⟩,⟨⟨Z459,(R (R Z5164 u84 84) u127 127),Z459,Z459⟩,⟨Z1578,Z5968,Z1578,Z1578⟩,⟨(R u116 Z2695 116),(R (R Z6868 u99 99) u119 119),(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z4160 u84 84)⟩,⟨⟨(R u7 Z719 7),Z5391,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1836,(R Z6144 u99 99),Z1836,Z1836⟩,⟨(R u121 Z3059 121),Z7212,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4761 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4859 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,(R Z5582 u93 93),Z1056,Z1056⟩,⟨Z2186,Z6410,Z2186,Z2186⟩,Z3534⟩,⟨⟨Z297,(R Z5046 u127 127),Z297,Z297⟩,⟨Z1370,Z5781,Z1370,Z1370⟩,⟨(R Z2450 u127 127),(R (R Z6688 u104 104) u119 119),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3818⟩,⟨⟨(R Z492 u76 76),Z5198,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u1 Z1672 1),Z6016,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2769 u118 118) u119 119),Z6924,(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,(R Z4415 u93 93)⟩,⟨⟨(R Z783 u12 12),(R Z5427 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1898,Z6196,Z1898,Z1898⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7470 u80 80) u99 99),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4877 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),Z5634,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2244,Z6464,Z2244,Z2244⟩,Z3608⟩,⟨⟨(R u71 Z328 71),(R Z5080 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1401,(R Z5816 u127 127),Z1401,Z1401⟩,⟨(R u57 Z2515 57),Z6754,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3875⟩,⟨⟨Z605,Z5271,Z605,Z605⟩,⟨Z1744,Z6062,Z1744,Z1744⟩,⟨(R u121 Z2950 121),Z7024,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4704⟩,⟨⟨Z875,(R Z5472 u127 127),Z875,Z875⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z6244,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨Z3352,(R Z7615 u99 99),Z3352,Z3352⟩,(R (R Z4800 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4897 u12 12) u76 76) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u120 (R u88 Z1224 88) 120),Z5675,(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2280,Z6558,Z2280,Z2280⟩,Z3692⟩,⟨⟨Z387,(R Z5129 u84 84),Z387,Z387⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5846 u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6840,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨Z653,(R (R Z5339 u93 93) u127 127),Z653,Z653⟩,⟨Z1770,Z6104,Z1770,Z1770⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7078 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R Z916 u84 84),(R Z5509 u93 93),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R (R Z2024 u99 99) u104 104) u119 119),(R Z6312 u80 80),(R (R (R Z2024 u99 99) u104 104) u119 119),(R (R (R Z2024 u99 99) u104 104) u119 119)⟩,⟨Z3390,(R Z7760 u104 104),Z3390,Z3390⟩,(R (R (R Z4820 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4843 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R Z5558 u93 93) u127 127),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z2131,(R Z6374 u99 99),Z2131,Z2131⟩,Z3498⟩,⟨⟨Z267,Z5008,Z267,Z267⟩,⟨Z1328,(R Z5749 u127 127),Z1328,Z1328⟩,⟨Z2401,(R Z6638 u99 99),Z2401,Z2401⟩,Z3776⟩,⟨⟨Z472,(R (R Z5171 u84 84) u127 127),Z472,Z472⟩,⟨(R Z1600 u93 93),Z5980,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6878,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z4190⟩,⟨⟨(R u7 Z725 7),Z5401,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 Z1864 116),(R Z6152 u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7297 u80 80),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4863 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u93 93),Z5596,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2198,Z6420,Z2198,Z2198⟩,Z3568⟩,⟨⟨(R u7 Z314 7),(R Z5056 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1384,Z5789,Z1384,Z1384⟩,⟨Z2454,Z6713,Z2454,Z2454⟩,Z3833⟩,⟨⟨(R Z517 u12 12),Z5203,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1703 65),Z6032,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2839,(R Z6932 u80 80),Z2839,Z2839⟩,Z4463⟩,⟨⟨(R u1 Z817 1),Z5434,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1905,(R Z6206 u99 99),Z1905,Z1905⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7526 u104 104),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R (R Z4787 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5642 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,Z6484,Z2250,Z2250⟩,Z3620⟩,⟨⟨(R u71 Z332 71),(R Z5096 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1409,Z5821,Z1409,Z1409⟩,⟨(R u121 Z2541 121),(R Z6783 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z618,(R Z5284 u127 127),Z618,Z618⟩,⟨Z1752,Z6072,Z1752,Z1752⟩,⟨(R u121 Z2954 121),Z7059,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4719 u127 127)⟩,⟨⟨Z887,Z5483,Z887,Z887⟩,⟨Z1977,Z6260,Z1977,Z1977⟩,⟨Z3359,(R Z7736 u104 104),Z3359,Z3359⟩,(R (R Z4805 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4905 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1239 57),Z5685,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2290 u76 76),(R Z6576 u99 99),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3710⟩,⟨⟨(R u1 Z398 1),(R (R Z5137 u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5853,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2611 u118 118),Z6844,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z683,Z5350,Z683,Z683⟩,⟨Z1790,(R Z6112 u80 80),Z1790,Z1790⟩,⟨(R u57 Z3020 57),(R Z7094 u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z926,(R (R Z5520 u93 93) u127 127),Z926,Z926⟩,⟨(R Z2055 u56 56),(R (R Z6322 u80 80) u99 99),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3417,(R Z7778 u99 99),Z3417,Z3417⟩,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,(R (R Z5565 u93 93) u127 127),Z1027,Z1027⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6382 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3509⟩,⟨⟨Z287,Z5019,Z287,Z287⟩,⟨(R Z1339 u94 94),Z5756,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2412,(R (R Z6652 u99 99) u119 119),Z2412,Z2412⟩,Z3783⟩,⟨⟨Z484,(R Z5178 u84 84),Z484,Z484⟩,⟨(R (R Z1605 u93 93) u127 127),Z5996,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6891,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z4252 u127 127)⟩,⟨⟨(R u71 Z748 71),(R Z5411 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1877,Z6172,Z1877,Z1877⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7302 u80 80) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R (R Z4770 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4868 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5610,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2222,Z6428,Z2222,Z2222⟩,Z3575⟩,⟨⟨(R u71 Z319 71),(R Z5064 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1391,(R Z5795 u127 127),Z1391,Z1391⟩,⟨(R u64 Z2474 64),(R Z6733 u80 80),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3854⟩,⟨⟨Z535,(R (R Z5234 u93 93) u127 127),Z535,Z535⟩,⟨Z1724,(R Z6042 u80 80),Z1724,Z1724⟩,⟨(R u57 Z2939 57),(R Z6938 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4619 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5442 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1921,(R Z6216 u104 104),Z1921,Z1921⟩,⟨Z3320,Z7543,Z3320,Z3320⟩,(R (R Z4791 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4887 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5649 u127 127),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2259,Z6538,Z2259,Z2259⟩,Z3645⟩,⟨⟨(R u7 Z336 7),(R (R Z5108 u84 84) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1421,(R Z5831 u127 127),Z1421,Z1421⟩,⟨(R u121 Z2548 121),Z6796,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z625,Z5296,Z625,Z625⟩,⟨Z1757,Z6080,Z1757,Z1757⟩,⟨(R u121 Z2958 121),Z7064,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z907,(R Z5493 u127 127),Z907,Z907⟩,⟨(R u7 Z1987 7),(R Z6276 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3376,Z7744,Z3376,Z3376⟩,(R (R Z4809 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4920 u84 84) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1270 121),Z5693,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2294 u76 76),Z6592,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3716⟩,⟨⟨(R u65 Z421 65),(R Z5146 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1555,Z5864,Z1555,Z1555⟩,⟨Z2632,(R Z6851 u104 104),Z2632,Z2632⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5355,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1820,Z6124,Z1820,Z1820⟩,⟨(R u57 Z3030 57),(R Z7130 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4752 u12 12) u76 76) u84 84)⟩,⟨⟨Z943,(R Z5528 u93 93),Z943,Z943⟩,⟨(R u57 Z2089 57),(R Z6340 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3427,(R Z7808 u104 104),Z3427,Z3427⟩,(R (R Z4829 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4834 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R (R Z5541 u93 93) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2117 121),Z6356,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3446,(R Z7843 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4983,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1290,Z5711,Z1290,Z1290⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6612 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3738⟩,⟨⟨(R u65 Z431 65),(R Z5160 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1568,Z5958,Z1568,Z1568⟩,⟨(R (R Z2665 u99 99) u119 119),(R (R Z6864 u99 99) u104 104),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,Z4077⟩,⟨⟨(R u7 Z713 7),Z5377,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1829,Z6138,Z1829,Z1829⟩,⟨(R u121 Z3047 121),(R (R Z7153 u99 99) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4855 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1047,(R Z5577 u93 93),Z1047,Z1047⟩,⟨Z2177,(R Z6398 u119 119),Z2177,Z2177⟩,Z3522⟩,⟨⟨Z294,Z5040,Z294,Z294⟩,⟨Z1358,(R Z5773 u127 127),Z1358,Z1358⟩,⟨Z2432,(R Z6674 u104 104),Z2432,Z2432⟩,Z3805⟩,⟨⟨(R Z489 u76 76),(R (R Z5192 u84 84) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1659,(R Z6010 u104 104),Z1659,Z1659⟩,⟨(R (R Z2744 u54 54) u61 61),Z6919,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4404 u93 93)⟩,⟨⟨(R Z779 u12 12),(R Z5422 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1894,Z6184,Z1894,Z1894⟩,⟨(R u64 Z3221 64),(R Z7408 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4874 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1114 88),Z5627,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R Z2241 u99 99),Z6454,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3594⟩,⟨⟨(R u71 Z325 71),(R Z5071 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1396,Z5809,Z1396,Z1396⟩,⟨Z2507,(R Z6743 u104 104),Z2507,Z2507⟩,Z3864⟩,⟨⟨(R Z544 u76 76),Z5260,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1739,Z6052,Z1739,Z1739⟩,⟨(R u57 Z2947 57),Z6950,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4671 u127 127)⟩,⟨⟨(R u65 Z854 65),Z5459,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,(R Z6236 u80 80),Z1928,Z1928⟩,⟨Z3328,Z7608,Z3328,Z3328⟩,(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 (R u88 Z1217 88) 120),Z5672,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2274,(R Z6550 u104 104),Z2274,Z2274⟩,Z3689⟩,⟨⟨(R u71 Z361 71),(R Z5123 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1442 u84 84),Z5841,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6813 u104 104),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R Z650 u93 93),(R Z5309 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1762,Z6092,Z1762,Z1762⟩,⟨(R u121 Z2963 121),(R Z7074 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R Z912 u84 84),(R Z5502 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u7 Z1996 7),(R Z6300 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3385,(R (R Z7753 u99 99) u119 119),Z3385,Z3385⟩,(R (R (R Z4816 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4839 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,(R Z5551 u93 93),Z973,Z973⟩,⟨(R u121 Z2125 121),Z6368,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3472⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5000,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5741,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2342 u110 110),(R Z6632 u99 99),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3756⟩,⟨⟨(R Z461 u12 12),(R Z5165 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1579,(R Z5972 u80 80),Z1579,Z1579⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6874 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u7 Z720 7),Z5392,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1858 116),Z6146,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z3060 121),Z7287,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4860 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u93 93),(R (R Z5583 u93 93) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2187 u110 110),Z6412,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3563⟩,⟨⟨Z298,Z5047,Z298,Z298⟩,⟨Z1372,(R Z5782 u127 127),Z1372,Z1372⟩,⟨(R Z2451 u127 127),(R Z6700 u119 119),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3823⟩,⟨⟨Z493,Z5199,Z493,Z493⟩,⟨(R u65 Z1692 65),Z6020,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2770 u118 118),(R Z6925 u99 99),(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R Z784 u12 12),(R Z5429 u93 93),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1899,Z6200,Z1899,Z1899⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7479 u80 80) u104 104),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R (R (R Z4783 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4878 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),Z5636,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,(R Z6468 u99 99),Z2245,Z2245⟩,Z3609⟩,⟨⟨(R u71 Z329 71),(R Z5081 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1403,Z5817,Z1403,Z1403⟩,⟨(R u57 Z2518 57),(R Z6757 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3881⟩,⟨⟨Z606,(R Z5276 u127 127),Z606,Z606⟩,⟨Z1746,Z6064,Z1746,Z1746⟩,⟨(R u121 Z2951 121),Z7054,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4707 u127 127)⟩,⟨⟨Z877,Z5476,Z877,Z877⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6248,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3353,(R Z7623 u104 104),Z3353,Z3353⟩,(R (R Z4801 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4899 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u120 (R u88 Z1228 88) 120),Z5678,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2282,Z6560,Z2282,Z2282⟩,Z3696⟩,⟨⟨(R u1 Z389 1),(R Z5133 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,Z5848,Z1461,Z1461⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6841 u99 99),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z654,Z5345,Z654,Z654⟩,⟨Z1773,Z6106,Z1773,Z1773⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7082,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z917,(R Z5512 u93 93),Z917,Z917⟩,⟨Z2052,(R Z6316 u80 80),Z2052,Z2052⟩,⟨Z3412,(R (R Z7762 u104 104) u119 119),Z3412,Z3412⟩,(R (R (R Z4821 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4844 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z994 u52 52),(R Z5559 u93 93),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2136,(R Z6376 u99 99),Z2136,Z2136⟩,Z3501⟩,⟨⟨Z268,Z5010,Z268,Z268⟩,⟨(R Z1336 u94 94),(R Z5752 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2402,(R Z6640 u99 99),Z2402,Z2402⟩,Z3778⟩,⟨⟨Z473,(R Z5172 u84 84),Z473,Z473⟩,⟨(R (R Z1601 u93 93) u127 127),Z5984,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6880 u119 119),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z4192⟩,⟨⟨(R u71 Z742 71),(R Z5402 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1866 u99 99) u104 104),Z6154,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u116 Z3105 116),(R Z7298 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4864 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z5597 u127 127),Z1076,Z1076⟩,⟨Z2207,(R Z6422 u99 99),Z2207,Z2207⟩,Z3569⟩,⟨⟨(R u7 Z315 7),(R Z5060 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1388,Z5790,Z1388,Z1388⟩,⟨(R u64 Z2462 64),Z6715,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3835⟩,⟨⟨(R Z518 u12 12),Z5204,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1704 65),Z6036,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2840,(R Z6933 u80 80),Z2840,Z2840⟩,Z4464⟩,⟨⟨(R u1 Z823 1),Z5438,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1918,(R Z6208 u99 99),Z1918,Z1918⟩,⟨Z3317,Z7528,Z3317,Z3317⟩,(R (R Z4788 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4883 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),Z5645,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2253,(R Z6492 u119 119),Z2253,Z2253⟩,Z3632⟩,⟨⟨(R u71 Z333 71),(R Z5100 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1412,(R Z5822 u127 127),Z1412,Z1412⟩,⟨(R u121 Z2542 121),(R (R Z6786 u80 80) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z620,Z5287,Z620,Z620⟩,⟨Z1753,(R Z6074 u99 99),Z1753,Z1753⟩,⟨(R u121 Z2955 121),Z7060,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4731 u127 127)⟩,⟨⟨Z895,Z5484,Z895,Z895⟩,⟨(R u7 Z1981 7),Z6264,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3372,Z7737,Z3372,Z3372⟩,(R (R Z4806 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4913 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 Z1242 57),(R Z5686 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2291 u76 76),Z6580,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3712⟩,⟨⟨(R u1 Z402 1),(R Z5140 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5855,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2613,Z6845,Z2613,Z2613⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5351 u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1791,Z6114,Z1791,Z1791⟩,⟨(R u57 Z3021 57),(R Z7100 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z938,(R Z5523 u93 93),Z938,Z938⟩,⟨(R Z2056 u56 56),(R (R Z6324 u80 80) u99 99),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3422,(R Z7787 u104 104),Z3422,Z3422⟩,(R (R Z4826 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4849 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R Z5566 u93 93),Z1032,Z1032⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6384 u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3512⟩,⟨⟨Z288,Z5031,Z288,Z288⟩,⟨(R Z1340 u94 94),Z5759,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2413,(R Z6656 u104 104),Z2413,Z2413⟩,Z3784⟩,⟨⟨Z485,(R Z5179 u84 84),Z485,Z485⟩,⟨Z1606,Z6000,Z1606,Z1606⟩,⟨Z2719,Z6892,Z2719,Z2719⟩,Z4284⟩,⟨⟨(R u71 Z749 71),Z5413,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,(R Z6176 u80 80),Z1879,Z1879⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7303 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4869 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5615,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2225,(R Z6432 u104 104),Z2225,Z2225⟩,Z3581⟩,⟨⟨(R u71 Z320 71),(R Z5065 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1392,Z5796,Z1392,Z1392⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6735,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3858⟩,⟨⟨Z538,Z5235,Z538,Z538⟩,⟨Z1726,(R Z6044 u80 80),Z1726,Z1726⟩,⟨(R u57 Z2940 57),(R (R Z6939 u80 80) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4624⟩,⟨⟨(R u65 Z847 65),Z5445,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1922,Z6224,Z1922,Z1922⟩,⟨Z3322,(R (R Z7547 u99 99) u104 104),Z3322,Z3322⟩,(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5652 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2269,(R Z6542 u99 99),Z2269,Z2269⟩,Z3647⟩,⟨⟨(R u7 Z338 7),(R (R Z5111 u84 84) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1424,Z5833,Z1424,Z1424⟩,⟨(R u121 Z2550 121),Z6803,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z626,(R Z5297 u127 127),Z626,Z626⟩,⟨Z1758,(R Z6082 u104 104),Z1758,Z1758⟩,⟨(R u121 Z2959 121),(R Z7068 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z908,Z5497,Z908,Z908⟩,⟨(R u7 Z1990 7),Z6284,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3378,(R Z7748 u99 99),Z3378,Z3378⟩,(R (R Z4811 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4922,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1271 121),Z5696,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R Z6600 u119 119),Z2295,Z2295⟩,Z3718⟩,⟨⟨(R u65 Z422 65),(R (R Z5147 u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1557,(R Z5865 u127 127),Z1557,Z1557⟩,⟨(R Z2634 u52 52),Z6852,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5358,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1822,Z6130,Z1822,Z1822⟩,⟨(R u57 Z3031 57),(R Z7132 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4753 u12 12) u76 76) u84 84)⟩,⟨⟨Z958,(R Z5530 u93 93),Z958,Z958⟩,⟨(R u57 Z2093 57),(R (R Z6348 u80 80) u119 119),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3428,(R (R Z7823 u99 99) u104 104),Z3428,Z3428⟩,(R (R Z4830 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4836 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R Z5545 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2119 121),Z6362,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3469,(R (R Z7845 u104 104) u119 119),Z3469,Z3469⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4984,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1302,Z5732,Z1302,Z1302⟩,⟨(R (R Z2320 u46 46) u61 61),Z6620,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3739⟩,⟨⟨Z436,(R Z5161 u84 84),Z436,Z436⟩,⟨Z1574,Z5960,Z1574,Z1574⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6865 u99 99),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z4108⟩,⟨⟨(R u7 Z714 7),(R Z5381 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,Z6140,Z1831,Z1831⟩,⟨(R u121 Z3048 121),(R Z7154 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4759 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4857 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R Z5579 u93 93),Z1049,Z1049⟩,⟨(R Z2183 u110 110),(R Z6400 u119 119),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3528⟩,⟨⟨Z295,(R Z5041 u127 127),Z295,Z295⟩,⟨Z1359,Z5775,Z1359,Z1359⟩,⟨Z2434,(R Z6676 u104 104),Z2434,Z2434⟩,Z3806⟩,⟨⟨(R Z490 u76 76),(R Z5194 u93 93),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u1 Z1663 1),(R Z6012 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2766 u118 118) u119 119),Z6922,(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,(R Z4405 u93 93)⟩,⟨⟨(R Z780 u12 12),(R Z5423 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1895,Z6188,Z1895,Z1895⟩,⟨Z3231,(R (R Z7446 u80 80) u99 99),Z3231,Z3231⟩,(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5628,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2242,Z6456,Z2242,Z2242⟩,Z3595⟩,⟨⟨(R u71 Z326 71),(R (R Z5072 u84 84) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1398,(R Z5810 u127 127),Z1398,Z1398⟩,⟨(R u57 Z2509 57),Z6744,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3866⟩,⟨⟨Z545,Z5268,Z545,Z545⟩,⟨Z1740,Z6054,Z1740,Z1740⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6963,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4687⟩,⟨⟨(R u65 Z856 65),Z5460,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z6238,Z1937,Z1937⟩,⟨Z3341,(R (R Z7613 u99 99) u104 104),Z3341,Z3341⟩,(R (R (R Z4798 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4894 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 Z1222 88),Z5673,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2276,(R Z6552 u104 104),Z2276,Z2276⟩,Z3690⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5125 u84 84),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5842 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6814,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R Z651 u93 93),(R Z5312 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1763,(R Z6098 u119 119),Z1763,Z1763⟩,⟨(R u121 Z2964 121),(R (R Z7075 u80 80) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z5505 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1997 7),(R Z6304 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3386,(R Z7754 u104 104),Z3386,Z3386⟩,(R (R (R Z4817 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4840 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z978,(R Z5552 u93 93),Z978,Z978⟩,⟨(R u121 Z2126 121),Z6370,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3475⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5005,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5745,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2344 u110 110),(R (R Z6634 u99 99) u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3763⟩,⟨⟨(R Z462 u12 12),(R Z5168 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1584,Z5974,Z1584,Z1584⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6875 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R u7 Z722 7),Z5395,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1859,Z6148,Z1859,Z1859⟩,⟨(R Z3069 u127 127),(R Z7293 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4861 u12 12) u76 76),Z35,Z35⟩,⟨(R Z1073 u93 93),(R (R Z5586 u93 93) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2188 u110 110),Z6416,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3564⟩,⟨⟨(R u7 Z304 7),Z5052,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1373,(R Z5785 u127 127),Z1373,Z1373⟩,⟨(R Z2452 u127 127),(R Z6706 u119 119),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3824⟩,⟨⟨(R Z514 u12 12),Z5200,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1694 65),(R Z6028 u119 119),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2836,(R Z6927 u104 104),Z2836,Z2836⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z811,(R (R Z5430 u93 93) u127 127),Z811,Z811⟩,⟨Z1900,Z6202,Z1900,Z1900⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7522,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4879 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R Z5637 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2247,Z6472,Z2247,Z2247⟩,Z3610⟩,⟨⟨(R u71 Z330 71),(R (R Z5087 u84 84) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1405,Z5818,Z1405,Z1405⟩,⟨(R u121 Z2535 121),(R Z6764 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨Z609,Z5277,Z609,Z609⟩,⟨Z1749,Z6068,Z1749,Z1749⟩,⟨(R u121 Z2952 121),Z7055,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4715⟩,⟨⟨Z879,Z5479,Z879,Z879⟩,⟨(R (R Z1975 u110 110) u118 118),Z6254,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3355,Z7627,Z3355,Z3355⟩,(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4900 u12 12) u76 76) u127 127),Z164,Z164⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5679 u127 127),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2285,(R Z6568 u119 119),Z2285,Z2285⟩,Z3707⟩,⟨⟨(R u1 Z392 1),(R Z5134 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1464,(R Z5849 u127 127),Z1464,Z1464⟩,⟨(R u116 Z2589 116),Z6842,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z4034 u12 12) u76 76)⟩,⟨⟨Z657,Z5347,Z657,Z657⟩,⟨Z1787,Z6108,Z1787,Z1787⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7087,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z919,(R Z5516 u93 93),Z919,Z919⟩,⟨(R Z2053 u56 56),(R Z6318 u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3413,(R Z7769 u99 99),Z3413,Z3413⟩,(R (R (R Z4822 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4845 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5561 u93 93),Z1023,Z1023⟩,⟨(R (R Z2157 u46 46) u58 58),Z6378,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3503⟩,⟨⟨Z269,(R Z5011 u127 127),Z269,Z269⟩,⟨(R Z1337 u94 94),Z5754,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2404,(R Z6644 u99 99),Z2404,Z2404⟩,Z3780⟩,⟨⟨Z476,(R Z5174 u84 84),Z476,Z476⟩,⟨(R (R Z1602 u93 93) u127 127),Z5990,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2706 116),Z6887,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4224⟩,⟨⟨(R u71 Z745 71),(R Z5407 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z6160,Z1871,Z1871⟩,⟨(R u116 Z3117 116),(R Z7299 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4866 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z5606,Z1082,Z1082⟩,⟨Z2210,(R Z6424 u99 99),Z2210,Z2210⟩,Z3570⟩,⟨⟨(R u7 Z317 7),(R Z5061 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1389,Z5792,Z1389,Z1389⟩,⟨Z2463,(R Z6716 u80 80),Z2463,Z2463⟩,Z3837⟩,⟨⟨Z519,(R Z5207 u127 127),Z519,Z519⟩,⟨Z1712,Z6038,Z1712,Z1712⟩,⟨Z2842,(R Z6936 u80 80),Z2842,Z2842⟩,(R Z4467 u127 127)⟩,⟨⟨(R u65 Z840 65),Z5439,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,Z6212,Z1919,Z1919⟩,⟨Z3318,Z7531,Z3318,Z3318⟩,(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4884 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5646 u127 127),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2254,Z6534,Z2254,Z2254⟩,Z3642⟩,⟨⟨Z334,(R (R Z5101 u84 84) u127 127),Z334,Z334⟩,⟨(R Z1417 u12 12),Z5826,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u121 Z2544 121),(R (R Z6788 u80 80) u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨Z621,Z5290,Z621,Z621⟩,⟨Z1755,(R Z6076 u99 99),Z1755,Z1755⟩,⟨(R u121 Z2956 121),(R Z7061 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4732 u127 127)⟩,⟨⟨Z897,Z5486,Z897,Z897⟩,⟨(R u7 Z1984 7),(R Z6268 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3373,(R Z7741 u99 99),Z3373,Z3373⟩,(R (R Z4807 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4914 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1248 57),Z5691,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2292 u76 76),(R Z6584 u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3713⟩,⟨⟨(R u65 Z415 65),(R Z5141 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z5858,Z1553,Z1553⟩,⟨Z2625,(R Z6847 u119 119),Z2625,Z2625⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5353,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1818,Z6116,Z1818,Z1818⟩,⟨(R u57 Z3022 57),Z7103,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4750 u12 12) u76 76) u127 127)⟩,⟨⟨Z940,(R Z5524 u93 93),Z940,Z940⟩,⟨Z2083,(R Z6328 u80 80),Z2083,Z2083⟩,⟨Z3424,(R (R Z7798 u99 99) u104 104),Z3424,Z3424⟩,(R (R Z4827 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4850 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,(R (R Z5571 u93 93) u127 127),Z1038,Z1038⟩,⟨Z2164,Z6386,Z2164,Z2164⟩,Z3517⟩,⟨⟨Z291,Z5034,Z291,Z291⟩,⟨Z1341,Z5762,Z1341,Z1341⟩,⟨Z2425,Z6664,Z2425,Z2425⟩,Z3786⟩,⟨⟨Z486,(R (R Z5182 u84 84) u127 127),Z486,Z486⟩,⟨(R u64 Z1616 64),(R Z6002 u99 99),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2735,(R Z6894 u99 99),Z2735,Z2735⟩,Z4307⟩,⟨⟨(R u71 Z751 71),(R Z5417 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1885,Z6178,Z1885,Z1885⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126) u128 128),(R Z7355 u99 99),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126) u128 128)⟩,(R (R Z4772 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4870 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1103 88),(R Z5616 u127 127),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R Z2236 u99 99),Z6438,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3589⟩,⟨⟨(R u71 Z321 71),(R Z5066 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1393,Z5800,Z1393,Z1393⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6738,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3859⟩,⟨⟨(R Z540 u76 76),Z5245,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1729,Z6046,Z1729,Z1729⟩,⟨(R u57 Z2941 57),(R (R Z6941 u80 80) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4630⟩,⟨⟨(R u65 Z849 65),Z5449,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1923,(R Z6230 u119 119),Z1923,Z1923⟩,⟨Z3323,(R Z7558 u104 104),Z3323,Z3323⟩,(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4889 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),Z5661,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2270,(R Z6544 u99 99),Z2270,Z2270⟩,Z3649⟩,⟨⟨(R u7 Z339 7),(R (R Z5113 u84 84) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1427,(R Z5834 u127 127),Z1427,Z1427⟩,⟨(R u121 Z2551 121),Z6808,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z646 u93 93),Z5301,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1759,(R Z6084 u104 104),Z1759,Z1759⟩,⟨(R u121 Z2960 121),(R Z7069 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z909,(R Z5498 u127 127),Z909,Z909⟩,⟨(R u7 Z1992 7),(R Z6292 u119 119),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3380,(R (R Z7749 u99 99) u104 104),Z3380,Z3380⟩,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z4951 u127 127),Z194,Z194⟩,⟨(R u121 Z1276 121),Z5698,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z6602 u99 99),Z2310,Z2310⟩,Z3733⟩,⟨⟨(R u65 Z424 65),(R Z5153 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1558,(R Z5868 u127 127),Z1558,Z1558⟩,⟨(R Z2635 u52 52),(R Z6856 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4052 u84 84)⟩,⟨⟨Z705,Z5361,Z705,Z705⟩,⟨Z1823,Z6132,Z1823,Z1823⟩,⟨(R u57 Z3032 57),(R Z7145 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩,⟨⟨Z961,(R (R Z5531 u93 93) u127 127),Z961,Z961⟩,⟨(R u57 Z2095 57),Z6350,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3441,(R (R Z7824 u99 99) u104 104),Z3441,Z3441⟩,(R (R Z4831 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29529 ok29529)
