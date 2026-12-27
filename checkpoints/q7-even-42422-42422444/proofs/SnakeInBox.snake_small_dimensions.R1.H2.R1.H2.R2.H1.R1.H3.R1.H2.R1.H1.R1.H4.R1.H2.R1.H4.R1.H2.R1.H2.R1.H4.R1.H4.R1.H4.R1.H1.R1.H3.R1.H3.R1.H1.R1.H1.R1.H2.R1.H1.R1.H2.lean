import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s13084 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 13556711498) (lf 155659) (lf 155659)) (lf 1387139475112869924) (lf 131957033582792) (lf 963870381587300406)) (node (lf 1695883) (lf 4362592313) (lf 3383707) (lf 1080980466855444564)) (node (lf 87970997764232) (lf 7449731147) (lf 3359067) (lf 693635712381304852)) (node (lf 1026919682631049378) (lf 123710025195735) (lf 98960341893160) (lf 8191147090228696973344))) (node (node (lf 1409392645) (lf 93696104730988573316399126) (lf 69826438324327) (lf 1008916274136809536)) (node (lf 11879456905) (lf 55531042086981) (lf 3227925) (lf 1026943868799320160)) (node (lf 15944730714125) (lf 14430134419) (lf 3391859) (lf 87970996813846)) (node (lf 57728186064937) (lf 15504023779) (lf 117653516058664) (lf 8781478932684030279718))) (node (node (lf 1188972292932182020) (lf 35737953558581) (lf 2023635) (lf 117655797940288)) (node (lf 10182981059645083369476) (lf 1468229558850879554) (lf 3277089) (lf 1080992561483350122)) (node (lf 6375858207) (lf 135254830145746) (lf 9328656424) (lf 111060741341206)) (node (lf 4228243499) (lf 7047274535) (lf 126452293746728) (lf 107763951239216))) (node (node (lf 6346382602072256233604) (lf 104466155454618) (lf 13872496543862660726840) (lf 131949851967552)) (node (lf 1252047979033116695) (lf 127556839309448) (lf 3350935) (lf 6493992581253686394892)) (node (lf 1008894837821505680) (lf 1558297154224275482) (lf 123154631426144) (lf 101165404979226)) (node (lf 131953275027628) (lf 57731273498665) (lf 819754096684089396) (lf 130854232637496)))) (node (node (node (node (lf 1138821) (lf 1044946171204403274) (lf 1138821) (lf 1138821)) (lf 101716973740197) (lf 1925349) (lf 100063611715638)) (node (lf 7600842271574581133446) (lf 565315) (lf 3260681) (lf 8855446079352376918102)) (node (lf 1269787) (lf 14966972619) (lf 3318163) (lf 101165002326036)) (node (lf 1026919682631049348) (lf 8265145767599913156766) (lf 98964099989544) (lf 104464342564896))) (node (node (lf 11074084997) (lf 105015642841255) (lf 1080995317913796782) (lf 963882476215304256)) (node (lf 1812111379) (lf 117111478853827) (lf 3211543) (lf 1080987063925211232)) (node (lf 88521223397517) (lf 1531272257522516036) (lf 3408249) (lf 1071939182068580374)) (node (lf 1417261) (lf 57731139264581) (lf 131948912050216) (lf 12348489770))) (node (node (lf 900799099506311300) (lf 66524816023607) (lf 1728691) (lf 1026943867054456896)) (node (lf 14295408787) (lf 1646665) (lf 3522861) (lf 6051162634893771505672)) (node (lf 10671579287) (lf 53332287348821) (lf 100064886784054) (lf 130851950936086)) (node (lf 12819243183) (lf 135805324288167) (lf 8456699944) (lf 127555160834096))) (node (node (lf 7527046286980775231620) (lf 34638576148511) (lf 1040481) (lf 954873080219074632)) (node (lf 14429905047) (lf 120410282221763) (lf 3342661) (lf 101164465455116)) (node (lf 15235063971) (lf 122610245001371) (lf 810733699129049116) (lf 855768597501820954)) (node (lf 1466419) (lf 66528037642341) (lf 1053941275965259828) (lf 111063425695806)))) (node (node (node (node (lf 1204363) (lf 130856782774366) (lf 1204363) (lf 1204363)) (lf 101167217918100) (lf 1974445) (lf 954865381221597242)) (node (lf 3288473613) (lf 14161584323) (lf 3260685) (lf 8855491115348650704982)) (node (lf 6862900449933387776138) (lf 6107603027) (lf 3424613) (lf 9932832788)) (node (lf 127005875364007) (lf 1843297) (lf 1008906378532012072) (lf 111061412429856))) (node (node (lf 13221601413) (lf 135801968320663) (lf 132507124957360) (lf 963886874261880896)) (node (lf 14161191059) (lf 125908377215173) (lf 3326231) (lf 1035953266674679908)) (node (lf 2214846491) (lf 14295908548) (lf 3187075) (lf 8191147084731138834454)) (node (lf 97318390243469) (lf 1603336999258325028) (lf 1080981565829988392) (lf 15570108458))) (node (node (lf 352267) (lf 66524279119913) (lf 8121147479) (lf 1080989262411497536)) (node (lf 12147925125) (lf 7047159881) (lf 3391797) (lf 101164197019656)) (node (lf 14966579351) (lf 66526963769431) (lf 116557561364544) (lf 87971265249306)) (node (lf 16040583343) (lf 1071984270166999206) (lf 963864884029161516) (lf 8781695110963702595632))) (node (node (lf 647215) (lf 860289795624386718) (lf 991297) (lf 109959619477576)) (node (lf 12416376981) (lf 8634058124478159274122) (lf 3260743) (lf 9395961868)) (node (lf 55528357437477) (lf 120410617757850) (lf 837755296893321244) (lf 10335485978)) (node (lf 12282405043) (lf 57731139051561) (lf 918833288083767348) (lf 130854635290686)))) (node (node (node (lf 1597603) (lf 1499191) (lf 1957999) (lf 102263037624378)) (node (lf 9731940489) (lf 1613893) (lf 3293455) (lf 8855446081551400173658)) (node (lf 8043618172539877081226) (lf 14295916739) (lf 3457387) (lf 6493947550754970746902)) (node (lf 1035927981531652230) (lf 15101313184) (lf 102258876825640) (lf 130852622024736))) (node (node (lf 1122439) (lf 9076626847213796245654) (lf 811059) (lf 116556688949312)) (node (lf 7748434236364146507923) (lf 8412634141899923931268) (lf 3490077) (lf 125352782266468)) (node (lf 4228112411) (lf 1761367) (lf 819740903416971292) (lf 8191183113528157863958)) (node (lf 3288719399) (lf 128108474179749) (lf 125352379449384) (lf 828759094365454384))) (node (node (lf 1663115) (lf 1414164371814629402) (lf 16577781975) (lf 126452293746752)) (node (lf 7822230220957683957892) (lf 15570903236) (lf 3424567) (lf 7010456379322219577356)) (node (lf 10625756950164884652048) (lf 66526426865737) (lf 9329115200) (lf 10335109146)) (node (lf 62126769446953) (lf 1908841) (lf 1080958476622889004) (lf 111063023042616))) (node (node (lf 1433745) (lf 105015575691422) (lf 3162371) (lf 963886876543598676)) (node (lf 10805747849) (lf 182524098150412) (lf 3490125) (lf 6493929535256949604372)) (node (lf 125906229436579) (lf 69825498701911) (lf 85770363207708) (lf 1044919782925336602)) (node (lf 12550856883) (lf 132506789404873) (lf 7822257256844736544822) (lf 13154058308))))) (node (node (node (node (node (lf 548875) (lf 122059347443786) (lf 548875) (lf 548875)) (lf 1387139475112869908) (lf 61030076604459) (lf 1008906378532094006)) (node (lf 1302663) (lf 35738356162593) (lf 3178761) (lf 116556689244244)) (node (lf 101165808402580) (lf 778319) (lf 3473755) (lf 87970862596116)) (node (lf 1026915284114751620) (lf 123710025162959) (lf 918833285130780712) (lf 7010591498306157215776))) (node (node (lf 4630683653) (lf 101717107957927) (lf 132507192058063) (lf 1026930672914726976)) (node (lf 11879587985) (lf 97926090784102505085681668) (lf 3277077) (lf 8855473106447699329120)) (node (lf 18143888187405) (lf 14698569923) (lf 3506547) (lf 8191075027137100775446)) (node (lf 57728185999369) (lf 15504007363) (lf 123151745286184) (lf 855780690384781354))) (node (node (lf 1188989885118226436) (lf 31339772813353) (lf 2023603) (lf 117656200593472)) (node (lf 10182981059645553156100) (lf 1468229559387750466) (lf 3293473) (lf 1080992561886003306)) (node (lf 10805829787) (lf 122060220809366) (lf 9329115176) (lf 10067050518)) (node (lf 7449468971) (lf 7449927719) (lf 128650914381864) (lf 111062486171696))) (node (node (lf 7526974222789667537028) (lf 35738356244535) (lf 69826438225983) (lf 8456699968)) (node (lf 10256777044239291965458) (lf 1663051) (lf 3547567) (lf 8560027917512914272268)) (node (lf 2886000675) (lf 1558295504352788506) (lf 9060728952) (lf 828746999737548826)) (node (lf 1080961229026328720) (lf 66528037642343) (lf 918833285130879028) (lf 8781650079365475319864)))) (node (node (node (node (lf 1204357) (lf 14898937944) (lf 1204357) (lf 1204357)) (lf 99517816152213) (lf 1925293) (lf 100064014368822)) (node (lf 1187857) (lf 5033730115) (lf 3178765) (lf 1008923972329013334)) (node (lf 50031738724379) (lf 16040845519) (lf 3514795) (lf 828743701202665492)) (node (lf 1368103) (lf 1008928926708908190) (lf 98964502642728) (lf 855771896036704288))) (node (node (lf 13221568645) (lf 100617327796375) (lf 1080995317645164718) (lf 1026932871938015296)) (node (lf 1812127763) (lf 125907571876035) (lf 3227927) (lf 1080987064327864416)) (node (lf 87971467575444) (lf 1531272257522515988) (lf 3449251) (lf 6789194535126662774806)) (node (lf 26941055131661) (lf 57731139018789) (lf 8053588008) (lf 12751192106))) (node (node (lf 1138699) (lf 66524279136297) (lf 135255098540210) (lf 1080987063388209216)) (node (lf 10537312389) (lf 5973286981) (lf 3260721) (lf 7010456377123196321800)) (node (lf 12819095707) (lf 48934106603593) (lf 100064887291958) (lf 999881586957287446)) (node (lf 16040468655) (lf 131407143526567) (lf 810742495222071340) (lf 130853695766576))) (node (node (lf 139275) (lf 69823216705591) (lf 1040449) (lf 8265105225299742343240)) (node (lf 7896026205551422750854) (lf 8043708269824413548682) (lf 3162439) (lf 828739303156154380)) (node (lf 12013854883) (lf 122060489244874) (lf 6863008536317934354460) (lf 107762474844186)) (node (lf 3691421747) (lf 62129454227497) (lf 1080962874132135988) (lf 12751405118)))) (node (node (node (node (lf 1335435) (lf 130857453863016) (lf 1335435) (lf 1335435)) (lf 828761849185206420) (lf 1876173) (lf 963872580610555962)) (node (lf 2214731785) (lf 15235326147) (lf 3162383) (lf 1080981566367072342)) (node (lf 8043492070650799079562) (lf 6107619411) (lf 3457381) (lf 127553281785876)) (node (lf 819750800901554310) (lf 53332690018337) (lf 1026920777309929512) (lf 10738139168))) (node (node (lf 11074183301) (lf 7010591510958326464662) (lf 974947) (lf 1026937269984591936)) (node (lf 10403111059) (lf 117111478853765) (lf 3162395) (lf 1035953267077333092)) (node (lf 2214846487) (lf 14295908500) (lf 3219847) (lf 8781442895090918227990)) (node (lf 11879686309) (lf 1603338648727093284) (lf 117655797940264) (lf 15972810794))) (node (node (lf 614411) (lf 66524816023593) (lf 8121147447) (lf 125352379449408)) (node (lf 14295408773) (lf 5973286921) (lf 3473717) (lf 6493929530858903093260)) (node (lf 14966841503) (lf 66526426882121) (lf 119856096297024) (lf 720660608680460314)) (node (lf 35737416605737) (lf 1108013067185963174) (lf 1026915279751872556) (lf 104465953177656))) (node (node (lf 9961593105864873607178) (lf 105015844192430) (lf 925793) (lf 112158642733132)) (node (lf 10805764233) (lf 1679437) (lf 3342663) (lf 122055186694156)) (node (lf 55528894308389) (lf 999919527894007962) (lf 837755301054070812) (lf 122056126218266)) (node (lf 12550840499) (lf 66528037642281) (lf 1053941276905127988) (lf 999903577189843006)))) (node (node (node (lf 7158066364012550996100) (lf 34638441930775) (lf 62129856929895) (lf 954865384040333370)) (node (lf 10805715085) (lf 42336097181763) (lf 3326223) (lf 1008926171352268890)) (node (lf 1286173) (lf 14295916691) (lf 3285391) (lf 7010456384819777716246)) (node (lf 26940786663433) (lf 1843360) (lf 109955995140136) (lf 999887084515426336))) (node (node (lf 1237127) (lf 9076653869361651826838) (lf 679987) (lf 1008923970718318656)) (node (lf 1220629) (lf 8412670170696942895236) (lf 3178785) (lf 1053968764695822438)) (node (lf 6375596059) (lf 6376071255) (lf 85771235622940) (lf 104463671476246)) (node (lf 4228259887) (lf 15369543845) (lf 125352782102568) (lf 104465416306736))) (node (node (lf 42334217805837) (lf 105015911276699) (lf 16577781943) (lf 128650914381888)) (node (lf 1237015) (lf 13490487432) (lf 3440955) (lf 693631314334793740)) (node (lf 10625756967207516225552) (lf 66526963769417) (lf 9060728896) (lf 84668301262874)) (node (lf 91880723694654925561987088) (lf 62129454243941) (lf 94566456688684) (lf 12348751928))) (node (node (lf 1695889) (lf 860289795624386718) (lf 3285391) (lf 981901275053113428)) (node (lf 12416360585) (lf 1695823) (lf 3391829) (lf 82473304375316)) (node (lf 125906229502117) (lf 69825364451415) (lf 85770363666460) (lf 10737762336)) (node (lf 12282388643) (lf 132506789388489) (lf 8264979114614571089974) (lf 122058944790596))))) (node (node (node (node (node (lf 548883) (lf 127556905664586) (lf 548883) (lf 548883)) (lf 1387137825643986964) (lf 1630363545429098570) (lf 1026920777310011446)) (node (lf 1433759) (lf 35737953509409) (lf 3211529) (lf 8855419057754612645974)) (node (lf 101165137297544) (lf 909391) (lf 3490139) (lf 9932455956)) (node (lf 1026919682161262724) (lf 123710025162911) (lf 1053941275965161512) (lf 101165807632416))) (node (node (lf 9463472261) (lf 105015777091751) (lf 132507192058031) (lf 109959216431168)) (node (lf 1204243) (lf 97926681115941660810297348) (lf 3326229) (lf 1035951068054077536)) (node (lf 1279039888305635340) (lf 14698569875) (lf 3252619) (lf 792716001010860054)) (node (lf 89464347826474012186542088) (lf 15504007331) (lf 125351036977192) (lf 11811553322))) (node (node (lf 13490004101) (lf 66524279136309) (lf 1859795) (lf 119854821228608)) (node (lf 10537312403) (lf 1468229559387799624) (lf 3309863) (lf 128651317149802)) (node (lf 12819112095) (lf 135254360342678) (lf 98965375156276) (lf 122055857782806)) (node (lf 7449600047) (lf 128108608643239) (lf 131949449314344) (lf 11811881008))) (node (node (lf 7527046280383705464964) (lf 69823350956091) (lf 1040505) (lf 7896161336625625464904)) (node (lf 12282159251) (lf 58829979623499) (lf 3178821) (lf 7231871351402665394188)) (node (lf 11208532131) (lf 122610245066955) (lf 9329164408) (lf 7453340374375221149722)) (node (lf 131953275027600) (lf 62129454243881) (lf 963869282075672628) (lf 8781695115361749106744)))) (node (node (node (node (lf 1335429) (lf 15570108504) (lf 1335429) (lf 1335429)) (lf 101716973625493) (lf 1974501) (lf 8855401025763917086774)) (node (lf 1140957193) (lf 614467) (lf 3195149) (lf 8855464093750886432854)) (node (lf 85231410240267290920763402) (lf 1728595) (lf 3375461) (lf 7453340371076686266388)) (node (lf 10847144912193109418018) (lf 1008928926440472734) (lf 100059853537320) (lf 8191210140623480274976))) (node (node (lf 10000375941) (lf 105015642742935) (lf 1076488969238724782) (lf 112158239719488)) (node (lf 10403094675) (lf 117111747322053) (lf 3277079) (lf 123153759010912)) (node (lf 87971467575436) (lf 1531270608053633044) (lf 3473785) (lf 7010555464011580047382)) (node (lf 1351104630041640972) (lf 1603338648727339076) (lf 8456241192) (lf 13556596778))) (node (node (lf 106507) (lf 35737953542185) (lf 8523817079) (lf 123153356161088)) (node (lf 12147990677) (lf 7047028805) (lf 3309873) (lf 693629115311538184)) (node (lf 14966579355) (lf 66526426882133) (lf 102263910039610) (lf 8781650060673777647638)) (node (lf 12819226791) (lf 1108016365787996386) (lf 918828887084367916) (lf 999895880608448560))) (node (node (lf 253969) (lf 96111964126363120197550110) (lf 991345) (lf 963880279473832008)) (node (lf 10805764245) (lf 8634004080183119200394) (lf 3211591) (lf 7453340366678639755276)) (node (lf 15235080355) (lf 122060489244826) (lf 819740898383806492) (lf 111061009776666)) (node (lf 3959857203) (lf 66527500738633) (lf 98964100087860) (lf 122058542137406)))) (node (node (node (lf 1335443) (lf 99517749035156) (lf 1876141) (lf 1008908577555349562)) (node (lf 3288473609) (lf 14161633475) (lf 3244303) (lf 1080981566769725526)) (node (lf 8043618172539944263818) (lf 14430150867) (lf 3506533) (lf 130851816718356)) (node (lf 1035923583015338118) (lf 1843422) (lf 100063611633704) (lf 122056528871456))) (node (node (lf 13221666949) (lf 9076653869361651925158) (lf 974899) (lf 1080980466318344256)) (node (lf 12013756563) (lf 125907571875973) (lf 3195163) (lf 1080989262948466788)) (node (lf 4228128799) (lf 117112082825364) (lf 3416479) (lf 7010591492808599076886)) (node (lf 1433647) (lf 128108474425509) (lf 1035953265466703912) (lf 130849266401322))) (node (node (lf 1155211) (lf 12416639157) (lf 8523800663) (lf 125352782102592)) (node (lf 14295670933) (lf 7047028745) (lf 3506485) (lf 7231799293808627335180)) (node (lf 1318945) (lf 53332287332425) (lf 131948912050187) (lf 8191075029336124031002)) (node (lf 62125695672361) (lf 1108016365787996326) (lf 94566053576748) (lf 855785090176237624))) (node (node (lf 1187979) (lf 105015844192414) (lf 925761) (lf 8265105231896812109908)) (node (lf 12416458903) (lf 42336231399437) (lf 3162443) (lf 127552744914956)) (node (lf 55528894341157) (lf 1826911) (lf 1026906483658850332) (lf 127553684439066)) (node (lf 12148170915) (lf 66527500509225) (lf 1080962874669400116) (lf 1071961172301512766)))) (node (node (node (lf 872488965) (lf 30239992635415) (lf 69826572574827) (lf 8855401027962940342330)) (node (lf 11879456909) (lf 55530505183301) (lf 3178773) (lf 1080983765792981082)) (node (lf 18143888236565) (lf 14698602707) (lf 3482023) (lf 84672461881366)) (node (lf 57728185999399) (lf 6913040483) (lf 112155286831144) (lf 11006574628))) (node (node (lf 1368199) (lf 9076653868811560468630) (lf 1666396739890462770) (lf 1026938369496236096)) (node (lf 46732801187861) (lf 8412670172895966150788) (lf 3211553) (lf 1080990362460094566)) (node (lf 4228112407) (lf 5973401623) (lf 98965375057960) (lf 8191210135125922136086)) (node (lf 7449485359) (lf 1892455) (lf 1080990361923141672) (lf 855780692129726512))) (node (node (lf 80999653353768227677749252) (lf 12752216242) (lf 16577650871) (lf 128651317035072)) (node (lf 1252030385236402194) (lf 127556839309448) (lf 3506491) (lf 87970325725196)) (node (lf 15100813469) (lf 52232909840411) (lf 9329164352) (lf 96767358402586)) (node (lf 91882494649641645491191824) (lf 66527500755045) (lf 819754092523339828) (lf 122058139484216))) (node (node (lf 1302667) (lf 35738356228145) (lf 3318163) (lf 8855446078252865290324)) (node (lf 12416458889) (lf 647243) (lf 3490133) (lf 7010456383720266088468)) (node (lf 125906229436549) (lf 69825364451359) (lf 94566053412904) (lf 96767761055776)) (node (lf 12282388627) (lf 131957033582820) (lf 837769594302578742) (lf 127556503011396))))) (node (node (node (node (node (lf 9518817198302440800260) (lf 130855440597066) (lf 9518817198302440800260) (lf 9518817198302440800260)) (lf 1387139475112755220) (lf 1974507) (lf 1080963973643763766)) (node (lf 1695919) (lf 1597507) (lf 3227913) (lf 981902374564741206)) (node (lf 101165808386184) (lf 7449862223) (lf 3277151) (lf 96766955749396)) (node (lf 8412526040113556504708) (lf 122610245099727) (lf 1080962874132037672) (lf 828750298272432160))) (node (node (lf 10000343173) (lf 135802102669479) (lf 1080995317913796814) (lf 109959619084352)) (node (lf 1543675923) (lf 112713432342723) (lf 3162391) (lf 8855491120846208843872)) (node (lf 1279039888305586188) (lf 48933972254741) (lf 3375481) (lf 10066673686)) (node (lf 58827831877675) (lf 1876069) (lf 128649974513704) (lf 96762929217578))) (node (node (lf 13490069641) (lf 35737953558569) (lf 1859763) (lf 119855223881792)) (node (lf 12147925139) (lf 1468229559387799618) (lf 3408169) (lf 131949852033136)) (node (lf 14966595743) (lf 135254830145686) (lf 98965375615028) (lf 127553416003606)) (node (lf 11879702695) (lf 131407277777063) (lf 131949851967528) (lf 122057602613296))) (node (node (lf 7527046286980976582794) (lf 69823350956087) (lf 1040497) (lf 8265096218100487585864)) (node (lf 12282224791) (lf 99740291179273090748661770) (lf 3293509) (lf 7010591487311040937996)) (node (lf 12013838499) (lf 122610245066907) (lf 85769960357916) (lf 104463939911706)) (node (lf 131953275011216) (lf 66527500754985) (lf 1026919677798383668) (lf 107764890763326)))) (node (node (node (node (lf 1597573) (lf 15972810840) (lf 1597573) (lf 1597573)) (lf 101167217918116) (lf 1974477) (lf 1026920778652483638)) (node (lf 2214731789) (lf 13624713411) (lf 3244301) (lf 8855473100950141190230)) (node (lf 120407060603027) (lf 5839167571) (lf 3391845) (lf 104463537258516)) (node (lf 127005875298467) (lf 1004422578034032798) (lf 963870381587218472) (lf 107762877497376))) (node (node (lf 11074117765) (lf 135802505322663) (lf 62129856913457) (lf 112158642372672)) (node (lf 12013707411) (lf 125907840344261) (lf 3293463) (lf 8855473108646722584676)) (node (lf 87971467526284) (lf 117112149942421) (lf 3539321) (lf 96767089967126)) (node (lf 1351106279510409228) (lf 1603338648727339044) (lf 112158239719464) (lf 720938))) (node (node (lf 221195) (lf 66524816023605) (lf 8121147495) (lf 123153758814272)) (node (lf 14295474325) (lf 4899512329) (lf 3375413) (lf 90169080578056)) (node (lf 12819095703) (lf 53332287348809) (lf 102263910547514) (lf 7010483408616565243930)) (node (lf 16040452263) (lf 9076870068535266394278) (lf 954857684640202796) (lf 1071953475720118320))) (node (node (lf 385055) (lf 96114251527134608588390430) (lf 991329) (lf 1008916275747618888)) (node (lf 10134659209) (lf 8634058124478226456714) (lf 3227975) (lf 111060070252556)) (node (lf 1351717) (lf 122060489179290) (lf 819740902544556060) (lf 909811793030365210)) (node (lf 3959873587) (lf 66527500738601) (lf 98964502741044) (lf 127556100358206)))) (node (node (node (lf 1597587) (lf 101167217803412) (lf 1679533) (lf 102262634971194)) (node (lf 3288604689) (lf 1017928978064244931) (lf 3260687) (lf 117656200872022)) (node (lf 8043618171440365453450) (lf 14698586323) (lf 3539301) (lf 5903651740395191353366)) (node (lf 1035927981061849222) (lf 15101313184) (lf 100064014286888) (lf 127554087092256))) (node (node (lf 13221798021) (lf 9076653869361651925142) (lf 811091) (lf 116556286296128)) (node (lf 14161240211) (lf 7822338331541218279556) (lf 3440925) (lf 1080989263351119972)) (node (lf 2080595991) (lf 14295793812) (lf 3383707) (lf 101165136543766)) (node (lf 3288719403) (lf 125909316706469) (lf 1080989262411497512) (lf 101166881374256))) (node (node (lf 1269899) (lf 34638576050203) (lf 7986798647) (lf 126451891093568)) (node (lf 117110136348821) (lf 128106595131529) (lf 3522869) (lf 82472767504396)) (node (lf 10625612834976808796176) (lf 66526963769429) (lf 9060679744) (lf 855768595756826650)) (node (lf 62126769446957) (lf 1108016365720846502) (lf 94566456229932) (lf 107764488110136))) (node (node (lf 1302673) (lf 105015844126878) (lf 794689) (lf 8855401042256591503444)) (node (lf 12416376969) (lf 1495237412451287052) (lf 3195211) (lf 130851279847436)) (node (lf 99517413499043) (lf 69825498701915) (lf 85769960554524) (lf 130852219371546)) (node (lf 12148170899) (lf 128108608659657) (lf 98964503199796) (lf 8781650082664010203198)))) (node (node (node (lf 1409359877) (lf 34638307581975) (lf 69826572574823) (lf 963880277192015936)) (node (lf 10805715081) (lf 55531042054213) (lf 3195157) (lf 119855224127578)) (node (lf 18143888236557) (lf 14430134467) (lf 3359091) (lf 7010483406417541988374)) (node (lf 31339370061833) (lf 7181475939) (lf 116553870213160) (lf 101166210285606))) (node (node (lf 1122313) (lf 1515577) (lf 2023651) (lf 1080981565829988416)) (node (lf 10182836931262867980292) (lf 1468220762757857346) (lf 3244321) (lf 126452293894246)) (node (lf 6375596055) (lf 6376054807) (lf 100064886702120) (lf 107762206408726)) (node (lf 3154468903) (lf 7449944167) (lf 126451891093544) (lf 8191210149419573297200))) (node (node (lf 81000833945388945089052676) (lf 12550815898) (lf 66527500640313) (lf 131949449314368)) (node (lf 1252047977422446610) (lf 15570903176) (lf 3309887) (lf 6125057699778824273932)) (node (lf 15100813457) (lf 1558297154224275530) (lf 1008923970718318603) (lf 7010591495007622332442)) (node (lf 97318457409680) (lf 57731273498697) (lf 819754096281436212) (lf 127555697705016))) (node (node (lf 1433739) (lf 35738356228129) (lf 3350935) (lf 1008922872817385556)) (node (lf 828750302433935496) (lf 6375989323) (lf 3539285) (lf 84672327663636)) (node (lf 810742502000967812) (lf 105785658228184424395685918) (lf 819754091852234792) (lf 792721501253402656)) (node (lf 1482805) (lf 128108541542600) (lf 954863182198341686) (lf 130855037943876))))))
set_option maxRecDepth 524288 in
private def p13084 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4600880418ab211ac2b2401180fa0044075870b008211c42a9404180fa004407580f1109604b42a6807f00aa015c13880410a721524085854b04ca1bf436c81230e9e03d43af82530a7d0106020804b04c609ac2ae404b81b614ec085845303de016402a804b00ae1bb412c86fd0eae1b6426d84dd0042048c26c850508e21d3c110855101e606fc18883590d960d842ae808d00860bfc1be882c808314ec02b810b04f61d6c3b480f301ea0704134805900aa012c02b86eb0e021dbc36d86cd04960084046804109060bf4249427b80aa015c380875302461b6a078c07d00fe09ec078454f82c6001a078c0ed01e204b42a784710a91153e2a7853b88e214ea2a7c6e70a9d1c2e02c8057063a0dc2096c12d0ac311c42a7c4650ab904b6096815d0ab211dc2b0412d80aa015c096454d8a9a11ac2a746e780aa09243b1870b0dce047c3c1476380ae1d7c385c26304ce153a375c70b0ec60484375488d838e222e0b2819491130f0c1624887815601ca0a2c0a3028a022243bc14510ed221621888839102220c233846b0cbd220e36384750cc52206236846508e2198206bc31501ad0b9e1cf83b084e7100c173425b84b609ca43fc037003521f61d1887b88b6112a43cc305077e0b02266c149016603aa0f3c133099a03820f0c1e700f2078243bc1c904f50db618e836c90eb02b40884873862e0cc2438c4d7040121be1c0839490db0c5c199486b83e6097a21bc4fb0a1e0eb421b832890d3117411b486785620cda425c315066520fe0f882128ecb1174074823681af035c199470d801605fa246c157091a0172106c20d00660612288c021011e1c3428884a709151c36091805c84db06ec141826c8ddb1d9438681210dd9205601280628b23052405981108ad70d9c30f453784360372049c283026a024a27bc13d09ed14c6188835e8a5707c41074525873a0ec2291c2570272043228fc1c91095147614482be891b123425e451b84760aea15cc05d017e1284247429380320ae211dc2930522112a119c233088608ea1a1c0d10685146617f883e8a27164440a45118266219a285c0390ad50436027810c80bb013402e42e780a60b9a02fc04d00bd136629584d889eb14ac28844a18a4a1282249c5310925001e298800689c714c427a44d789c6135a264c4e309911416285850489fb142c27e44f98a1613e225cc50b0971141e28e851889d3147428944798a6e11e2270c4e109d1130628d8506890f146c260443d8a4610f223cc51f0879001e23c80068127024c243483d84ae04e40e0826c85d702ac41e419380b20baa034c05500d1019602a8064807b00f40c942ed80b20bb20cbc03d032d065601e8194833300f40cc40eb807603aa031c05500c5019e02a8066809300e4024461f80ae187a089c0570225044602b8110822f015c08b434780520d1a243c487008114260d485089077025441d484d909a055a428c139043e2142284c1ff02fd137e28484de896714c42594867814e0372432c0170579218e0b281828ae300e401480488ad70fe402445338ad6099c2b844a38a36128a27bc21f01b9125e29984f685df0164177407380e6125c06f4861845a09ea178c05905e1217e01e81c70111217603d808703bd216e03b808503bd2166131815690af02ac06f482981be14d634482c48927124c039449989320c1403945218a6a148421e415988ee0562041c085010620a242ac46304dd20d6039883502b513ce27084f2890f121c0ab44ad82ca12b235bc4650d6d214e0b2817e90a302ac06e4849807a2122427c1c703bd213625584be909702740d881de9093071c414484782ba0e6a27dc53509f51b0e23686c283db07b4100484588e21b12421c30b0715018604c8060904b20942ed418d82c60f0c0c64487897e1494243483b833620ea31dc65b08ca1972246c5330919126e21e863b0a19018602a802500c111fe279807308fe126a24ac49500e5210603982c1092a13be29284ee907f0a3419f82c688f702ac23d44cd892e01ca23dc47b00e512ae29284aa892f12ac292849488f711ec24b447d88fa1332253c531094d20b6039882d090512b60e6803d044a064a23dc47b095a037241ec13701b920ee00f8040896b14cc25a44eb8a6213aa41cc051036e0a1404b883782ae01cc41ac82d0975045602b81149067051413b483182ae02fc25e849f8a66127a417c255030118ee29b851e898b016431d418988fa13120c0c181001a062208cc05701660462416c531092520ae01e81cd105305940c9482780ee01e413b482588e2175a13ac057023109ce13a808504e505b6156833082d705ac0b6844a904703a411c44d18a6a1342410c1f1042105a60b4801a903f033c199450183e603541084481890214041af481d8a6e140240dc34b10330c3c194481781be1a26278867d8a3612b233bc1f3041d05a60b38169089518ee18482f0868f00e405080488687031c0bb801a82fb0d1c220834282f305f40bc801a8a1f14d42874621889211040a4814b046d0d8e17283628c3f02dc0894601888a11041e983cd039e064a18dc31b0cfa0d34344431b86a20d5c33b431986320c6c00d458782f6161a2c8c59106a20d4c31045918c3e0d6c31d458f8c020924129859106a2163a300c817049618041a88602902f16841a885a2902b1904326834f0c49) (ReplayFast.packedGroup 6 0xfae1f083eb0d79132e24384ca837706ec41a471b826a1c6a00ec01d008521a60a6811090cb00a4411c185082a05fa0ccc1cf03311ee605e81c0830f00dc0c3478783ea006c0638210869f09540f887b9069d1e0606a83348bc300dc3c3434f84aa1e02121c34f0bc2090c126860a8bc317bc12385e08287050c08844d98606136240ac2fd051a0afa0f4c1e908f11fce22d83d3088e08f23eac36103091ef609980de89bb013c26e4169805205a2325c1fb0c951e2e22084430171019604c80648bfb17f43de82850f151f36223843f046d1a6e188832c87a7116c1e9468783fa09d21bdc37b0d0e1a6a3dfc45d01d20d122c0c45d0b0117c623285888b5f17c412685ae8ec71d8c2f147b982ca18423cdc1f110f91e1e02c87868f1b07cc108470d802a1c323c3c28f0035037e05380de83270a540c9437d80ee0df23c0c0e90c2221a4350c1cd0329165e12982490b2d19ee3cd87f305061f32198c33110ca19ea2f9c45b03f6112a2c5c58b0d4116ce2d9824d0c81170e2e185f28e0309442d0464b88ba192a0fac1f503ee006a0fdc1fb0e011dfe1cd84688e0307f400d46ab84ce09ac2cc46a5839e0652350c61704d61822343c3790d0d16262c488890b920934331468b88ba0c840fe844a81cf039c080461188ba208a2fcc3570bf117fe3ea87b905061e1a2fec27d04fe1dfa2fac5f504fa0a143c645f58f7e09fc3c045df8c2209ac2ff458b84ce09942fe40af815e02c42254589912617da1a7c58b0d4216b2120c34f0482177c2f682470b110d562f685f503b216221a7c34f06a9177631383530c850b6e07c82da86c717741b1468582ea05cc2be467f8a52118233cc3f905b119a60f586688ceb0fbc2d445db8baa11ac2ed46258ce2138623586248757211c234437d80f60e3a198c311062619e20cdc45303350a8e448801a84b30a6419840cf8532033a122c4e10545066e0f5824508f209641be852704020eac23040938336024a27dc50f09f603c433a832a8bbb177417346658e021542240c4810a1915fe332857f0d5519d605d816f04290dde1bb83790d0906b60d6866f8992145a334c17505fd1016184838887530ea42024667865a1c041b745dd903a14322cac7010765160618f844a844b089412e457f88361a921d0c31106c50d6e1d0887a86ab0d54124824b0b010d562bf82530bb909062ca824110290d3e1278251048a16321a5c34b06aa0d6c1a7434b8cce19a41a546678cea19fc1a986668cd30d341ac866a869719bc1a5868a869f19e41a78668912717bc129858a8fdb1fb41c987888b2b1654126860886630c34198465b862a0cc2067c0cf066d170e2e1865a9123116c1d2844a86f70dec1bb868a911f0e542344889849e09442d6420384060b9a443c221040d14de22d853690e307e41304865861e1a1a373c6e70f05218635c846b0ca510de150843685ef048417b457b8c9215ea429c4710c5d115e0f5845708f1080e1018206909b116c11c484585ee0ca41d8483780b60bda416c4d704091e0e3c1864988e2192240cc5150a2e135c27e88190409206e0b985ac903310ec196445188a2190a40ac2430b551e0e2bd846b0aed1dbe316846b0ce51da612782510b4d1d8e128859c8b07094c2c1475f8542206234fc4590799191e16c802b05bd1916323846b08ca1912323c64708e21a7a37ec75f08d61bf23afc63908e21a0a31dc63b08d62112234c46908ef11bc23884650c9d11a6234846b08ee1ab2234c66308d219323adc75b0dd711c4375475b8bee11ac2f6475781da05f23a9c0e902f91c0627e85148d470c8400d46a1849a09042cb4665883a1084351435b86a20d6c332464b8642112a324c4650af1170e126824f0b85187630e846b08ee1a8230ec65508d2192223ac2650c3911ce239847508ee1c02239c47308d2119c32544738cc211cc327470b853e206a361c6c308ce119436046c38d861b12380c6ab08d6192a37ec4650c6d19b6232865486ab0d541ab83490cd91bb62f686eb88ca17ba060c02301811b9e0ae83968db70c144444145839205120c6c1c3031914fe0a6853e89a7053c26946d983e609721b3c14d06cd1b360668360875f00941d7456b829a15aa365c1650079030619380c0832f05940cb4565889208e22aec02910a50b0e14482c286170c2c0a9838a8aa700cc06c455185420b9a2a6c45b07420f321b3c0b706cd10a6055811f011e10a22a5c099102914de225823b074a006a214c13304fe213429b41e583be10440f24427884e021c2144549838e0652031c12900c514fe1b481128a7704cc04b8072891b023c246453981760412297c1750a0f081c10183b28a0b04cc0ad400189e213bc33e84950002037a1eac445087e0d121e8c3d5087e0f42167c2cf0fad140e00182c689bb04dc44344db82ea0eca136c13504d9136614482cb057d134e0e68860885b01ec03c842c887b04d413f883686cf0d9c13a416b82d600f21d7c09900910ea6283850286fb133c26b84790a5e0ea4230436f873e0eb21b0c25510410ca627c8514856b0aac15a801a8017002c4324031806201a217fc39f075e21c428b427b85320cd2134c6d705ea1cfa12cc43d09fa0ca2110c3af040713a426941c183d6080a0dfc45906890206040807d00b2015c385838d06dd04b60b880f1873e0eba025c2e506bd)) (q (ReplayFast.packedGroup 6 0x1c2439b8785000e07fc10b80110dd2007601b87da802304cc05380210246023c05f8831094212fc0ac40078022001c0814011803a08440fb80070f0a085c410878d025e0ebc00882c90fa620ac28f80eb029e1e7c3db833904e206e404b81d104b61ea43f0876100a21b6c182813108fd00460038785026a08440fb8217003a112422188210f1a00440b48447003e0ebc09582c9007204640a484cd06720d041c08369070e02043ec8297036a014c40a82fd054e13bc01284950362025c3db401d820e001e003801c803f1e34384807900ee027404d80990f6e1e14368801f0076046c41082110892110c0b5879f012609c43e9403b81361e1438480990da2007c04e87b701161e340ff803b0e6e16443b080a9023a04c405f883109460a0c24487d31076134c3cf403b8136026406d80fe806f029c0ff802f00aa00dc01c8061075e152c0bb82c905e61e1c14382a70fae008c0608327048a129201bc0db0a71001e0ff87090236208410b821101e61cdc05387db000e1ba42bc8021035202fc24e84a1094e123c02e806d067a037a003c7db01e61cdc053809f0ae20b240fb81670052046c0ff803900aa04a400d8761050e1ea400387d70bc21f6419e88150d1217a2003c04f0046030424e84b3000e017c0b1879e803b1b4401b8709003e08440fb821702ce208408d81ff0076010c266812906721ba43ed82d3003a120c24284eb093e030c3eb85e1102a1f6201bc7090da2007c10b882102361e340ff8737014e00dc05f8761093a128c25384b30912017c3cf885110761f4c43b87b680bf20ac3e985230f5100de38481ff003e046c05380bf09461224250848f093a084410b882102521ba4026808d003a017402f81a90a3600dc3db87d710920a6c3d4854f0f3d010e410878d002200ec38487610152013c00f821103ee085c0b3811b03fe02fc24e80430116023404a86e90f6e00bc0d8884f00361e7c3d482870a9d010e38481ff003e046c3b080a9017e128c244804305a61f6a01bc167006e060c1dc82d50fbd15e6108821703fe15e438486e902ce00a408d8183081a146c0f087b68af31cdc079812e8a37029c0488021017e1284247805d03561ea220fc44b042202c42c5432f83e22084225832f0a35106e20f841a8adf110c22383ce8adb027c2b8456388d611c42b14533802e003c06c43f587de0fd431144cb88ba0d14220c615039a1102135c60b08ca1822132c2630a65076e09a809703b6132c0ad426384c615e4135856c84c70994131856e8b071df4217879881a7093c2c140c98192034c00d43eb81ca0faa2b2c1410ac9177e18185de85d30ba4325410588b2041235ec02910c50076046801c8d7707244194119829204620b4c03902d1018e04d8062829b0da40a645e9826e215a2b2c1c510a913161b484c4888311042b245c381aa212a19ac0d305660cd22c2c5c30ed2161412985e8883f107c35e84210d81107e20e841f0d75106e35f86c708361b12391c2550f0e0344410470d8c7202f42bc45538e1a154a380c8210a56034443145c782a20e32180c4650b8d06661e3819884e70c0413946ef806a146a033c09b00cd030e19380c28ccf0a8433342a383e21e6c15146cf815a044a08fc7910eda047c37746ad82e60fbc443469d83ea112a1bdc37b0d591a6615083ac842707c412a80d104251a1e0f882550ec900ce0748405031e1844019831f0689184612a852a806709540198610820b0e8c1e64033806600a408246118036031c3ea440583e2095430843778d320ddc34e414d829a1012318c1f90d0d18562208449046d13661568336887f0d343af4235888e10fc11a428b812e1362139c28b04e5180e0f982148bff01e401e435786a20d5c31845f987720ffa26cc1bd0929130619e800086ff0e4c1bf40e381c61a2440a42bf86ce08a2000c001057d0dfe19d84d906fe130427845df867e0b12075c14f01d516d614682c0814300e405080888b1708ec43f442b80f201ec2154309861216d21c5c36905dd099e2c585df04ca0e2c13385f88bbf177c1ab860304d618522fec6390c9e0d5c33141178296045a2f6c6370aee02f42f645fb8bfa17fa248c133067a0382245c0370579121e01a80d8800b01cc0008005057d052e12f814b04b90e2e13282670bf502061c58081011110a605a8110821b02ac247848b092212ac259848705d6216408642d18eea1fbc3ef87470f2e10a437a42cd8d9e0b4416687f88d9f1ff4165880c8057028401580488ac3158402046b584aa20fa195c30f069a0caa1d4c2e507520d7a358c443088e0f32357c1e50861146609b80ab067e205c28c466f80ae21aa325c01706460dae1b8886906d516fe236863e8b7b0a841b7459b835e19bc1d843ed8b360fb42d245b388ca190a194c5b3049e1c0217cc2f906520eca24dc49b075916de09e80de87af11ac34b422987ae16dc114844a8b6f07340b545b5852a0d941784537815e006a240c2d30d9d0a4e006829288eb192c00d43eb83f614da09dc137026204ec391420d82ca0832032c3150f7d0096012806486270c441cf82a1075a0b94240404b8626012a116c165045a073401e43e5867a1ef21f1c63f08ea1a521edc3e307ca16e42e283db0b7d0f8e1f585bd0b6e0f8c2da45bd87ba0fa42de43eb87ce0fbc1f986ae87cb0fac35a83e50d61) (q (ReplayFast.packedGroup 6 0x7407e80f901ca08da00ec16500720b5c04a85610016065c352854908620f6c15a80a500520aac0fd83b70d420654043868b05620abc07580850432026402382c9017e0154030803b003a00840368093871e0e62010c79300421c4200ec583003a02c41468093016502c6403842f0f85018602a8871014a1a2c1ed840904320b2407d80c7018a154c05881630a9604bc06e838d095212d4030801d067a038c08f80c280c30f6c0ac806d00c202e43ed40bf815a02fa061c76d0fd2148c3d6400b8776002a05cc1a10b8a16a41278586816b159c1268576814716bc316409181460372005c03900520b5c2b0800b00e60f2c22d8165030a1f541058255083d01ce22d81650a9a0f340c283a30e45002e0b2803900161784039400b905600a408688630122059401e81cf0132002a039c2d702ca00f40e786b1021a04540148185013200e430081bf077a158405a801b050e01ca05ac09905ae031c05a80b880e7212441581650052061416b8863012200f40e78431010e021404c80950ac20b2401c801b055201cc07d80cd022204bc1b5838d0186160c05980df0f8e1f0c28c875c81bf04a40834073909220ac0b282d7007a073c21881b5010e021404c8095059202d4097838d06e6030c2c180b300e61c1c217871480e7037c053812900e5030e061806d0cf620043b8835d06ed045601480fd01f20462005c029030a0b5c35880850072180406380b9022a105c0054115903e21b408a410d82ca0b5c01c803d039e15841db82b5079a026407280c7029d039616b80b50f15026616b80950ac20594014803901e608b407780f701320394424803d032e18040428087039e10c4358826102320edc15880eb021a1a7c2fd812f071a01b41b98583023a117c13f85f50fda0dea097c39906e20e3a08ec5830fa60a0c3db411982ca08440c2410d876e0ac4204869f021a046432f84670cc504661f984650cc104362d5858d0b52167c2d385a10b5a0d34355841d0fe903963ea80e50569041e3f587890fa6117c14281a10b5501762f485b70ecd00860aa80550fd61d0c3b880a7023a008437881190f8a0a0c04b8157097a12d429187ae804304740b2808f0042041c086805d050606a442787c4816b0b2404a812f01321bec388833d029200a40b28039016a212401e882b0c021c1438381b5039e1c3c0df805108621c5409e8305085e0014306809704361c0c07e8708816b1f541db80b4829305940cb86a10d4a08643878715027a0efc182853501c104be0b28029025e05220b1c7270e921d0439b84030b0905661f1868f0d2a1a4421087f0829f0594014814987760612097c12f0292026404a8165005200e40bd87d5109200f40cb8601039e06fc21886b1042203f439087930b060cf434685b107de1a4a0a4c3bb0d79050e2e2857d03ae16aa097c09902ca0554097855d008e026c4278139807a073c442412f805202fc04c809505920594424803d1056065c0da81cf077a10c420580df027204bc39d80a700e504e63a487b3101e029c028833d0a760c0c17e8811100e0a3c262412f850604d404b81a9085e077423e85550931037e39787c50f960f9419e80de82530a0c061842f0e92203c19e809e8187194433a865e80e71cec3dd87f10f561fac0998097060a014419e807281671c9c397873b0e9221e40288135060a13bc14540998ac20594014803901ee02ca04ac165005200e404a80c30e8e03dc04c877500ae02ce05982b5030a2084108803d032e02a60e786b0813300a40798797045a1fbc09a80f70fbe09fc3898165023a041c37a8099015212cc25d8157012e1f2408cc1b1109d02a608e80a90a461ec2083c11d0152023c01088310a121232075c28f055e102417640c3812a0b240b280c3007a20ac0cb81cf077a1c4c40687ef10260cf42db80df860a14d2061c095005202fe0b283bb0fa902d61558057056a02dc2f940a3867a14d204dc255020502560b2802901f2028c05a80db012a07f405680fb018e031405f81850d420abc2a582d0812b00e40b285e1016a028c10c809b059200a4061809500ae01fc44583bd100a0bf406f84f10cfa1244175877881bf0b142da833d1011030e051802901f600e40b280b501b603e422d822f032a01fc04282b50036218c0c282a7012203342a5887505a102fe05880c706b6061205ac0ef0e8d028e04d81650072212401e882b032e03bc30081cf037e1d1c21887ef0f92027c19e880c813f0a0c04ec5bf0c81026e07c8796812b162c15a820b0309024e19e80e28123059401486d9082a0612046c39b028e0e52040c2db073501b618d86a90d260d243404061867e1f1a02fc28303b5015602a8137026604f43a7405580aa04c409c871e80ab1c6c38b4037824200da029c6410a260d2416b83370c6d010e2bf86a680770c9405c403784ca098c2b940278bfe012200fc039004e14da00ec80f085e1f12008c021012206ac05481210571001e00387090e6e004400e82168023085c38486e90042004439b80a7000e1e340ff801f035208440fb81430ec2048401b87b701220ae201bc1b3003f1c240088737014e1e3400f87b70146213c3d4879f0d761f4c10f84f7095e06240ef81cb031a1f8200fc6e90e120044003878d03fe1ea400f81210ec2050c05a8210803f06ac048870900421cdc05382b88023) (ReplayFast.packedGroup 6 0x152c408880f0f321ffc37b844b067a04cc144808f05ea000440382fb06ca064a01ec02101f603e400380db02ca15240cb81950d421a9410c84cb003b1fc440787990f961f8413f833d0922025c19486410956179425f80d500a5004600b802101f603e400380db001605940148039003a015401e82190022065435086a50882132c3f8880f0f321f2c3f0827f067a124404b86410c5212ac0b684bf00a70d5c2824011859205941fb83c7030a203c3cc87cb0ffe004419e8133012e0a2440382fd000100f600b802101f6001c06d802902ca00e40cc803d1056065c03f8085010e0f241fb83f9078a02e40c2820b017e0e3c3fb80530fc5015e318825d04e9015600b8047111a071c1fc81b303c500ee02b8621017e1b3a00ec02102ca00a400b803b07ee061410580cd018e218c1e283c901f2001c00582c900720ef40b2840b003a015c05f81170225007600e8055026e01f202ac7710eb21dac19e830508960b1418484ed00aa1db203ec0ab060a20a419e87f90f5e112c1448309058220042768055892e09ca00ec80b0ff61dcc00e833d058602ac40b403b802e00a401d83fb0822218a01dc02101f6065c00380db002e05940ca84cb0882021c042807f04321a842a480f900160b2401483fd00fa00ec1cc838f06d221c402a804301261dc43b58751067a0c1414480970001024e02782eb096212ac279830501060a2c3c94083860a0cf428e828b0f1d010e3e287a50efa1d743dd87b7067a095c13f86128077102420d838d00861f1c40587950fba0a1401d407d81f6036c3e680f904320b2401c8297003602940568055025e0e3402c80e31005010e20d846d008501b603e866f04ed018616187fe807f11741a283d508920172010c00b05b20594010819700521f541fd8882804300fc0b2802110ca018409c803f02ca2194256800701b6008a031c1d303b21762030c2551091017e1448036804300a40b283f70faa008202ec58108e9008601f816500520fdc0c2820903fe0f141fc83c9095a03f400380db001600e4424803d01061b6403f80b9017e017c010833d00ba12a424f8061014e03043e0878f013e1f9a030c7070e1e027c381405d80ba17a437f405f80c209d2010c03f095a059401e8029000e036c07e8079004100fe014803f008e142c4414059867a0cfc405405384360a04303846d0c1100fe0b28865042207c4054803c806f0c14420402388b60142003c007002f002c16c400782ca001c0cb8195010a021c00b83910046014c221845d071a00fc1fd8115006e1d1201fc165000e06540438017010a065c029845d044e008c35286a10a920e441c6872f0e7600fc13e873680a705940148007032e1a84011882300a307c412a8236807f1d0c1fe84090076106c320866306f21d3201dc3510139008e00b839102ca001c0cb802901de1f541fd8472802f05940038195010e021403f8197005200e402887d5076a0fec00b80f3046208ac07480bf071e0e642394017800e065c014816500a21f541fd8195036a0864350854907b205bc0c5803f002e0554081809b047e05fc0d4872f00461cec04b813500be056c0d284c3098e137c268826d04de07b4232835480470a0c39d4017800e05943508549002e008c397873704fa1cea00bc00702ca1a8401180170e75008e07e8720802f001c0cb8165032a132c02881030d4a00a43ea8409074e021c10c800b05921d243a1873f0e4e1bec144832700460a9427384e509be138c2b2883d0e8a1c7401d82730e820534262815d002e14fa01dc2f300c60e2c01d405182ca001c35286a10a9203e407780fb0e42014c3a4872f0e4e1cec182809700a204d40dd405380a609fc141872a80a71cd4142872c806f1d0c1c98720800f059401480470a160fdc00387d501f20e6c239401180b201b43914007816200a41fb8165030a0f1c1e283c9001600e401e882b00fe021404380b9000e03e41058053017e024c05b4007807200a40b2800b07ee061401e807f006e02c405c8085078e20ac4248011000e0454029c73b02821c843a487430e7e0c1c231837e800f1b641048103012a057439d80070e5e1d0c13e8052812b10a439d87490e861c7439f87270df6118c19382570c35004601c802902ca002c1fb8185007a01fc008803786321e02008c03900520594058803d00fe02e4043808507ee218c20583c50016030c008803701fa024a01bc165007a021c03f818510c604643c38449052e105c177401182ca00f4042807f105600a41fb81850db2212405881ff078a0f2401c80950166112c34e842905d2152c00886d30e5a1c6401b86f880231b5c38e872700221bea061c03900520594058803d00fe02e4043808507ee06141e28047079202dc04a81610206082405fc44b01670c9405940b9837e0c7c35140b787121d1204ac165007a021c042807f105600a41fb81850db2212405883c5079200e405b80fd022a057422481bf071a0252029c58f00a6193204ac74b0e7a1cc404a8738816f040c0958209021e112c059c323003502c6079877e81330264307859304a6181204cc0990b72091c3294099849609242d2409584ce09f42fe406d852a1e6a030c017016e1a7201dc2690e81007606d8133027604fc3aa400b85ae02542b0802902ca00e404c800b0a92065c35086a508620f6c15582b503f6)))) (q (q (ReplayFast.packedGroup 6 0x2c2e640758b3e002c2ce407388ca18ba019c459006501b612886ac80d714a4293839f061e07a427d4061806a0af202fc40d1105017603f806c80b318f41958632807300e44404057869a0c3c0cd405586da16440be4053908e11da022c5970b5a092c305403d849609242cc403b88e211943054039881a01aa018c23b0579009e16a86d0802f22042068016804b11c4336402180620094170401b88ca1962007c019001e060a00bc017003611942dd83e70d65006e23283dd07de170200bc03d00b2014c2b08065002e223c0a9807302a6017c1ec8561003610c422d8057079e00840508445074a0e8c1708335007200ec080401b88b615841ec819100c20f3a00bc059007a014c032856107b2017402a8423084a006c0a887f3008a063c1e58017004d01561ec8055032210c402f807703c9017e1ec85610322017c00d4045808a0acc16e405d872a0172013c56107b20b6432382a9004d01ce211807480bb1874238846f07de168a01ec05d0322223c0298059007a1584039842300360234234407380a601740c883d900be014c02c803d00ba0644447856107b2006c03b86ae80bb223c0298059007a15841ec805700ba054c0398075884a006a039c88f00ba054c1ec805300b2015c01e85610862072400d405d87b2014c02c8057111e00f42b08055084a006c0a887f280370e3400d815f0735015602b845b079e15bc11a8073047a03d41cd403d88b615841ec80e900aa1d4c0df83d506420c7402e83d30616210c0c78687028e00f402280e705ba032c243407388b6171c11e407188ca11c42d6406f85ca18a2035c46508e216b41f7865480b311c402c4061874a11141d1803b0665017e03d86ae80bb11141e6405987ea0fb202bc42307a1014e02983ef07d20c0202ac0e90ac20f640df84450ea60f4c1c283830322006c02382de80a711b435b401f83e20d8412a801f041d013e312804d88ca11c4313404381aa21b201fc0d50d69000e00180b2807b000c05c403b8006032201cc00307d500de00187228067000c019402980060a8a013c0030be5008e00181f48043000c0a2401f80060d0a00ec00302f1006e0018088802f000c18c401182aa049a005c4370cfd001e20c83a8800b112419940038ac6156c2328556800305940148001004e012403c888b08b601dc03a803900060f2c00281f10d9a02fc225861f000e097c0148049104e008a003c02902ca0004013800504aa03bc410400582ca2192001c16500520004013804900f2222c22d80750ada0ebc01c8073078a001400b80110016116c1de82190116006c390878f0dba1e6419e8289059601341828003006e13743ca80530ea208a40038366803701d401f845b077a0864045807b00ee007400d8007003e0cf424884b109e60084182850303cd00863ff82cb00c1007e1de87490dae1cfc02682cb00be04d4098873b057e1c7200dc39900360cec181866b0abe0b2c0f3873e803b08641c88393071a006e3a288110de60cf4182804d03cd0046008802900020ebc0b28027068e012403c888b08b600e403a8073078a005c0028219011615b400d801d04aa1e4c378871102fe06a4288401d805200040248079111600e403a8165004e01cc1d7856d068e022c10c845b078a001400b80110036036c000856d0205006e07d87c5101e1f6c3c986f1003e02bc182828502660134249803d03ce12ec3b8833f02ae202c08d853f0ad60a5a00bc165077206143ea820d065d0046002874300520004024808b0ada0ebc11680ef01ee1e4c38886f1009a048c40783050fb610f43f5400780ea07e405f844b00ba0c641a5837d0731001601c802902ca00040248079111601d40138073000e1af41a384090009001e01c80290002012403c888b00ea0594013807300020d1c2058005800a001c0e181bd0f4d001e3e781b70f6900160148001009201e444583c502ca009c22d83bd00f601d41a38039000a001c0058729036e1cca005c0290002012403c888b078a0594013845b00f601dc03a856d007208ac07480bf08960e3c18c83990695001e0008347038a070c0de8725045a1e8a002c07100de086419e80e1096213cc1638287051a07ec05f82f1100e070c3d640018052059401c82c9000e036c01080fb002e00040da888b0d960f241fb83c5078e0614066820b004608641de807100de0594114803b000a070c00540058eee0014407400b8f5e1d64002c0ab0121000e09f833f000900060b280010d420ef4415821900060dd4003813f05920164002c0e1096213cc2ef4001802e008407c800306ea0e6400083f908e5000600380db00060dd40be802101f603e400582c902ca00a401c8549032e0654352821900fe02140028871003a010c183813f067e0004070806b012e12c4255879309e6020a001c02101f603e400380db00160b240148165007200440278549032e0654350807f010a132c001800510e2010c04b87850f261dec3c4875104fa095c19e8612800b006c06688228007014c10c8055060a000c01e87db0f5e1f143b888390236006a001c305067a00060028003000101563c9878f060a0a242604053826604f43c4401b815a015c43a801b10e61b64299404f802e0fe4441403d809e11ea008c01105e6005c01080f9000e002c164802902ca00f41e483f7078a0f1c0c280cd0416) (ReplayFast.packedGroup 6 0x6c001822f00920064016802b012610aa00cc2550006009a006c0190019005612a81f100a208e402e80150cee08ec0b28036802b014412a81f1047207344138833005a03fc06a80350dde08ec20982b6801b0054006866f04aa1b34280878d003a0aea020c07100c500fe1ba8394807306b42a8402d8ae20102011c02d00d100861118224803701e4238801b00f1007e0f980208023005c001846100ea10cc110400b801611c42d9400b801600441a98023008603543668255007e0ccc19b878d02de0c3414c8465009a007c26c84710c7619143c180250c5e1864085836280470d4c0058003002211dc01c8465009a028c238863b11061d6c04c862f081a211c1ca8299004a026c1ba836f02de1434101881d0176012c4368644803b007401140558c761dbc1728644805f214c339402d805a00bc30140498f3e0f0c02a401d803a0362023c003040d01061098048806712043ce402982ea1492010c07b039a1b6200fc0d510cd004e1a786108007017c001806e800b1a8412e400380060014020400380420e9c0198021000a08fc00980291042007c05d80c701a20354295801902de000c1988883080e103c022c6fd0c7601143b74029802611a401081f1074e08fc4108701109a03b41cd4013807a011c0b7802108d200141d3800f00ce034406a8083074e00a420783a7057a02040094067804207c411f82108027004c37e4047804208fc295402987b60ff401481e1008d018e03185aa808f109c20d87d08043001401085430a8e09342ac40218eb611a4423803d000a02d42c48469074e0604342809d110601dc03383d9081e0084048805b008e11ac2d54047834206740d186e10dbe1b2442d885d008e217a033c09d0d0a02d42c4846b0b56019c37e85ed081e024415080ac80cf0e9c0c0839b0076028c033829901220ecc02d80970a2e0b5c26486c9033e06ba03bc0050b12029c235807707e216aa053c883000a027434280a7016902b640c83b2814f162403b840f01220a7402d82f8813b15f412685d4808b199404e401380f2023c022801300ed023e1eb8640808b19c434b86bf00270f7c02240098ce60a843414005800a002400980a7074e060c308808e800b0e9c00285f100671a1c20281cd0c2200cc4454005800a02ae2078882815311342284005802e00142f886cd013605bc23284710dfa18bc32182a10b2a10fa002c23f000a11dc05383a7108e060404d40a788222202052c0f10c75028e156803a8143102c005409f8526061a04dc05f004a119404d823f010e14ac2c4409d85420cb204dc09b08e201ca04dc09b0c22021a04dc087002e119404d86eb08e2220c32484110bae027429784db0176145427c886d106e191420382e50c75027614c829d0132013204dc087002e119437584710dfa1c3415085ad02e6141a04cc03b08d1025e0ba805b0dc5024604880a2812b0a841d940938862101c216409181a61d8a047c08f04a6093c29e408f8a8a09442a0401188ca11c4008408d8e1a17ba045c40d110102262068400810f002c041c4071105018e23585c88053018c0a14003800600a2031c0630cbe018c041408580b60b94422406180c2122c10a408383aa175203fc2a106c501f632d86fc80f709740a5827880f3195c23586be80ef1194270406f804a2182002c0d5000a0842035c0ed0689015e02b87da804f009c3ef4059859e1b4202bc2d30da101563d083c10fc9011614f85950e1500ee0408336801700ec31d8881081e2204238800b08ee015c42380550b8600e4206804480ab0e0402a8381072e05f43ab80f50f19015e4408471007a00e42068465048601e2022c4650dfa1954324862f0c8a16f4150831105ca143428a8667103a13e417b83a0807b1044441400b88e22204206800a8023015c37e400b80161194022400b804a00f40088453007211b40358011007a01bc232845300721bf402c839f0a1e03c434c840f0c520d34005406f88da114c01c841100d718d431f807b069a01aa02cc52908c2015e1a68642807b004423b8453007203541998337061a0a6402b803d03de022c04c403d847e140401e4057804a0354229833708ca0a6401c836f0a1a13a440e852d08c2177406a804309b20ccc186839506ea191402b806f06bd015e322804b0c5d0046120801100a6015c2f385750c6601dc05e84d509fa016202bc01100721d6c1cf81eb05fe05cc2cf80570b4101de2f385750f7218ca008c24108a600e4008804d010a01dc1a984610a52134404180bb00fa01fc012408588da114c044808501760ccc19b830d05320232042c08908a6021c042808f08221942047c39f075a096423c408588a6145c27484d70a5a0212043c453099e149c042c1c108c20d4c2f2401180a611dc2298039010a00441998337061a0a64046807d83d61d6a008c0bb002215d42e9807d0736020426a8155055a12e4093805b0c55004605d80870102145428b82ad0972135c0e085690b96178c1cd805b002102162368453010a0ccc19b830d05320224046c02501170e7c24d408983d610442f5408581760214012808786de0a6404040858a2e135c041c1c10eb501fe1cf850f0a420dbc186827a80fb07042f3407b88c20d342df407988ca1d6c01286690bad01de2f285d10cd218f203ac201086a1182011c023041d002e03a81710b9e)) (q (ReplayFast.packedGroup 5 0x1b5200cc17100b6009c02181a700710026235800187560104412857b005e016c00c81d3081a01bc00080090b3600a61cf8042804302f4019401f8042007a001c003005100ee02f800300dd00ce187832c805310340374017802e02f42bd4013873e00dc024802d010a1e0a003c3710c89000e441801308d2001c02783a70052101c31d82e70a2a13e401f8645081e00b401d80030dfa196c01e884b073600dc07c883700661e0c06b809e800700a400982e70a2a0e7c42284fd0a1a207423485310d36000c1ba81210dcd00fe43784688053001c0278299053e01f200dc3b109fe10e4416400788d2220c1d3886f0c8a00a437e8311081e00b401f801b080e0fe416c863b072a191c15e839f06ea001c082403f910600a437e886f0c8a103c016803f00820f8418980428053170c441886f0c8a004c3ad8053081e012c01e865b009a00dc14c801b0052145c26b8207040a162421d846b008d012e37e83110095014e05d884b0dfa02f4028c8470f050136425839b062a11640354047873a00a4286851708ae135c023826a8097101c01a404982e20102009c3a71106104401b8171000211ac0094045881e00b2021c4070c75000e188807e80030004001403b80020152004c001001100de00085da806b000402240318002023a016c0010edd00ae00085ec804f000430b4025800218b200ec0010ba900660008662802f00042fb4015800215da009c0010b55004618b86448003022c01280110816006400b80010a52143c0098015013605bc0524015802a0044208840b0d85005600c80010a52143c00b8015019e0dba00cc0a10021005604386fd002e0004294850f002a05bc04a8471002601ca00ac01300a6026a009c4170023021c00085290a1e005c008847108ca175c32e812d0b5900462038880801b05d4103400b8b661902002c299053a00ec02740038b9205c435c400188ca11c4237864f1102005c001800108e202a4230840700150006440840d08e2119432a800100ca18e41ac80e9009a211c0068659073a004c008400180ca11c400b800308ca118422786591102103432a800508ba103400081f107f219e42078647006100462348883108e11c420686550eb6023403685ac801b10340df840f0cf20a44245809a800b1d6c40d801080030004312804d00030954001800500b214ac00281f100022084077884d059a02241ff4005800a09540f8800d01de0842006c00304aa015a002c1f10006095400a845b000a0034413802d041e17e4013400d84aa08cc00a845b03e2000c10785f90002009a002c01508b609540f8800d003200141194019802a116c12a86770bf2) (q (ReplayFast.packedGroup 3 0x142344003800605543bf400380b602ac037800100920024008800305c6001c0848125096e13d41738042801301bc0008469000a004c021400380b60004234800500522112000c88300160024000875b0dfa11ac001840d0b1213fc03784d7007a0eac01b80170019000e234800300620084028400b8dfa00f401d800b061e007400086ed0012103403783ab02ea00ac40c801b0659002637e840d00de0a8402240018822103c02083ab0002103403786fd0012009400e80150542016c0b88003006211541878019004607cc203863b006a0e7c2a880bb0a1a180c3c68479001e097c00f882f00c2133413586e5043a) (ReplayFast.packedGroup 0 0x220c20683ab007a220c01b8783015600b403780010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13084 : (runProg 6 (evenMask 217) (s13084,get4 s13084 0) p13084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h35 h40 h64 h76 h84 h85 h96 h99 h104 h108 h118 h124 h127
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s13084 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z7833 u40 40) u104 104) u108 108),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1310 u30 30) u58 58),(R (R Z2717 u84 84) u124 124),(R Z5434 u96 96)⟩,⟨(R u71 Z326 71),(R u64 Z1613 64),Z3341,(R Z5786 u124 124)⟩,⟨(R (R u76 Z594 76) u108 108),(R u7 Z1993 7),Z3733,(R Z7064 u108 108)⟩,⟨(R Z912 u84 84),Z2428,(R (R Z5075 u84 84) u96 96),Z7441⟩⟩,⟨⟨(R u1 Z40 1),Z1367,Z2836,(R Z5591 u96 96)⟩,⟨(R u71 Z366 71),Z1729,Z3415,(R Z5842 u127 127)⟩,⟨Z657,(R u121 Z2125 121),Z3835,(R (R Z7197 u40 40) u104 104)⟩,⟨Z988,(R u121 Z2535 121),(R (R Z5118 u84 84) u96 96),Z7596⟩⟩,⟨⟨(R (R Z162 u3 3) u12 12),Z1395,(R u121 Z2956 121),(R (R Z5623 u96 96) u124 124)⟩,⟨(R Z464 u12 12),(R u35 (R Z1788 u3 3) 35),Z3472,(R Z5869 u124 124)⟩,⟨(R u7 Z725 7),(R (R Z2236 u99 99) u108 108),(R (R Z4140 u84 84) u96 96),(R (R Z7278 u40 40) u104 104)⟩,⟨(R u7 Z1143 7),(R u35 Z2623 35),(R (R Z5186 u84 84) u127 127),(R (R Z7707 u40 40) u104 104)⟩⟩,⟨⟨Z294,(R (R Z1499 u85 85) u125 125),(R Z3095 u58 58),(R (R Z5651 u96 96) u127 127)⟩,⟨(R (R Z518 u3 3) u12 12),(R (R Z1870 u104 104) u108 108),Z3613,Z6948⟩,⟨(R Z808 u96 96),(R (R Z2318 u46 46) u61 61),(R Z4668 u124 124),(R (R Z7357 u40 40) u104 104)⟩,⟨(R (R Z1230 u84 84) u96 96),Z2670,(R Z5326 u127 127),(R (R Z7762 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7838 u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1316,(R u126 (R u118 Z2803 118) 126),(R (R Z5441 u96 96) u124 124)⟩,⟨(R u71 Z333 71),(R u35 (R u1 Z1663 1) 35),Z3355,Z5799⟩,⟨Z599,(R u71 Z2018 71),Z3756,(R (R Z7132 u40 40) u104 104)⟩,⟨(R Z916 u84 84),Z2449,(R (R Z5086 u84 84) u124 124),(R (R Z7456 u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z64 65),Z1378,(R Z2873 u127 127),(R Z5599 u96 96)⟩,⟨(R u1 Z392 1),Z1740,Z3424,(R Z5850 u124 124)⟩,⟨Z680,(R (R Z2157 u46 46) u58 58),Z3859,(R Z7237 u85 85)⟩,⟨Z1076,Z2563,(R (R Z5124 u84 84) u96 96),(R (R (R Z7647 u40 40) u85 85) u104 104)⟩⟩,⟨⟨(R Z190 u84 84),Z1401,(R u121 Z2963 121),(R Z5632 u96 96)⟩,⟨(R u76 Z470 76),Z1818,Z3534,Z6717⟩,⟨(R u71 Z742 71),Z2243,(R Z4320 u96 96),(R (R Z7286 u40 40) u104 104)⟩,⟨(R u71 Z1163 71),Z2648,(R (R (R Z5192 u84 84) u124 124) u127 127),(R (R Z7725 u40 40) u104 104)⟩⟩,⟨⟨Z298,Z1565,(R u64 (R u62 Z3267 62) 64),(R Z5670 u124 124)⟩,⟨(R u76 Z529 76),Z1902,Z3641,(R (R Z6996 u40 40) u104 104)⟩,⟨(R u65 Z847 65),Z2336,(R Z4939 u96 96),(R Z7366 u108 108)⟩,⟨Z1235,Z2677,(R Z5348 u96 96),(R (R Z7782 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7847 u40 40) u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1337 u94 94) u122 122),(R u126 (R u118 Z2813 118) 126),(R Z5511 u96 96)⟩,⟨(R u7 Z337 7),(R u65 Z1694 65),Z3376,Z5811⟩,⟨Z646,(R u57 Z2089 57),Z3778,(R (R (R Z7163 u40 40) u104 104) u108 108)⟩,⟨Z961,Z2454,(R Z5095 u84 84),(R (R Z7474 u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z68 65),Z1387,(R (R Z2929 u104 104) u128 128),(R Z5608 u96 96)⟩,⟨(R u65 Z422 65),Z1752,Z3430,(R Z5855 u124 124)⟩,⟨(R u7 Z707 7),(R (R (R Z2183 u108 108) u110 110) u122 122),Z3866,Z7245⟩,⟨Z1114,(R (R Z2585 u54 54) u58 58),(R Z5162 u84 84),(R (R (R Z7680 u40 40) u85 85) u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1409,(R u57 Z3021 57),(R Z5640 u96 96)⟩,⟨(R u76 Z480 76),(R u35 Z1826 35),Z3564,(R (R Z6843 u40 40) u104 104)⟩,⟨(R u71 Z749 71),Z2248,(R Z4432 u96 96),(R (R Z7302 u40 40) u104 104)⟩,⟨(R u71 Z1175 71),(R Z2662 u99 99),(R Z5238 u96 96),Z7732⟩⟩,⟨⟨(R u7 Z316 7),(R Z1600 u96 96),(R u64 (R u62 Z3277 62) 64),(R (R Z5707 u124 124) u127 127)⟩,⟨(R u76 Z575 76),Z1923,Z3647,(R (R (R Z7027 u40 40) u104 104) u108 108)⟩,⟨Z877,(R (R Z2346 u110 110) u125 125),(R Z4966 u96 96),(R (R (R Z7388 u40 40) u104 104) u108 108)⟩,⟨(R u121 Z1265 121),Z2682,(R Z5371 u124 124),(R (R Z7790 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1341,Z2825,(R (R Z5520 u96 96) u127 127)⟩,⟨(R u71 Z361 71),Z1712,Z3388,Z5820⟩,⟨Z651,(R u121 Z2117 121),Z3806,Z7177⟩,⟨(R Z968 u84 84),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R Z5102 u84 84) u96 96),(R (R Z7482 u40 40) u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1391,(R u57 Z2946 57),(R (R Z5616 u96 96) u127 127)⟩,⟨Z436,Z1761,Z3456,(R (R Z5862 u124 124) u127 127)⟩,⟨(R u7 Z719 7),Z2189,Z4064,Z7254⟩,⟨(R u7 Z1135 7),Z2602,(R (R Z5181 u84 84) u124 124),(R Z7693 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z1470 u30 30) u61 61),(R u121 Z3058 121),(R (R Z5646 u96 96) u127 127)⟩,⟨Z491,(R (R (R Z1865 u99 99) u104 104) u108 108),Z3575,Z6923⟩,⟨(R Z780 u12 12),Z2256,(R (R Z4464 u96 96) u124 124),(R (R (R Z7338 u40 40) u85 85) u104 104)⟩,⟨Z1200,Z2666,(R Z5310 u124 124),(R (R Z7754 u40 40) u104 104)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1604 u96 96) u127 127),Z3317,(R Z5759 u124 124)⟩,⟨(R u76 Z583 76),(R (R (R Z1950 u40 40) u46 46) u54 54),Z3677,Z7042⟩,⟨Z899,Z2407,(R (R Z4990 u96 96) u127 127),(R Z7393 u108 108)⟩,⟨(R u121 Z1274 121),Z2698,Z5421,(R (R (R Z7808 u40 40) u104 104) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7834 u40 40) u104 104),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1311 u30 30) u58 58),Z2735,(R Z5436 u96 96)⟩,⟨(R u71 Z327 71),Z1614,Z3351,(R (R Z5788 u124 124) u127 127)⟩,⟨(R (R u76 Z595 76) u108 108),(R u35 (R u7 Z1995 7) 35),Z3738,(R (R Z7077 u40 40) u104 104)⟩,⟨(R Z913 u84 84),Z2432,(R Z5077 u84 84),Z7444⟩⟩,⟨⟨(R u1 Z44 1),Z1369,Z2857,(R Z5592 u96 96)⟩,⟨(R u71 Z368 71),Z1734,Z3417,Z5844⟩,⟨Z663,(R u121 Z2126 121),Z3840,Z7199⟩,⟨Z990,(R u121 Z2547 121),(R (R Z5120 u84 84) u96 96),(R Z7634 u85 85)⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),Z1396,(R u121 Z2957 121),(R (R Z5624 u96 96) u127 127)⟩,⟨(R Z466 u12 12),(R u35 (R Z1789 u3 3) 35),Z3473,(R Z5870 u127 127)⟩,⟨(R u71 Z733 71),(R (R Z2237 u99 99) u108 108),(R (R Z4184 u84 84) u124 124),(R (R (R Z7283 u40 40) u104 104) u108 108)⟩,⟨(R u7 Z1145 7),(R u35 Z2632 35),(R (R Z5188 u84 84) u124 124),(R (R Z7718 u40 40) u104 104)⟩⟩,⟨⟨Z295,Z1554,Z3231,(R (R (R Z5652 u96 96) u124 124) u127 127)⟩,⟨(R Z519 u3 3),Z1871,Z3620,Z6957⟩,⟨(R u1 Z823 1),(R (R Z2320 u46 46) u61 61),(R (R Z4730 u124 124) u127 127),(R Z7358 u108 108)⟩,⟨(R Z1231 u84 84),Z2671,(R Z5341 u96 96),Z7767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7843 u40 40) u104 104) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1322,(R u126 (R u118 Z2807 118) 126),(R (R Z5442 u96 96) u127 127)⟩,⟨Z334,(R u1 Z1666 1),Z3372,(R Z5800 u124 124)⟩,⟨Z609,(R u71 Z2023 71),Z3763,(R Z7133 u108 108)⟩,⟨Z917,(R Z2451 u127 127),(R (R Z5087 u84 84) u127 127),(R Z7457 u108 108)⟩⟩,⟨⟨(R u65 Z65 65),Z1381,(R Z2876 u127 127),(R Z5602 u96 96)⟩,⟨(R u1 Z398 1),Z1741,Z3425,(R Z5851 u127 127)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z2159 u46 46) u58 58),Z3861,Z7238⟩,⟨Z1079,Z2576,(R (R (R Z5125 u84 84) u96 96) u124 124),(R (R (R Z7655 u40 40) u85 85) u104 104)⟩⟩,⟨⟨Z194,Z1403,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5635 u96 96)⟩,⟨(R u76 Z477 76),(R u35 Z1820 35),Z3548,Z6770⟩,⟨(R u71 Z745 71),Z2244,(R Z4368 u127 127),(R Z7287 u108 108)⟩,⟨(R u71 Z1165 71),Z2652,(R Z5195 u96 96),(R (R Z7726 u40 40) u104 104)⟩⟩,⟨⟨(R u7 Z302 7),Z1566,(R u64 (R u62 Z3268 62) 64),Z5673⟩,⟨Z545,Z1919,Z3642,(R Z6997 u108 108)⟩,⟨(R u65 Z851 65),(R (R Z2342 u110 110) u125 125),Z4952,(R (R Z7372 u40 40) u104 104)⟩,⟨(R u57 Z1239 57),Z2679,(R Z5349 u96 96),(R (R (R Z7787 u40 40) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7848 u40 40) u104 104),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1338 u122 122),(R u126 (R u118 Z2815 118) 126),(R Z5512 u96 96)⟩,⟨(R u7 Z339 7),(R u65 Z1695 65),Z3382,(R Z5814 u124 124)⟩,⟨Z647,(R u57 Z2095 57),Z3780,(R (R Z7165 u40 40) u104 104)⟩,⟨(R Z964 u84 84),Z2461,(R Z5096 u84 84),(R (R (R Z7479 u40 40) u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z69 65),Z1388,(R u57 Z2939 57),(R Z5611 u96 96)⟩,⟨(R u65 Z424 65),Z1753,Z3441,(R Z5856 u127 127)⟩,⟨(R u7 Z710 7),(R (R (R Z2185 u108 108) u110 110) u122 122),Z3868,Z7247⟩,⟨(R u118 Z1115 118),(R (R Z2586 u54 54) u58 58),(R (R Z5163 u84 84) u124 124),(R (R (R Z7681 u40 40) u85 85) u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1412,(R u57 Z3022 57),(R (R Z5641 u96 96) u124 124)⟩,⟨(R u76 Z481 76),(R u35 Z1827 35),Z3568,Z6906⟩,⟨(R u71 Z751 71),Z2250,(R Z4440 u96 96),(R Z7303 u108 108)⟩,⟨Z1193,(R Z2663 u99 99),(R Z5241 u96 96),(R (R Z7736 u40 40) u104 104)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z1601 u96 96) u127 127),(R u64 (R u62 Z3278 62) 64),(R (R Z5752 u124 124) u127 127)⟩,⟨(R u76 Z577 76),Z1924,Z3651,(R (R Z7028 u40 40) u104 104)⟩,⟨Z879,(R Z2347 u125 125),(R Z4978 u127 127),(R (R Z7389 u40 40) u104 104)⟩,⟨(R u121 Z1268 121),Z2684,(R Z5413 u124 124),(R Z7791 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1347,Z2826,(R Z5550 u127 127)⟩,⟨(R u71 Z362 71),Z1713,Z3390,(R Z5821 u124 124)⟩,⟨Z652,(R u121 Z2119 121),Z3823,Z7179⟩,⟨Z976,(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R Z5115 u84 84) u96 96),(R Z7483 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1392,(R u57 Z2947 57),(R Z5618 u96 96)⟩,⟨Z440,Z1762,Z3469,(R Z5864 u124 124)⟩,⟨(R u7 Z720 7),(R u35 Z2194 35),(R Z4072 u96 96),(R (R Z7260 u40 40) u104 104)⟩,⟨(R u7 Z1137 7),(R u118 Z2605 118),(R (R Z5182 u84 84) u127 127),(R (R Z7700 u40 40) u104 104)⟩⟩,⟨⟨Z267,Z1485,(R u121 Z3059 121),(R (R Z5648 u96 96) u124 124)⟩,⟨Z493,(R (R (R Z1866 u99 99) u104 104) u108 108),Z3593,(R Z6928 u108 108)⟩,⟨(R Z783 u12 12),Z2259,(R (R Z4466 u96 96) u127 127),(R (R Z7339 u85 85) u108 108)⟩,⟨Z1203,Z2667,(R (R Z5312 u124 124) u127 127),(R (R (R Z7759 u40 40) u104 104) u108 108)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1605 u127 127),Z3324,(R Z5766 u124 124)⟩,⟨(R u76 Z586 76),Z1977,Z3708,(R (R Z7048 u40 40) u104 104)⟩,⟨Z908,Z2413,(R (R Z5056 u124 124) u127 127),(R (R (R Z7429 u40 40) u85 85) u104 104)⟩,⟨(R u121 Z1276 121),Z2704,Z5424,(R (R Z7809 u40 40) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7835 u40 40) u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2740 u54 54) u61 61),(R Z5437 u96 96)⟩,⟨(R u71 Z330 71),Z1623,Z3352,Z5793⟩,⟨(R (R u76 Z596 76) u108 108),(R u35 (R u7 Z1996 7) 35),Z3739,(R (R (R Z7113 u40 40) u85 85) u104 104)⟩,⟨(R Z914 u84 84),Z2434,(R Z5084 u84 84),(R (R Z7448 u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z62 65),Z1372,Z2858,(R (R Z5596 u96 96) u124 124)⟩,⟨Z387,Z1736,Z3420,(R Z5846 u127 127)⟩,⟨(R (R Z676 u30 30) u46 46),(R u121 Z2128 121),Z3854,(R Z7227 u85 85)⟩,⟨Z994,(R u121 Z2548 121),(R (R Z5121 u84 84) u96 96),(R (R (R Z7638 u40 40) u85 85) u104 104)⟩⟩,⟨⟨(R u76 Z182 76),Z1398,(R u121 Z2961 121),(R (R Z5630 u96 96) u124 124)⟩,⟨(R u76 Z467 76),(R u35 (R Z1790 u3 3) 35),Z3505,(R (R Z5871 u124 124) u127 127)⟩,⟨(R u71 Z739 71),(R (R Z2239 u99 99) u108 108),(R Z4264 u96 96),(R (R Z7284 u40 40) u104 104)⟩,⟨(R u7 Z1149 7),Z2643,(R (R Z5190 u84 84) u124 124),(R (R (R Z7723 u40 40) u104 104) u108 108)⟩⟩,⟨⟨Z296,Z1557,(R u64 (R u62 Z3265 62) 64),Z5663⟩,⟨(R u76 Z522 76),Z1879,Z3632,Z6963⟩,⟨(R u65 Z840 65),Z2332,(R (R Z4732 u124 124) u127 127),Z7364⟩,⟨(R (R Z1233 u84 84) u96 96),Z2673,(R Z5343 u96 96),Z7768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7844 u40 40) u104 104) u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1328,(R u126 (R u118 Z2809 118) 126),Z5478⟩,⟨(R u7 Z335 7),(R u35 (R u1 Z1672 1) 35),Z3373,Z5804⟩,⟨Z620,Z2083,Z3775,Z7139⟩,⟨(R Z943 u3 3),(R Z2452 u127 127),(R (R Z5089 u84 84) u96 96),Z7458⟩⟩,⟨⟨(R u65 Z66 65),Z1384,(R Z2877 u127 127),(R (R Z5606 u96 96) u124 124)⟩,⟨(R u65 Z418 65),Z1749,Z3427,(R (R Z5852 u124 124) u127 127)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z2161 u46 46) u58 58),Z3862,Z7239⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z2581 u54 54) u58 58),(R (R (R Z5126 u84 84) u96 96) u127 127),(R (R (R Z7673 u40 40) u85 85) u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1405,(R u57 Z3019 57),(R (R Z5636 u96 96) u124 124)⟩,⟨(R u76 Z478 76),(R u35 Z1821 35),Z3550,(R Z6775 u108 108)⟩,⟨(R u71 Z746 71),Z2245,(R Z4372 u96 96),Z7291⟩,⟨(R u71 Z1172 71),(R Z2660 u99 99),(R Z5236 u96 96),(R Z7727 u108 108)⟩⟩,⟨⟨(R u7 Z304 7),Z1574,(R u64 (R u62 Z3275 62) 64),(R Z5678 u124 124)⟩,⟨(R u76 Z573 76),Z1920,Z3644,Z7003⟩,⟨(R u65 Z853 65),(R (R Z2344 u110 110) u125 125),(R Z4953 u96 96),(R (R Z7383 u40 40) u104 104)⟩,⟨(R u57 Z1242 57),Z2680,(R (R Z5350 u96 96) u124 124),(R (R Z7788 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1339 u94 94) u122 122),(R u126 (R u118 Z2816 118) 126),(R Z5514 u96 96)⟩,⟨(R u7 Z340 7),(R u65 Z1703 65),Z3385,(R Z5815 u127 127)⟩,⟨Z649,(R u121 Z2112 121),Z3782,(R (R Z7166 u40 40) u104 104)⟩,⟨(R Z966 u84 84),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R Z5100 u84 84) u124 124),(R (R Z7480 u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z70 65),Z1389,(R u57 Z2941 57),(R Z5614 u96 96)⟩,⟨(R u65 Z430 65),Z1754,Z3443,(R Z5860 u124 124)⟩,⟨(R u7 Z713 7),(R (R Z2186 u108 108) u122 122),Z3875,Z7248⟩,⟨Z1129,Z2590,(R Z5178 u84 84),(R (R Z7684 u85 85) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u76 Z1423 76),(R u57 Z3030 57),(R (R Z5642 u96 96) u127 127)⟩,⟨(R u76 Z482 76),(R u35 Z1828 35),Z3569,Z6909⟩,⟨Z758,Z2253,(R Z4459 u96 96),Z7304⟩,⟨Z1195,(R Z2664 u99 99),(R (R Z5245 u96 96) u124 124),(R Z7737 u108 108)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z1602 u96 96) u127 127),(R u64 (R u62 Z3279 62) 64),Z5754⟩,⟨(R u76 Z578 76),Z1931,Z3661,(R (R Z7029 u40 40) u104 104)⟩,⟨Z882,Z2401,(R Z4985 u96 96),(R (R Z7390 u40 40) u104 104)⟩,⟨(R u121 Z1270 121),Z2686,(R Z5415 u124 124),(R Z7793 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1355,Z2827,Z5556⟩,⟨(R u71 Z363 71),Z1724,Z3412,(R Z5836 u127 127)⟩,⟨Z653,(R u121 Z2121 121),Z3830,(R (R Z7183 u40 40) u104 104)⟩,⟨Z979,(R u57 Z2509 57),(R (R Z5116 u84 84) u96 96),(R (R (R Z7557 u40 40) u104 104) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1393,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5619 u96 96)⟩,⟨Z459,Z1763,Z3470,(R Z5866 u124 124)⟩,⟨(R u7 Z722 7),(R u35 Z2198 35),(R Z4128 u84 84),Z7262⟩,⟨(R u7 Z1139 7),Z2613,(R Z5184 u84 84),(R Z7701 u108 108)⟩⟩,⟨⟨Z268,(R (R (R Z1495 u85 85) u94 94) u125 125),(R u121 Z3060 121),(R (R Z5649 u96 96) u127 127)⟩,⟨(R (R Z514 u3 3) u12 12),(R (R Z1868 u99 99) u108 108),Z3595,(R (R Z6941 u40 40) u104 104)⟩,⟨(R u76 Z797 76),Z2310,(R (R Z4468 u96 96) u127 127),(R (R Z7348 u40 40) u104 104)⟩,⟨Z1206,Z2668,(R Z5314 u96 96),(R (R Z7760 u40 40) u104 104)⟩⟩,⟨⟨(R u71 Z324 71),Z1611,Z3326,Z5771⟩,⟨(R u76 Z589 76),(R u35 (R u7 Z1990 7) 35),Z3713,Z7059⟩,⟨Z910,Z2417,(R (R Z5071 u84 84) u124 124),(R (R Z7439 u40 40) u104 104)⟩,⟨(R u121 Z1277 121),(R (R Z2714 u84 84) u124 124),(R Z5429 u124 124),(R (R Z7810 u40 40) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z7836 u40 40) u104 104),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,(R (R Z1314 u30 30) u58 58),(R u126 (R u118 Z2800 118) 126),(R Z5440 u96 96)⟩,⟨(R u71 Z332 71),Z1659,Z3353,(R Z5794 u124 124)⟩,⟨(R (R u76 Z598 76) u108 108),(R u7 Z1997 7),Z3754,(R (R Z7123 u40 40) u104 104)⟩,⟨Z915,Z2438,(R Z5085 u84 84),(R Z7449 u108 108)⟩⟩,⟨⟨(R u65 Z63 65),Z1376,(R Z2872 u127 127),(R (R Z5597 u96 96) u127 127)⟩,⟨(R u1 Z389 1),Z1739,Z3422,Z5847⟩,⟨(R (R Z678 u30 30) u46 46),Z2151,Z3858,(R (R (R Z7233 u40 40) u85 85) u104 104)⟩,⟨Z1032,Z2560,(R (R Z5123 u84 84) u96 96),(R (R Z7639 u85 85) u108 108)⟩⟩,⟨⟨(R u76 Z185 76),Z1399,(R u121 Z2962 121),(R (R Z5631 u96 96) u127 127)⟩,⟨(R u76 Z469 76),(R u35 (R Z1791 u3 3) 35),Z3509,(R (R Z5872 u124 124) u127 127)⟩,⟨(R u71 Z740 71),(R (R Z2240 u99 99) u108 108),(R Z4308 u124 124),(R (R Z7285 u40 40) u104 104)⟩,⟨(R u71 Z1161 71),Z2646,(R (R Z5191 u84 84) u127 127),(R (R Z7724 u40 40) u104 104)⟩⟩,⟨⟨Z297,Z1560,(R u64 (R u62 Z3266 62) 64),Z5665⟩,⟨(R u76 Z525 76),Z1894,Z3639,Z6992⟩,⟨(R u65 Z845 65),Z2334,(R (R Z4919 u84 84) u124 124),(R (R Z7365 u40 40) u104 104)⟩,⟨(R (R Z1234 u84 84) u96 96),Z2675,(R Z5346 u96 96),(R (R Z7771 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z7845 u40 40) u104 104) u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1336 u94 94) u122 122),(R u126 (R u118 Z2812 118) 126),(R Z5497 u124 124)⟩,⟨(R u7 Z336 7),(R u65 Z1692 65),Z3375,Z5808⟩,⟨Z632,(R u57 Z2086 57),Z3776,(R (R Z7140 u40 40) u104 104)⟩,⟨Z958,(R Z2453 u127 127),(R Z5093 u84 84),(R (R Z7463 u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z67 65),Z1385,Z2885,(R (R Z5607 u96 96) u127 127)⟩,⟨(R u65 Z421 65),Z1750,Z3428,Z5854⟩,⟨(R (R Z704 u94 94) u110 110),Z2171,Z3864,(R (R Z7243 u40 40) u104 104)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z2582 u54 54) u58 58),(R (R Z5146 u84 84) u124 124),(R (R (R (R Z7678 u40 40) u85 85) u104 104) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1407,(R u57 Z3020 57),(R (R Z5637 u96 96) u127 127)⟩,⟨(R u76 Z479 76),(R u35 Z1822 35),Z3563,(R (R Z6801 u40 40) u104 104)⟩,⟨(R u71 Z748 71),Z2247,(R Z4420 u127 127),Z7298⟩,⟨(R u71 Z1174 71),Z2661,(R Z5237 u96 96),(R Z7729 u108 108)⟩⟩,⟨⟨(R u7 Z314 7),Z1578,(R u64 (R u62 Z3276 62) 64),(R Z5691 u124 124)⟩,⟨(R u76 Z574 76),Z1921,Z3645,(R (R Z7022 u40 40) u104 104)⟩,⟨Z864,(R (R Z2345 u110 110) u125 125),(R Z4965 u127 127),(R Z7384 u108 108)⟩,⟨(R u57 Z1248 57),Z2681,(R (R Z5351 u96 96) u127 127),(R (R Z7789 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1340 u94 94) u122 122),(R u126 (R u118 Z2818 118) 126),(R (R Z5519 u96 96) u124 124)⟩,⟨(R u7 Z342 7),(R Z1706 u99 99),Z3386,(R (R Z5816 u124 124) u127 127)⟩,⟨Z650,(R u121 Z2115 121),Z3783,Z7173⟩,⟨(R Z967 u84 84),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z5101 u84 84) u127 127),(R (R Z7481 u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z71 65),Z1390,(R u57 Z2945 57),(R (R Z5615 u96 96) u124 124)⟩,⟨(R u65 Z431 65),Z1760,Z3454,(R Z5861 u127 127)⟩,⟨(R u7 Z716 7),(R (R (R Z2188 u108 108) u110 110) u122 122),Z3881,(R (R Z7252 u40 40) u104 104)⟩,⟨(R u7 Z1132 7),Z2596,(R Z5180 u84 84),(R (R Z7692 u40 40) u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1461,(R u57 Z3033 57),(R (R Z5645 u96 96) u124 124)⟩,⟨Z485,Z1860,Z3570,(R (R Z6912 u40 40) u104 104)⟩,⟨(R Z779 u12 12),Z2254,(R (R Z4462 u96 96) u124 124),(R Z7334 u85 85)⟩,⟨Z1197,(R Z2665 u99 99),(R (R Z5246 u96 96) u127 127),(R (R Z7743 u40 40) u104 104)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1603 u96 96) u127 127),(R u64 (R u62 Z3280 62) 64),Z5758⟩,⟨(R u76 Z580 76),(R (R Z1949 u46 46) u54 54),Z3663,(R (R Z7030 u40 40) u104 104)⟩,⟨Z895,Z2404,(R (R Z4989 u96 96) u124 124),(R (R Z7391 u40 40) u104 104)⟩,⟨(R u121 Z1271 121),Z2695,(R (R Z5417 u124 124) u127 127),Z7795⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1358,Z2830,(R Z5589 u96 96)⟩,⟨(R u71 Z365 71),Z1726,Z3413,(R (R Z5837 u124 124) u127 127)⟩,⟨Z654,(R u121 Z2123 121),Z3833,Z7193⟩,⟨Z987,(R u57 Z2512 57),(R (R Z5117 u84 84) u96 96),(R (R Z7592 u40 40) u104 104)⟩⟩,⟨⟨Z141,Z1394,(R u121 Z2955 121),(R Z5622 u96 96)⟩,⟨(R Z461 u12 12),(R u35 (R Z1787 u3 3) 35),Z3471,(R (R Z5868 u124 124) u127 127)⟩,⟨(R u7 Z723 7),(R u35 Z2207 35),(R Z4132 u84 84),(R (R Z7267 u40 40) u104 104)⟩,⟨(R u7 Z1141 7),(R u35 Z2619 35),(R (R Z5185 u84 84) u124 124),Z7702⟩⟩,⟨⟨Z269,(R (R (R Z1498 u85 85) u94 94) u125 125),Z3091,(R (R Z5650 u96 96) u124 124)⟩,⟨(R (R Z515 u3 3) u12 12),(R (R (R Z1869 u99 99) u104 104) u108 108),Z3611,Z6946⟩,⟨(R u76 Z802 76),(R (R Z2316 u46 46) u61 61),Z4595,Z7353⟩,⟨(R (R Z1229 u84 84) u96 96),Z2669,(R Z5325 u124 124),(R (R Z7761 u40 40) u104 104)⟩⟩,⟨⟨(R u71 Z325 71),Z1612,Z3328,(R Z5772 u124 124)⟩,⟨(R u76 Z593 76),(R u7 Z1992 7),Z3715,(R (R Z7063 u40 40) u104 104)⟩,⟨(R Z911 u84 84),Z2426,(R Z5073 u84 84),(R Z7440 u108 108)⟩,⟨Z1288,(R (R Z2716 u84 84) u124 124),(R Z5433 u96 96),(R (R Z7811 u40 40) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13084 ok13084)
