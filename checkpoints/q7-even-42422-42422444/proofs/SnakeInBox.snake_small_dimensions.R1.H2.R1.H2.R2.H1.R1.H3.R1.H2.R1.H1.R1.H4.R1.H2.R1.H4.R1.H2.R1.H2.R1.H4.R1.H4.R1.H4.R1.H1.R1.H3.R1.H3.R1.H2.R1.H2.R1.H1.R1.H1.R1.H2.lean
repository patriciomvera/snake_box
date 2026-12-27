import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s14695 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130525565817438282) (lf 155653) (lf 155653)) (lf 3691421747) (lf 1957999) (lf 12482723880)) (node (node (lf 1663115) (lf 6051207673089068548108) (lf 1663115) (lf 1663115)) (lf 55531042086981) (lf 3277077) (lf 112162266251316)) (node (node (lf 7896026205551422750854) (lf 7231871356900223533078) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 5839167571) (lf 3424599) (lf 14630469704)) (node (node (lf 55528894341157) (lf 111062083518506) (lf 55528894341157) (lf 55528894341157)) (lf 14832738461) (lf 1080980468130512980) (lf 1130493675819008012))) (node (node (node (lf 1597579) (lf 675614713043927048) (lf 1597579) (lf 1597579)) (lf 1387139475112869908) (lf 2023651) (lf 14362001448)) (node (node (lf 81605370723245044590002182) (lf 6125057699778824273932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1035941177349128326) (lf 3227941) (lf 126455917625396)) (node (node (lf 8043492070650799079562) (lf 7453376403172240179226) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 990910679573217476) (lf 3359083) (lf 117661971955796)) (node (node (lf 30239724216359) (lf 118760409858116) (lf 30239724216359) (lf 30239724216359)) (lf 1859683) (lf 963856087935942684) (lf 1130511268676403222))) (node (node (node (lf 11074084997) (lf 7231862342004387381256) (lf 11074084997) (lf 11074084997)) (lf 31339772813353) (lf 2023641) (lf 98967589650476)) (node (node (lf 1187981) (lf 108861046964236) (lf 1187981) (lf 1187981)) (lf 120410282221763) (lf 3391797) (lf 8855392018564662329398)) (node (node (lf 1302559) (lf 7453232293481722200100) (lf 1302559) (lf 1302559)) (lf 1777753) (lf 1026906483658555403) (lf 123159664394326)) (node (lf 1333096278779019300) (lf 1603336999258325028) (lf 8855392004271011168284) (lf 138002265882656))) (node (node (node (lf 1630343) (lf 999873890375630856) (lf 1630343) (lf 1630343)) (lf 1597507) (lf 3178761) (lf 125355869110316)) (node (node (lf 46732801187861) (lf 90169885884436) (lf 46732801187861) (lf 46732801187861)) (lf 120960037978252) (lf 3260743) (lf 131953610063926)) (node (node (lf 2617548835) (lf 891803990382542886) (lf 2617548835) (lf 2617548835)) (lf 121510733439131) (lf 12214919222) (lf 131956697071716)) (node (lf 1417261) (lf 15503777959) (lf 11543085096) (lf 1130511270018580522)))) (node (node (node (node (lf 548883) (lf 1130534363252768862) (lf 548883) (lf 548883)) (lf 12148170915) (lf 131407411994831) (lf 589864)) (node (node (lf 81000834017446539126980612) (lf 6125012663782550487052) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1026937276964839618) (lf 3293463) (lf 8486457135990288580660)) (node (node (lf 14563844233) (lf 111060741341206) (lf 14563844233) (lf 14563844233)) (lf 14698602707) (lf 3440987) (lf 15704342600)) (node (node (lf 125905692565667) (lf 13288128568) (lf 125905692565667) (lf 125905692565667)) (lf 53332690034767) (lf 14362402902) (lf 1130512367516958732))) (node (node (node (lf 7158066364012550996100) (lf 7305586267904576503816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 99517816152213) (lf 2056403) (lf 1053965465221333032)) (node (node (lf 1695889) (lf 7305649320498383061004) (lf 1695889) (lf 1695889)) (lf 40136939708425) (lf 3211559) (lf 8633913996089433210934)) (node (node (lf 18143888236565) (lf 909817289648668704) (lf 18143888236565) (lf 18143888236565)) (lf 48934106488855) (lf 3359091) (lf 8634085149367948017748)) (node (node (lf 88859811084653856798556166) (lf 122059079008326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15772459235) (lf 10469310492) (lf 1130525562327777302))) (node (node (node (lf 13221601413) (lf 8781388844198808289288) (lf 13221601413) (lf 13221601413)) (lf 171527639564328) (lf 2056379) (lf 8412553061706957799468)) (node (node (lf 1812111379) (lf 82473304375316) (lf 1812111379) (lf 1812111379)) (lf 8634004080183119200394) (lf 3178809) (lf 8412679167994082541622)) (node (node (lf 2080595991) (lf 882795691481956388) (lf 2080595991) (lf 2080595991)) (lf 53332287332425) (lf 119856096297000) (lf 131955757547606)) (node (lf 90067113590792198824411146) (lf 15369543845) (lf 117658213859356) (lf 1130496975964553252))) (node (node (node (lf 9740061023700435124228) (lf 107761266884616) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 13356277955) (lf 3293449) (lf 8412535051706494795828)) (node (node (lf 12147925139) (lf 7305793440084505690132) (lf 12147925139) (lf 12147925139)) (lf 7449731147) (lf 3162443) (lf 8265096210403906191418)) (node (node (lf 11476967587) (lf 1071947978161717286) (lf 11476967587) (lf 11476967587)) (lf 9224371956933029675162) (lf 1026922976333217803) (lf 1130484879457419272)) (node (lf 11611234469) (lf 1974503) (lf 963869282075574312) (lf 1130522265135022122)))) (node (node (node (node (lf 1204357) (lf 630578716770140168) (lf 1204357) (lf 1204357)) (lf 12282388627) (lf 131407344877774) (lf 1008922871206674472)) (node (node (lf 112711552835717) (lf 84671790792716) (lf 112711552835717) (lf 112711552835717)) (lf 1630279) (lf 3440925) (lf 8855401024664405458996)) (node (node (lf 14496727176) (lf 84666153697306) (lf 14496727176) (lf 14496727176)) (lf 48933972254741) (lf 3375461) (lf 117661435084876)) (node (node (lf 125905692565637) (lf 972888576092618808) (lf 125905692565637) (lf 125905692565637)) (lf 1008928926708973726) (lf 15033491552) (lf 1130496974890811412))) (node (node (node (lf 2483101701) (lf 693629111553441800) (lf 2483101701) (lf 2483101701)) (lf 12148048020) (lf 1728691) (lf 15301640232)) (node (node (lf 1695879) (lf 91268860657676) (lf 1695879) (lf 1695879)) (lf 12101460469257547055112) (lf 3326247) (lf 8412634131997808754742)) (node (node (lf 1279038238836817932) (lf 13153894432) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 122610110881991) (lf 3449251) (lf 8634112170965712289876)) (node (lf 100066766635142) (lf 15504007363) (lf 7527091322972686172188) (lf 1130496975293464602))) (node (node (node (lf 1105927) (lf 91268592222216) (lf 1105927) (lf 1105927)) (lf 12550824107) (lf 3187075) (lf 8412634126500250615852)) (node (node (lf 12013707411) (lf 7231817312605183361044) (lf 12013707411) (lf 12013707411)) (lf 1679437) (lf 3359035) (lf 8634058111277509328950)) (node (node (lf 1302683) (lf 7305793448880598712356) (lf 1302683) (lf 1302683)) (lf 1777877) (lf 126452897726504) (lf 128657491050586)) (node (lf 102815948431523) (lf 13208400238163494748198) (lf 8855464061865049227292) (lf 1130514568150859812))) (node (node (node (lf 79174032212100) (lf 122054918258696) (lf 79174032212100) (lf 79174032212100)) (lf 13624729795) (lf 3293453) (lf 102266661453876)) (node (node (lf 12147925125) (lf 111060607123476) (lf 12147925125) (lf 12147925125)) (lf 13893198023) (lf 3375445) (lf 123157785346106)) (node (node (lf 12013854883) (lf 8191237165519779430438) (lf 12013854883) (lf 12013854883)) (lf 15101305051) (lf 125353654517832) (lf 1130493675550572552)) (node (lf 3154468903) (lf 61030076604459) (lf 1080962874132037672) (lf 138002265882680)))) (node (node (node (node (lf 1335431) (lf 5682263782215928414216) (lf 1335431) (lf 1335431)) (lf 1482805) (lf 811059) (lf 1080980466318344232)) (node (node (lf 7527046280383705464964) (lf 882782497342226444) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 98531217785703672605851654) (lf 3211553) (lf 123157382692916)) (node (node (lf 85232590831888008332066826) (lf 7453223280784909303834) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1531272257522401300) (lf 3539301) (lf 125358016593996)) (node (node (lf 1026915284114751620) (lf 15972810808) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1843297) (lf 15435874315) (lf 137998775877654))) (node (node (node (lf 4630618117) (lf 747672307484590088) (lf 4630618117) (lf 4630618117)) (lf 12282388631) (lf 2023655) (lf 16107044904)) (node (node (lf 1140957193) (lf 7305793435686459179020) (lf 1140957193) (lf 1140957193)) (lf 99739700883462732043010058) (lf 3244331) (lf 8265096208204882935862)) (node (node (lf 86321998758028) (lf 1071967769371164704) (lf 86321998758028) (lf 86321998758028)) (lf 9076798002144061571222) (lf 3383707) (lf 131955623329876)) (node (lf 31338833174565) (lf 1876069) (lf 1008892084880998428) (lf 137999849668640))) (node (node (node (lf 581639) (lf 7305676339897124077576) (lf 581639) (lf 581639)) (lf 1532087) (lf 3252619) (lf 8412679162496524402732)) (node (node (lf 14161207443) (lf 81367618813972) (lf 14161207443) (lf 14161207443)) (lf 121509793800333) (lf 3547567) (lf 8855464076158700388406)) (node (node (lf 1297054836638056464) (lf 111061680865316) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 1558297154224275530) (lf 963869282075574283) (lf 126458870415456)) (node (lf 1053936882281627786) (lf 15504007335) (lf 131951865233436) (lf 1130514568285077542))) (node (node (node (lf 614411) (lf 666609714423037964) (lf 614411) (lf 614411)) (lf 1613893) (lf 3260687) (lf 1026919677798449204)) (node (node (lf 10256777031044682629126) (lf 738672806019235862) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16040714439) (lf 3490133) (lf 1026937269984591944)) (node (node (lf 1351717) (lf 8191264187117543702566) (lf 1351717) (lf 1351717)) (lf 15101305037) (lf 963882476215304203) (lf 1130514566271811592)) (node (lf 1974445) (lf 1126030764498763946) (lf 981884780365135912) (lf 16845946950))))) (node (node (node (node (node (lf 286725) (lf 1130534361910591562) (lf 286725) (lf 286725)) (lf 3959857203) (lf 62129856929895) (lf 112155286896680)) (node (node (lf 1155085) (lf 7453160222693544607756) (lf 1155085) (lf 1155085)) (lf 117111747289283) (lf 3162391) (lf 7896161325630509187124)) (node (node (lf 10134659209) (lf 909809593067438102) (lf 10134659209) (lf 10134659209)) (lf 6107603027) (lf 3473751) (lf 15033172040)) (node (node (lf 88253503491431971867082756) (lf 13153894456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8265136760400524181660) (lf 14228185172) (lf 1130494775330652172))) (node (node (node (lf 1335443) (lf 6051207670890045292552) (lf 1335443) (lf 1335443)) (lf 11363446580124630417428) (lf 2023635) (lf 1053962166686400552)) (node (node (lf 1187979) (lf 6272631652368769122316) (lf 1187979) (lf 1187979)) (lf 1035945575395639430) (lf 3260709) (lf 128654940913716)) (node (node (lf 8043618172539944263818) (lf 111061009776666) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 990910679573217428) (lf 3285391) (lf 119860995244116)) (node (node (lf 56628540153895) (lf 122058944790596) (lf 56628540153895) (lf 56628540153895)) (lf 6913040483) (lf 981870486713860124) (lf 1130512368188047382))) (node (node (node (lf 13221568645) (lf 7453223270889304653832) (lf 13221568645) (lf 13221568645)) (lf 1405154423445291048) (lf 2015448) (lf 819749695013699628)) (node (node (lf 1187977) (lf 111060070252556) (lf 1187977) (lf 1187977)) (lf 129206375243971) (lf 3473717) (lf 116560447045686)) (node (node (lf 2214846491) (lf 91270471270436) (lf 2214846491) (lf 2214846491)) (lf 53332287348821) (lf 10469212171) (lf 8855464093750886432854)) (node (lf 1333088032240467976) (lf 195719848296484) (lf 116558702215196) (lf 2056224))) (node (node (node (lf 1122313) (lf 1071931485487300616) (lf 1122313) (lf 1122313)) (lf 4765294659) (lf 3211529) (lf 819754093060210740)) (node (node (lf 10182836931262867980292) (lf 91269397528596) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1695823) (lf 3408201) (lf 954865381221662778)) (node (node (lf 2885984291) (lf 909818389160460326) (lf 2885984291) (lf 2885984291)) (lf 122610245066907) (lf 102259413696523) (lf 131956831289446)) (node (lf 24741897609229) (lf 131407143297191) (lf 98960878764072) (lf 1130512369530224682)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5460866824533992112136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12148170899) (lf 131957436268774) (lf 954875276826345512)) (node (node (lf 81000834017453136398098442) (lf 693631312187310092) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 954875284410613892) (lf 3162395) (lf 116560312827956)) (node (node (lf 10067542152) (lf 122055857782806) (lf 10067542152) (lf 10067542152)) (lf 14698569923) (lf 3539291) (lf 16107044936)) (node (node (lf 125906229436579) (lf 972886377069330488) (lf 125906229436579) (lf 125906229436579)) (lf 53332690001999) (lf 14630838362) (lf 1130514566540247052))) (node (node (node (lf 1089541) (lf 7453160220494521352200) (lf 1089541) (lf 1089541)) (lf 12148162724) (lf 2056371) (lf 15033172008)) (node (node (lf 1302667) (lf 7453223273088327909388) (lf 1302667) (lf 1302667)) (lf 48933166964745) (lf 3227943) (lf 1026920777310076982)) (node (node (lf 18143888236557) (lf 91263223513120) (lf 18143888236557) (lf 18143888236557)) (lf 52232641372183) (lf 3424627) (lf 123159530176596)) (node (node (lf 88859811120682653817520134) (lf 122059347443786) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 15369789635) (lf 6641602571436743295004) (lf 1130534358420930582))) (node (node (node (lf 11074183301) (lf 6272640657369000624136) (lf 11074183301) (lf 11074183301)) (lf 1531963) (lf 2056413) (lf 954857684640268332)) (node (node (lf 1812127763) (lf 6051225691885624573972) (lf 1812127763) (lf 1812127763)) (lf 8634058124478226456714) (lf 3211577) (lf 8486466144289054965814)) (node (node (lf 6375596059) (lf 909817289648832548) (lf 6375596059) (lf 6375596059)) (lf 15101272279) (lf 123154362794024) (lf 123159932829786)) (node (lf 90068884478223274941366282) (lf 125909249589412) (lf 8412724189696705167388) (lf 137999715598372))) (node (node (node (lf 9740205138888510980100) (lf 108860778528776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 13624713411) (lf 3178765) (lf 8486322028001467220020)) (node (node (lf 10537312389) (lf 107762072190996) (lf 10537312389) (lf 10537312389)) (lf 6375989319) (lf 3195211) (lf 116560715481146)) (node (node (lf 12013838499) (lf 7305793449980110340134) (lf 12013838499) (lf 12013838499)) (lf 9224371956933029609626) (lf 12483354682) (lf 1130485978969063432)) (node (lf 11611234445) (lf 1974501) (lf 1008905279020367912) (lf 1130525563669954602)))) (node (node (node (node (lf 1335429) (lf 6124949611188743929864) (lf 1335429) (lf 1335429)) (lf 12550824099) (lf 1974385) (lf 1026937269984591912)) (node (node (lf 112711552966797) (lf 738667307118886924) (lf 112711552966797) (lf 112711552966797)) (lf 56630151028807) (lf 3490077) (lf 117659824472116)) (node (node (lf 1269787) (lf 882790193923620890) (lf 1269787) (lf 1269787)) (lf 1531272257522516036) (lf 3391845) (lf 119860458373196)) (node (node (lf 125906229436549) (lf 999910174259494968) (lf 125906229436549) (lf 125906229436549)) (lf 1008928926708908190) (lf 15033171979) (lf 1130514567077117972))) (node (node (node (lf 4630585349) (lf 6051225685288554807304) (lf 4630585349) (lf 4630585349)) (lf 1499191) (lf 1126035161941164210) (lf 1053968763756265512)) (node (node (lf 1695903) (lf 93467883945996) (lf 1695903) (lf 1695903)) (lf 1663051) (lf 3408169) (lf 8855355989767643299894)) (node (node (lf 121506572230805) (lf 909835981346619424) (lf 121506572230805) (lf 121506572230805)) (lf 119311441649815) (lf 3187075) (lf 8855473099850629562452)) (node (lf 126455045701766) (lf 15504007331) (lf 8633895967397272535068) (lf 137999044509722))) (node (node (node (lf 73735) (lf 8781397851398063046664) (lf 73735) (lf 73735)) (lf 12550824091) (lf 3195139) (lf 8265096202707324796972)) (node (node (lf 14161191059) (lf 7453178241490100633620) (lf 14161191059) (lf 14161191059)) (lf 42336231399437) (lf 3506491) (lf 119858981978166)) (node (node (lf 14966579355) (lf 107763145932836) (lf 14966579355) (lf 14966579355)) (lf 1843417) (lf 1105960) (lf 131956025983066)) (node (lf 129205167038635) (lf 13208400242012120989734) (lf 125354795368476) (lf 1130525563267301412))) (node (node (node (lf 106507) (lf 130851011411976) (lf 106507) (lf 106507)) (lf 14161600707) (lf 3162383) (lf 918833285130944564)) (node (node (lf 14295670933) (lf 118757188632596) (lf 14295670933) (lf 14295670933)) (lf 14966972619) (lf 3391829) (lf 8855464078357723643962)) (node (node (lf 15235080355) (lf 108862791794726) (lf 15235080355) (lf 15235080355)) (lf 14832853205) (lf 1105992) (lf 1130494775062216712)) (node (lf 7449468971) (lf 1630363545429098538) (lf 12080021544) (lf 2056248)))) (node (node (node (node (lf 1597575) (lf 666607513789169672) (lf 1597575) (lf 1597575)) (lf 31339638579221) (lf 679987) (lf 14227767336)) (node (node (lf 7527046286980976582794) (lf 891789696731185164) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 98531217821735768159698950) (lf 3244321) (lf 8486529193584326639668)) (node (node (lf 102814874558611) (lf 747682204297248794) (lf 102814874558611) (lf 102814874558611)) (lf 121510599237829) (lf 3359079) (lf 128656551526476)) (node (node (lf 1026919682161262724) (lf 1071975465952673848) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 123710025212121) (lf 16107233392) (lf 1130493676490096662))) (node (node (node (lf 2483200005) (lf 909801896485847048) (lf 2483200005) (lf 2483200005)) (lf 12282290327) (lf 2023639) (lf 6862999537914772619308)) (node (node (lf 2214731789) (lf 7453367388276404027404) (lf 2214731789) (lf 2214731789)) (lf 99740291233317385855918090) (lf 3309867) (lf 8412670160794827784246)) (node (node (lf 120956816408724) (lf 6272640672762163413028) (lf 120956816408724) (lf 120956816408724)) (lf 9076770979996205891734) (lf 85771235426332) (lf 8634058128869695373398)) (node (lf 22542605918217) (lf 195719848542276) (lf 1080949679992668188) (lf 138000118136864))) (node (node (node (lf 1122439) (lf 93467615510536) (lf 1122439) (lf 1122439)) (lf 1532063) (lf 3260675) (lf 119858310889516)) (node (node (lf 12013756563) (lf 882786895388737556) (lf 12013756563) (lf 12013756563)) (lf 120960038027460) (lf 3162439) (lf 125356540198966)) (node (node (lf 10625756950164884652048) (lf 8191264186018032074788) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1558297154224275482) (lf 1026919677798285323) (lf 128657893703776)) (node (lf 1053944578930204810) (lf 16040911047) (lf 837764092583575592) (lf 16845684774))) (node (node (node (lf 1155211) (lf 7453151215494289850380) (lf 1155211) (lf 1155211)) (lf 46734412161093) (lf 3293455) (lf 12080185396)) (node (node (lf 10256777044239291965446) (lf 7231862349700968775702) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 16040845519) (lf 3539285) (lf 14227767368)) (node (node (lf 29140078370853) (lf 122056931524646) (lf 29140078370853) (lf 29140078370853)) (lf 15101304989) (lf 1008918473160097803) (lf 16845438984)) (node (lf 1974417) (lf 1126030764498567338) (lf 1008906378532012072) (lf 1130525565549002822))))) (node (node (node (node (node (lf 155659) (lf 16846143582) (lf 155659) (lf 155659)) (lf 12282405043) (lf 62129856929839) (lf 116553870278696)) (node (node (lf 80999653353768227677749252) (lf 82472767504396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 125907840311491) (lf 3227927) (lf 8265096207105371308084)) (node (node (lf 14563860629) (lf 10066788374) (lf 14563860629) (lf 14563860629)) (lf 6107619411) (lf 3490135) (lf 15301640264)) (node (node (lf 88255274414891845003001860) (lf 999906875724562488) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1826911) (lf 14227767307) (lf 1130496974353940492))) (node (node (node (lf 1597587) (lf 6272568599774962565128) (lf 1597587) (lf 1597587)) (lf 1387137825643986964) (lf 2023603) (lf 14630469672)) (node (node (lf 1187975) (lf 738667308461096972) (lf 1187975) (lf 1187975)) (lf 1035945575865442438) (lf 3309861) (lf 131953475846196)) (node (node (lf 8043618172539877081226) (lf 8191264180520473935898) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1761367) (lf 3342703) (lf 8412724220483030745172)) (node (node (lf 56628540203047) (lf 111063962566726) (lf 56628540203047) (lf 56628540203047)) (lf 7181475939) (lf 1008892084880736284) (lf 1130514567211335702))) (node (node (node (lf 10000375941) (lf 90169080578056) (lf 10000375941) (lf 10000375941)) (lf 171527639580724) (lf 2056427) (lf 7822239236948668891180)) (node (node (lf 1204243) (lf 7231799298206673846292) (lf 1204243) (lf 1204243)) (lf 129207314784459) (lf 3506485) (lf 8043744286519220420662)) (node (node (lf 2214846487) (lf 8191102056431446442020) (lf 2214846487) (lf 2214846487)) (lf 48934106603593) (lf 9060286504) (lf 126458199326806)) (node (lf 58827831877675) (lf 15369789637) (lf 8265105201110486532124) (lf 138003608223776))) (node (node (node (lf 40134925950981) (lf 7305793433487435923464) (lf 40134925950981) (lf 40134925950981)) (lf 5033730115) (lf 3227913) (lf 7822239241346715402292)) (node (node (lf 10182981046450943836164) (lf 909808493555810324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 5302214727) (lf 3457353) (lf 1008908577555415098)) (node (node (lf 2886000675) (lf 11140530214) (lf 2886000675) (lf 2886000675)) (lf 120410684874907) (lf 954865381221548043) (lf 131957099724906)) (node (lf 164929764409380) (lf 9076870067985174806694) (lf 918833285130780712) (lf 1130514568553513002)))) (node (node (node (node (lf 1106053) (lf 5534653800828964536328) (lf 1106053) (lf 1106053)) (lf 12550856883) (lf 131957436268750) (lf 1026932871938015272)) (node (node (lf 95118293049477) (lf 7231817308207136849932) (lf 95118293049477) (lf 95118293049477)) (lf 1026937276495052932) (lf 3195163) (lf 8412679166894570913844)) (node (node (lf 14496743572) (lf 738675003700281370) (lf 14496743572) (lf 14496743572)) (lf 14698569875) (lf 3318163) (lf 8265096220299510841420)) (node (node (lf 99517413499013) (lf 1071965570347876408) (lf 99517413499013) (lf 99517413499013)) (lf 1008928926708973774) (lf 14630469643) (lf 16845471756))) (node (node (node (lf 872488965) (lf 82472499068936) (lf 872488965) (lf 872488965)) (lf 12148162708) (lf 1859795) (lf 1053967664244621352)) (node (node (lf 1695883) (lf 8191093036038052151308) (lf 1695883) (lf 1695883)) (lf 48933166948361) (lf 3260711) (lf 12214403126)) (node (node (lf 15944730714125) (lf 111055640920096) (lf 15944730714125) (lf 15944730714125)) (lf 103367511432038939215151174) (lf 3506547) (lf 8855464092651374805076)) (node (node (lf 88859811120685952419553286) (lf 122060286967896) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 15369789603) (lf 8412490002516081475612) (lf 137999044313114))) (node (node (node (lf 13221666949) (lf 747672308692598792) (lf 13221666949) (lf 13221666949)) (lf 172627285393434) (lf 2048220) (lf 1026915279751938092)) (node (node (lf 10134659219) (lf 6125012668180596998164) (lf 10134659219) (lf 10134659219)) (lf 8634058123378647646346) (lf 3277113) (lf 8855401025763917086774)) (node (node (lf 6375596055) (lf 11006312484) (lf 6375596055) (lf 6375596055)) (lf 1777879) (lf 123154631229480) (lf 125358956118106)) (node (lf 90068884532267570048622602) (lf 1892455) (lf 8855446047466539712540) (lf 1130511269615927332))) (node (node (node (lf 9740205152082650513412) (lf 111059801817096) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 14161584323) (lf 3195149) (lf 8855256909476329340980)) (node (node (lf 12147990677) (lf 8191237155624174780436) (lf 12147990677) (lf 12147990677)) (lf 7449731143) (lf 3342667) (lf 117660227125306)) (node (node (lf 15235063971) (lf 7453367402570055188518) (lf 15235063971) (lf 15235063971)) (lf 9224362949183415074970) (lf 12482723851) (lf 1130488177992351752)) (node (lf 11611185293) (lf 16108011748) (lf 1026919677798285352) (lf 1130534359763107882)))) (node (node (node (node (lf 1597573) (lf 630578718380752904) (lf 1597573) (lf 1597573)) (lf 12550824083) (lf 1974511) (lf 1035944469373550632)) (node (node (lf 6346382602072256233604) (lf 747674506507845644) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 56630687899719) (lf 3522845) (lf 119858847760436)) (node (node (lf 50029725442067) (lf 909811792090497050) (lf 50029725442067) (lf 50029725442067)) (lf 1531272257522515988) (lf 3457381) (lf 8412724216084984234060)) (node (node (lf 810742502000967812) (lf 14496235576) (lf 810742502000967812) (lf 810742502000967812)) (lf 1008928926440472734) (lf 1080989264223535204) (lf 1130525562193559572))) (node (node (node (lf 1409392645) (lf 693629113164054536) (lf 1409392645) (lf 1409392645)) (lf 31339772698647) (lf 7986798679) (lf 15435874344)) (node (node (lf 927828394321723526) (lf 909804095509299212) (lf 927828394321723526) (lf 927828394321723526)) (lf 50032947060803) (lf 3162411) (lf 112162400469046)) (node (node (lf 121506572230797) (lf 13556596768) (lf 121506572230797) (lf 121506572230797)) (lf 122609976533143) (lf 3219847) (lf 126458065109076)) (node (lf 1035927981061849222) (lf 15772442819) (lf 8855256896282189807644) (lf 16845586458))) (node (node (node (lf 188423) (lf 765686707202113544) (lf 188423) (lf 188423)) (lf 12550758555) (lf 3219847) (lf 8412670155297269645356)) (node (node (lf 10403111059) (lf 738671705165398036) (lf 10403111059) (lf 10403111059)) (lf 182524098199620) (lf 3522875) (lf 8412724203990356328502)) (node (node (lf 1302679) (lf 8191237164420267802660) (lf 1302679) (lf 1302679)) (lf 1794139) (lf 98960878764043) (lf 8855464099248444571744)) (node (lf 129205167022243) (lf 16040911075) (lf 8855473069064303984668) (lf 1130534359360454692))) (node (node (node (lf 221195) (lf 6051198665889813790732) (lf 221195) (lf 221195)) (lf 15235342531) (lf 3211535) (lf 954862082686779444)) (node (node (lf 7822230220957683957892) (lf 7453178242589612261398) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040714443) (lf 3424597) (lf 13690830920)) (node (node (lf 12013887651) (lf 8191246172719034187814) (lf 12013887651) (lf 12013887651)) (lf 14832853197) (lf 589835) (lf 137997836550152)) (node (lf 7449468967) (lf 131407411765419) (lf 954863182198259752) (lf 138003608223800)))) (node (node (node (node (lf 1204363) (lf 7453151213295266594824) (lf 1204363) (lf 1204363)) (lf 31339638464533) (lf 1666396739890462770) (lf 1053959967663112232)) (node (node (lf 7527046286980775231620) (lf 909804095509102604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 127007486173379) (lf 3277089) (lf 125356405981236)) (node (node (lf 120409073885339) (lf 909811792090693658) (lf 120409073885339) (lf 120409073885339)) (lf 119311307415701) (lf 3408231) (lf 131955086458956)) (node (node (lf 1026919682631049348) (lf 1071978764487606328) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 15101313244) (lf 774704900767809564) (lf 1130496975025029142))) (node (node (node (lf 9463472261) (lf 6272631650169745866760) (lf 9463472261) (lf 9463472261)) (lf 16577388695) (lf 2023607) (lf 7896017206044386557996)) (node (node (lf 2214731785) (lf 107761535320076) (lf 2214731785) (lf 2214731785)) (lf 99740291233317385788735498) (lf 3375405) (lf 8486457137089800208438)) (node (node (lf 120956816408716) (lf 747687701855387684) (lf 120956816408716) (lf 120956816408716)) (lf 9076798002144061472918) (lf 963856087935844363) (lf 119861129461846)) (node (lf 31338833174537) (lf 195719848542244) (lf 10469572636) (lf 16844783648))) (node (node (node (lf 1237127) (lf 8781415865796572561416) (lf 1237127) (lf 1237127)) (lf 1499295) (lf 3285391) (lf 8412724198492798189612)) (node (node (lf 14161240211) (lf 909808493555613716) (lf 14161240211) (lf 14161240211)) (lf 112713499443340) (lf 3211591) (lf 126456051843126)) (node (node (lf 1297089471455674384) (lf 130852890460196) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 1558295504352788506) (lf 12080701492) (lf 131956428636256)) (node (lf 8633913990596238000266) (lf 16040911015) (lf 1008900880973791272) (lf 1130525563401519142))) (node (node (node (lf 1269899) (lf 81373255860236) (lf 1269899) (lf 1269899)) (lf 55530505183301) (lf 3326223) (lf 7822338320538517733428)) (node (node (lf 84023517546408279781031942) (lf 7453223278585886048278) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1071978770998051014) (lf 3359063) (lf 1008923970718318664)) (node (node (lf 55528357437477) (lf 11408965674) (lf 55528357437477) (lf 55528357437477)) (lf 14832804045) (lf 1026932871938015243) (lf 1130525561388253192)) (node (lf 16107536528) (lf 1126029114627145898) (lf 12214255656) (lf 1130534361642156102))))) (node (node (node (node (node (lf 286739) (lf 16846274670) (lf 286739) (lf 286739)) (lf 12550840499) (lf 110620845065368920025317422) (lf 125351037042728)) (node (node (lf 81000833945388945089052676) (lf 6051225687487578062860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 125907840311429) (lf 3277079) (lf 8412670159695316156468)) (node (node (lf 14563860617) (lf 107762206408726) (lf 14563860617) (lf 14563860617)) (lf 14295916739) (lf 3359067) (lf 15435874376)) (node (node (lf 99517413499043) (lf 1071964470836232248) (lf 99517413499043) (lf 99517413499043)) (lf 53332690034775) (lf 1008923970718318603) (lf 137998104985612))) (node (node (node (lf 1597603) (lf 675614714654539784) (lf 1597603) (lf 1597603)) (lf 1387139475112755220) (lf 2056419) (lf 1026943867054456872)) (node (node (lf 1302673) (lf 7231862344203410636812) (lf 1302673) (lf 1302673)) (lf 48933166964805) (lf 3162407) (lf 837769591081353270)) (node (node (lf 1286173) (lf 8781559990880253329434) (lf 1286173) (lf 1286173)) (lf 52232775720983) (lf 3482023) (lf 8486511196778003169364)) (node (node (lf 88858040197222780681601030) (lf 118760544075846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7181492323) (lf 1026906483658653724) (lf 16845553686))) (node (node (node (lf 11074117765) (lf 8191093033839028895752) (lf 11074117765) (lf 11074117765)) (lf 171527639580712) (lf 2056411) (lf 8412535047308448284716)) (node (node (lf 1543675923) (lf 7453160227091591118868) (lf 1543675923) (lf 1543675923)) (lf 129206509461699) (lf 3522869) (lf 8265105215404137693238)) (node (node (lf 6375612447) (lf 8781397866791225835556) (lf 6375612447) (lf 6375612447)) (lf 53332287348809) (lf 117656804573224) (lf 128657222615126)) (node (lf 58827831894059) (lf 15369789605) (lf 8855401011470265925660) (lf 138004682096672))) (node (node (node (lf 40134926016521) (lf 7453367386077380771848) (lf 40134926016521) (lf 40134926016521)) (lf 5033746499) (lf 3260681) (lf 7896026217641687826484)) (node (node (lf 10537312403) (lf 9932570644) (lf 10537312403) (lf 10537312403)) (lf 6375989323) (lf 3490121) (lf 12482838586)) (node (node (lf 11208532131) (lf 999890383050047526) (lf 11208532131) (lf 11208532131)) (lf 9224371956933029675210) (lf 963872580610506763) (lf 1130480481410842632)) (node (lf 1351104630041640972) (lf 1892581) (lf 954862082686615592) (lf 16845717546)))) (node (node (node (node (lf 1138821) (lf 5682227753418909384712) (lf 1138821) (lf 1138821)) (lf 12282388643) (lf 131957436235982) (lf 963886874261880872)) (node (node (lf 112710479093893) (lf 7453178237092054122508) (lf 112710479093893) (lf 112710479093893)) (lf 1026937276964839556) (lf 3244315) (lf 8486466143189543338036)) (node (node (lf 14496743560) (lf 747682203089240090) (lf 14496743560) (lf 14496743560)) (lf 8043744303020015894674) (lf 3514795) (lf 116561923440716)) (node (node (lf 125906229502117) (lf 13556596792) (lf 125906229502117) (lf 125906229502117)) (lf 8265145767599913156766) (lf 1026943869671735392) (lf 1130525561656688652))) (node (node (node (lf 1409359877) (lf 8781325793804024987656) (lf 1409359877) (lf 1409359877)) (lf 99517749035156) (lf 1859763) (lf 1080989262411497512)) (node (node (lf 1302663) (lf 747674507715854348) (lf 1302663) (lf 1302663)) (lf 1477229061188665412) (lf 3309863) (lf 7822338321638029361206)) (node (node (lf 18143888187405) (lf 458784) (lf 18143888187405) (lf 18143888187405)) (lf 103367511405016791359471638) (lf 3252619) (lf 125358553464916)) (node (lf 88859811120685952352403462) (lf 15772475619) (lf 8412526031313100505116) (lf 1130493676758532122))) (node (node (node (lf 13221798021) (lf 7453232278088559411208) (lf 13221798021) (lf 13221798021)) (lf 1414162721943142426) (lf 925793) (lf 11543314476)) (node (node (lf 10403094675) (lf 693635710233821204) (lf 10403094675) (lf 10403094675)) (lf 8634058124478159274122) (lf 3309881) (lf 117659958689846)) (node (node (lf 10671579287) (lf 999889283538419748) (lf 10671579287) (lf 10671579287)) (lf 15101272277) (lf 125353654517800) (lf 126458467762266)) (node (lf 90068884532267569981440010) (lf 61029808136231) (lf 123155772080156) (lf 1130512369127571492))) (node (node (node (lf 9740205152083120300038) (lf 118756383326216) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15235326147) (lf 3244301) (lf 100067638165556)) (node (node (lf 14295474325) (lf 108861583835156) (lf 14295474325) (lf 14295474325)) (lf 7449862223) (lf 3457357) (lf 119859250413626)) (node (node (lf 11476983971) (lf 107763280150566) (lf 11476983971) (lf 11476983971)) (lf 9224371956382669815962) (lf 123151745351691) (lf 137997836353544)) (node (lf 95119165653132) (lf 1925227) (lf 1035926877187244072) (lf 138001997414456)))) (node (node (node (node (lf 1204359) (lf 76974940848136) (lf 1204359) (lf 1204359)) (lf 6863008549520194945170) (lf 811091) (lf 1053958868151468072)) (node (node (lf 7526974222789667537028) (lf 76969572302860) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 98530627489893313900199942) (lf 3178785) (lf 8412724202890844700724)) (node (node (lf 50031738724379) (lf 738675005042491418) (lf 50031738724379) (lf 50031738724379)) (lf 1531270608053633044) (lf 3506533) (lf 123158993305676)) (node (node (lf 1026919682631049378) (lf 14898937912) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1004422578034032798) (lf 15436144742) (lf 1130488178931875862))) (node (node (node (lf 2483134469) (lf 84671522357256) (lf 2483134469) (lf 2483134469)) (lf 12282388647) (lf 7986667575) (lf 15704342568)) (node (node (lf 1187857) (lf 9395699724) (lf 1187857) (lf 1187857)) (lf 58829979623499) (lf 3195179) (lf 7896161326730020814902)) (node (node (lf 121506572181645) (lf 999910174259494944) (lf 121506572181645) (lf 121506572181645)) (lf 8191327264458147414166) (lf 3416479) (lf 128657088397396)) (node (lf 126456052375686) (lf 15772442787) (lf 102265050841116) (lf 1130534358689366042))) (node (node (node (lf 319495) (lf 7231889363602151653384) (lf 319495) (lf 319495)) (lf 1126002723126591642) (lf 3227907) (lf 116559775957036)) (node (node (lf 12013723795) (lf 747678904554356756) (lf 12013723795) (lf 12013723795)) (lf 121509793849541) (lf 3350935) (lf 123157516910646)) (node (node (lf 1826975) (lf 108862657576996) (lf 1826975) (lf 1826975)) (lf 52232909840411) (lf 954862082686615563) (lf 125359358771296)) (node (lf 837764100167843978) (lf 15504007367) (lf 126454307012636) (lf 1130496976098770982))) (node (node (node (lf 352267) (lf 6124985642184786214924) (lf 352267) (lf 352267)) (lf 14161633475) (lf 3244303) (lf 1008905279020531764)) (node (node (lf 10256632915856606773254) (lf 909809593067241494) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 14966972615) (lf 3473749) (lf 1008922871206674504)) (node (node (lf 15235113123) (lf 111061815083046) (lf 15235113123) (lf 15235113123)) (lf 14832853149) (lf 1138760) (lf 1130512367248523272)) (node (lf 1417361) (lf 1126030764498763978) (lf 963870381587218472) (lf 1130514570432561222)))) (node (node (node (node (lf 1335435) (lf 81372987424776) (lf 1335435) (lf 1335435)) (lf 1387139475112869924) (lf 2056439) (lf 1080981565829988392)) (node (node (lf 385041) (lf 9395503116) (lf 385041) (lf 385041)) (lf 963883583311200390) (lf 3195173) (lf 8855473082258443518004)) (node (node (lf 6862900449933387776138) (lf 10335223834) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 121510330671253) (lf 3457383) (lf 8855401042256591503444)) (node (node (lf 1368103) (lf 108864805060676) (lf 1368103) (lf 1368103)) (lf 15101296856) (lf 810733698323644444) (lf 137998776074262))) (node (node (node (lf 10000343173) (lf 738665109437841416) (lf 10000343173) (lf 10000343173)) (lf 1107986125593821334) (lf 16577781943) (lf 8264952087519248678956)) (node (node (lf 9731940489) (lf 7453376395475658784780) (lf 9731940489) (lf 9731940489)) (lf 113813212455107) (lf 3522861) (lf 8634031089679745056822)) (node (node (lf 120956816359564) (lf 7231871364596804927524) (lf 120956816359564) (lf 120956816359564)) (lf 9076798001593970114710) (lf 1008892084880637963) (lf 8412724221582542372950)) (node (lf 31338833158153) (lf 1603336999258325028) (lf 112160655638556) (lf 138001997414432))) (node (node (node (lf 1368199) (lf 9127264264) (lf 1368199) (lf 1368199)) (lf 12483739806) (lf 3318163) (lf 123156845821996)) (node (node (lf 1220629) (lf 9932374036) (lf 1220629) (lf 1220629)) (lf 120960038027404) (lf 3227975) (lf 8855491097756464660534)) (node (node (lf 1335331) (lf 765703199876530214) (lf 1335331) (lf 1335331)) (lf 121510733439179) (lf 12080021515) (lf 128658162139236)) (node (lf 1053944578863022218) (lf 16577781959) (lf 1053936877918584872) (lf 138000118251562))) (node (node (node (lf 1400971) (lf 675616912067182604) (lf 1400971) (lf 1400971)) (lf 55531042054213) (lf 3195157) (lf 8412634130898297126964)) (node (node (lf 12282159251) (lf 747680005273993238) (lf 12282159251) (lf 12282159251)) (lf 1728595) (lf 3408215) (lf 14362001480)) (node (node (lf 55528894308389) (lf 999892582073303082) (lf 55528894308389) (lf 55528894308389)) (lf 14832803997) (lf 963886874261880843) (lf 1130485979237498892)) (node (lf 1466419) (lf 9224444022773874507946) (lf 963872580610506792) (lf 16845979722))))))
set_option maxRecDepth 524288 in
private def p14695 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa5e3f183570fd5072651c8157039205543d68489146e000429b8a110282014c3d780a109c2121c3de41c982ae05543d68489146e000429b8a110282014c40381c9014207cc14b80cb0f3907263cd81c901961e823cdc1550f5a122408a8157052e1e6a3d7c291088e107c214833f0f72201a270c155146e000429b8a11028211d429a848d0232121e06587a6852f000429b8141016602ac0298447088a201c0f9879d0fd60cac1ab87b30fca121c167852304c209ac270829705521f820e4c4770a5e12142398533092e05540a0815903911e860aa87ad000202cc05780ab088e11143d483570f4a0b3c3d7826b0f411ef60ab8489100e055414880010a6e111c20f8429067e1e6c3dcc1f30f3a1fac3cfc32b0e791e6e0aa8001024e1eb451b85371422050402980a108e611dc299852f08c212140e4812b0efe1ecc19587f50f1e286c3e98787837e27da3bfc0530f3e1dfc50d879b006206fc03441c98282014c3c38799065603e2031ca37000214dc50881c9039a058c3ea87d307e2018a3c8c7bb02521e423d9c05301f11ec61f882bc8f5f11dc29784df04c2009c02982a914260a623d6c48905da201a3c3c1570f890f8e22283e2895f2724400448994020002241c473014100060aa80010f4d06760ce81a88003000424180b3088a12bc24481f103ea1eec3e389fd03f21032244ca370f5a122411a87bc895f06f43de448980a605043fe84af0a1a122407b44838f7200063ed8001046a1fca000c0bd146e050424180010f5e07743d881f1000e06f43d94483828202f402980cb01ee28d42418487024e04ac299852308c212b43c387b780a606ec01880688f0f02f40a087b70f021e1c0ee81bd0f0a07c400347b794361fb40de87ca882302cc0d5c4451481000605e8a37028202cc029844503760584003800103ea14343db84af03560f3420847ed817a05040598053088a001c03481f103ea000c0d58a43079a10443f64a1d8a6e1f9a3e6c0b3088a0b9417487fb10120f8e1f1841080c702cc055805300c6111c22287d113920b3c3e7826104d60cac3e6829694270f340d94a018166111451347fd8156111422489f9034e28743dd400780a6000428684af034e001c0018a008003014c234848900010bbe17787fc835b284c0d64a49817a1f0a523c44908fd123e50b848e8977143425d4a45882a102a0eec16903b9290e03d8445089207ac0ed4a41882a103251fc475014114de03f853683bb1114224807f03d2077251eca1502b103de06580f686b70c141c3835a947701dc0e449e793ce033c09f4537888a112429b4a398f6a28de0318125145a042a51ac053017a05140ac80f7142e126a238c4bb0a1a11c250dc07b018207b450d453782de077a23dc47b014113ce29b84f29467080c110424d84060932518c203043d11fe0a8825e824b053c092446388fe14d4231439187221db2517c0bf144128b60678a02944f0f742084803814e02ac4014797944e1e5c0a187989417072c0508a0b096d12d629984b48fc7111c22287e513921f8a515c52f0955285624d84658a5e119207ec0550142285407e44d18a721342514c0b304bd289e0a281490f5911b629a846c866b1fe419a88048a53107429485109437011c04a44a980ee015c0b28a1b039612a4512c535096d284e50984aa9447015c50d433585ee0cd2510c07b007a025250fc477014128760af81de943705940d44335888e0cd41cb412580fa0492062c0c50196280c3d8400180d2000407b445d8196117250cc05501ed117622e80a0942f14bc2424a15890a284e297847688bb117423c4a1180ea01dc3d84a0f8a66120a228c05508a127de02a8031017a01a405089f708c11f363e6877105521f3a506c12702b1117622e848701ed129e0a480f6893314cc253445588aa12640ac44db8a66136a505c53508e9282624b815a88bf117c23d4a07816a0b8c0ac80a113ee125a091c07d02452816224825e88b310ac20f805d00be08fc4fa445181960284239847508ee114422a8459092e1234242815b02320e1c07c4a0382a2279a500c0f700d2120c299846093ff056407184990a6a11fa294c5390a5127f6224844500fe076a22fc1a708be12ba0cec4af0142117c23d41258892111c0924197832e004c0ce49fb80fa04924fcc165034d049606a812493ef14cc2394803808a02523fec447088a0bac17387fd1392200a4fac449015e097a4f9c44913e3029c12f49ef80be059c0d849ed80be059c0d949eb802a009c0ca49e9818607f24f3c449088e05ce03e812482e305c40b98432898314dc26049e5886a0a5419649e3840a08b24f0c43d0885270e4e1802893bf03b44eec207045903ce079822c93b7124427ac53109e9276627885078a72141a295c41d0a1214c429549d7865a275627884fd8a7213f24e9c1fb016927461a289cf86020c4a4e6c011004a0a2a4e5c25700fe05a40ec49c981020bc413882ce84af112412b43df8a46121a1ebc3d707be10ca4e3c2070455271605680b10051270e0b5816d0865270603082f1053d26fe17d80b4937b034c18749bb86f20b824dcc05b018601c24dbc05b00e10cf6074818700510cde19e8423066d0e463bc83570ef90e361c880b3071926d61c0844c8a2714dc28949b3856e0d724d8c0dd02410d661c3830506b126be1a38295055d) (q (ReplayFast.packedGroup 6 0x1c2092c0010ef503f62918480800328dc00040c5824a08fc523406380c61eaa000c0010f69018e1f8879c8007136c230400194920004001806305c603f41f182ef100e0ba406240fd85c60b9417580c5888e20143ff815d0725018e0018001056a000c29b80750002014c224806304be08cc11d80c507c6201c07e87e6818b01d402987e7018a03f60f980a108ee14bc2428053035d031640382f90ff1018e0018537018a01d400084470892097c119823b035a06ac40382970196076c0318397143a0c940f980fc835b000c000844904be08ec1198537018a01d402981c7100e0a5c0ed806305e61f9c3ff81f30359076e148841f08520e1419f81da852f000c000844904be08ec3d341ad814206b414b847483b7111c3cf41c7852201d4223841f088a10a417d81db067e1f9c3d380f701960cac39d81c701f9076e17d8804835b099c3d8406380c61faa07bc44708921bba037c05300dd000e000842b083e112412f823f00060b8c0d5880705de0bb419a40038fb6076c06280f7035a201c03a8002835b00042238445081a0aec3f981bd0a91000e00187f281ef076c07b880700ea1fcc3ed80038002112412f823300a607d4050847308ee14cc29784610956014c0de80690006069a07bc0010892097c11980c500ea044c029844b088e0bec16787f30fb61f0c0de80f7035a07c423e8083025604f42d141ad835a0282167c14b08090b360f889f881ef111407b42cb89ba0a5e29a84ea81ef0f3452240c59492111c062800101ee0e4c14b8396856b044c22487970476097a14bc44b06960e7a0edc1430f8507262238445033b020416740f7818a07240008449018a097c11982fb100e0b8c03a80530f86050c07b853704761f9c3d381f308b903de06287c302861fcc17d880705e60b8c03a80530fb607d41e781bd01ee06740b287e683930bdc3fc415f80be02d20aec081088e1114167826b00360b2c05a80c11375045650a815c81ef01fc03a80530142031400084450892077452181db03be07840af811501ee07243fb40f78896111c17b839701ee0e4a0e4c4750a6a114c239853308d601d402987cf0f1200c40e4411580ea014c05084750a6a114c239853308d60a5c01882b50fb21e0c1338114856b014c1e781bb03390a5e23a853508a611cc299846b00ea014c3e8878104ce00b408ac115010903de198839e80c720240f982ed00ea00040298449014211dc297848500c61f7412f8233047603dc3d4406383e60bb403140c5818a2012031c0750002014c224825f0f8a08cc0a180630fe9072622c8085056a045608a800a818b29240e482ef00ea052c14b80c5100e07cc02980a108ee14bc24280010892097c119823b035f03dc3d340c594920724177807502960a5c40381f300a6028423b852f0956111422380c513921fe40f9800100a611243ed8165079e097c11981ae852f111422380c51392000420f844908520b3429b829704be08cc11d879d067e1eec065832b146a045c37642cd8fce072440380c5090e0b340fa87da859b111c22280810892077c01382cd05a2076c0f082ef029601d402980a108e614cc235845908bd121e05c847d8fce117e521878c88b300b404444558806175a0e4c1c9100910160a187c4839300042258447088a0724062808105960b3c00d826b016a030417042bb88b2274a0e4c35705ea1ffa062c3570ffd018e0b281bd08be0282000ca491472055c0318a37000214dc5088141091211f40aa880703e61eec3ce80c50392046422a848c8393000429b847d0912072440381f30f761f7c3f1848700c628dc50880a70156014c22381270f2204ac3c28a1b008a200c3e48097006206fc168806908c214cc27482bb080a07e43a9447d891200040e4848700c628dc29b8a110282014c2238445014211d429a848d09d60554403847d0232002406587a30f3a272426f447d946e000429b8a110282014c05084750a6a13ac0318447088a11f425789c9096e002406584df8f621e9225bc445088e12bc4e4847d146e000429b8a110282014c05084770a5e121423a853509d6018c26f87990f821ec407c8325096d137e22284471392049c51b80010a6e28440a08053014211dc297848508ea14d427584730a661184031812b0efe1ecc19284b70f621fc43c58a1b0f0e1f4225bc0b3015e098414f44af824e072451b80010a6e28440a087bf0f461fbc095878914361e1c3e7447d824e28dc0008537142205043dd879d0fbe04ac3c28a1b0f0e1f221cec47d014107363d483570f49018e0ab81c9146e000429b8a110282014c14b84870912201c0f980a108e614cc24b8063039a05643e241cd80c6000429b81c9052e28dc0aa8489100e07cc2438a110282111c2228357039a27243e084510f4907360e48a37000214dc50881410f7e11443d14063946e000429b8a110392121c0a08053052e122440381f3014211d429a84b7088e1114093811700c607343fd4063822e049c51b80010a6e28440e484870282014c14b81550912201c0f980a108ee14bc24284df08ea14d425b8447088a0d5c1ce89c90f821e94094812b0f261e2c50d880303c2018a1cec115022e050422584490f461ecc1c3839d0de1121e0598447088a0f8c17787fb0f9a12ba1f1c3e30ff107363e289c9025204ac40087950f1e0fc440181e10399) (ReplayFast.packedGroup 6 0x30400087b7018a06f4050894a818b1edc060800100d200ac26c807b03e2059403b8057027624a402e8155016a0c9c171812708f6046404a40a1943607b402384d680df07c403b8057097228942328a2b147e01a40378a2305c600cc0168293079a22ec25b88be810725dc49184e510da0284062808303e20e2c0d689588107020c24740c583e213a4062838b0296055c48481ad019607c403b89291296256c256845101fa283c504414b818a016c0a5800f136d052e27481f100ee015c05a82e30906125c270815911ed04ee47e83df1295031604180c5007e26da07cc8c7095a2392050c0f9014204ec0ad88b48277028444e814302aa016c2478327020604e429d40a182aa016c0f8816500ee015c03d80b505c604ec276814309ce028409384928277016c0aa807b016a0b8c0f8813b0286052c49b89bf05ee24e449983cf0916288c0f084b1083a101c20981fc8277016c0aa807b016a0b8c01e81f102ca01dc02b84e708f6049c25d83270396078404c8381095204ea07cc0f9116a12ac0adc1b9035a22aa07cc4e9095e03e40ad87a512061374275415b89da01ec02d81f100ee13840ab84ef08a2032c07e815b0936285c256898e89df264c40081b909ba256a276c7c1125a13740dc892889c307c403b8057016a0b8c50f8a17095a281c49640f989d207c40b28057024e138450d84e703c2055c0e584b9142e03e448184eb837223f207cc0cb095a03e2193c1f100ee015c50340f981f224b44c983270252264408488e489d3050c0a488f689cf016c03b807b145e02d40f082e314151396061886c89470ffc25144e1824e28bc04a883b008a04a440e44df84b602d226ec03d0186136650d81ed09af26d404c44d582ae26fa267c3af072d13360668100898f125414644bf805a04ac0ae44ad846a0f8a24fc2fb081d08f611e82390865123e08180c488e312b4166438b83c611c21c4c02d00d104660f0849e81fb0e2c1c480f9091e0462005c0fd001512de13482a0895f263c1ef8908895b12b41ff8242895722d41ef88828953040c49683df11ed129e0f08a2f01320e0409d43df846a0f7a252c137089912861e4828c88eb11d41fc449387fa0562042c085092611ba24fc4bb039512760a18129005e0572238c03702c6021423881ca892b09bc1368432890f058c10e81cb0306121c25c449388ca01a21efc2cd095a0f7c1f144518296114219ec0f1067912360a287b2891707c4254439180020e42034c05300d101b6029806c80d7014c03541a780ae069a044c0730111072e03b81ca823301d408c429980b20a62042c07301090a6e02c829a8353015c0d440f980aa03e207dc05501f50ae603c82b8810f01cc043408b80e6022a0e7c077039d0af603c82bc891314c428043f78a5e0fda243c52f0941120e2998482890b14cc274448189b2135223ec4d9098d11e626c84be88ef136424a44758a1e1412239c50f09f1117e28784e688bb143c249445b8a4e147a22cc52709dd115e29384e488a7149c28a44298a72148220fc5390a35107626b85248823143426744058a1a12921ffc52309990ff6291849c87f714d424f43f98a5a1072005c45b00150fde22b800a82bb02f4029815c859b015c16643e381960154253409d80f6027204cc07b013106c602f81b08593020416443b5888a0fe20dac05f036906ce02f81b2836f017c0db41df80fe077a0ebc07f03ad076603f81d886d3111c1b44397888a0ff21b5c44706d50db6223836c86cf111c1b342a180c20a82080c05d0201025e03d8096812b01ec04a409b80f6026a1b7c44507f50d2e22283fe867f11141fb433980fa26c2090c07d0241047e03e811e866b111c1b742a380c20a8a152c06105490a7e030829e80c70acc03142f384e22702177c0010ef90aee0008778856b00043bb429180021dd20eec0010ee10736000876a838f00043b441af80021db20aeca3d00d103de1da8028818b0314095812910f5031644e812d11b901c601e80bf136d001e0a48235000d018e215841f018a0a444f989f50892097c03189fd015606bc0098079028205540ab81dd148607840388001038e1daa031c29100c603dc0ae844904be055422384450da2073401e829793ea27cc03841cd80021dac3ba82350ee5057603187b508920a4412f815502ae0004225841f088a0e440e683570fba1fd411a86a9022e16cc09d8109088503de03187b50522112c2238445027a1d44224825f02ae055422281cd06ae1f743fa82b5046a16ca031c4490522097c0ab8063052e1ed2031c2910892097c0aa812501ee055c2258447083e10a415d813b02120ce4167880700c605741f887d70fbe1fa411a83270d890b3e224841104bd0aee224825f02aa049405989f3088e111450d8a2103f21034403806307e21f5c3ef87c9046a06e42fc429786ae10440ae40f78f6a0a44225813d052e112412f80b3088a1f9c1f88807081a07e407b42b58f8a04ac3c740f7888e03dc0e2865a852f112412f815702aa112c15b81cd06ae1f143ee87f50f1e08d409582df0b610a46215841f047e0494083844283b7135c27641c780021db43b783910ee21d9c0658037025602ec042811908d614cc245415d82ba1faa0d7c4450892077a0d6c0411371059e0b381988357016c020807082bb0fc440440a188f2028200cc0190026))) (q (q (ReplayFast.packedGroup 6 0x79a237c17f0779119601180110335069e11a81a688c310c411f43b3899a04420d3c1610372069a1cfc04b01e90c4614083108737095c0f489ca871f0a0413f8602810b00b4042437b82d206621bcc3b300510c7e12b825e810b02e4042431d817a01a215dc2bb063a16ac0bf85ac863b05ec0be85ae857716742d381810b3d06a61bd844c834b1084213842d034305c40d94049809202520a6c3cf035104561c0813e81f70c0c189405186aa0e3a00dc30f086500264ce899307e225fa000c46509f200042764005817a0452000c01b00020c74473400180b6000402f805d00a211bc175885f120a25940a6832b094225344978031037602f4034846109b6283c07d848d000a00240d2829a822b032c0d0401b80c213e44c482ab1329000608a806d00020c7c15d82a905560de400d89a086f301b4000839e869f129c1e142bb822a01b4000831f00c213bc15682bb133d0c7e000806d022a018402d886b00b621bc02d82a710d20aee1cf801b8036003418f83790515018e03182ba8003000427c431b90da0b4c40b4001800201b44cb839b0899045603088ef0a1e140408a82a9055623ac479805b038e0d3c470831b09410d3e02f88e30376152a08ac50f05520aac280805f00ba232447188eb11e6237c05e8145069e128447081150f6d068609581a08a1f016c40f4501873201b227cc05b10bd13be03089a689db01844c484b98552260a250c01b001a1282237c0611311119602e805b01be042a18dc31b08990686039802d010e11bc2358465142e120c03481a11431104607a810a87270e4c40d880b025620621c9c393102204b44184393825e04a4407434d84fe0c0428089e486770c044f2433780ba016c085432986ea11320d2c7b708c206942414309887a13e2123c05d00b6043a001c263000501b6184806d065202c4057806100ba0e541238392865302c4057843b07290c2603689ad00ba242c0308309065226a2184c05d00da018419b8588848f0c2419d406d869a02c4057805f072a25ec03680af01620e54030805b132e21c44d481bd09dd01b605880af00c2017c02d801b001a0d441a683950972265c438897b135206f4276828d134600cc1548247082201b225cc05f00ba12e2286c295105114161bb844c8a032754189435d831e0d7411544f980be0174102823e89df151c14a854488eb10d423a89e489db0f9c2a844b992f6265c11a890a87ef0ddc09f41a983ea06a21f0c3e113d9072e01b81f302c6078c1fb84b9039513ae0b881b0814b0294051826b009a00a2274c05f0366007c05a44e788921132272c27f09c30e941dd44dd84fa0eea111c17f0446130c262845308e60ef420b8314899f020403f84ce89b3113c2a644d792be258c1f88968897f01ec03f818f03dd12ee1a88442896f252447d8235127d12d61a98442896302ac12f43f987f212be239831289572364467812b10f1121e24384c489530ef4253c453098508861008220894b23540958874893b0e941de449b862a125e110849388fa13ea00ec01d015604041a680ab003a118c080448f82fa0e2a245c0a303f910462088468890f11cc18a447b80f601f409c44638876110a165c43b069a110a0bbc6130c1609f4302417582ea05dc21942bd85ca099c14d82cb0579114603c82e70905060e0dd8161030510fe17c82a4883b07a41e0c16903ad0c461d283c081cb0ab4188806b08c60392209c82f07e220aa203c3b1087e10ca1fec0a908190066054801903650cc619980d5829e035408042f186620bdc152427185e209c21dbc0c101310e2e1d183bc86db0c041a18314854303b4116428f819e047a138c27105410a261448015051d0d8e135828a86bb10bc1e54327840e095a149c1d304ad09d61d4833e84970dd4162836683e30eb41d580288263038409841cf83a60ed20adc203049d0566181835c8297095423f41438022065209dc37506d90466024809682070ebc19f400380660aa414c800300d503f60a780d5023d03e61b1833881ef030c02189b6818b047c09180dd06cd02861db80f6810726ac17589a480df09d41398432800f001c4c0403b892a0a2a003c007007602f449a403b9246001c4bb8083007621b40378103095d00ee01d8083926a02ec461403b90da00ec037c7ff131e06e426e8958807700f404f80b70ffe263c47884dd12b200ec2538486805708141154007930225dc04180070056223c037802d03e205940348461093212d416681cf0466092c48e823501f223d2015c007005601be0de891c8057001c000891d005601bc23087b700d224640178a1b094a234a037c0c100f607c424c82cd144608d448a88f5028e031449282fb05ee249c1e789208057030403d802b08c2125c3db89191436283448a402b83e201dc02b849909060b341718235018a23d2003c007028624d2003c007037a263a003c0a102ca07c403781cb03c2073c125802b08c212641668233000e03e60aa825e800f07c425584bf000d00ae000806901f200ac019802d005e22ec43d83c90332009c146831f089903e63db8069005a22aa050c0a108ce0ff407c81bb037a252c4968a0d143503e603d80c103e2015c03b80a108c2120c17180c502ca12d40e581e108ce0ff4507800701fa127407c40fd818201145068094800f23dc003892c818b01740aa80b48143) (ReplayFast.packedGroup 6 0x440cc41d383a607ba31dc379045d093e25383be83cf0e1c3a441c58406060412781c503ce04b4112439582ae0e52313c1d3072d100e162839687e7100c1d383f28bb703040238099136a286a2d2c151027111a6205840f05ea0e5a228c207045d1016202846887530ea41e54147828e11420bac17503bd160e0f481fc8ad70554080405b80b6030c05a455d8152103a15ec32b057912ae4d082a910dd0b9617284aa8a53013407a40db81b6047a193c529022a10bc19344bd80f601fc0f7419b801e007c0cd43f383ca07141f984bc894b1294465453b9126243409688d4882704b444a436788262092193c08100fe0e5a0a9c84b07e2214a03ec07f00fa0c9a09dc025061604ec0a9836689c707bc060809683ab271c4ee804b03a910ee2f5869702fa18fa1fac53b0cba05ec31343d381c21692127c203038a093a0eac1d303aa06621d9c3e509d608dc219415b83a2095a02cc2c502b50156029805500b220a2176c95705da25721b9c44706e611321cec6490c7605fc2ed4385939e0c044eb436588920d9412b42e5870a0b940968910870b04bc1724369825e04a4444434f869e04b40948898869f2234097891286530ca443b433791a204ac46d4329919a04ac46b42e5912e04a444542cd82ea075a062c15104aa0312035c02d00d5036606c810082a7054c08f4217804e009410b849482df05bc0d84267832e059c102804b04590936070822083b70de401480e9045906d6222844c8293111c194411784ce0b9402c807902920e7451f81db144a11b415c8a3b022e022a0b8c1710369039611a81bd059900be01780e4841b0fd420640b183460f4a057c4f309c501b60068a32802f0884006c49306d900062c4806d048e0cdc06f80b1015e0e541c28591002e00341a7855d06a215cc2c180f500020db41bb84f109a208342b082410aa5083602f805d047e10c410683690ad6044c12643858876110421e80af00b60eca041c38501051ad621e84b4800b01540024681806601aa302c1f70169178e0708a328b170134145454d83be07ba2a2c0b3081914e607f823e81ab04e406a810a85fb0e3417e4407840a101a0f2c1c503c914ae2f385e304f61792294c07d00fe095a28bc0810a2d149622689e70279148e0a881728287008c0a1451b827a28b409f451784d600a2173c013004e14e2041c2e7010510a633d827b0d010fe60118a0287e710a41f943b182f628c21d2c23f01b210ca1bcc209041600a2107c20f042200a21a7c5910b160e1c2c440d3821204e2068c0d101a610ca10fc34f043d09a613482a286870b94001432388b6140a188c3b106f10b56013819883b3149407d411581de04540ec8757022a0764224875f0e5e26d438c873b0e9a0b54382411581de0b2c08a82590b3a277c39d87410eb61d2c34c872b060a0e943a0865f0dae1c5c21b8181040214a4188411581de045215bc18106450456165825903b211244ef89b50e76146c29582b7074a0d0c35a820102290d0e36182010a2d0ade384871b0e6e1d1c29183470a4d04561d28517022a1c4416a86fe822b0c0c1d28437068604541fc82b70a8914ae3b3868a8a371c4c34a873d0da61d443918281040210dc1a18301074a0fe228bc7210e1e0adc08ac437060a14aa047c08f02290dfe28d875c81df0dfc077445f88be145a295c52b06b103be25d842301dd0c8e2a6864081df03bc1a883228bbb009c18745ad869216b2293c28101f6133629283c288b30a0427041d98c0a1da40ec811d02260964293859d059603541f5852d0e961164181850909ea07f4061810b021e07fe06f83410629076612c85270b3a1814377873b07d613bc298874b06060b2c12d81fd0186030409c80df099a043c0ec834103fe0c5427d847d0bba0892377c2070ddd126e10083030935149e30285270ed30fac29845278b3a1cec29346b58d6a0b5435647678d021a8c16a867a8a4f0fac227871d0ea6149c16a870a8ecb02a41ca473b86ee139a377c9cb0455168e100817b0b45146e201875888b31c5c28d874a83b3076412b40e384f62742005c00b01c50b5618182b7069209ec18982d508b213da28dc3031365076628d81d90da3004c013828a8d8b1c5c13d87028d530a141e5465b8d2a184e1c38692842b03040fe421384260854014460b815207f2302c37f09cd180e17c829e8bf3254419588fa865b0cb424485088a77060429d45e1883208922eec65f02f618aa2d9c7250ca6123c308451b8a3607622d8c17b0c25138625784e08b5f0c042d6c27f09ca12be25785168b5704d40f7451b875a146a2d1c241043d167e1a4827f0625167622489b48aa30fac34e4497892e0c6229bc5370a2d15360bf85e087770a041dd44878602121a2a5c201043d152625382268a8f121c110436586ca10ca2a2c27f0de914ee0bf85dc8a730a2c1e5453788e60c6229ac17f071514ce21c83e48a631ce4297c44f0e5514b63ad8527889e1d92277c4ef0d31149623985168a4718dc0bf875e8a430c0c0ac89d906250ece1d9810e8a3f10d4294451b82d20f2a28ac0e106d9143e13f89d08a030a7c1f244f9850e06441e544ef889e1a92276c44f0e71072e03981ca830700c40c1415b86ee056a250c4470892054409141a587b2069207cc15301f1056e08e836a80ef01d403b815a891b0f9c2cc41e78302)) (q (ReplayFast.packedGroup 6 0xffc24c8467063a01a41c4809f112621fc0d3889486ff09241ff84670712230415488bc86bb09241ff8467063a0e2444f4349877a042411840338066229a156c80d102612b440742ab90e621b41f8885a84e7208441c84ad106108be4c484b910bd07fe4cc898f07e225f20f3c1e70eb9070637a84590e0906ae20f84f082eb09fc29b84e480130114004405d86ba063c11781f7089a0a2c135805d0da2271c0d540458d6a0d4c288400980120ef42f0840b035a01141bf899b10c61c0c15682ab130e09a44c640458012113c385899506920d1c38f40098682002401589e3040a10f40bc8109020a0a4411f819f13da0f641f3843305fe05d4227870b0a3e0704259851309e612740ff872c80130d04004804507ce09cc22785ce84e7148c2dd4045881600242ec845513310026022800907ce0d040bac70300fb1d043ab85af0e55002621c80090892277403e8207138e096c07480f1062210cc1cd812106c21132005c44f0e150026514840d02220a3c21c800b01d203c4084829104be02ac188852705e60a7c139833502ea002422781e783ce1d4a293c3e5076627bc218822a808b01144ee807d040e271c07480f104b60e6c09082e588820fb40c583c70001011620583ed082e0b941ae818f045e07dc0788045078a0a2c368826b0355148e2e885c70b5e170228fc6190c5e16bc30f451b8d7e185c0d187308a2f0d0416589e10a230ef40d680cc85cb2774118828f14360b92282c3530a5913e613f84cd0a1d137e01589e3040a062c08281b3047d12fe227875a882f092c12f436b84f60c8614a8672845f08bc25f818f06ba08ac0788320862f105c18b422f831e08bc1b5842f0d510dae0c784bf045e0dac21784f88827111c2824321850a0c821dbc17f0a9504ee1ba813a86d3112c28d423984a2197206bc23901ad00f6225803d007e04fa0abc27f0d5d04460ab825e821f07b41db40cd821e15ac08880cd021d0ca619483690826243a08cc9c7040e0462147c04f02a20a3c11644d581c2125a268c201044912ae101822482cb080c0b244a584b60c2223cc047009604fa230c3870eb1115e1b8844c88a3029c3b2443b8022023416d4211842214e2207c25d0169089618080e1044a0c5208cc1191395101e0bd817d0cf1100e40a885503c620fa18dc31b10d10b4e45b898f05a6260a1fbc20f047d046609080970c7e114204dc0c101350006000811881fb000407e40db8002036a1bcc00109550be600082f886d7000431d431180020c420f8c00103e10cf6000860483b700040ed43338002145a195c00109bd0c860008378841f000410742138002084a186c00109a90c2600089d285eb000419e40b5800202d2014c00100510bae47488ed0656231216cc2f307c90ade1d1851f07150ac61c081b48497029c0fe416b82d612720ffc9e103fe278a0b5c16b0a31031601185dc80b3092c02c842d06ea0b1420180c506d5028600080a0803b046c00e428385060c82131c2a912dd091e018815c80c306fc0de894480bf06e44234001848e1644227859b048e0004184857305960fa4030805f0ac2154c2cb858903460a544b9400185960002123c353048d0716288851909a211e423e81c484a706b408540f381e6109425d40c78746031a0f2c3f5087504a609484a4839f08740e7412f85d61a1c13d867e825314ec0978129110d073e32d869883570cfc2a6416b88f207920b2c52701c20892096c3350705036e04080db081d0466223843301fb0c34185802881b709dc20340c9873e14a41e540c788a6115c22d83bf056206ec1e840bf887a12ea02ec2d90231015e31382f5039d013e0a8825301b500d61c386fe805f0adc2f9817d02fe190200ec0e70271002e47381ab13ba02fc07e891f0192017410c89e3046208b400e816b0416286c20e89ef116e25f44b28035025a059402b80c7028a217c00582610052013c4c18263131205540808333005e2652005c0c900ea002a0a2c1ad0461031e05d892e817f239c482892f043208c406388b7017e042a063c145018e00d409780bb13fd053e0a78138835708b4105823113ba06ac16dc139027e0ddc29141ab8fe6118205fc0bf0355053e1fb814e817302f405c889a80930b7c02482da8ce70d144e880af055d087e0bf821e89bb0e8c26e4475868e0c141c384748ce3009400a80f48b6f19c42db80e10dd50e2605c8388811302ec04444c1885e1302112c49304491976212842b058310c40ba40d781ae15aa09dc2c10275176e0f5821480d702e4035420d85ea08320a7c14f13f50e9610883a48a0310e42804005828a001215bc219056d0be619f82f9016912ae02589c288c307b42ed442388461182153c65d09560aac15388688cbb269c4cf82ad10d51836210842f084e192222fc45f135d181e21b82950746068c1e840b1886e0a5405845e18872110a293c0e10631103e0ed80f113c50df6207833e86430df419044c1834208fa1dec22b084a110a1ddc3a307750b860bf85268303060428984c10bc20ef20aec14502b9087e101821e82ef0b840bb860c807300b401b803910810e3e037829e85d719e4140c673050219d20bbc17705c209ec303404d809a131a170c38f02ed0a6e1708375033a0b72067c2eb06560a6a04bc0cf0241011602280968c9301bc151424f82fe093c113463f8046) (ReplayFast.packedGroup 6 0x7e402580e9082a00cc03f8169083a0dec0ed84a5058e09d2001c003046203c41158209041610c44e3802b00021114022828f000e0fb425883a900521134199828504ea0e0c24f8334800f000c115842f0002001c17983db067d001e1e6800304620ef41158209005606c44e3828f008a1094078820b085e10c400083e508120e5412f8417015607840da802904c2001c1cb83350bb60e0c1688034806f00dc4a788610376259a01bc061006100d61158209005608c40d88105043200d4497885f017a25944a687b7080a060a01ac05f0062092426584c908da283c13982ad011202ec01b808b025620ca018c85103722112003c20d0586138a002c4690769000e00183e7014d000e0188207000211141f7821907da0f341d7843913ba0754219804b01a2013412d825704b2036407c812113de0164003835506ca0c2c04e834b0c0607f405b80050c12000c18d86f4800700d40de89970106260c0018988806b00d44b88975068625e201ac083006a000c4b9403592d6240415e896c800b08bc067831d063621c401a800502ae1ac201ac90710ca0af44334033876a0dbc04080a0806300c42f080a68063107400084450882062c0538229075e0f9c21980b5000f0ebc26782f504ee0e5a000c0090001001611a882c8003000410c804507d20fac054802b0456271c11883bd086210ac212820b041212c406f80f1068204140b8802903f208e402781fb082a025401c80310e120154130803304f20a2413582d10276001c01a851b063213c427e8069012e24bc002882710aa218c40a8835107e032c0e54005837623e448b82ed000a229204bc1b9037a2112034c61d0c5218cc3118301070e279201ac035127a24ac4b488af11fe21344af8961123602f40f1816303e6045a01ac63710a206fc4a14033819e08bc28d8033102e00d4422827f0372027c2ef40318072037c018864f0c1201a404b84030376253204bc1bd0372208c11a811880d3214403e893d115e078c4af403994520a92018c09704d602cc0ff803100d20d9c01c8175046a06e42fa40b382a600c426b4097819e08bc0188069108a05d40dc81610c2a183c04b850c815300041f581f90c7e02cc4f180a8816700040fc80db0a2e0fac1f4804b033202e401382a30e120fac0fc804b0332009c00f863f07d227b415380cf045e1104059851b01ca04042248a2903910406226837906be26f2072c1f900960664013801f01be18fc50d817900c60b741bc82ff062a13dc229871b04f60c6c1e181bd0c59036e06d83410201036e080800107d6036c0728441016618fc05441198c861aac0b586a681cb000422083eb07d2036c05989ef02f2012c114819901720dec013816d082a286c072844909ce096c4e5811906c210ca072c2a3043228a414d82c900c610cc17f80e503821be4371816b0c950396117831d0555036e0fc800180020d240d68000819f069c42840018202000428240b985aa0a3205ac4170167278c1028267020a08fa054c56b04a5025e11a824308e2132442e88590932053202ec06f138a0e3a000c001001306b41a44001800200241f6840b045600ac4e3842f085608c4078805d082d01f60df81bd128501a6018803504d6054c01c81610372092426584c907f6283c0c28037055900e6421884907e220f201ac81710a200e44228161037206142518248806300cc135806906ba092401680310992220445188a109320392019c26306ba00b40188032801300044e3802b006a002202fc05f128606f4124835d099200b426d88811152033c456403594521032004c009000208ac11c804507ce00d2034c1bf037a251c49d83f11281017e01881bf00d100d61158425085e10c421583b305e600ac275804f077a0d044e38111066a01f4304805f0e0200d4381407d80fa079c28f805f80c2017c0a9406b8e16113c38140018012029c21c844307ce062c114810501d203c406d8577062201ac1ee83fd0a8a08fc2c181fd063e061c000809680d7062c07480f10aee0c4403580a903ee059c0cc80270a0101ae0c580e901e215dc18881790c1208a450d84390b0607f40c3806b016a09744f783e505e6018c1c7406b808a062c07880e901be10e42218341079a086405680b305c62714188800104c20a740908533063e067c119824509920ffc26d846705320ad4263843305fe064c25981c300d602e434088b881b7062c07880e9014e0f9c06d80a3015207dc18881670332009c1fe850081b7029c21c844303160414114858303fa061c0c680db07aa0f7411f82cf0866103405680b300020ce418f40db83fa06340c38009031603a405384390886041411480df008a0f9c10c818f0466096411f825d048a0a3c1ec83e10992283c06d81af07c6073206dc0450872110c1a080db045a057c03e858102ea1652116c0ad00020bf203ec44f00f9064e28984f3093a0c54396844f0e49063e0fe818d030e160c21c89ef031e109c16c8062831f10e42218341098e063c1c785330622020415581a7037a136428f418f815a2714188806f0a4d062e11680d70215029e053810193c20332053c3ed0316064c0c781fd0146076c01280a7143601141e383c90882137c5028101089a042c11482e508660e0c13b82dc863b0dfc131c1bd034f098c4b9415382a6213a04fc85703c62102034c2490992)))) (q (q (ReplayFast.packedGroup 6 0x1b6200fc44f0d99003e00f800f032901a61d1806902fe12a204dc00305210266070804382fe089c12780430989017e210805e806b128422583f9006a07b40a88524812f05fc05040958482068c4b2408184820202049c27b0dfd02461d583ca805f00bc318866102f61a7203dc003089e1b8201fc463136e004401f856b0219004e00987690e49004e1dc807d00f6004c3294081836e259203ec3e90a6101ee29883eb0c220784000868500f61ae4001825907d21ba439383b1094e16ca03dc3eb0e4a1844000868502fa168c261845307d20e2c39340638bd205f431e405b8bd6113c2f84055868a0cea027c3030b59010e239831680830f24144403986aa0e3201ac4790329005600a8297024900ae13a86a2804b000433d802504821822012c0030d59008e20c846e804319ec51886e6803719542d8868680170e8c1e8400987b610fa002c2a31315000e000800307ce0b2c00183eb0d6a0014001808100f602fc24584bd07920b740114003800a02b405580a30042003c005854f033610f425a82cb017e163c1468571136e0a7c00183e9089e1652001c4e90005001600086b505960012003c02b008100160028009000e0f9c1f5825d01de006c011c0230e821d64381872b0d8a0c82011c4ed089e1c2c38e876306d61d2200dc0930189004e0fc83ec800f00140fc82cb000e0f9c0044007817e004c33880090756009400282590036097408f8023035a00540138035088e03f400340358706049422640238756005401384e307960154135826d036a00d4096401b800a002400983ab050a0f2c01c81ed057e0b72009c0bf000a002421e82590036008c0098191008606cc1d4854d00e202f2001c0cb0005010e00981910366010c05e40238516016a00dc43d04b200140048063003603d4011804e80c7004c0c882870122010200dc43d000a083c00d805b805600a4027c1b30421006e0a4838d079203dc00d81c705de073c0ee401b878a0f2421e80b3003501061d4854c8073097419e402b875a06241e54009812a07e40024007847a042a002c6b5000a0fa41f38094800b001c00283eb032d0016003819707920f1c125814313d6278421e825909760b2c4f683c1000a00e430581fd01820a6c16480630012104c16d830f06f100264f582a30286047c1cf8049001200ac131831b0b7d00e6020810707ed00ae38580a90cf5001e4f0843d0016016c1f58007059612ec12c81fb082600ac01c8211016e01c408482da807306cc05a801307f2112c04c813c805726d404589b70249001e21e805b07d6278400582cb09760964015828904ba0c2404d80070212041c00c823f009e00e2003c00b0c6210f42e980bb0422047c003867100fa0a8c4228097019e02e2015c05b07d6002c21e84bb13c2096412e83090ba605240058631024600ac5178109003204a40dc83288057002c318802b017706cc11d80130046104202dc43d0176097425d860b03fa016c06080c507da012401581b3034a0b9a062c3810a4902ee21e83ed059612ec12582590c1607f402d80c10176111c062805f021602cc06440c58496182c02d80c4817710f4062805f021602ec338819d018e162c1e540cb8372033a063c2df0192112c06840c5847602f60158048817710f402f8445000a02d421182cc8173101c32640b7805618c205ac0b5036502762e9809d0d3900e601c81290ba502d606281a0815312fc227865f0de21d640bd83f2813b038439740958016012e3ab844f0ec1002e35a8001001607e416580bf009618ac29887030d321d04044c17f09f1012e05a8531089e1a94385817f0095012605486388063143c06384f6801710f44f08341059612ec0248259016e002c1f4841300621cac04487028063000401880890cf61b9c37f870704060272044c27f09f20f0c0ec873c80631bac39a868b0e421bec044872280170ee400081970596002c018870309f21d02018c3b90dd2194c37b816b0e520ac4144803112a5002e16585310016012e27c844f0e91012605b825913c2000421e84bb05960d0405c8049017616e437e86770dca12ac37b404987d2278412c843d09760b2c1a0800100921bec33d80950dfd0126024827f09f2172437681650d2501261dc86eb0b861cd4345804b0cae1c8410183a3038a027c23a87370e1e1c8c0fd8375058a012205cc0b90e0602ee3a084f90e5502e600084ef0a62113c04a8748816f000401740b5889e18e2059c43d004606cc1d2407f8bf2255201cc289057600e403f83288153113c31540a784fe19f2050c5130715027e13e845f09b9027618082b68113080c044409589f21b9c25585bc811f11941cf4035806a0cfa045c0eb011d02261d18474810717a431e848f0d1d01fe0dc817680d309041db4061860e0a0a02bc1d303ee01ec046832b00ae10bc050811b0525017e21684270981016606880c880ab09640ef404d80021a2a025c7350e5e186c2478656808f011c0874045889e1b0200dc01b079500e61a7833710f9006e24a801a806b0bec1be4033888e115a018c27d04fe1c32000c2cb000100ae03e803080130e4c0de8328800f001c1c9400180020514004400181da0002004c00101da062a000c0f30001001e09481bb0651000e1318844800300240008003000e08ac11889c70416082407881f9082a075c01940078316) (q (ReplayFast.packedGroup 6 0xc406280b28063008401f8109020e0bac10e807e805f01cc4b289990182262200cc07300020fac0cb803f08820c94015828907d200bc001803d04ba1134053803100320844055804d017a260c324817701ae00da00cc003046e006432480bc806f0c9401c8003042202ac026810b017a00dc09b82f3070e0b4c38b404d80e2034a018c00303f60fa401f82a5081e02f4084847a805f0c941f5802b05120fa401f81b704be28a40aa82a5005e009405e807102121692017c02b0002065c1448177005e17f2010c00100620084214804c8043016c00080730d320fac165807900b60f9c03983eb00021a6401080250596260c1348989016201da02dc05b00c200ac0188289004a260a02dc061005600c4165803f068200042f285e90bce17b44e784f708a6016c1f483bb0bdd016e000807300b50086000806b0056179c16585e9007e0d041f380210bdd0186018800100560184097406b80620004015852a802b00544dc80c8806301ac0008551006101ae000804d00d200fc1a0806b036a1134351809f06061382035c00100e61a640268069059601ac01c8083019a184c4c24083809a00fc1a0806900d603ec278850709ee114c01882cb00e600e4000869907d20b5c0fc808306b6044c05c80cd800200942f9404d80560132018c0010061032e1f580488193139c2268a29022211fc04f81c90721030601c83cf0182265a063c85b10a220b404b8836816721c44d180b31351011615180bc8047008c022406f887201bc05683d6818b0e1c31540c38c7205fc37940af81ba02b2051c3150926028a010c9cf015e02c401040c188c21d1205fc06b09cd02f64c1885f0166262205dc44903520c9a053c0a7089902e605c898e8143028422640b9932e0d5c48f4021855e0082059c2a900410196032802080cf019c01040b1852a0082056c355061d02ae1aa8172800b047400240a786ee0012050c3710009027e22380048137009410f4097804a0f7a022c045044500be01784b68127006c07082ba8113104c002407b84f6008201ac125006a01c42258445089215341fc813c806b112c21582a103da00d409e406b86ea001201ec09b007a26e2034c27f004301cc01083e900d50086383802107d601ec3854021800219ec304870502fe1c1430480250a6a01a428c847d0d5a09640104081879a020203dc03f089e0d4c381405585e60be41d7860c809f02b4059403380aa120a012c04f000200cc012404f808a000402784ee806300c401f407584aa053a027c001009e01141f4803f059600ac1a986990d421a4c055868a80c30a0413e80a6809f0004001866f008b09040018045059600ac1f586db0d861ab404486ce808b0114120807a808b00fc120800306a61b5a015c351007d009601f800500060d04165835106a600ac03a86d70006024c012801f00c20284022817f089e09fc027850f05c21b7c27b86b30562114c2da83bf08320892049c00307d2024c1c380970cca19ac331834d0cd1025e00186ad00060fa40498387060a025c35e86bb0746279423a84ff043606040fc8644812f000c1f4809301121b6a049c6ff0d921b2c33386b702fe09fc1d18303095e0efa03ac02b06a60d441658341000a090404983e900ea1bfc346868304fe0c0c18984f708a607e4041407587d2090434c867b086e0e1c1828241012e027c34d81a3052a01d44f282b30a06116c05883d108020e841d3833f0d45027e21b824104fe0e1414a86a0812f1a1c344860706462792049c24100630d4c277402b86a60b2c1a0800507d6009401882410d3200ac03cc44f0d2100ae12083e7005601de227869e805710dc1c3830503460a5403a89e50566140c22d80b107a210041d3802a80630fac1a9803080c3113c3364031800601ec36b40058e0200141f480790ea5001603b874f01261d3404b86d300061ad43a582cb0e7a027c14a871300620d44030800480630a5421a862500ee00c439140978c4a024c3a6874f00021a5404b851d0c0e0b2c39e409380f20fac3a94079889e01cc3a54077868200fa006c00d044d01d61c38359060a10d414a83470659015602a807386a600fa02ac0b90b2600042c6803f06a20b2c1a0807500f201cc05d850b08ee120402a8077017a0e3405f857f0a4204c4049859d0a7902fe01f83510b0a0e1c18282cb007e0d4405d850b090201dc05e84770a12122427a834100ea01cc09880bf0b3227942ba40bf87ce02fc0128996817f167c07185410b3a15f202ac0bb0a12122427a85590aaa155c18283870b3e0154246855a817b02ec284848909ea15942b3856306060e1c2cf8055091a15a205dc07500f205641ac857e817301d4039803f0172000405d869905960d442c3856f0026139c20983750a7e15ec09889db01c502ee05c80010176104c2a140bb89ce0dcc1ba855f0b0a00fc1a0807500e60384098849109ea0c641b680938596024c2bc40b9882600042b6803f00ea01cc2af854300ee134c22e835102621612051c0a30d3100a6014821302b502de0bd817f07ea0e740368654816b05fc0bd865080c702a4031868c815305fc05440b38e8a1b7439a87070c6a0c041a282410a8d02b62eb80e10e6902ae18083eb0cf61a7430381ab0b3d02060d18080807f118c4f080cd018600fa018c27f006102a60bd8658814728cc37840a1889e) (ReplayFast.packedGroup 5 0xd040158019059601cc00986d50e7e13442e540198032009401085490032008401f83410056008c00ec073002500661f38005004200fc1a0802b00e6113c00980e10596172c2e28069099a273a00ac3e900230014010802b0e7203842ec400f80e60014010802b07a6004a004c9cf0a2a01a42d3400780d2026a002c005002a011c03981ad000e000c16580d5007e110409282cb000200ac07381050012003c4f58379015a0222004c125000627bc012812703c207a42268133018e021444888b1110a025c4594007802a001402381ad024e00fc004885f125e22dc016815d120a004408280070179002600281ad10be01940338053002a011c45b892f024e0b2c00880bd13060bcc169898f07c20024043826512ca266423581f505d212140198147057205044cb82f700a1004600a800500560102003c14f02720964198400580320054002803500560b2c00381eb011a11340448135026e042c0aa80d704ae004400e80ff04bd007606b802b007e15ac00180bd00de00ba008c9cd051609bc136823d0ad5001e1658019002a00140fb84bd006a0004015803f002200740738105005200c422680890266001c14486d105160d8c2a6827508820c3410b80030171001e00280890032005401a8127005600fc0038027004a02f4017800905e611040378103058100c60f780048053001401481ee804f00ac14480268053001402b802b04b200fc00c801d020a039c00882cb002a12f401a81270472052c0e88029088200ec02e80910061007609f8139021601d42d54019800a07dc01f810900e226dc026813f087609542d54005803227a40158015006e0a2400c821500420b2c0028003017a260c179817705a602d44a640058032005410a801100e60b2c30581fd006e00e401582890916049c4f989f1003a04542b58311000a0024018c0bd004a009e0bb8030800b10e4002838f05e609441a54005887214cc1d9816f036210c412b8027015e001201cc01907d900de00c8215006e0064125801503fa0f9c01c802b139a122c039801103e20d8c01e81150aba0cfa01ec019082d00e600a802b139a1b441b4800304b20b6c05281a901120b2c22880ab017100de1f380190c1600dc00180bd05960a9201bc3a9003201cc08a8416806321a44988907048e254a017c0bd005e09c405c401180220b2c075810b05b609642b54019803200561c089b5007a022c00a402f85e202f200cc019059600bc0128620805f07e416583eb0002065c0158289130605dc031894c803307e400083eb032e0c94015828907d201cc0fd84150032112405d8259022a096c0db80a700aa00e4017802502ee))) (q (q (ReplayFast.packedGroup 4 0x1cc0158017098a11cc1b68530802f006c00683eb000e06dc00b8007000a00843708025049a006200ac0150629006e21e8011001a00940038005007e000401588e70fe6041402f8058802b008401f83410836135413c88e70596001c0028001005600fc33881090089004600a8073000a173c006844f07d6004200cc0950ba9005600683eb005601cc00a8020802f001c015873300420204360401581c214c2006c00d004a001c00283ed03f20054010802500e60b2c000802b02f60794054801b0032005c05b82590c8d006601080010056024a006c00700020fb40068025004205fc4a64015929a001c1f68001001b07e40cb4007800a008401583e907ce001c31c8025001a01cc00985cd0eaa01a404c400d8596001c00a83e707d2006431c8025004200343a180690085003631c8025004201b400b800d02fe030c12c86d8803300ac1cc807c800f001c1f480730091001e1f38005000200ac00e809d005600740398019000a008400085b7000e14ba00ec01d004a0f9c00280010056253404788e6803b0f9c1f4802102fe01cc025401987ce00140108001005600640bf809d003200ac227801d004205fc12c83e7004601cc36a4023804a00840bf83e7089200fc1a082010936125c03d80a1017e1c5200cc44f04b20f9c0028021007e) (ReplayFast.packedGroup 3 0xd0402780b1065e08d4227863907d6002c3184003801a01cc3154001801a00ac039803f068200040088009001e004c2fd8301000609640514009802200342fe8009001a09640018005004200542d485e30c010056006802b0c350026002800d0056131423980150c36008401f834100110056006807301950046006802b05960014010803f0682168430785f701c2000c12c85ff146613142398014801b01cc165800d0036004400b80190d8d005e008801b00e6005c36b4011803a0044012802b00e60b2c0038021007e0d0404a8745002e004c2438220803b006c00381b680330b2c1f5801e802f113c008800d07d6)) (q (ReplayFast.packedGroup 1 0x1401080010a2a16a2000c001001a001401084fb08fa001c12685a8800f13c427e84f708b60c040018001086e08cc006802b0596001c0028021007e) (ReplayFast.packedGroup 0 0x341658621001a00ac30d8003001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14695 : (runProg 6 (evenMask 217) (s14695,get4 s14695 0) p14695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h40 h63 h64 h76 h80 h84 h94 h96 h100 h104 h116 h118 h124 h127
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u124 (R u96 (R u76 Z1439 76) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u95 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96) u128 128)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u87 := (R u95 (R u88 (R u71 Z1163 71) 88) 95)
  have u24 := (R u88 Z1182 88)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s14695 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6664,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1239 57),Z2825,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6903,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1729,Z3417,(R (R Z5372 u63 63) u127 127)⟩,⟨⟨Z545,Z7219,Z545,Z545⟩,(R u57 Z2086 57),Z3719,(R (R (R Z5686 u63 63) u100 100) u127 127)⟩,⟨⟨Z882,(R (R Z7673 u40 40) u104 104),Z882,Z882⟩,(R u126 Z2394 126),Z4580,Z6048⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6749 u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1311 u30 30) u58 58),(R u121 Z2955 121),(R (R (R Z5164 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z317 7),Z6946,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1814 u100 100),Z3491,(R (R Z5411 u63 63) u127 127)⟩,⟨⟨Z647,Z7377,Z647,Z647⟩,(R Z2183 u122 122),Z3801,(R (R Z5760 u63 63) u127 127)⟩,⟨⟨Z922,(R (R Z7808 u40 40) u104 104),Z922,Z922⟩,Z2507,(R Z4912 u84 84),Z6204⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6798,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1396,(R u124 (R u116 Z3105 116) 124),(R (R Z5207 u63 63) u127 127)⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z7017 u40 40) u104 104),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,Z1902,Z3564,Z5470⟩,⟨⟨Z705,Z7495,Z705,Z705⟩,Z2242,Z4099,(R (R Z5801 u63 63) u127 127)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R Z2585 u54 54) u58 58),Z5018,(R Z6328 u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6845 u92 92),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1659,Z3351,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨Z459,(R (R Z7090 u40 40) u104 104),Z459,Z459⟩,(R (R Z1976 u104 104) u118 118),Z3647,(R (R Z5507 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z7590 u92 92),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2328,(R (R Z4366 u63 63) u127 127),(R (R Z5861 u63 63) u127 127)⟩,⟨Z1076,(R u116 Z2649 116),(R (R (R Z5072 u63 63) u84 84) u127 127),Z6464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6708,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u121 Z1270 121),Z2863,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127)⟩,⟨⟨Z270,Z6919,Z270,Z270⟩,(R Z1759 u100 100),Z3428,Z5377⟩,⟨⟨(R u76 Z587 76),(R (R Z7278 u40 40) u104 104),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u121 Z2121 121),Z3737,(R (R (R Z5704 u63 63) u100 100) u127 127)⟩,⟨⟨Z897,(R (R (R Z7749 u40 40) u92 92) u104 104),Z897,Z897⟩,Z2403,(R (R Z4618 u63 63) u127 127),Z6076⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6757,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1322,(R u121 Z2959 121),(R Z5174 u84 84)⟩,⟨⟨(R u71 Z322 71),Z6952,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1822,Z3500,Z5427⟩,⟨⟨Z653,(R Z7405 u80 80),Z653,Z653⟩,Z2198,Z3833,Z5770⟩,⟨⟨Z940,(R (R Z7824 u40 40) u104 104),Z940,Z940⟩,(R u121 Z2538 121),(R (R (R Z4920 u63 63) u84 84) u127 127),Z6224⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6805,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1420 u12 12) u32 32) u60 60),(R u126 (R u121 Z3157 121) 126),Z5229⟩,⟨⟨(R u1 Z392 1),(R (R Z7048 u40 40) u104 104),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1920,Z3581,Z5475⟩,⟨⟨(R u7 Z716 7),(R Z7523 u92 92),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2253,(R Z4160 u84 84),(R (R Z5815 u63 63) u127 127)⟩,⟨Z1044,(R u116 Z2602 116),(R (R Z5028 u63 63) u127 127),Z6356⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z6858 u40 40) u104 104),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u65 Z1689 65),Z3357,Z5321⟩,⟨⟨(R u76 Z469 76),Z7145,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u7 Z1993 7),Z3661,Z5544⟩,⟨⟨(R u65 Z843 65),(R Z7596 u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2344,Z4399,Z5960⟩,⟨(R u88 Z1103 88),(R u124 (R u116 Z2697 116) 124),(R Z5079 u84 84),Z6480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6716 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1277 121),(R (R Z2877 u87 87) u127 127),(R Z5150 u84 84)⟩,⟨⟨Z292,(R (R Z6927 u40 40) u104 104),Z292,Z292⟩,Z1765,Z3454,Z5387⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R (R Z7297 u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,Z2151,Z3775,(R (R Z5724 u63 63) u127 127)⟩,⟨⟨Z909,(R Z7755 u92 92),Z909,Z909⟩,(R Z2450 u127 127),(R (R Z4670 u63 63) u127 127),Z6124⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6764 u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u121 Z2963 121),(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z329 71),(R (R Z6966 u40 40) u104 104),(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1842 u52 52),Z3506,Z5458⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z7463 u40 40) u80 80) u104 104),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z2220,Z3861,Z5779⟩,⟨(R (R Z964 u84 84) u87 87),(R u121 Z2547 121),Z4955,Z6248⟩⟩,⟨⟨⟨Z88,(R (R Z6813 u40 40) u104 104),Z88,Z88⟩,(R u95 Z1484 95),Z3318,Z5262⟩,⟨⟨(R u65 Z421 65),Z7060,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1924,Z3589,Z5484⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z7539,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,(R u124 (R u76 Z2284 76) 124),(R Z4170 u84 84),(R (R Z5834 u63 63) u127 127)⟩,⟨Z1054,(R Z2637 u52 52),Z5044,Z6380⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z6875 u40 40) u104 104),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u65 Z1698 65),Z3378,(R (R Z5339 u63 63) u127 127)⟩,⟨⟨(R u76 Z480 76),(R (R Z7158 u40 40) u104 104),(R u76 Z480 76),(R u76 Z480 76)⟩,(R u71 Z2016 71),Z3707,(R (R Z5571 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),Z7609,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u126 Z2377 126),(R Z4492 u100 100),Z5976⟩,⟨(R u7 Z1141 7),Z2735,(R Z5085 u84 84),(R Z6548 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6732,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1288,(R u57 Z2946 57),(R Z5154 u84 84)⟩,⟨⟨Z296,(R Z6938 u80 80),Z296,Z296⟩,Z1788,Z3470,(R (R Z5402 u63 63) u127 127)⟩,⟨⟨Z621,Z7314,Z621,Z621⟩,(R (R Z2162 u46 46) u58 58),Z3783,(R (R Z5742 u63 63) u127 127)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z7762 u40 40) u92 92) u104 104),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2454,(R (R Z4707 u63 63) u127 127),(R Z6176 u80 80)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6780 u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u95 Z1379 95),(R u124 (R u121 Z3046 121) 124),(R (R (R Z5191 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z335 7),Z7009,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1893,Z3521,Z5466⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z7478 u80 80),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z2238,Z3881,(R (R Z5787 u63 63) u127 127)⟩,⟨Z972,Z2560,(R Z4995 u100 100),(R Z6300 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6822,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u96 (R u95 Z1580 95) 96),Z3322,Z5279⟩,⟨⟨(R u65 Z428 65),(R (R Z7072 u80 80) u92 92),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1968,Z3620,Z5496⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z7552 u40 40) u104 104),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,(R (R Z2316 u46 46) u61 61),Z4279,(R (R Z5846 u63 63) u127 127)⟩,⟨(R Z1072 u87 87),(R u116 Z2643 116),(R (R Z5055 u63 63) u127 127),Z6428⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6891 u92 92),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1712,Z3386,(R Z5357 u100 100)⟩,⟨⟨(R Z515 u12 12),(R Z7205 u92 92),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u71 Z2022 71),Z3713,(R Z5666 u100 100)⟩,⟨⟨Z864,Z7620,Z864,Z864⟩,(R u126 Z2388 126),Z4519,Z6008⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z2767 u118 118),(R Z5094 u84 84),(R (R Z6636 u40 40) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6672,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u57 Z1242 57),Z2826,(R (R Z5127 u84 84) u100 100)⟩,⟨⟨Z247,Z6911,Z247,Z247⟩,Z1743,Z3422,Z5373⟩,⟨⟨(R u76 Z574 76),(R Z7251 u92 92),(R u76 Z574 76),(R u76 Z574 76)⟩,(R u57 Z2089 57),Z3721,(R (R (R Z5692 u63 63) u100 100) u127 127)⟩,⟨⟨Z885,(R (R (R Z7743 u40 40) u92 92) u104 104),Z885,Z885⟩,Z2396,(R (R Z4586 u63 63) u127 127),Z6052⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6750,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1312 u58 58),(R u121 Z2956 121),(R Z5168 u84 84)⟩,⟨⟨(R u71 Z318 71),Z6947,(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1815 u100 100),Z3493,(R (R Z5414 u63 63) u127 127)⟩,⟨⟨Z649,(R (R Z7383 u40 40) u104 104),Z649,Z649⟩,(R Z2185 u122 122),Z3823,(R (R Z5767 u63 63) u127 127)⟩,⟨⟨Z926,(R (R Z7809 u40 40) u104 104),Z926,Z926⟩,(R u57 Z2509 57),(R Z4913 u84 84),Z6208⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6800,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1415 u12 12) u32 32),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R Z5210 u100 100)⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z7022 u40 40) u104 104),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,Z1903,Z3568,(R (R Z5472 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z7496 u40 40) u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2243,(R (R Z4119 u63 63) u127 127),Z5804⟩,⟨(R (R Z993 u24 24) u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5020 u63 63) u127 127),(R (R (R Z6332 u40 40) u80 80) u104 104)⟩⟩,⟨⟨⟨Z141,(R Z6847 u92 92),Z141,Z141⟩,(R u1 Z1663 1),Z3352,(R Z5315 u100 100)⟩,⟨⟨(R Z461 u12 12),(R (R Z7102 u40 40) u104 104),(R Z461 u12 12),(R Z461 u12 12)⟩,Z1977,Z3653,(R Z5522 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z7591 u92 92),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2334,(R Z4375 u100 100),(R (R Z5867 u63 63) u127 127)⟩,⟨Z1082,Z2658,(R (R Z5076 u84 84) u100 100),Z6468⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6713,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u121 Z1271 121),(R (R Z2873 u87 87) u127 127),(R Z5138 u84 84)⟩,⟨⟨Z271,(R Z6922 u92 92),Z271,Z271⟩,(R Z1760 u100 100),Z3441,(R (R Z5381 u63 63) u127 127)⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R (R Z7284 u40 40) u104 104),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,(R u121 Z2126 121),Z3741,(R (R (R Z5706 u63 63) u100 100) u127 127)⟩,⟨⟨Z899,(R Z7750 u92 92),Z899,Z899⟩,Z2406,(R (R Z4646 u63 63) u127 127),Z6080⟩⟩,⟨⟨⟨Z35,Z6758,Z35,Z35⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u121 Z2960 121),(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z324 71),Z6953,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1827,Z3501,(R Z5448 u100 100)⟩,⟨⟨Z654,(R (R Z7413 u80 80) u92 92),Z654,Z654⟩,Z2207,Z3837,(R (R Z5773 u63 63) u127 127)⟩,⟨⟨Z941,(R (R Z7834 u40 40) u104 104),Z941,Z941⟩,(R u121 Z2541 121),Z4921,Z6232⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6806,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1447,(R u126 Z3198 126),(R Z5248 u100 100)⟩,⟨⟨(R u1 Z398 1),Z7054,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1921,Z3582,Z5476⟩,⟨⟨(R u7 Z720 7),(R Z7525 u92 92),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u76 Z2275 76),(R Z4162 u84 84),(R (R Z5822 u63 63) u127 127)⟩,⟨Z1046,(R (R Z2611 u118 118) u122 122),Z5036,(R Z6364 u92 92)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z6864 u40 40) u104 104),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u65 Z1692 65),Z3372,Z5322⟩,⟨⟨(R u76 Z477 76),(R (R Z7147 u40 40) u104 104),(R u76 Z477 76),(R u76 Z477 76)⟩,(R u7 Z1995 7),Z3663,(R (R Z5550 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),Z7605,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2345,(R (R Z4418 u63 63) u127 127),Z5964⟩,⟨(R u88 Z1105 88),(R u124 (R u116 Z2703 116) 124),(R Z5081 u84 84),Z6484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6718,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1279 121),Z2878,(R Z5151 u84 84)⟩,⟨⟨Z293,(R Z6932 u80 80),Z293,Z293⟩,Z1771,Z3456,(R (R Z5389 u63 63) u127 127)⟩,⟨⟨Z599,(R Z7299 u80 80),Z599,Z599⟩,(R (R Z2157 u46 46) u58 58),Z3776,(R (R Z5731 u63 63) u127 127)⟩,⟨⟨Z910,(R Z7756 u92 92),Z910,Z910⟩,(R Z2451 u127 127),(R (R Z4671 u63 63) u127 127),Z6148⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6765,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1341,(R (R u121 Z2964 121) u122 122),(R Z5183 u84 84)⟩,⟨⟨(R u71 Z331 71),(R (R Z6977 u40 40) u104 104),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1871,Z3509,Z5461⟩,⟨⟨Z685,(R Z7468 u80 80),Z685,Z685⟩,Z2224,Z3866,Z5780⟩,⟨(R (R Z966 u84 84) u87 87),(R u121 Z2548 121),Z4962,(R Z6256 u92 92)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6817,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u95 Z1485 95),Z3319,Z5270⟩,⟨⟨(R u65 Z422 65),Z7062,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1931,Z3595,(R (R Z5487 u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R Z7541 u40 40) u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u124 (R u76 Z2287 76) 124),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z5836 u63 63) u127 127)⟩,⟨Z1058,(R Z2638 u52 52),(R (R Z5046 u63 63) u127 127),Z6392⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6877 u40 40) u104 104),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u65 Z1700 65),Z3382,(R Z5352 u100 100)⟩,⟨⟨(R u76 Z482 76),(R (R Z7163 u40 40) u104 104),(R u76 Z482 76),(R u76 Z482 76)⟩,(R u71 Z2018 71),Z3708,Z5574⟩,⟨⟨(R u65 Z853 65),(R (R Z7613 u40 40) u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u126 Z2380 126),(R (R (R Z4510 u63 63) u100 100) u127 127),Z5980⟩,⟨(R u7 Z1145 7),(R (R Z2741 u54 54) u61 61),(R (R (R Z5087 u63 63) u84 84) u127 127),(R (R (R Z6552 u40 40) u92 92) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6733 u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1291,(R u57 Z2947 57),(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨Z297,(R Z6939 u80 80),Z297,Z297⟩,Z1791,Z3471,Z5403⟩,⟨⟨Z631,(R Z7322 u92 92),Z631,Z631⟩,Z2173,Z3784,(R (R Z5749 u63 63) u127 127)⟩,⟨⟨(R Z914 u84 84),(R Z7765 u92 92),(R Z914 u84 84),(R Z914 u84 84)⟩,Z2481,(R (R Z4726 u63 63) u127 127),Z6180⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6787 u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u95 Z1384 95),(R u124 (R u121 Z3047 121) 124),Z5194⟩,⟨⟨(R u7 Z336 7),Z7010,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1895,Z3524,Z5467⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z7489,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z2239,(R Z4052 u84 84),Z5792⟩,⟨Z973,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4999 u100 100),(R Z6304 u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z6824 u40 40) u104 104),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u96 (R u95 Z1582 95) 96),Z3323,(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u65 Z430 65),(R Z7074 u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1971 u104 104) u118 118),Z3642,(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R Z780 u12 12),Z7554,(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R Z2318 u46 46) u61 61),Z4291,(R (R Z5849 u63 63) u127 127)⟩,⟨(R Z1073 u87 87),(R u116 Z2645 116),(R Z5059 u84 84),(R (R Z6432 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6895,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1723,Z3388,(R (R (R Z5362 u63 63) u100 100) u127 127)⟩,⟨⟨(R Z518 u12 12),Z7207,(R Z518 u12 12),(R Z518 u12 12)⟩,(R u71 Z2023 71),Z3715,(R (R (R Z5671 u63 63) u100 100) u127 127)⟩,⟨⟨Z875,(R (R Z7624 u40 40) u104 104),Z875,Z875⟩,(R u126 Z2390 126),Z4527,(R (R Z6012 u40 40) u104 104)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z2769 u118 118),(R Z5095 u84 84),Z6644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6680 u40 40) u104 104),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u121 Z1265 121),Z2829,(R (R Z5128 u84 84) u100 100)⟩,⟨⟨Z268,(R (R Z6912 u40 40) u104 104),Z268,Z268⟩,Z1744,Z3425,Z5375⟩,⟨⟨(R u76 Z576 76),(R (R (R Z7252 u40 40) u92 92) u104 104),(R u76 Z576 76),(R u76 Z576 76)⟩,(R u57 Z2095 57),Z3722,(R (R (R Z5697 u63 63) u100 100) u127 127)⟩,⟨⟨Z888,(R Z7745 u92 92),Z888,Z888⟩,Z2401,(R (R Z4587 u63 63) u127 127),Z6056⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6752,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1313 u30 30) u58 58),(R u121 Z2957 121),(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z319 71),(R Z6949 u92 92),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1816 u100 100),Z3495,(R (R Z5416 u63 63) u127 127)⟩,⟨⟨Z651,Z7385,Z651,Z651⟩,Z2189,Z3825,Z5768⟩,⟨⟨Z935,(R (R Z7818 u40 40) u104 104),Z935,Z935⟩,(R u57 Z2512 57),(R Z4914 u84 84),Z6212⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6801 u40 40) u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1417 u12 12) u32 32) u60 60),(R u126 (R u121 Z3155 121) 126),Z5212⟩,⟨⟨Z387,Z7045,Z387,Z387⟩,Z1905,Z3569,Z5473⟩,⟨⟨(R u7 Z710 7),Z7498,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2244,(R (R Z4142 u84 84) u100 100),(R (R Z5810 u63 63) u127 127)⟩,⟨Z1032,(R u116 Z2589 116),Z5022,(R Z6340 u80 80)⟩⟩,⟨⟨⟨Z157,Z6856,Z157,Z157⟩,(R u1 Z1666 1),Z3353,Z5317⟩,⟨⟨(R Z462 u12 12),(R Z7131 u92 92),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u7 Z1990 7),Z3656,(R Z5525 u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z7592 u40 40) u92 92) u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2339,Z4383,(R (R Z5870 u63 63) u127 127)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z2665,(R Z5077 u84 84),Z6472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6714,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1274 121),(R (R Z2875 u87 87) u127 127),(R Z5142 u84 84)⟩,⟨⟨Z290,Z6924,Z290,Z290⟩,(R Z1762 u100 100),Z3443,Z5384⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z7293 u80 80),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,(R u121 Z2128 121),Z3756,Z5710⟩,⟨⟨Z907,(R Z7753 u92 92),Z907,Z907⟩,(R Z2448 u127 127),(R (R Z4647 u63 63) u127 127),(R (R Z6084 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6759 u40 40) u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 Z2961 121),(R Z5179 u84 84)⟩,⟨⟨(R u71 Z326 71),Z6956,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1833,Z3503,(R (R (R Z5453 u63 63) u100 100) u127 127)⟩,⟨⟨Z657,(R (R Z7447 u80 80) u92 92),Z657,Z657⟩,Z2210,Z3840,Z5776⟩,⟨⟨Z942,(R (R Z7843 u40 40) u104 104),Z942,Z942⟩,(R u121 Z2542 121),Z4931,(R Z6236 u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6808 u92 92),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R Z5252 u100 100)⟩,⟨⟨(R u65 Z415 65),Z7055,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1922,Z3585,Z5478⟩,⟨⟨(R u7 Z723 7),(R (R (R Z7526 u40 40) u92 92) u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u124 (R u76 Z2278 76) 124),(R Z4164 u84 84),(R (R Z5827 u63 63) u127 127)⟩,⟨Z1047,Z2613,Z5039,Z6372⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z6869 u40 40) u104 104),(R Z165 u12 12),(R Z165 u12 12)⟩,(R u65 Z1694 65),Z3373,Z5324⟩,⟨⟨(R u76 Z478 76),Z7149,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u7 Z1996 7),Z3670,(R (R Z5558 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),Z7606,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2346,(R (R Z4419 u63 63) u127 127),Z5968⟩,⟨(R u88 Z1114 88),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z5082 u84 84),Z6492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6721 u92 92),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1280 121),(R u116 (R u88 Z2911 88) 116),(R Z5152 u84 84)⟩,⟨⟨Z294,(R Z6933 u80 80),Z294,Z294⟩,Z1773,Z3458,(R (R Z5396 u63 63) u127 127)⟩,⟨⟨Z606,(R Z7301 u80 80),Z606,Z606⟩,(R (R Z2159 u46 46) u58 58),Z3780,Z5732⟩,⟨⟨(R Z911 u84 84),(R (R (R Z7759 u40 40) u92 92) u104 104),(R Z911 u84 84),(R Z911 u84 84)⟩,(R Z2452 u127 127),Z4684,Z6160⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6769 u92 92),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1349,(R u57 Z3032 57),(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z6995 u92 92),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,Z1876,Z3517,(R (R Z5463 u63 63) u127 127)⟩,⟨⟨Z687,(R (R (R Z7474 u40 40) u80 80) u104 104),Z687,Z687⟩,Z2233,Z3868,(R (R Z5782 u63 63) u127 127)⟩,⟨(R Z967 u84 84),(R u121 Z2550 121),Z4963,(R (R Z6276 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6819 u92 92),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u95 Z1487 95),Z3320,Z5271⟩,⟨⟨(R u65 Z424 65),(R Z7068 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3596,Z5488⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z7543,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,Z2295,(R Z4267 u100 100),Z5840⟩,⟨Z1067,(R u116 Z2640 116),Z5048,Z6400⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6887,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u65 Z1701 65),Z3384,(R Z5353 u100 100)⟩,⟨⟨Z491,Z7182,Z491,Z491⟩,(R u71 Z2019 71),Z3710,(R (R (R Z5662 u63 63) u100 100) u127 127)⟩,⟨⟨(R u65 Z854 65),Z7615,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u126 Z2382 126),(R (R (R Z4511 u63 63) u100 100) u127 127),(R Z5992 u92 92)⟩,⟨(R u7 Z1148 7),Z2761,(R Z5092 u84 84),(R Z6560 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6742,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1302,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5161 u84 84)⟩,⟨⟨Z298,(R Z6940 u80 80),Z298,Z298⟩,Z1803,Z3472,(R (R Z5407 u63 63) u127 127)⟩,⟨⟨Z635,(R Z7356 u92 92),Z635,Z635⟩,Z2177,Z3786,(R (R Z5751 u63 63) u127 127)⟩,⟨⟨(R Z916 u84 84),(R Z7767 u92 92),(R Z916 u84 84),(R Z916 u84 84)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z4904 u84 84),Z6188⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6794,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u95 Z1386 95),(R u124 (R u121 Z3048 121) 124),Z5199⟩,⟨⟨(R u7 Z339 7),(R (R Z7011 u40 40) u104 104),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1897,Z3527,Z5468⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z7491 u92 92),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z2240,Z4087,(R (R Z5795 u63 63) u127 127)⟩,⟨Z978,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z5001 u63 63) u100 100) u127 127),(R (R Z6312 u80 80) u92 92)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6828,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u96 (R u95 Z1585 95) 96),Z3324,Z5292⟩,⟨⟨(R u65 Z431 65),(R Z7076 u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1973 u104 104) u118 118),Z3644,(R (R Z5502 u63 63) u127 127)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z7560 u40 40) u104 104),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,(R (R Z2320 u46 46) u61 61),(R (R Z4310 u63 63) u127 127),(R (R Z5851 u63 63) u127 127)⟩,⟨Z1074,(R u116 Z2646 116),(R Z5066 u84 84),Z6440⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6896 u40 40) u104 104),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1724,Z3390,Z5363⟩,⟨⟨Z519,Z7209,Z519,Z519⟩,(R Z2024 u104 104),Z3716,(R Z5673 u100 100)⟩,⟨⟨Z877,(R (R (R Z7647 u40 40) u92 92) u104 104),Z877,Z877⟩,(R u126 Z2391 126),Z4531,Z6020⟩,⟨(R u88 (R (R Z1231 u84 84) u87 87) 88),(R Z2770 u118 118),(R (R (R Z5101 u63 63) u84 84) u127 127),Z6652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6688 u40 40) u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u121 Z1268 121),Z2848,(R (R Z5132 u84 84) u100 100)⟩,⟨⟨Z269,Z6918,Z269,Z269⟩,Z1757,Z3427,Z5376⟩,⟨⟨(R u76 Z581 76),(R (R Z7267 u40 40) u104 104),(R u76 Z581 76),(R u76 Z581 76)⟩,(R u121 Z2117 121),Z3733,(R (R (R Z5701 u63 63) u100 100) u127 127)⟩,⟨⟨Z895,(R Z7747 u92 92),Z895,Z895⟩,Z2402,Z4595,(R Z6064 u92 92)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6754 u92 92),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1314 u30 30) u58 58),(R u121 Z2958 121),(R Z5172 u84 84)⟩,⟨⟨(R u71 Z320 71),Z6951,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1820,Z3498,(R Z5419 u100 100)⟩,⟨⟨Z652,Z7387,Z652,Z652⟩,Z2196,Z3830,Z5769⟩,⟨⟨Z938,(R (R Z7823 u40 40) u104 104),Z938,Z938⟩,(R u57 Z2518 57),(R Z4915 u84 84),(R (R Z6216 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6803,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1419 u12 12) u32 32) u60 60),(R u126 (R u121 Z3156 121) 126),Z5216⟩,⟨⟨(R u1 Z389 1),Z7047,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1909,Z3570,Z5474⟩,⟨⟨(R u7 Z714 7),Z7500,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2247,(R Z4154 u84 84),(R (R Z5813 u63 63) u127 127)⟩,⟨Z1038,(R u116 Z2590 116),Z5026,(R Z6348 u80 80)⟩⟩,⟨⟨⟨Z160,Z6857,Z160,Z160⟩,(R u1 Z1672 1),Z3355,Z5318⟩,⟨⟨(R u76 Z467 76),(R (R (R Z7132 u40 40) u92 92) u104 104),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u7 Z1992 7),Z3658,(R (R (R Z5531 u63 63) u100 100) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z7594 u92 92),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2342,Z4387,Z5956⟩,⟨(R (R Z1101 u30 30) u54 54),(R u124 (R u116 Z2694 116) 124),(R Z5078 u84 84),(R (R Z6476 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6715,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u121 Z1276 121),(R (R Z2876 u87 87) u127 127),(R Z5148 u84 84)⟩,⟨⟨Z291,Z6926,Z291,Z291⟩,(R Z1764 u100 100),Z3445,Z5385⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z7294 u80 80),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,Z2131,Z3763,(R (R Z5716 u63 63) u127 127)⟩,⟨⟨Z908,(R (R (R Z7754 u40 40) u92 92) u104 104),Z908,Z908⟩,Z2449,Z4652,Z6092⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6763,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1339 u94 94) u122 122),(R u121 Z2962 121),(R Z5180 u84 84)⟩,⟨⟨(R u71 Z327 71),(R Z6961 u92 92),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1839 u40 40) u52 52),Z3505,Z5454⟩,⟨⟨Z663,(R (R (R (R Z7448 u40 40) u80 80) u92 92) u104 104),Z663,Z663⟩,Z2213,Z3854,(R (R Z5778 u63 63) u127 127)⟩,⟨Z943,(R u121 Z2544 121),Z4946,Z6240⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6812,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1472 u30 30) u61 61),(R u64 (R u62 Z3278 62) 64),(R (R (R Z5257 u63 63) u100 100) u127 127)⟩,⟨⟨(R u65 Z418 65),(R Z7058 u92 92),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1923,Z3586,(R (R Z5480 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z7528 u92 92),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u76 Z2281 76),(R Z4168 u84 84),(R (R Z5831 u63 63) u127 127)⟩,⟨Z1049,Z2632,(R (R Z5041 u63 63) u127 127),Z6376⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z6874 u40 40) u104 104),(R Z166 u12 12),(R Z166 u12 12)⟩,(R u65 Z1695 65),Z3375,(R (R Z5326 u63 63) u127 127)⟩,⟨⟨(R u76 Z479 76),(R (R Z7153 u40 40) u104 104),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u7 Z1997 7),Z3675,(R (R Z5565 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z7607 u40 40) u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2347,(R Z4487 u100 100),(R Z5972 u80 80)⟩,⟨(R (R Z1127 u94 94) u118 118),Z2719,(R Z5083 u84 84),(R Z6544 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6726 u40 40) u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1282,(R u57 Z2945 57),(R Z5153 u84 84)⟩,⟨⟨Z295,(R (R Z6936 u80 80) u92 92),Z295,Z295⟩,Z1787,Z3469,Z5397⟩,⟨⟨Z609,(R Z7310 u92 92),Z609,Z609⟩,(R (R Z2161 u46 46) u58 58),Z3782,(R (R Z5737 u63 63) u127 127)⟩,⟨⟨(R Z912 u84 84),(R (R (R Z7760 u40 40) u92 92) u104 104),(R Z912 u84 84),(R Z912 u84 84)⟩,(R Z2453 u127 127),(R (R Z4706 u63 63) u127 127),Z6172⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6774 u40 40) u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u95 Z1378 95),(R u57 Z3034 57),(R (R (R Z5189 u63 63) u84 84) u127 127)⟩,⟨⟨Z334,(R (R (R Z6996 u40 40) u92 92) u104 104),Z334,Z334⟩,Z1879,Z3519,Z5464⟩,⟨⟨Z696,(R Z7476 u80 80),Z696,Z696⟩,Z2237,Z3875,(R (R Z5785 u63 63) u127 127)⟩,⟨(R (R Z968 u84 84) u87 87),(R u121 Z2551 121),(R (R Z4978 u63 63) u127 127),Z6292⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6821,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1498 u94 94),Z3321,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R u65 Z427 65),(R Z7069 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1955,Z3613,(R (R Z5493 u63 63) u127 127)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z7547 u40 40) u104 104),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,Z2310,Z4275,(R (R Z5842 u63 63) u127 127)⟩,⟨(R Z1070 u87 87),(R u116 Z2642 116),(R (R Z5050 u63 63) u127 127),Z6404⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6888,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u65 Z1703 65),Z3385,(R Z5356 u100 100)⟩,⟨⟨(R Z514 u12 12),(R Z7196 u80 80),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u71 Z2021 71),Z3712,(R Z5665 u100 100)⟩,⟨⟨(R u65 Z856 65),(R (R Z7618 u40 40) u104 104),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u126 Z2384 126),(R (R (R Z4512 u63 63) u100 100) u127 127),Z6004⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z2766 u118 118),(R Z5093 u84 84),Z6632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6743 u40 40) u104 104),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1310 u30 30) u58 58),(R u121 Z2954 121),(R Z5162 u84 84)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z6941 u40 40) u80 80) u104 104),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1813 u100 100),Z3489,Z5409⟩,⟨⟨Z646,(R (R (R Z7357 u40 40) u92 92) u104 104),Z646,Z646⟩,Z2180,Z3789,Z5758⟩,⟨⟨Z917,(R (R Z7798 u40 40) u104 104),Z917,Z917⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z4905 u84 84),(R Z6196 u92 92)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6796 u92 92),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1391 u92 92),(R u121 Z3059 121),Z5201⟩,⟨⟨(R u71 Z361 71),Z7016,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1898,Z3534,Z5469⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z7493,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,Z2241,Z4095,Z5796⟩,⟨Z984,(R (R Z2584 u52 52) u58 58),(R (R Z5011 u63 63) u127 127),(R Z6324 u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z6843 u40 40) u92 92) u104 104),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u95 (R Z1605 u87 87) 95) u127 127),Z3326,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨Z440,(R (R (R Z7077 u40 40) u80 80) u104 104),Z440,Z440⟩,(R (R Z1974 u104 104) u118 118),Z3645,Z5503⟩,⟨⟨Z811,(R Z7568 u92 92),Z811,Z811⟩,Z2326,(R (R Z4311 u63 63) u127 127),(R (R Z5859 u63 63) u127 127)⟩,⟨(R Z1075 u87 87),(R u116 Z2647 116),(R Z5069 u84 84),(R Z6456 u92 92)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6902 u80 80),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1726,Z3413,Z5367⟩,⟨⟨(R u76 Z522 76),(R Z7217 u92 92),(R u76 Z522 76),(R u76 Z522 76)⟩,Z2083,Z3718,(R (R (R Z5679 u63 63) u100 100) u127 127)⟩,⟨⟨Z879,(R Z7649 u92 92),Z879,Z879⟩,(R u126 Z2393 126),Z4555,Z6036⟩,⟨Z1235,Z2771,(R Z5106 u84 84),(R (R Z6656 u40 40) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14695 ok14695)
