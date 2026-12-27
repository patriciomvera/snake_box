import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s37074 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 7674638250666331865110) (lf 90117)) (node (lf 30239321546787) (lf 1035953265466703883) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989319) (lf 981884785868357686) (lf 6375989319) (lf 6375989319)) (node (lf 62129454227529) (lf 1103472078725873686) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1400971) (lf 9059893259) (lf 1071965575314260038) (lf 1400971)) (node (lf 12819226791) (lf 116561118134296) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834291348) (lf 1008906378532159542) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203773452495) (lf 747680010642702358) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161207443) (lf 11543863336) (lf 14161207443) (lf 14161207443)) (node (lf 12819259563) (lf 100066027700278) (lf 12819259563) (lf 12819259563)) (node (lf 1810645) (lf 1080983764853276744) (lf 1810645) (lf 1810645)) (node (lf 1693419988264484952) (lf 114361558433872) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2080595991) (lf 126456722931723) (lf 2080595991) (lf 2080595991)) (node (lf 15369674949) (lf 1144050655263965304) (lf 15369674949) (lf 15369674949)) (node (lf 15504007331) (lf 9372026973210245202010) (lf 15504007331) (lf 15504007331)) (node (lf 3195173) (lf 8781388846397831544844) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3514795) (lf 7674638256163890004000) (lf 1335431)) (node (lf 26940786663461) (lf 1117021359509012586) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843434569) (lf 139650863038590) (lf 62127843434569) (lf 62127843434569)) (node (lf 136355080093924) (lf 1103478676869480486) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647185) (lf 123154362794008) (lf 8560262135479863541828) (lf 647185)) (node (lf 132504104607889) (lf 1026937269984591896) (lf 132504104607889) (lf 132504104607889)) (node (lf 999917878626533526) (lf 119859653066824) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 132507192074449) (lf 738678308946083872) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 116558702747780) (lf 131950455947304) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953575599) (lf 128655746629738) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 1117019159478976584) (lf 17114603743) (lf 17114603743)) (node (lf 1720444884563640382) (lf 1044942874817134660) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 8191210140627843104918) (lf 126453166161992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 12885491752) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099005867797004484) (lf 9371981942711529554020) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3244337) (lf 7010501419716539875348) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 8781587017975575740452) (lf 9463472261)) (node (lf 15772000427) (lf 116558702215192) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 1117009267364134996) (lf 1728595) (lf 1728595)) (node (lf 130857656139946) (lf 1103509466014089296) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433759) (lf 11544002571) (lf 1433759) (lf 1433759)) (node (lf 169328146415636) (lf 1144039658134208536) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101272277) (lf 1008926176184107098) (lf 15101272277) (lf 15101272277)) (node (lf 2023669) (lf 936838891574001700) (lf 2023669) (lf 2023669))) (node (node (lf 48930482233365) (lf 126455381057638) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691389105) (lf 1035944472997576788) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332287299617) (lf 8634085149367948017748) (lf 53332287299617) (lf 53332287299617)) (node (lf 3350935) (lf 1071975467697684568) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453079196) (lf 1035944471588290644) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13893198019) (lf 136347495497768) (lf 13893198019) (lf 13893198019)) (node (lf 128108608643271) (lf 134700107628564) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277119) (lf 7969786154746709934100) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1237127) (lf 3375481) (lf 7969876236634862157862) (lf 1237127)) (node (lf 3288719399) (lf 131948911853592) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 1053968768185483366) (lf 48933972254741) (lf 48933972254741)) (node (lf 110621361578709332299202606) (lf 738671711876317204) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456905) (lf 125354795368455) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 131951865233448) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510733373595) (lf 1117019164310962278) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121147495) (lf 882798994580340778) (lf 8121147495) (lf 8121147495))) (node (node (lf 86322065875085) (lf 1035927978913873974) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1117015863360159840) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 9372062998708729348180) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195157) (lf 7969660049559096819724) (lf 3195157) (lf 3195157))) (node (node (lf 12013887651) (lf 1080983764853276683) (lf 12013887651) (lf 12013887651)) (node (lf 14027366541) (lf 1117015860944044072) (lf 14027366541) (lf 14027366541)) (node (lf 8781695141208057757862) (lf 134706147426414) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457353) (lf 8560226080294565445652) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 828753601236353050) (lf 548875)) (node (lf 30239724199971) (lf 1117018059967332363) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027448519) (lf 1080963977670688822) (lf 14027448519) (lf 14027448519)) (node (lf 57731139051561) (lf 1103486372645683226) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 147335631970314) (lf 126452897726475) (lf 1044957171689521246) (lf 147335631970314)) (node (lf 62125695688745) (lf 136352327729176) (lf 62125695688745) (lf 62125695688745)) (node (lf 14967054535) (lf 1116992771199664182) (lf 14967054535) (lf 14967054535)) (node (lf 8855513644349823500462) (lf 882787999464062998) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 4832165899) (lf 1220629) (lf 1220629)) (node (lf 12752142506) (lf 1026920781068402742) (lf 12752142506) (lf 12752142506)) (node (lf 53332690034767) (lf 1035951066443415624) (lf 53332690034767) (lf 53332690034767)) (node (lf 136905775456473) (lf 130854232850542) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375596055) (lf 136352327884920) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 116559775957032) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 9150612004428334268512) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 7969759128750899150860) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3457381) (lf 7674728328156437577760) (lf 1597579)) (node (lf 10920940892388331929636) (lf 1144042956669141003) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12396644407632502259728) (lf 125355869110344) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 61030076801099) (lf 1103509463866605616) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81605370723245044590002182) (lf 126450682494987) (lf 8560262136579375169606) (lf 81605370723245044590002182)) (node (lf 1080969475564880016) (lf 1117009263874179096) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1108007568218308758) (lf 128655746220104) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 132507124957392) (lf 882793497022201888) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 84022336846697872777953286) (lf 136347495235595) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691372703) (lf 116558702215240) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070927) (lf 1144042956669141064) (lf 14967070927) (lf 14967070927)) (node (lf 140204310388927) (lf 972886380290703430) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1297054836638023696) (lf 136347495497735) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 48933703852101) (lf 125357211287592) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099005867796758692) (lf 9372026978707803340900) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3391797) (lf 8560027921910960783380) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 828759099599880230) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 126454307012632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107586579) (lf 1053962171115716698) (lf 6107586579) (lf 6107586579)) (node (lf 1957999) (lf 1103512766159634536) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 12886179851) (lf 1187857) (lf 1187857)) (node (lf 11437260579116744491030) (lf 1144046255204073496) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354476007636) (lf 1117012567241195610) (lf 136354476007636) (lf 136354476007636)) (node (lf 2023651) (lf 765703205245239334) (lf 2023651) (lf 2023651))) (node (node (lf 10404368998033136959498) (lf 136350985674872) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115624272048) (lf 1144030864054665300) (lf 106115624272048) (lf 106115624272048)) (node (lf 12986944728738332016672) (lf 8486529211176512684116) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3383707) (lf 5682263784414951669772) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 1080980467862077524) (lf 1335331) (lf 1335331)) (node (lf 15772246211) (lf 1026937269984591912) (lf 15772246211) (lf 15772246211)) (node (lf 131407277777063) (lf 134701315588134) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 972878684514615316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79174032212100) (lf 3473785) (lf 8781587019075087368230) (lf 79174032212100)) (node (lf 4228243499) (lf 11543314456) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522401300) (lf 1144042959756312682) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132507192090831) (lf 855765302188163092) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14027202705) (lf 126454307012619) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 12886311068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1144046259633373296) (lf 120410684874907) (lf 120410684874907)) (node (lf 7986798647) (lf 101166882029616) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506840682645) (lf 1080963973643681803) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235375299) (lf 1080989265364385892) (lf 15235375299) (lf 15235375299)) (node (lf 1013430876934635680) (lf 9150593986731289870426) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277079) (lf 6493929530858903093260) (lf 3277079) (lf 3277079))) (node (node (lf 6778298403) (lf 1144034160575987723) (lf 6778298403) (lf 6778298403)) (node (lf 114362766885004) (lf 1144039658134208552) (lf 114362766885004) (lf 114362766885004)) (node (lf 1908841) (lf 1103486371706159116) (lf 1908841) (lf 1908841)) (node (lf 3244363) (lf 8781623037976501747732) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 7010501426313609642016) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1080990363466727526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 116561118855252) (lf 14966972619) (lf 14966972619)) (node (lf 66527500509225) (lf 1103500666699710496) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10537279629) (lf 10470121496) (lf 7674737355146901635140) (lf 10537279629)) (node (lf 1369155862660497424) (lf 123151745351704) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14564253847) (lf 8634103147273783115830) (lf 14564253847) (lf 14564253847)) (node (lf 1974385) (lf 999881589775908886) (lf 1974385) (lf 1974385))) (node (node (lf 10182981044251920580612) (lf 123151745089547) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 104465551409306) (lf 1116992773615976502) (lf 104465551409306) (lf 104465551409306)) (node (lf 12913153249393756454942) (lf 1144037459110920264) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 1121531563521933528) (lf 972881982244192318) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12819112095) (lf 119855827861576) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 126455380754472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603338648727339044) (lf 9150639026026098540640) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3457321) (lf 8781650055176219508748) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 8560036937906308562980) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1144046255204073483) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 136350985551944) (lf 15101206735) (lf 15101206735)) (node (lf 1630363545429098570) (lf 134705074077790) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433745) (lf 136348502523928) (lf 8560262142076933308496) (lf 1433745)) (node (lf 1499315) (lf 1144034160575987736) (lf 1499315) (lf 1499315)) (node (lf 53332287332377) (lf 981901279884951636) (lf 53332287332377) (lf 53332287332377)) (node (lf 132506722107568) (lf 999887087334047776) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10256632915856606773254) (lf 116559775956999) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819292335) (lf 126454307012680) (lf 12819292335) (lf 12819292335)) (node (lf 140202699612319) (lf 8412697198885266473044) (lf 140202699612319) (lf 140202699612319)) (node (lf 140204243271870) (lf 936859782294929482) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 123705863954589) (lf 139646433034251) (lf 123705863954589) (lf 123705863954589)) (node (lf 99135754527527676485877828) (lf 139650862661672) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731273252903) (lf 9150666050922397696102) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522869) (lf 7305658332095684329492) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 891813892429758502) (lf 13221666949)) (node (lf 97318390243469) (lf 139648446742552) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1026943871886327904) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574823) (lf 101164466110476) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288604689) (lf 116558702633044) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503480342) (lf 12886179880) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224275530) (lf 1080987068757049440) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1859763) (lf 891803994811842598) (lf 1859763) (lf 1859763))) (node (node (lf 14698127515) (lf 139649520590974) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 1053962170041974874) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 8855473099850629562452) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260685) (lf 6272559594774731063308) (lf 3260685) (lf 3260685))) (node (node (lf 3422904355) (lf 1144030862645379156) (lf 3422904355) (lf 3422904355)) (node (lf 8634058124478159274122) (lf 1008926169741606952) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407143526567) (lf 134702926200894) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342661) (lf 7674728321559367811092) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9664798852) (lf 3219847) (lf 8781650069469870669862) (lf 9664798852)) (node (lf 7449600047) (lf 126455380754456) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237829) (lf 954868686333313078) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192058031) (lf 936830095480979476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812111379) (lf 131951865233419) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 123156846313568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 1035944469373550664) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16712130743) (lf 936845488643768368) (lf 16712130743) (lf 16712130743))) (node (node (lf 990879889489084556) (lf 1144014369366392843) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042021443) (lf 1080990364876013670) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 9371972930014716657754) (lf 7181492323) (lf 7181492323)) (node (lf 3162395) (lf 6272586616372495335436) (lf 3162395) (lf 3162395))) (node (node (lf 125905692565637) (lf 1035951066443415563) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 1144040757645852712) (lf 1695823) (lf 1695823)) (node (lf 57731273498665) (lf 1103512759985618956) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244369) (lf 8560009908611962896406) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 7969741125347505913888) (lf 1335429)) (node (lf 1035923583015338118) (lf 1117019159478976523) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 126456723505254) (lf 16040845519) (lf 16040845519)) (node (lf 136905372803301) (lf 1103486373316771876) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11610988677) (lf 12886007832) (lf 7969930296323065118788) (lf 11610988677)) (node (lf 132504104607919) (lf 131948912115736) (lf 132504104607919) (lf 132504104607919)) (node (lf 14161600663) (lf 9371981917422762115126) (lf 14161600663) (lf 14161600663)) (node (lf 62129454063665) (lf 882790198487318554) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954848892909928580) (lf 125353654517800) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1432179319744348190) (lf 119859653607514) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025195727) (lf 1117018059967332424) (lf 123710025195727) (lf 123710025195727)) (node (lf 1999068) (lf 909834885995774020) (lf 1999068) (lf 1999068))) (node (node (lf 14966579355) (lf 125353386082376) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 139649520484392) (lf 15503843527) (lf 15503843527)) (node (lf 128108474425541) (lf 9372063005305799114848) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260715) (lf 7969714097152671875092) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3391851) (lf 8560172045895129923620) (lf 4630618117)) (node (lf 11745468587) (lf 11544002584) (lf 11745468587) (lf 11745468587)) (node (lf 15101206673) (lf 1026937274816561236) (lf 15101206673) (lf 15101206673)) (node (lf 13355938164155175485482) (lf 1103509465208782916) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695883) (lf 139646432641035) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 1117015860944044056) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 1053958873923010644) (lf 66526963769417) (lf 66526963769417)) (node (lf 811091) (lf 101166076723236) (lf 811091) (lf 811091))) (node (node (lf 819742003734659206) (lf 119858310889483) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325151) (lf 139648446742600) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 9150566961834990714964) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 1044949471886901328) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454621) (lf 1008922873824018516) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979639883) (lf 125351037042728) (lf 58829979639883) (lf 58829979639883)) (node (lf 108203214782563847118798918) (lf 9372026982006338224234) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473719) (lf 8560036929110215540756) (lf 3473719) (lf 3473719)))) (node (node (node (lf 188423) (lf 3424627) (lf 999900283486847014) (lf 188423)) (node (lf 95119165653132) (lf 116553870016536) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569923) (lf 1053967668673855588) (lf 14698569923) (lf 14698569923)) (node (lf 69826438291535) (lf 1044912088491556876) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715085) (lf 119857237147659) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 123155772080168) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287405265141786) (lf 1080989267780304996) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2007269) (lf 999890385868931110) (lf 2007269) (lf 2007269))) (node (node (lf 8043492070650799079562) (lf 981884780365135883) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 1026943870812586080) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 9150639019429028773972) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244303) (lf 7231790286609372577804) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 1035947767908483083) (lf 15235063971) (lf 15235063971)) (node (lf 14832722117) (lf 1144034160575987752) (lf 14832722117) (lf 14832722117)) (node (lf 131407143297191) (lf 134704134160464) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 8191246162823429537812) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352267) (lf 3408255) (lf 8560262121186212380714) (lf 352267)) (node (lf 16040468655) (lf 139649520484376) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406084) (lf 1053947878135644214) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 131407411994831) (lf 1071938084302340116) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013707411) (lf 136349911965816) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 131952939335792) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 1144030862041055304) (lf 14832853149) (lf 14832853149)) (node (lf 2023655) (lf 104465953783870) (lf 2023655) (lf 2023655))) (node (node (lf 2214846491) (lf 116561118584916) (lf 2214846491) (lf 2214846491)) (node (lf 11953868501719538221060) (lf 1117021360918298730) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369789635) (lf 8855491117547673960538) (lf 15369789635) (lf 15369789635)) (node (lf 3178785) (lf 8191048000041778364428) (lf 3178785) (lf 3178785))) (node (node (lf 125355399856260) (lf 1117015860944044043) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747535) (lf 1144046255204073512) (lf 7449747535) (lf 7449747535)) (node (lf 66527500755017) (lf 1103496267847827476) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391829) (lf 828753600967917590) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 7969786155846221561878) (lf 548869)) (node (lf 56627600613411) (lf 1035953267949748324) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449731143) (lf 1008906383632629814) (lf 7449731143) (lf 7449731143)) (node (lf 62129454227497) (lf 134702523662358) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1663115) (lf 9060024331) (lf 1044946176573243466) (lf 1663115)) (node (lf 16040452263) (lf 125357211287576) (lf 16040452263) (lf 16040452263)) (node (lf 14967054547) (lf 1026920777310076982) (lf 14967054547) (lf 14967054547)) (node (lf 140203773452463) (lf 792716006916489238) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013756563) (lf 100059182333963) (lf 12013756563) (lf 12013756563)) (node (lf 12819259547) (lf 954863187030343734) (lf 12819259547) (lf 12819259547)) (node (lf 14832803997) (lf 1117012562409111624) (lf 14832803997) (lf 14832803997)) (node (lf 206716307161192) (lf 118759604944984) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 4228112411) (lf 128655746220043) (lf 4228112411) (lf 4228112411)) (node (lf 14295801989) (lf 100067101294632) (lf 14295801989) (lf 14295801989)) (node (lf 15772442819) (lf 9372063002007264231514) (lf 15772442819) (lf 15772442819)) (node (lf 3162407) (lf 828753600296828940) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3375461) (lf 7969786161343779700768) (lf 1597575)) (node (lf 57727112241189) (lf 1117021358502264843) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192777) (lf 116559775957064) (lf 62128917192777) (lf 62128917192777)) (node (lf 136355549880550) (lf 134702523793446) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 647179) (lf 123151744958475) (lf 8560289157077627813956) (lf 647179)) (node (lf 864788446912544912) (lf 1035944469373550616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568621060246) (lf 123158187999304) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 132507192074417) (lf 747685508200841248) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 131948911853579) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 131954281513072) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 1144040757645852744) (lf 15101321375) (lf 15101321375)) (node (lf 1720444884563509310) (lf 1071964472581406788) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1318945) (lf 128651921014856) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 116561118134312) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099005867797004452) (lf 8855491123045232099428) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3309873) (lf 7231862348601457147924) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 8560262117887677497380) (lf 10000343173)) (node (lf 11745452195) (lf 119857237147672) (lf 11745452195) (lf 11745452195)) (node (lf 6107603027) (lf 1144030865128407124) (lf 6107603027) (lf 6107603027)) (node (lf 130857655943338) (lf 1103503968992739416) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695903) (lf 11544002699) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 1117019159478976536) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 1026940574693621850) (lf 16711885013) (lf 16711885013)) (node (lf 2007267) (lf 972867688593031204) (lf 2007267) (lf 2007267))) (node (node (lf 1261056276323049492) (lf 128654404042763) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 106115691389089) (lf 1053958871507091540) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457315920) (lf 8855446078252865290324) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3482023) (lf 1044957168468295774) (lf 3482023) (lf 3482023))) (node (node (lf 8265006124671624773776) (lf 1035944469373550603) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14698537163) (lf 139646433034280) (lf 14698537163) (lf 14698537163)) (node (lf 128108608643239) (lf 134700241846294) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309887) (lf 882806691967041556) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 3408249) (lf 8191246172719034187814) (lf 1368199)) (node (lf 4228259887) (lf 136347495235608) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 1117019162968784998) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 110621361574202983892762670) (lf 747678911131074580) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14026940553) (lf 125354795655268) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841239) (lf 136349911810088) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 1080992566315188330) (lf 122610245066955) (lf 122610245066955)) (node (lf 8121147447) (lf 891806193835098154) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572230805) (lf 1035927976698888203) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 1144037461124431968) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764448) (lf 8412724223781565628506) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162391) (lf 8191020978444014092300) (lf 3162391) (lf 3162391))) (node (node (lf 15235113123) (lf 1117012563415990362) (lf 15235113123) (lf 15235113123)) (node (lf 14832771213) (lf 1035953265466703912) (lf 14832771213) (lf 14832771213)) (node (lf 9076843046387410583718) (lf 1103463281961631756) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490121) (lf 8781587009179482718228) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 7969741122048971030554) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1144039658134208523) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966989007) (lf 1116992774689718326) (lf 14966989007) (lf 14966989007)) (node (lf 66528037642313) (lf 1103492969715548186) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95117487743109) (lf 131950455947275) (lf 1071984267011932264) (lf 95117487743109)) (node (lf 62125695639569) (lf 139650862661656) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577716441) (lf 1144014369366540342) (lf 16577716441) (lf 16577716441)) (node (lf 9372026984762365821102) (lf 891795198718820374) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5704425491) (lf 9328721960) (lf 5704425491) (lf 5704425491)) (node (lf 12752142490) (lf 1035927980323160118) (lf 12752142490) (lf 12752142490)) (node (lf 69825498701915) (lf 1053965465221333064) (lf 69825498701915) (lf 69825498701915)) (node (lf 136905775456441) (lf 882809989696618558) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375858207) (lf 139650862661643) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 119858310889512) (lf 1630279) (lf 1630279)) (node (lf 55531981545509) (lf 8855473106447699329120) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309863) (lf 7969849200743446724620) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3506533) (lf 7969876233336327274528) (lf 1335443)) (node (lf 1333122667058085924) (lf 1117024658043895920) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 12396716465226540187664) (lf 126455380754504) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 61030076801067) (lf 134702926594110) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187979) (lf 128651921014808) (lf 8560289158177139441734) (lf 1187979)) (node (lf 1080969475564863632) (lf 1144030862041055256) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1777753) (lf 131954281152584) (lf 1777753) (lf 1777753)) (node (lf 132507124957360) (lf 891800696276959264) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10256524826167014998022) (lf 136348770959400) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200686117047) (lf 119857237147720) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587355) (lf 1117024657037197384) (lf 17114587355) (lf 17114587355)) (node (lf 140204310257855) (lf 999907978054975558) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10625756950164884619280) (lf 136348502523976) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729796874309) (lf 128655746220072) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 8855491124144743727206) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 8781388850795878055956) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 7969786164642314584102) (lf 11074117765)) (node (lf 97318390292645) (lf 128653330300952) (lf 97318390292645) (lf 97318390292645)) (node (lf 1745107) (lf 1080983768879988826) (lf 1745107) (lf 1745107)) (node (lf 62129856929895) (lf 666609719791747084) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731789) (lf 12886179979) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 1144050653250650136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1144034165005467738) (lf 1794139) (lf 1794139)) (node (lf 2023635) (lf 792724803009511462) (lf 2023635) (lf 2023635))) (node (node (lf 10671595675) (lf 136350985551883) (lf 10671595675) (lf 10671595675)) (node (lf 106115624272032) (lf 1008926173768187994) (lf 106115624272032) (lf 106115624272032)) (node (lf 1585320401054597152) (lf 8855464092651374805076) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178765) (lf 5903624713299868942348) (lf 3178765) (lf 3178765))) (node (node (lf 2617548835) (lf 1080980466318344203) (lf 2617548835) (lf 2617548835)) (node (lf 15772377291) (lf 1080980466318344232) (lf 15772377291) (lf 15772377291)) (node (lf 135805324288199) (lf 134701584023594) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 1044936278552674324) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79174032212100) (lf 3506553) (lf 8560262118987189125158) (lf 79174032212100)) (node (lf 7449468971) (lf 116559775957016) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 1117024660526923888) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192090799) (lf 882786899952435220) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7674638256168252833928) (lf 126454307315814) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653869361651925142) (lf 11544002632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867210) (lf 1144050657679884408) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17114800375) (lf 855780695350951984) (lf 17114800375) (lf 17114800375))) (node (node (lf 121506840682637) (lf 1116992772206690358) (lf 121506840682637) (lf 121506840682637)) (node (lf 8338874188302428700867) (lf 1117018062383415396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 9371954915616207143002) (lf 1859683) (lf 1859683)) (node (lf 3293463) (lf 7969669056758351577100) (lf 3293463) (lf 3293463))) (node (node (lf 6778331173) (lf 1144034161448697946) (lf 6778331173) (lf 6778331173)) (node (lf 120960239353996) (lf 1053968763756265512) (lf 120960239353996) (lf 120960239353996)) (node (lf 62129454243941) (lf 1103496267310956556) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293515) (lf 8560289130689348747284) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7231862355198526914592) (lf 1106053)) (node (lf 100617059360931) (lf 1080990361923141643) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040714443) (lf 119859653738586) (lf 16040714443) (lf 16040714443)) (node (lf 132506789404901) (lf 1103503965234642976) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11611021453) (lf 9060024344) (lf 7969885260326791331908) (lf 11611021453)) (node (lf 11216124826914795094032) (lf 125351037042712) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577667223) (lf 8855464076158700388406) (lf 16577667223) (lf 16577667223)) (node (lf 62129856913489) (lf 1044917586049695766) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525670547) (lf 123154631229480) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 1144014371380248630) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668928030) (lf 1035953265466703944) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 1121531563521933496) (lf 999903580008464446) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966595743) (lf 119852807815179) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106405347334) (lf 128654404042792) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134550210374361710628) (lf 9371999954911015813216) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3522857) (lf 6051207677487115059220) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1089541) (lf 3424615) (lf 1044936279626416164) (lf 1089541)) (node (lf 1342097980609806346) (lf 1144050653854679160) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16174948559) (lf 139649520484424) (lf 16174948559) (lf 16174948559)) (node (lf 1630363545429098538) (lf 134705745166440) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695889) (lf 136347495104523) (lf 8781650092559614853200) (lf 1695889)) (node (lf 12282388643) (lf 1026943867054456856) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 1008922877649223764) (lf 66526426865737) (lf 66526426865737)) (node (lf 974947) (lf 1044923083607834656) (lf 974947) (lf 974947))) (node (node (lf 10671546515) (lf 116559776374868) (lf 10671546515) (lf 10671546515)) (node (lf 12819292319) (lf 128653330301000) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 8486484175180238897236) (lf 17114587343) (lf 17114587343)) (node (lf 140204243140798) (lf 972888579313958986) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 123708011454623) (lf 981901273039798283) (lf 123708011454623) (lf 123708011454623)) (node (lf 12101532535098593321030) (lf 116553870278696) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 56631493189671) (lf 9372026979807314968678) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359031) (lf 7674593213570546450452) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3506545) (lf 909828290939273254) (lf 13221798021)) (node (lf 792728653582860428) (lf 11543052312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1794259) (lf 1053965469650600032) (lf 1794259) (lf 1794259)) (node (lf 62129856897103) (lf 882782501905924108) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5436088337) (lf 116558702215179) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 10469572648) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224275482) (lf 1117015865776078944) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1728691) (lf 909818393321357350) (lf 1728691) (lf 1728691))) (node (node (lf 10671579283) (lf 105565330522123) (lf 10671579283) (lf 10671579283)) (node (lf 4765294659) (lf 1080983767806247002) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 9150621005030519259220) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326221) (lf 6493920523659648335884) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 1144030862041055243) (lf 11208532131) (lf 11208532131)) (node (lf 14027415749) (lf 1053962166686400552) (lf 14027415749) (lf 14027415749)) (node (lf 127008828350631) (lf 134703328854084) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162439) (lf 7969876226739257507860) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 3416479) (lf 8781695105466144456742) (lf 1138699)) (node (lf 11879702699) (lf 128654404042776) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237781) (lf 981890284097585206) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203907735759) (lf 972858892500008980) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1812127763) (lf 131951865454704) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 125355869569124) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 1053958868151468104) (lf 15101305051) (lf 15101305051)) (node (lf 17114783975) (lf 972874285662797872) (lf 17114783975) (lf 17114783975))) (node (node (lf 990878240020267148) (lf 12886007880) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 1117019161895043174) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459491) (lf 8855473103149164445786) (lf 7181459491) (lf 7181459491)) (node (lf 3244315) (lf 7231817308207136849932) (lf 3244315) (lf 3244315))) (node (node (lf 94569074278532) (lf 1053965465221333003) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 1080992560946429992) (lf 5436465227) (lf 5436465227)) (node (lf 66528037642343) (lf 1103469879568367636) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293521) (lf 7010501420816051503126) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 8560036935707285307424) (lf 1597573)) (node (lf 1035927981061849222) (lf 1117019160754192486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092566125297862) (lf 128655746760810) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117024664621465828) (lf 1103503965503078436) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11611119757) (lf 9060286488) (lf 8191291225207982391364) (lf 11611119757)) (node (lf 106114751766673) (lf 136347495497752) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577716423) (lf 8855491097756464660534) (lf 16577716423) (lf 16577716423)) (node (lf 1657386792662138960) (lf 891797397742075930) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 116558702747794) (lf 126452897726504) (lf 116558702747794) (lf 116558702747794)) (node (lf 1432213954964668462) (lf 123158188490848) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 140202833862875) (lf 1144039658134208584) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089087) (lf 936856483760046148) (lf 2089087) (lf 2089087))) (node (node (lf 12819095703) (lf 125353654517832) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 105565330522152) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108474425509) (lf 8634112179761805312100) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309867) (lf 8191075026037589147668) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3441003) (lf 8560181053094384680996) (lf 2483200005)) (node (lf 129204361732267) (lf 100066027552792) (lf 129204361732267) (lf 129204361732267)) (node (lf 16174948497) (lf 1035944474071318612) (lf 16174948497) (lf 16174948497)) (node (lf 131407411962027) (lf 1103509465343000646) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302663) (lf 10469310471) (lf 1302663) (lf 1302663)) (node (lf 417829) (lf 1035953265466703896) (lf 417829) (lf 417829)) (node (lf 53332287234073) (lf 1080980471687282772) (lf 53332287234073) (lf 53332287234073)) (node (lf 811059) (lf 855774098281185316) (lf 811059) (lf 811059))) (node (node (lf 18143619768341) (lf 125355869397092) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551833775) (lf 981901277469032532) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018385) (lf 9371927890719907987540) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195139) (lf 1071971069651173456) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454609) (lf 1008922871206674443) (lf 123708011454609) (lf 123708011454609)) (node (lf 12175256455500754599946) (lf 126450682888232) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 108203214782563847118798886) (lf 9372063010803357253738) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522871) (lf 8781397857995132813332) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3473779) (lf 1044936279760633894) (lf 319495)) (node (lf 96768634421388) (lf 123151745089560) (lf 96768634421388) (lf 96768634421388)) (node (lf 1744981) (lf 1080989266438127716) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 675621317093015572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456909) (lf 119857237549146) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 125354795368488) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350219) (lf 1117018064799334500) (lf 122610379350219) (lf 122610379350219)) (node (lf 2007253) (lf 1044926382142717990) (lf 2007253) (lf 2007253))) (node (node (lf 88521223397525) (lf 1008906381149601846) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 1035951070067343456) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 9371999948313946046548) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260687) (lf 7305577262904345001996) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 1053962168632688730) (lf 11476983971) (lf 11476983971)) (node (lf 13624713357) (lf 1026943867054456872) (lf 13624713357) (lf 13624713357)) (node (lf 135805189808295) (lf 134704671031384) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293511) (lf 8560181044298291658772) (lf 3293511) (lf 3293511)))) (node (node (node (lf 614411) (lf 3441023) (lf 8560262124484747264048) (lf 614411)) (node (lf 11745452199) (lf 105565330522136) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406036) (lf 1080969475899916342) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 131407411994799) (lf 693636815114158102) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161191059) (lf 139648446742535) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 136350985846904) (lf 16644513974) (lf 16644513974)) (node (lf 15101305045) (lf 1026940568519524424) (lf 15101305045) (lf 15101305045)) (node (lf 16577781943) (lf 107764488667204) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846487) (lf 119859653066763) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 1144042958682570858) (lf 14295802051) (lf 14295802051)) (node (lf 15369789603) (lf 9150639022727563657306) (lf 15369789603) (lf 15369789603)) (node (lf 3211553) (lf 8781343810401557757964) (lf 3211553) (lf 3211553))) (node (node (lf 1026915284114751620) (lf 1144037459715145824) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 105565331488822) (lf 5302214727) (lf 5302214727)) (node (lf 66527500754985) (lf 1103503964429336596) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424597) (lf 8560036930209727168534) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155659) (lf 3391835) (lf 8781587010278994346006) (lf 155659)) (node (lf 56628003282983) (lf 1053967664244621323) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449862223) (lf 1026920782142144566) (lf 7449862223) (lf 7449862223)) (node (lf 66527500738633) (lf 1103509462121775126) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 100064618266635) (lf 1044949475108126800) (lf 1155085)) (node (lf 16040583343) (lf 128655746220056) (lf 16040583343) (lf 16040583343)) (node (lf 14564352199) (lf 1035927976699035702) (lf 14564352199) (lf 14564352199)) (node (lf 9372026984762366017742) (lf 101165137199126) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14161240211) (lf 12885229579) (lf 14161240211) (lf 14161240211)) (node (lf 12819194011) (lf 981884784794615862) (lf 12819194011) (lf 12819194011)) (node (lf 1810589) (lf 1144034160575987784) (lf 1810589) (lf 1810589)) (node (lf 206716307161176) (lf 122058139828318) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375596059) (lf 131954281152523) (lf 6375596059) (lf 6375596059)) (node (lf 15369543813) (lf 12886310952) (lf 15369543813) (lf 15369543813)) (node (lf 15772442787) (lf 8486529217773582450784) (lf 15772442787) (lf 15772442787)) (node (lf 3211559) (lf 7453232280287582666764) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3391845) (lf 1044936279357980704) (lf 1204363)) (node (lf 57727649128487) (lf 1117021359777448042) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750363153) (lf 119858310889544) (lf 53331750363153) (lf 53331750363153)) (node (lf 136355549880548) (lf 1103509463195516966) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 647199) (lf 125353386082328) (lf 7969930297422576746566) (lf 647199)) (node (lf 1080969475564880044) (lf 1053958868151468056) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108004269683425430) (lf 125357211287624) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 132507191877809) (lf 792721504474628128) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 30238247673875) (lf 131950724382760) (lf 30238247673875) (lf 30238247673875)) (node (lf 17114341567) (lf 136352328024184) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862863) (lf 1080992560946430024) (lf 140202833862863) (lf 140202833862863)) (node (lf 1720444884026638398) (lf 909835985507401798) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 53328528793625) (lf 131950455947336) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729796874311) (lf 119859653066792) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003056068993060733092) (lf 9371999957110039068772) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326257) (lf 7674584206371291693076) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 8781650068370359042084) (lf 11074084997)) (node (lf 15772016811) (lf 123155772080152) (lf 15772016811) (lf 15772016811)) (node (lf 5704933443) (lf 1008926174841929818) (lf 5704933443) (lf 5704933443)) (node (lf 129207784521898) (lf 1103509466550960216) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695919) (lf 12886179847) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1117021358502264856) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 1053962172457893978) (lf 16711950553) (lf 16711950553)) (node (lf 2007251) (lf 999889286357303332) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 128654404313194) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 1080980469271363668) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457315872) (lf 9150593983432754987092) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3514795) (lf 1071984263790706792) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079184) (lf 1053958870097805396) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15772278987) (lf 981901273039798312) (lf 15772278987) (lf 15772278987)) (node (lf 135805726957799) (lf 134700912934944) (lf 135805726957799) (lf 135805726957799)) (node (lf 3326271) (lf 891813891221798932) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1630343) (lf 3424633) (lf 7969903258232626429990) (lf 1630343)) (node (lf 7449485359) (lf 100067101294616) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 1080992564973011050) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507192090855) (lf 792714907404861460) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879587985) (lf 125354795368459) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 139648446742568) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 1117021363334217834) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800679) (lf 936842190108885034) (lf 8523800679) (lf 8523800679))) (node (node (lf 121506572230797) (lf 1053942375476805643) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235342531) (lf 1035953269090599012) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714698912) (lf 8634085152666482901082) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211543) (lf 8559955859918876213260) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 1117012562409111563) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832672909) (lf 1080989262411497512) (lf 14832672909) (lf 14832672909)) (node (lf 9076870068535266164902) (lf 1103466580496564236) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162443) (lf 8191327227616722354196) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3162463) (lf 7969876230037792391194) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1053968763756265483) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730831) (lf 1144014372453990454) (lf 16040730831) (lf 16040730831)) (node (lf 66528037642281) (lf 1103472079396962336) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731940485) (lf 10470088728) (lf 8781587032269226901566) (lf 9731940485)) (node (lf 1369121227842846736) (lf 116553870278680) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14967054487) (lf 9150566945342316298294) (lf 14967054487) (lf 14967054487)) (node (lf 9372026984762097385646) (lf 936831194992607254) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5704458261) (lf 116557292929064) (lf 5704458261) (lf 5704458261)) (node (lf 12752076954) (lf 1053942378832674870) (lf 12752076954) (lf 12752076954)) (node (lf 69825498701855) (lf 1080987063388209224) (lf 69825498701855) (lf 69825498701855)) (node (lf 136905775325369) (lf 891817188951375934) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805829787) (lf 116557292929096) (lf 10805829787) (lf 10805829787)) (node (lf 56630151028807) (lf 123156845821992) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139018789) (lf 9150621011627589025888) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326247) (lf 7969876222341210996748) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3539301) (lf 8191237162221244547104) (lf 1597587)) (node (lf 1333122667527872550) (lf 1117024657037197323) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 12396716473473078771728) (lf 128654404042824) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 61030076604459) (lf 134703329247300) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 131950455947288) (lf 8781650087062056714310) (lf 1187975)) (node (lf 1466419) (lf 1053962166686400536) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 136352327729224) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507124760752) (lf 936836692550746144) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10256632912558071889926) (lf 139646432772107) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 140200686117039) (lf 123155772080200) (lf 140200686117039) (lf 140200686117039)) (node (lf 14967070879) (lf 1144046255204073544) (lf 14967070879) (lf 14967070879)) (node (lf 140203773386943) (lf 1044943974328762438) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1297089471455674384) (lf 136348770959432) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 57730333745221) (lf 131954281152552) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029942616135) (lf 9150639029324633423974) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473717) (lf 828753600833699860) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 855785095410728998) (lf 13221601413)) (node (lf 97318390292621) (lf 131951865233432) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1117012565899018330) (lf 14698586323) (lf 14698586323)) (node (lf 69826572574827) (lf 675616919046504460) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288473613) (lf 10470088776) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 11544002600) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905995) (lf 1026943873228505184) (lf 52232909905995) (lf 52232909905995)) (node (lf 2023603) (lf 101166210940966) (lf 2023603) (lf 2023603))) (node (node (lf 120407194837147) (lf 136350985707640) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624206496) (lf 1026940572277702746) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025212121) (lf 9150611997831264501844) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195149) (lf 6051198665889813790732) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 1117009264881107028) (lf 2885984291) (lf 2885984291)) (node (lf 129207314800843) (lf 1117009263874179112) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108608413863) (lf 134701986676784) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195205) (lf 1071957876316946452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9195012228) (lf 3539321) (lf 8781623047872106397734) (lf 9195012228)) (node (lf 4228243495) (lf 119858310889496) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 1144050656337707128) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203907735783) (lf 891794099207192596) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1204243) (lf 128653330300939) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 116559776546900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867162) (lf 1008922871206674504) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 16712130791) (lf 882802293115224112) (lf 16712130791) (lf 16712130791))) (node (node (lf 720662262378037388) (lf 1116992771199516683) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 1144039660147687524) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 8486529214475047567450) (lf 6913040483) (lf 6913040483)) (node (lf 3326231) (lf 5903651734897633214476) (lf 3326231) (lf 3326231))) (node (node (lf 10773348921001831055364) (lf 1026943869403299936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120959836651660) (lf 1080990361923141672) (lf 120959836651660) (lf 120959836651660)) (node (lf 66527500755045) (lf 1103503963892465676) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178833) (lf 8781650059574266019860) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 8781388857392947822624) (lf 1138821)) (node (lf 127005875298467) (lf 1080990363735162982) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972615) (lf 123158188621920) (lf 14966972615) (lf 14966972615)) (node (lf 136904835916005) (lf 1103509462792863776) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95118293049477) (lf 11543830552) (lf 8560181070686570725444) (lf 95118293049477)) (node (lf 106114751783085) (lf 126450682888216) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967005383) (lf 9371972910223507357750) (lf 14967005383) (lf 14967005383)) (node (lf 62129856913457) (lf 747682209665957914) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670533) (lf 125353386082344) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216672815) (lf 12886179912) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913288357382577569822) (lf 1053967664244621384) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 1121531563521802424) (lf 1044939576282251326) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10671579287) (lf 123154362794056) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 131952938975272) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603336999258325028) (lf 9150666047623862812768) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195179) (lf 6051252713483388846100) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 7674728330355460833316) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 1144050653250650123) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353743) (lf 981901278542774356) (lf 132506252353743) (lf 132506252353743)) (node (lf 1630363545428901930) (lf 134706147819630) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302667) (lf 136348770959384) (lf 8781695132953935151192) (lf 1302667)) (node (lf 12282388627) (lf 1035951066443415576) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 1026937276158738516) (lf 48933972287513) (lf 48933972287513)) (node (lf 974931) (lf 747687707224096804) (lf 974931) (lf 974931))) (node (node (lf 12282159251) (lf 116559775957003) (lf 12282159251) (lf 12282159251)) (node (lf 17114325175) (lf 131951865233480) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 8634058127770183745620) (lf 17114587295) (lf 17114587295)) (node (lf 140203706269886) (lf 972891877848842320) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 106113677893777) (lf 981901276328181844) (lf 106113677893777) (lf 106113677893777)) (node (lf 12101532535098593321028) (lf 119852807815208) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 61029808136231) (lf 9372063008604333998182) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408183) (lf 7969741118750436147220) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 936849888703545382) (lf 7231862348606289805445)) (node (lf 96768634470564) (lf 12885229592) (lf 96768634470564) (lf 96768634470564)) (node (lf 1728707) (lf 1117015864433901664) (lf 1728707) (lf 1728707)) (node (lf 69826438324327) (lf 891789701160681484) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 116558702665812) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 116558702215208) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224209946) (lf 1144037463540351072) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1108019663920054450) (lf 936839991085629478) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14698143899) (lf 100064618414134) (lf 14698143899) (lf 14698143899)) (node (lf 5033730115) (lf 1117012564825276506) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 9371981933915436531796) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162383) (lf 828743704692031500) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 1008926169741606923) (lf 11476967587) (lf 11476967587)) (node (lf 14832771275) (lf 1080983764853276712) (lf 14832771275) (lf 14832771275)) (node (lf 135805726941383) (lf 134703463071814) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211591) (lf 8560172037099036901396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 3359103) (lf 1044936280029069354) (lf 106507)) (node (lf 11879702695) (lf 131952938975256) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 1008911881861857334) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203907735727) (lf 999880490264281108) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10134659219) (lf 136349911933048) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 126455381196902) (lf 12886417590) (lf 12886417590)) (node (lf 14832853205) (lf 1080980466318344264) (lf 14832853205) (lf 14832853205)) (node (lf 2089207) (lf 999895883427070000) (lf 2089207) (lf 2089207))) (node (node (lf 990879889489035404) (lf 116561118134279) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 46734143692805) (lf 1144040759659315302) (lf 46734143692805) (lf 46734143692805)) (node (lf 15504023779) (lf 9150621008329054142554) (lf 15504023779) (lf 15504023779)) (node (lf 3277083) (lf 7305604284502109274124) (lf 3277083) (lf 3277083))) (node (node (lf 125355869642914) (lf 1080987063388209163) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 1144042956669141032) (lf 5436465223) (lf 5436465223)) (node (lf 62129454243913) (lf 1103472078591655956) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342673) (lf 8191093041535610290198) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 7231916398394055458848) (lf 1138823)) (node (lf 1035927981531652230) (lf 1144040757645852683) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 131954281644144) (lf 1712209) (lf 1712209)) (node (lf 1117024664621465828) (lf 1103509463061299236) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 6346382602072256233604) (lf 116557292929048) (lf 8560226106682844512324) (lf 6346382602072256233604)) (node (lf 132504104607917) (lf 139646433034264) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966907031) (lf 9371999931821271629878) (lf 14966907031) (lf 14966907031)) (node (lf 1657386792662138928) (lf 936833394015862810) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 116558232961156) (lf 126453166161960) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732696719070564040734) (lf 125357211746404) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195679) (lf 1053968763756265544) (lf 123710025195679) (lf 123710025195679)) (node (lf 69826438225983) (lf 972885280779075652) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579351) (lf 126452897726536) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 100060390408232) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 8855473108646722584676) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178801) (lf 8781370836397368541204) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3457387) (lf 8191291207615796346916) (lf 4630683653)) (node (lf 11611234467) (lf 12886179864) (lf 11611234467) (lf 11611234467)) (node (lf 132506252353681) (lf 1053958872580833364) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411765419) (lf 1103509465611436106) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433735) (lf 10470121512) (lf 1433735) (lf 1433735)) (node (lf 417813) (lf 1080989262411497496) (lf 417813) (lf 417813)) (node (lf 66526963769369) (lf 1117009268706312276) (lf 66526963769369) (lf 66526963769369)) (node (lf 679987) (lf 882795696045457444) (lf 679987) (lf 679987))) (node (node (lf 48929945346069) (lf 125355869110283) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551833759) (lf 1008922875233304660) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690018337) (lf 8412724220483030745172) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227907) (lf 999917873659625560) (lf 3227907) (lf 3227907))) (node (node (lf 864779649745649808) (lf 1008922874092453972) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12175328513094792527882) (lf 128649974579240) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 108203214755541699262988326) (lf 9372063014101892137072) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211583) (lf 7231916391796985692180) (lf 3211583) (lf 3211583)))) (node (node (node (lf 581639) (lf 3506547) (lf 1071957877524906022) (lf 581639)) (node (lf 1433647) (lf 125351036780568) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1117018063457157220) (lf 48933972369429) (lf 48933972369429)) (node (lf 110620845065368920025317422) (lf 693635715602530324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940557) (lf 123155772399712) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 126454307012648) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 1144039662563606628) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023543) (lf 1071947979906990118) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397517) (lf 1026920779659116598) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 1053965468576858208) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 9150666041026793046100) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293455) (lf 7453151215494289850380) (lf 3293455) (lf 3293455))) (node (node (lf 12013854883) (lf 1053962166686400523) (lf 12013854883) (lf 12013854883)) (node (lf 14832722061) (lf 1035951066443415592) (lf 14832722061) (lf 14832722061)) (node (lf 9076870068535266394310) (lf 134705073684574) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 7969930269934786052116) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155211) (lf 3473791) (lf 8781623053369664536624) (lf 1155211)) (node (lf 12819226795) (lf 1116992771199516696) (lf 12819226795) (lf 12819226795)) (node (lf 9002984002601856041108) (lf 1116998272918945846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203773485263) (lf 720658412878430230) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403111059) (lf 139648446742539) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 139649520730238) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843421) (lf 1035947767908483144) (lf 1843421) (lf 1843421)) (node (lf 2023607) (lf 108864000294982) (lf 2023607) (lf 2023607))) (node (node (lf 4228128799) (lf 123158187999243) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 1117024659453182064) (lf 15369543875) (lf 15369543875)) (node (lf 15772475619) (lf 9371999951612480929882) (lf 15772475619) (lf 15772475619)) (node (lf 3244321) (lf 6493974566855176880140) (lf 3244321) (lf 3244321))) (node (node (lf 125355869642884) (lf 1144037459110920203) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 100067101442102) (lf 6375989323) (lf 6375989323)) (node (lf 57731273269289) (lf 1103509461987557396) (lf 57731273269289) (lf 57731273269289)) (node (lf 3473749) (lf 7231916392896497319958) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286731) (lf 3440987) (lf 8560262110191096102934) (lf 286731)) (node (lf 56628540153895) (lf 1080989262411497483) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448523) (lf 1035927981396901942) (lf 14027448523) (lf 14027448523)) (node (lf 66527500738601) (lf 1103475377529241626) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1206973497100812292) (lf 9060286475) (lf 1044953873154637912) (lf 1206973497100812292)) (node (lf 1450033) (lf 131954281152536) (lf 1450033) (lf 1450033)) (node (lf 14564352151) (lf 1080963973643829302) (lf 14564352151) (lf 14564352151)) (node (lf 9372026984762366017710) (lf 855766401699790870) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7748434236364146507923) (lf 9060286504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013887643) (lf 1008906382558887990) (lf 12013887643) (lf 12013887643)) (node (lf 1826911) (lf 1026943867054456904) (lf 1826911) (lf 1826911)) (node (lf 206716307046488) (lf 127555697967208) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 4228112407) (lf 136352327729163) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 11543314472) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 8855464099248444571744) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227943) (lf 7969741114352389636108) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3424613) (lf 8560145022098342395936) (lf 1335435)) (node (lf 57727649128485) (lf 1144042957273284714) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843385361) (lf 123156845822024) (lf 62127843385361) (lf 62127843385361)) (node (lf 1925227) (lf 1103509463463952426) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 126452897726488) (lf 8560226107782356140102) (lf 647215)) (node (lf 1080961229026328720) (lf 1080980466318344216) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108007568620961942) (lf 126456722931784) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 132506789224625) (lf 101165808287776) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 30238650343447) (lf 136348502523944) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691372719) (lf 139650862907518) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202833862815) (lf 1117021358502264904) (lf 140202833862815) (lf 140202833862815)) (node (lf 140204310388959) (lf 936857583271673926) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 53328528744465) (lf 131950724382792) (lf 53328528744465) (lf 53328528744465)) (node (lf 57730333745223) (lf 123158187999272) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099004218327990436) (lf 9150666049822886068324) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375413) (lf 7969732111551181389844) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 828755801064947750) (lf 13221568645)) (node (lf 15771984035) (lf 125354795368472) (lf 15771984035) (lf 15771984035)) (node (lf 6107586627) (lf 1026940573351444570) (lf 6107586627) (lf 6107586627)) (node (lf 1071985919098699946) (lf 1103509466953613406) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7600842271574581133446) (lf 12886179975) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65424633159703) (lf 1117024657037197336) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930389) (lf 1080983770222166106) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007219) (lf 1044925282631090212) (lf 2007219) (lf 2007219))) (node (node (lf 1270031589404983306) (lf 131952939163760) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115288670369) (lf 1117009266290393172) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 9371954912317672259668) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3547567) (lf 5534689831825006821388) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453062800) (lf 1053958868151468043) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14698504387) (lf 1008922871206674472) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777095) (lf 134701181370404) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 936849887495585812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 7969930279830390702118) (lf 79174032212100)) (node (lf 3154468903) (lf 12886310936) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 1117021361992040554) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203907735787) (lf 101165002981396) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14027071633) (lf 125354795688036) (lf 14027071633) (lf 14027071633)) (node (lf 7010591510958326464662) (lf 100067102130230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1144042961098489962) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523800631) (lf 972870987127914538) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521223348365) (lf 1080963975187660854) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 1053967667600113764) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976446263456) (lf 8855446081551400173658) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227927) (lf 8781316788803793485836) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 1144034161180262490) (lf 1351717) (lf 1351717)) (node (lf 120960239354052) (lf 1117018059967332392) (lf 120960239354052) (lf 120960239354052)) (node (lf 9076870067985174806694) (lf 1103469879031496716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195211) (lf 8560262109091584475156) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3211615) (lf 8560262112390119358490) (lf 548899)) (node (lf 88859811120685952419553286) (lf 1053968765970890854) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893198023) (lf 12886310984) (lf 13893198023) (lf 13893198023)) (node (lf 62129453998121) (lf 134702523744288) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95118293082253) (lf 10469179403) (lf 8560262132181328658494) (lf 95118293082253)) (node (lf 11216124826914795094032) (lf 119852807815192) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577667271) (lf 9371927874227233570870) (lf 16577667271) (lf 16577667271)) (node (lf 9372022478413690945710) (lf 972859992011636758) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704425477) (lf 123154362794024) (lf 5704425477) (lf 5704425477)) (node (lf 11946770586) (lf 1080963976596946998) (lf 11946770586) (lf 11946770586)) (node (lf 69825364451407) (lf 1117015860944044104) (lf 69825364451407) (lf 69825364451407)) (node (lf 136904835801273) (lf 936853185225162814) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805829783) (lf 116557561364552) (lf 10805829783) (lf 10805829783)) (node (lf 12027628456416746422278) (lf 125355869110312) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1603338648727339076) (lf 9371981940512506298464) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408169) (lf 8560289126291302236172) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597603) (lf 3359079) (lf 828753601907441700) (lf 1597603)) (node (lf 1333122667527872548) (lf 1144046255808168048) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 101553901350691461298454544) (lf 131952938975304) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 58830516477995) (lf 134704671424600) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302673) (lf 136347495104519) (lf 8560262138778398425162) (lf 1302673)) (node (lf 450611) (lf 1117012562409111576) (lf 450611) (lf 450611)) (node (lf 66526963769429) (lf 139650862661704) (lf 66526963769429) (lf 66526963769429)) (node (lf 1085498367650955440) (lf 972865489569775648) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10256632915856673923078) (lf 12886310923) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200686117023) (lf 125354795368520) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612367) (lf 1144050653250650184) (lf 140202699612367) (lf 140202699612367)) (node (lf 140204243271902) (lf 1071965572093034566) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 106113677910173) (lf 139647037456456) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333810761) (lf 136352327729192) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616103) (lf 9371999958209550696550) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506485) (lf 7231871355800711905300) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 882806693175001126) (lf 11074183301)) (node (lf 95119232770189) (lf 136349911810072) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1144034163663290458) (lf 14295916739) (lf 14295916739)) (node (lf 62129856929871) (lf 720652915320291340) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957261) (lf 10470121544) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 100066027552808) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 1053965470992777312) (lf 52232909840411) (lf 52232909840411)) (node (lf 1859795) (lf 882796795557085222) (lf 1859795) (lf 1859795))) (node (node (lf 10537361555) (lf 139649520484363) (lf 10537361555) (lf 10537361555)) (node (lf 106115221553312) (lf 1035947771532460122) (lf 106115221553312) (lf 106115221553312)) (node (lf 123710025212113) (lf 8634112170965712289876) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244301) (lf 6124985642184786214924) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 1117009263874179083) (lf 2886000675) (lf 2886000675)) (node (lf 129207314768067) (lf 1144030862041055272) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143526599) (lf 16443179144) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227973) (lf 8560145015501272629268) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9664798854) (lf 3187075) (lf 8560289140584953397286) (lf 9664798854)) (node (lf 7449468967) (lf 125355869110296) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 105565330669622) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192058063) (lf 909808497716707348) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1543675923) (lf 131951865421936) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 119858311430234) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253801626) (lf 1026937269984591944) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2040055) (lf 891809492369981488) (lf 2040055) (lf 2040055))) (node (node (lf 990879889489084564) (lf 1116992772475125814) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734143692867) (lf 1053968767111741542) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181475939) (lf 8855464095949909688410) (lf 7181475939) (lf 7181475939)) (node (lf 3490073) (lf 6125012663782550487052) (lf 3490073) (lf 3490073))) (node (node (lf 125905692565667) (lf 1035951068658057312) (lf 125905692565667) (lf 125905692565667)) (node (lf 120960239304844) (lf 1117019159478976552) (lf 120960239304844) (lf 120960239304844)) (node (lf 57731273498697) (lf 1103509461450686476) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211601) (lf 8781695095570539806740) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 828753601639006240) (lf 1204357)) (node (lf 819750800901554310) (lf 1117019160485757030) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 125357211877476) (lf 16040714439) (lf 16040714439)) (node (lf 136905372803303) (lf 134702523777060) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10537246853) (lf 100064618266648) (lf 7969903274725300846660) (lf 10537246853)) (node (lf 132503030849709) (lf 128649974579224) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967005335) (lf 9150620988537844842550) (lf 14967005335) (lf 14967005335)) (node (lf 62129856716849) (lf 101165405634586) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85771907383428) (lf 125351036780555) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216672799) (lf 116561118724180) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321435) (lf 1080989262411497544) (lf 15101321435) (lf 15101321435)) (node (lf 2007261) (lf 891820487486259268) (lf 2007261) (lf 2007261))) (node (node (lf 12819095707) (lf 123151745351691) (lf 12819095707) (lf 12819095707)) (node (lf 15503777987) (lf 136350985551912) (lf 15503777987) (lf 15503777987)) (node (lf 1603338648727093284) (lf 9372026976508780085344) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244331) (lf 7674566191972782178324) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3359083) (lf 8191237164420267802660) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 10469310488) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16175079633) (lf 1008922876307046484) (lf 16175079633) (lf 16175079633)) (node (lf 1630361895557480490) (lf 1103509464806129726) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433739) (lf 139647037456408) (lf 8781695136252470034526) (lf 1433739)) (node (lf 1466531) (lf 1053965465221333016) (lf 1466531) (lf 1466531)) (node (lf 66526426865689) (lf 1035944475413495892) (lf 66526426865689) (lf 66526426865689)) (node (lf 974899) (lf 792723703497883684) (lf 974899) (lf 974899))) (node (node (lf 12282224791) (lf 119858311258202) (lf 12282224791) (lf 12282224791)) (node (lf 17114325167) (lf 136349911810120) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161129118) (lf 8855419056655101018196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1148553160883421374) (lf 999913475613114448) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123705863938193) (lf 1008922871206674439) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 123151745351720) (lf 1663051) (lf 1663051)) (node (lf 65427854647335) (lf 9150666053121420951658) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424567) (lf 8191102047635353419796) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3391859) (lf 972878685722574886) (lf 1105927)) (node (lf 96768634470540) (lf 4832165912) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728659) (lf 1144037462198173792) (lf 1728659) (lf 1728659)) (node (lf 69826438324303) (lf 972854494453497868) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731940489) (lf 119857237147655) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 119857237147688) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558295504352788506) (lf 1053967670016032868) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2040053) (lf 972868788104658982) (lf 2040053) (lf 2040053))) (node (node (lf 14698111123) (lf 954863185621057590) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 1144034162589548634) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 8855491114249139077204) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211535) (lf 7010429357724455305228) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 1026940568519524363) (lf 12013838499) (lf 12013838499)) (node (lf 14027415693) (lf 1117012562409111592) (lf 14027415693) (lf 14027415693)) (node (lf 135805726941351) (lf 134703731507274) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227975) (lf 7674737328758622568468) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 3383707) (lf 7969876238833885413418) (lf 221195)) (node (lf 12819243183) (lf 136350985551896) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 1026926280371372086) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203773485287) (lf 1044916486538067988) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10403094675) (lf 136349911810059) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 128654404452458) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810651) (lf 1117009263874179144) (lf 1810651) (lf 1810651)) (node (lf 17114783927) (lf 1044931879700856880) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 116561118134283) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 1080992563899269226) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772459235) (lf 9371981937213971415130) (lf 15772459235) (lf 15772459235)) (node (lf 3293467) (lf 7674539165976971395084) (lf 3293467) (lf 3293467))) (node (node (lf 1026915284114751620) (lf 1117015861950873696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 1117024657037197352) (lf 6376005711) (lf 6376005711)) (node (lf 62129454243881) (lf 134702523645972) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375445) (lf 8781388851895389683734) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 7305703374689027883040) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1080992560946429963) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 136352328155256) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957033582820) (lf 1103512761596231716) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 139275) (lf 119855827861528) (lf 8191327254005001420868) (lf 139275)) (node (lf 132503030833297) (lf 1008922871206674456) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568621060294) (lf 116561118134344) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1657386792259289136) (lf 1044919785072951322) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 954848892909928580) (lf 131948911853575) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575607) (lf 126456723374182) (lf 12953575607) (lf 12953575607)) (node (lf 15101321423) (lf 1080990361923141704) (lf 15101321423) (lf 15101321423)) (node (lf 1720444884563640414) (lf 999906878543347780) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14966841503) (lf 126450682888203) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 1080963973643681832) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474179749) (lf 9150621013826612281444) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211569) (lf 828752501322055700) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3506539) (lf 8560226089090658467876) (lf 4630814725)) (node (lf 129204227498147) (lf 10469572632) (lf 129204227498147) (lf 129204227498147)) (node (lf 1080987069898670224) (lf 1080980470345105492) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 130857656139978) (lf 1103500669920936016) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695879) (lf 11544002695) (lf 1695879) (lf 1695879)) (node (lf 303125) (lf 1117018059967332376) (lf 303125) (lf 303125)) (node (lf 66526426767385) (lf 1144030866470584404) (lf 66526426767385) (lf 66526426767385)) (node (lf 1666396739890462770) (lf 891802895300214820) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48930482233367) (lf 126455380754443) (lf 48930482233367) (lf 48930482233367)) (node (lf 9371810785588483047582) (lf 1026937273742819412) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332689952801) (lf 8486511196778003169364) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 1044953869933412440) (lf 3318163) (lf 3318163))) (node (node (lf 1008894837821505680) (lf 1026937269984591883) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99740291233317385788735498) (lf 131948912115752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407277777123) (lf 134699570757644) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244351) (lf 7674638249566820237332) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122439) (lf 3252619) (lf 7969849215037097885734) (lf 1122439)) (node (lf 3288719403) (lf 128649974317080) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 1144039661221429348) (lf 46734814781461) (lf 46734814781461)) (node (lf 110621361578709332567638062) (lf 720657313366802452) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10805715081) (lf 123155772080139) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 128653330300968) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 1080990367291932774) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523817079) (lf 101166479376426) (lf 8523817079) (lf 8523817079))) (node (node (lf 121506840682651) (lf 1026920777309929483) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235326147) (lf 1080987066341130336) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 9372026969911710318676) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326223) (lf 7674512144379207122956) (lf 3326223) (lf 3326223))) (node (node (lf 15235080355) (lf 1080983766396960858) (lf 15235080355) (lf 15235080355)) (node (lf 14832771269) (lf 1080987063388209192) (lf 14832771269) (lf 14832771269)) (node (lf 9076870068535266394278) (lf 134705744773224) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408201) (lf 8191291198819703324692) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1269899) (lf 3506559) (lf 1044943977549987910) (lf 1269899)) (node (lf 16040452267) (lf 12885491736) (lf 16040452267) (lf 16040452267)) (node (lf 9003002017000365523092) (lf 1144019870683217974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773485231) (lf 738672811387944982) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013723795) (lf 11543052299) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 105565331357750) (lf 16644571321) (lf 16644571321)) (node (lf 15101304989) (lf 1053962166686400584) (lf 15101304989) (lf 15101304989)) (node (lf 2039929) (lf 111063023550538) (lf 2039929) (lf 2039929))) (node (node (lf 6375612447) (lf 125357211287563) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 1144046257217454192) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 9150666044325327929434) (lf 15504007363) (lf 15504007363)) (node (lf 3277089) (lf 7969714092754625363980) (lf 3277089) (lf 3277089))) (node (node (lf 1368103) (lf 1035953267681312868) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 954863188104085558) (lf 7449731147) (lf 7449731147)) (node (lf 66528037642341) (lf 1103469879702585366) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490133) (lf 7305703369191469744150) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p37074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8de03c8183046e051a3cac79f0f2948d600f802d07351dd60c98555037d08de3ba8236a3d314dc22984f08eeb47a43ba47c390261f0a3b8c86f0ee148ce077813b025148c60f590cea45f018c0c782dd027148b613f868ea2ff17d489740418082017c8bf50f3808a43ca915c04521d901be05780bb00dd48a60748409018d489e07492258816031a911c0e100cf008400c8066a443038490fc05f00dd01c60238070a43b1a5c215521b90ae20c28c8c267232148663ea87e790e21f9a90bc08104e6031a3d1c29f018d02a605487a302550f4604183d097e72fb45f9865517f148560318275018d484e0c1807701e60b148e5521181660aa2907c3d10046031a8cbd1970151483621d80c68ebf1d7c054520b8e3a0c72870c475099121ce29f90e08eab1d5405441fd83fa083242bc87310ae1afa904c6a70551481e29f842e8f8321143e052058ece1dca3cdc8130f35480e13c868ea403031421f47cf90be1f3a8ffc1d504ad47f635190e68fbb1f1c3ee51fb86821a8c15447778f86204c3bb51b7a36e02a28fcc04b049e47de0ea81f28eaf1d5c05450e1815210bc8708754a3eb09e435451f386820bc28f8c6ff05f546260319188a3df110c231423380f208ca8f6d1e123d708a43c88868a3d321143cc50eb80be010c87551e7853a07ca8e1c07d01b609448e147418e821fd2525ca4b021a2d0a8f2c275042d1e464288790a34f02bc05d91a6a2eb110c25b91748e8b1d143ff518984ea46228f1d1270a89478636f8702a3bf21e4402c873100947762a291270e09219643388648ebb1d7405447f990e61fe28edc1b90699476621b86aca3af17b4867487590ee21d48b651d5802a44728e9c40d018d474620c8536a367035c8d9518b815e02d48c5519380c2066c8c951cf808a44728e6c05f01c601ba3c3c85f0f0d01b602f804300d9472e02c80a90f4604c28e4c35b07dd1d36438874ca31b463414751c7a182208a8e2c59123331afc8cc8822a387012c04e51c18f0a46fe4388794a37b06e41a751ad80b646b28ddc179237302a404391b78eaa21bc3a551b5819a0a3a8d9c07d008202728d8c64d16e946be3ee874181521d043af47598eb202a23ebc85f0fad46b60e7820ca357011487451a98e9a1e7e438879ea34f010c03351a5880e031a3adc75b01511d9e42f87668f471d9c42f87588eb71d6c88481288e7f1cfc3d1476390de1d8a8d1c8450ee946863c1828c8fa721bc3e9519f8ef206aa8cbd1970eb9467605782a2a33703d409c47698ed221143c4476190e21d828ccc87710a9440e0419102a32f082c3c5c73f0f15465643c883990e620e28c9c2db027107f63c580a90e7e1d720fac1f5003207f28c8c1cf0415463e146918d81521e744378754a317012404e518983a6085a8c3c4750239213e43e869d0e871d0c42751858dbe1c84861d0c30e01460e00d802f03e546060238068a2ff035c035517d8946129420a90d8a2f712fc53c50c58dbe4312895c66d0e611eee25c84230c1644aa3a3c7470f7545e636d84c30e2945de0ee81df0da944de2829136a2eb11948b9c7ff0e0a1d163a2886a8e931d2443a517181220fba8b7c6e10bf21c028b6c6df0e4545ae43187a990e61ea23a4c74910c21c128b4c6f10dae0bcc38a514b8dae452a8b3c6df0e0945968828030a2c71fec23251618dce1c8a3d9c8770f65457e2a1915d8ff221cc40c515b895e1c128acc44308c9455e27b8718a2ab0abc10382ca90b3216435f515388761ab23fdc8670ff5454637587308edf1d143b7514f8fee200e43b8802a29b200c43b8860a297185c388514981ca0a8a8a3c1b90ad1451626986bf100e219c42c514386160c3415b82488f57219c3d55141869a44fe1508299018d44f6015802d0b0d44ee2828091036e05c289cc1e304fe092289bc1b5012205c289ac6c321a144ce13d82488f9714041c083e68893110c224837900221f2c4378738a26313dc1e583e6a25f1c7c34d912d90ea21dc425512b8e0244a62a1912790ca219c40d51258c1a2e1a891c1d703aa0c3a890c30b061e02040ea827d0491447e192830aa23713ec88d511d80be01b288dc1c1037e06441a4511981f2045a88bc083081e0d841e8511581ea045a889d1131e6a0e947945113a21a3ce41d38f268f071e0c437879ca22302bc05985370dea1292887c0b3018606fa886c3af07463cb2885c0650df20e6a884c8450ed1172e1cd85c10b961b52883c0b9017e00c2882c1d703b21b52881c41107a144063778710a1ff1c3c26450fd8d521ac413c90fb8832031a87cc4fd07d543de36486cf0945151e2858546a1eb063c0df50f381be43a2406c86f1019071e27e83ee8383071c05781c0a1e31b5c3758714a1df102c21f41c38182070a876c05f21d7038403550e980be01aa873c0e5068e0aa2872c42921c71f4c870c86f0fd9129e13c868c8943129c36584a08abb157438c454f8a9e1c6286fc40b087e02bc29b50dd832606fc2a88718a1b7102486cc06506b20e6a86bc1930aae102c29b50d580be10241cd406980be038c03450d38d8a43462828718a19f1c0c2c890cd90c620964398824a1971b14864c4fd0e31431e36f85e30bce17a432490c58e061c84861c861218321dc43a50bf820a056285ec61109721c1a85dc6e30e0911462278451006142e60ed827b043d) (ReplayFast.packedGroup 6 0x41de2bd8030a01b17a420e92df143a1b7c99587049f1b4b7c50e86df00ee01ec28592d509a9058683b90971f1a403423c804902c213a422890bf047a462a996c3ab133d4cae43090c10e3e192434986a914254c964ec93238a16135297fc07700f6110422692fea6331074084807b00f212bc99489d9263220643fc883908ca11a435c836d26494c6608484af2652276498c932311d14ca603b807b259a4c9e2219163a2c6201a992d13126414c8e27c853f034612bc96f8a1d0dbe05440b880490e0a042496f8a1d0dbe2224039807b00f2218c43087f910724304232872308821ae418984f1061603e415b8031079e4c8631b8a0ca63312bc2a292df143a142c98c89d8a63f218c382531d89ee4c6e36c8718a633114c28388e9262f13e498ac15109d94c4e40c881b0ff2219423286b50e094c4608a847ea61f15ec2bc8030a61b10742a1530b895e1194231810906da4c260ba83ef034610742a55307889a13aa982c9f109fe23a2981c07b00f218d23d1c2970f454c063608718a5ff135c4ec52fd8cea19cc06392f9087a159297dc675018d4be60db81b1018d4bde0a888e8a5eb219485d52f38d8a1c62978c07700f613cc27d92ef93b24b344e152ed853a0d32972c2410c814b7e03b807b25ca283496f87190db61b1c36c89c314024b744748981107e447c4058151259a276296fc07700f64b7c41f880b09ee276496692eb9386140c47452dfa5ca283437a807b00f218d432492df0e614ba62bb85a2a5cb4b9496f87190d8e24fc973c24106114b9628288e8a5c70a7435652e183aa092296fc32513014b7603d8079259d4b6e38092d990ca20ea96bc1a306994b5640392d390ca1c12968c3250e614b3e2b78636a59b110c26b52cb8dea1cda964c05b0fb61f5c3c58759000e0832963c07b07fe1d52962c07d01b2031a961c01703e54b0627b84f0a437486c2dd477b83521dec04352bf87a20d6c0e352bd809e07e295dc74d0fa948960c980e724491d8e3b1874aa573098c18c52b78db207e295ac57d0c7d4ace3ae92b18f860c62957c4ff02e9482613b834124114ab603f85250a36031c00f8158a55714a4954c45309d54a9e27290bea54b1bd439852a381c201c2950c19502714a7e0c382c502514a7622984f30a2e13aa94dc0cf0072021a94cc55b0e314a5e2ac8718a473161491c45d58b9e175436a52958d4a0aa2949c50125231b6c38c528f80fa05ca946c5030e314a2e290856086c70d941b186d4a51313f41f3528788120e6a942c6730e5d4a0e13b80e5068a0a8a940c787041549fe13c8730a41303a4904527d87ee1d5293dc0610336031a93cc557038949de37a85210e6549d60279114a4e7067409c519f8ec6467a938c5770b4149be3338642a4db09e435182a6a4d7060c0a35269867e499e158830ea4cb0c8c063526384ee067c9135261833e43ea92fc68d0d1649762be8644a4b70d4c1c752598cd2031a91ec19b00c248f23bdc74d0ef5495e1ae8388a4ab08340078390a49f106492750fb850a43ea929c5770c8949463b4820ea49f1cb4923524d8b361b52925c7670255492636b8718a48f0a1434652458a021c62438c41721b11e5e4388796a4870b0c17a524186a60e4291fc6f50e5d48ce2b690cea4531fb421452138b3e0e22903c3e30e3146ee07981790e961dc40a351b986b20e2288dc0e7037d05ae0b5871886bb0d7c1ae86d4a2271bd4290872ea203207c2a14877823a140c0b848718f0e46423ded1bf0f7921be37e82e8846f03c411b42e785ce1b3417747998f32219e3e0831890bf01d48dc41fd80b607f2224c0cb2375111e22384488b9701942e5423784d208da42ec3f7240d216e131829290b309b490948518dae4402424c5e92225211e281911a908b05ec919406b80ca01aa420c0652451051e03b81468417016c105423580f208d20a4c07702910e4602e8390877b01ec1de438f80ba0e3a1cac05d07290e4e02e83928423016c108420d80b60832107c05b041d04c602c813082570164095412d80b204b2097c059025d04a602c8128877701ec1dd408780ea021a044c07501110efe03d83be9067219c42c482790ce20ca3dbc8670f6d208643388268023217c008475590de1d5239cc86f0e711f9643788408f9321bc3f247b18f921ec23c9c7c90f25207e410881e9017208440547ff90421ffa3f1c8210fc520f6428883c906b214441a47e190a21f82414c85110511cf643b873c906f21dc41b482f90ee20ba3e3c7c7109120563e388148feb1f1c3fa47d18f8e1f42409c813108d204642288108eff21143bf473b90e21cea3e6c8710f991e0643887808d7f217435f485590b61afa39ec8550d7d004639e80108e771cec00847398e7200428c8c05b2321479603191e4a2f31bbc8bc5139810244e2899c0812265446602791188b471b642d1421780c6085a10fc063043d086e031821a8433018c10c421d80c60872124c08104911c4636b871088f71b6c23d439b80ca0e6a09cc0610271027603e809c8b431b642d045a98db216a22d2c6d90b49169e36c85a689031b6c240447d8db611f223cc6db08f111fe36d847e8e271b5c38947158dae1c5285fc07f217d056603f8158a2971bb48a550b980c642e291ec28523a548ee0c7919b80c2466a91cc583006148de030818f02711e7e13180d10519)) (q (ReplayFast.packedGroup 6 0x192c2b88630a7b7026c12b525d8106020492e53d9850e1a729ebc64b0ae2486a9eac61f0e254f4e3d482c0a2571bcc89553d18dda1c4a9e7c6a1087d4f360138216a79713149c753a789fa4e9a9e4c44b0a421bd425153c7a1821c829dcc0830102494c03e8029002a4ee29e2c7ff08c54f0e03e8025002a01fc9e0c11d02e54efe3ff86bea77b14141f553bb8c921c829d1c4f327454ee61c483eca76f192439853b580fa0054040802703f209629d9c607219d4ec603e808104ad4ebe03e8081053a095a9cfc07d00fe4e7a9d6c4fb098238229d5c66110261d729d4c4f3037d4e9e041807d086e0faa9d2c56f0b214e8e041807f0a3613ba9d0c60d0e054e7e27f81b902e14e763018590a73712c48ac5397810601fc27a939691ab224408688d4a7331ec4400487780fa009400a807f10ee05b29cbc44d09e14e5600a802703e521b630c87108b7f16fc36a47478106020493742cd8dc60b34382874710d94e4e2908562a723142c269538f8dde1c529c6c83310f54e2e33386aca71309ec0ed8218a70f09d49c041e183c2078c36a53858daa078c187538380f2097c3ae538183a608629bfc3fb06ae0e5490c83bea6fb03941a382a2a6f70ffc1ab85b507294de607980a8a6ef01ec1fe8754a13f09b40c58758a05b03340688e4ea05740ac29d8541205940ae84f853f20554dd63728720a6e70644063537181ca4dbe0c980c6a6db09cc31f8248a6d718142ff8d1e90eb21d443053698886134a9b3c5ff0b2e4d968668702a6c7115424d83650da94d3e030934ea62b114c98a53618ade16529afc05324ad4d769a280c700fe0c3a9a9d35305f94d6e96c8632a6b31a749abc74310d14d4e377819126a607129aac6ef26a713149a8c2f50e294d3e03284a085a3105c39742c985921adc168534d89120d9439785cf07354d2e027811ca347468c3a88086a69306040798146a68f09dc1515345810209f4063534381de03cc7a440a980b202a29a0c181028e4814095533f80a600c299ec1cd04654cee2bf93398df61b5299bc0b301621cb4345533585361e560498256851b097c146879504654cce06280b300ce0862998c697052528062078a00a64b150c40c881b0ff22194234846507421ad438053218c664c26189823106114c16405887f101220f4326863105571acc38f42a5855602c41524657863e0ac4184450f8a1e195c38f52f18a0a026c0ba52dfa5be0d3a977c419094d4bae860871ea5bf498c2b451c58ada164250cc5bb105e208a4ecc56d2389270e40f887e933f1fec43d48e989f611e2090c45309d9046e0908017023505860b088e8915319343904161933e4b7c4ec8161143222a426189c2915312ac994810d11514b7e0b08a191f1313e49244a0d84fa0cfa500c3610735267e4cf8a0d14024baa703c58f143b208441d4a138c324ba2506c16124922862500d30500ee01ec50092cd141928065008a0d89ee2762500c8051032201c3fd84ad25be28740b08a190886142c231854306da0dcc2118a01142618642d086c90e2127c62858544930313d4226847a927f0f2c94e416182c2218c7c4416182c2280441c893f25ba283249fc80500ee01ec49f89f125e21c6436286db13024bba49fd309100a4b7c50e807700f64c8c4ec893f0e3201dc03c88e9048205447035309900a4b7c50e807700f613dc99252ff8ff220942c786b908c54bde226847e82c33e24431880502c227c4978931a82c34bdc1b6807b1f12218c402807702c24bfc4e192cd13b212bc435881f09ee24fc474809b26114bde03d8f8910c6201403b816125fe270c96689d9095e218486088390ff24b7c50e807908c6110435c92f726414cbe27b809b02a205ca97bc4f70dbe15dc1e584eb25ee18fa97fd2df143a01dc03d92ff2646276427a932d870211fa7c4c99f25be287436f8f8913e24cae25c8704a6331bf425453138dfa0baa23ec44b08f94bde32485070e3d3e2696f8a1d0dbe267c7c48704a31720f431b4f8982c212ac25989c309f63826225847a9bcb0e042d3416191d237944ec816113e2042427f87190db6270c99484b3133d3796229816113e213cc38c898189e62224039807700ea2604474893f1f12054470484ed1bca0c8c1908519011e031a84bc241061d403632686349f1b15dc31f4f89862613cc0a8830b1ed71b1c38c44d583720d2a0b0c4d5138612bc08493130212058426a89c3095e3dac99489d900f601e42a185071f12218c3fc883908ca1ae431b8a0d1f1713dc1e584ea9f134b7c50e84d513863dfe25791669ed74ca422989d889ab112c26a49639032150a26ac8e902c24b7c50e86df0a0622a425e870510d6207c2a185070a164c544ec416182c212f44544161a632270c08492df143a1b7c444807300ee01ec0b0870110c621843d488051072430497f896309aa1c8c4ec831311d213d4089811502a213c418582ad0da20adc160803103ce0f3c1ad8a0d25ba169c5004963a632270c40292ff25be2874283850b13b213d497b84ec82c34c644e186db111201cc03a8079265a3e344ec900d0a0e14fc0b084f5089a13b4275805108ea0d6c07b803107b63e247bf81e103c6076c36a8f87060a1bf47c5896324760b147b541618bd21074444807300ee01ec03a80790a02058423684ed09d603dc4cf860514020fbc1e385a10092) (q (ReplayFast.packedGroup 6 0x39ca4aed16900c6017c76b80611d1e004c010944303f23b0c1108ef306823c4416281eb12b9515e02f90b705de1b5c03280630046004c377871128ae45a47948ed7073a3c74a309469248a0e22a30c0230026243c4909460a8af019402f802300263ca41ce8f1d28ae51ac30c9460a8af02ec05681c500be3abc0308e8f003e004c09d94571ce551b602f8f3ca8d7228421188ac924318644838423124142de37790b6a8d3185430c94432156108c4b3820714213bae1578eeaa8cf0e8c76854438c2a510a4ffc95d040e27faa32c2211de5518e032805f1e8216d47945461a2020e22a2bd44702393a0e741813d1cc9511e3779100a0df02fc056906ea333018c030805f1d02018c02f813d1cc53bae2b691c50dd24662177c2ef0dde3bac85bd0b722030194030844b094942de85b88a1113a12b444d50b7a16e12d42588994a16f26e425d898ca15b27041038956a157256c10389eea0e316d4110891a9dd70bbc775506f8c3210fa775c06100be019400f80130dde1294225811d1ce6434c46849639e0604fc74242ef9dd6258c1774f139e26399c030805f20c704ec7424f1380be3a9a098c2110ed204c2758c01f002604724b1c0bf017614dc455c6d722ad0bbe26182ee912f11cc38c42ef85de017c78242ef85de1bbc032806109521b3c031870f0bc6225c00f8013023a018402f8e9112c63ac244bc897017602b4032805f038a0d0c1798f2b1e8622ac2d8896092c704ec73a48ab80c2017c74882c51e25225e031805f1db1205e40b906f20c616b48384817902e42ac2d790ac902f16c42da90b685df258c45587090e1e3bac255806300c2008c00984c3114222dc44d889d0dca150c40b90c10e461c7c189865105de22b444b8619112622941c4820706e6413a4b1c8ab0e1e12ac45386170c2a45e44b15031a5d6205a455c8ab14271bbc38948ab91423bac45b84ab0026008438688ab1426225c0fc94472882229c372893b92761c8a509c8b714261b9c009802103f251044538543102e430438f864928ad284e37382c300ca018c2a1881721821c7c32485e5114e479c32888ac91573bac45b88a10e1a224c255946111320bcc44b86e711561c7c49dd10110fd22ae03280630c9217944538651040e195445688ab053a284c49d88a50be240c2a23c06300c2511aa30c8a100ca018c44c82f3112e1b9c2a1881721821c7c32485e5114e515e32886ab115951361108ef6a88f0c4ca275027858a409aa1bc06500c619b42f24eeba88e1c3c3758eeb286e241c032806300be008c0098f271e723b541d085b11e36130c48d9441071150dea23870f28ae3bac44980bf015a017c00f8013087e50dc355866d1236130c486811d289a516e0868e76a89b224c032806300be007c009890d023a043473685b11cc53bd63fc84689dd7511c387945705e61baca2d944d017e02b421f94370d5619b436b806300be007c00994611dea255477584c3131a04740868e62a8c302ec056805f1e861cb438c834d28bf14140df4ef580ca018c02f85fd12c23bac76883a128ba3b3a775c06100be089477a8e830e5a0b14775544d80ca018c02f8013004251340fc81f328823c9c79c8ed50b6208944ce8ef10c1e0a74508545b8dd6226c44b945b113602fc056806300be10fca1b86ab0cda229c10385fd1db551761ef8718a8af1b5ca2b545b80ca018c02f8f271e723b542d88609114e5166a2088a4a8af43444635295817a02b494a5455864a0d32468c8d1111924ee0f5893aa8a713e438c545180c6018419a944f85620bc28f3c0130042479c17a544d80be5134760806300be088c76a544d80be3ce2a23d179288d512e032805f1df9511e02f8f010dd61c4c36b93cf288e4542a24ceb904423ba2a23c325015a02ec0e290d1003e004c08e806100be3a147538e6702762232a22c90728872554103899c92c7226c45688a1114a258c44e544180ca018ca1fc5750bc550f6009943b804207e24b1d3e712c550e630c81f8a79f02fc05693cea86f1a9435391510dd60d0438952b982fa4ae2a1ac26103f950ce158830aa8630d4c1cf838ea85f072c137820ca85b011c88e542ba20e0e6aa14c4170735509e33c857d0bb906a63bc81a8a84b1bdc3985423a2ee085a3f5c3bd0cba204c3f55421a1a20272905c18b04e2482aa0fc18101e604c2a0ec0d902ba0272a0dc45506d21b52a0cc0ad01560d6c0288030a82f099c10852ab89ee0f0c9555415870e013c2d353c9837610e42b245cfa58a4afa171c521222649dc26093ad27264f242b0923b05c6112c36d849f08f2436c2e786d4a82710e4a08d2f927e5503e41e8808a81b291c0868b3e91a30434468540b80c6086401380c6a813218c412858ea80f19b4a02c6f30e5d500e3708700a803112c9ffc6fd0da94ff6378861f0e214fee1b984690ffa200441487b10b2a4fe635d82c0a7ef0dcc9fac56f0b1d4fce27f8564a7e31bdc1958732a2d7114c2758a0109511ade2ff86b71052164435986bb0e0645ac16046b78f5a21a416086b70e054fbe0c89344a60b142c98286b90d6a18c49f6d1950e3d4c16285930527c14fae0f582c10f5a1ebc41487ff0b221ae423253e98dbe1c029f3c4ad0c024f961b992fe88bf1ae422f8594a7c70f2c1f64e078c9a15bc7038630a7c3142c26853df8ade208c41b8630a7bb) (ReplayFast.packedGroup 6 0x17c2128dd51e163ca223bc539024a02fc05d806500c6018402f84ab097212b49d589cd142e128485b91010a6e1bf44c0896b084a3b441038926884b049421284772489246e324806500c617a42d685e1142e184448d5245824a50dc922546b87423c6aa34cf4507423c8a922c05f003e376c76192452695516e0929436a8b31f5c1ca516f91621c148b787070dba229c2f4860528b111de23b945aa8c315d42d1545b824a50dca2d4449806e1122a2dc05f28b61c646ef83a71bb5516e00f80130a02141408f544d8d9e1b24252490da89a3b6a23bc125286e02fc0568477087e1a9c20f81252526243425c84ad13992436031805f1dae3bcc110890ca8af1c1c3f1c3b50fc621aaa25c44b08f111de20f812500be3764a258f35097212b41cf89cd1e3611dc38c544b80be107c6ec81251e15512631286230aea169aa21c077089150de264847388e64a429d5c4b9095a27349bcc6f922013c2e44b84c89d33491426445e586ae0fec05f80bb0b563c2c29b84cb1d320e522f0c5e50d921782996c5011c114c9605681c4a51b0f5438c521382f63d1a8f3c0230026484a486c927264a243220fc06500be111420f8efc9d23167ca1e41f78b3e09440fb4a2f87ca1c62515c4f712c1277e22585012659272637c9440928f1b7c38f488b879618fa20fc125083e109625c84bb1161107e032844500be018c76880611d16107c21280bb015a222c75581bf038a0d0c7868187058a09b442c8e9b02ba056c72a8e6d00ea03bc8e5488b824a0194222805f1e5213240308e8b11163cb41d58f1721c239b409d88b10c0a0e04452488b80be111403280611d1605ec0928f290992018c768841f084a222c4a38e6d01de04ec449826f04c23cbc3518eee928f019402f8f2908e623be032805f115b375438c488b824a0194222805f1e5213240308e8b08461074a358501027639b44778475128e220e04d83ee888b107c2128423024a0e8c1d2839d110628ac383886310c221ac3fc90c1103e4a4c4e4846908c6151435a84450886277c445813b1159222e445806300c2017c02b8e911d0214ac51787230e3e05f413685b5235e0e528f1c1250991220e1d283a3024a017c4418f3f0992017c1d283a31e7e0e7479084711bbe1c62785c6f3286d3a6690c83ba91070e7420f84250846049405f80bb00be007c4418f1f1ba6478c8f385371e163a6494681589e171c6c02f80611d12018c767805700ee060442c8f0b0e5a3c8c13785b52755479e02f8dd32155478e02f839d0746132478e50ad86ae0eea441c125215a1324441519783024de24b0c0bb003e222686881589107008c00990ad0712167c30986d9074a0e8c20f84250846049405f80bb00be51b4761888322ae14da441c05f00c63b5c0308e8f0e362584441872d28c6222450b91e70e0e05ec8f1488380c6017c76b81cb00c23a3c02b8f110e62061c162826d0d463bcc1108883232d42b61d189ff28da42dc85651e780c6017c76b80571e82518c13793aa92c3018c02f8ed700c23a3c37b87270de61caca3189611e2142de37a9100a15b1b6c05f80bb0a6e42ae27a871893ff11c4948492190d6068c40f85449133017c03a807b1ca20f6c77f4893910202a2177c26f04c23c243518ee8824b0bbc449812511321c3c4ff90ab0986019402f8efd017a02b4031805f0046004c1ce8ecd1df60e2430c89210b3e0aa4a2450ab8e1e017c05d80ad003e004c0e288a10402512c1ce91871df527fe09289729133049444982ef1132130c4ff4f1380ca017c77e83a51e0d27fe05d80ad038a019402f801f002604744b9895712ce04ec73b83a51cd9259e032806100be3a4c1d28e8a92af019402f8eb3074a3aaa44cc1251131243e3758712824b049444d890f024a224c38782ef083a51ac358829d1129243e44984c3121e284a48ac29d069d243e092889b024a0bbc02f802300262274a358619071242dc45241259126018c03089570e1e049418f82e6910f019402f83779cda0e74735420180be3c4a092c8930986224c4ab870f05de017c01180132156243c1c48125132a26e485b89ec824b224c011801305de243c1c4870f024a241c02f890d216e2452092c90f13fe16ac30b812512aa108c4b341258046004c1c4806500c2017c02b82011d0a3bec77e812507ea0d4c1ce8393110e26344cc87d506ee1cea4ffc02300260e24032805f215a27fc8f382071df63bf41ce899ca3cf017c4aa90b786e63bea856d0ad1219243ea348921121d42ae44989570e1e018c02f8ecc92af28444ab4961858a2582508c6f105e61c4a4abc89305de017c00f8013216e284c8f383a512ae130c08e945b1219255e03091e700be0e94749839d1e42018c76d870d0046004c0108957288207e41c48ec708ea088473b8ef702760d1c759495780be479c1d280631db6107400f80132156108c508820709860474a2d89569423018402f8e9300c63b6c5088961058a1ac41a08f14a3cf1c34032806300be004c0108ed11e5a510c30785fd0446089475f8eef03f2479ca208a10a887017c032801f0026130c08e890d021a39b285bc89312aa018c02f801f00261bbc261898d023a0434731890700be004c0108207133a51044cc81f903d639824aec10d08d1224ea2b90b7271e1bbc388897300be007c009895d1126440408e890d021a)))) (q (q (ReplayFast.packedGroup 6 0x5ec44280cb0e9e1d2c3b380110eaa08240944efd87b21c62777c18902553b8e9d6889c91a306e44684e55817602b42af8a2ba1a206fa4ffc0bb015a1c642ae945e883f14e420f489789ee0faa3baca2b0e311796032805f02d2375477e85e51e521dd4755889713fe4a5c79349ff8a72017c03280611d1605ec077813b02561d9c3be80d30355225e02f806500c23a2c0b48efd0eea3aac0bd80ef027604ac3b3877d0ed61cfc3b288971e4e034c0d5841f8a7e107a44bc05f00ca3aac05f80ad087e1a4444b89ff006a00f472a83e11e2d27fe3a6805f00ca018474580ef00c63b4402b88851caa0f8478b83d713fe3c947718355137127fe0568013013a018c032805f1da227fc1268ebf1dde088413080d1051d27fe0568013049e02724dcc079039e1cea48dc035110b032c043477580ca017c2f28f2900c23a2c0778dd521a2018c032805f1da2018474580bb015a1dd40de81bf1e560d1c1a1855f03123bbc7868f2704c2035416283f72396438444248ef8dfa0bc22f2c5e5112f1414477475f9e4e0ea478b45e580be01940308e8b027a2232213c9b909722732212c6cf08fd05a6032805f084a51cc21394890bca1d7ca428169112e39b20b4d485017e02b421f806300c2017c20089ff292639ac7678e891e4205a40c48ea9286a3bb43528eb128d2130c48d54358b62089413080d125920e54004800f2869524e4ff948500be0e8444b8e7693ff1c3c4ff949189924f3e280844b08fd1d7e05f9489015a179421f8427084a0194031806100be015c6e78efd1d9a3a1477d840108e606241a993cf0d4e3c2477485b5072a1f743af92071ca11796213806500be1794a45cefd1df60e7478045e5884e1794a45548f80ca017c7548ead073a3aaaa45c06500be43fe4438f171e4e0eac7964887a8d63c841ce8f388bcb10942838061084e221ca39948900ca1c3c87f846d0bc91d7e03a8261019a1d7aa44d473084e522ca44548d80ca018c37c85e2a917007c009855909f613fc08c8886a913521438c548780c2017c744839d1d1951ae1d2946a910f017c4438e70a90b017c00f80130db604746e05483a6ae1a6aa40c6a10d194eae282847e912f007c0098897023947ee2f485f90c0a229c45291878aea1682785c8690e0d05a60b4871893ff42dc3878f0a93db04ac28888150ed9179625486fd05f5109ea39801f0026461c213805f248a51747384427884a27b420085e528e6017c1d28e7713fe0e04213853921fd109e02f93ab0b3e39848fd80611cb6062402b84270e82033c72591e387ca4c6a3a0c7410859109e213869100be018c73181cb23f6018472d818900ae1d643af8787102a144ca4081fd042208841628e651cd20d048f154818e361a4405f80bd00be16ac328868d1cf146b623891ac93ff51cc011801313fe0e224f6c06500be27b4736420b8396082aa3fc6a323c527b64f69472a8fb019403086cf0d9212a2a3dc3df23591796a39805f0bca11d473345e58bca51cc02f84711d62399aa3cc6cd095151de77e9475873e3bea3a2c74508c505a605d80ad02d206faa39c4250a0e4d3aa37c05f1bb61c628d6d2450e313cde032805f10923cdc1d18f389e6f019402f88491e7d22b60e781fc8893099c8d644258892109479b946f00be019427e88aca8df017ca378ddb219151be1d1946ea8e321d48f0546f89fa017c6ec8718a8db019402f945b9dfa3c0c1d18f00a86f019402f8f2d073e3c8279bc42508923cdca1b945b0a9d518e13081cb10be021c1c6874f0f0e0832a2dc06500be376c6ea839f1ba551461109434a86f10942248f37248a153a975c6eb0e21491601180130db61b641c44f3780ca017c79e8f2b07460e7c79b8f1f07be017c6ee8718a3c702f405682a8a16f007c00986db02393bd60a8943293031bdca2844498892260421249ed88ea3ac24c0c4c11d611796011801326360e22212c42528b61122239cf0707423bea212c5e5084a04944fb805f08e64de44f785f91dea3cfa239c5e508e61094031805f0bd23bd476b898126f227ba4c0c12513ee16dc2da8701216e218497589fa8bcb11cc212812513ee02fc056806300be26e42598ed70bca3c741ce83a106e63cd479f89ed23c610fa2f2c425024a27dc4dc84b300be3cf423980650046004c1b683890bca21244c087068bcb018c02f8ed7017e02b421f83d31e6617948f1d3cf0c26518c4f745e580c6017c76b8f3f0bca16c44f74473884a04944fb806500be11cc4dc84b323c63ca2870c6fd289d11ce224847321c21404a2550e1884a1124032805f21c211d477a8f28a1c304944fb806500be26e425990e11e513bd6212812524891126224806500be39b24c0cef510c5112602f8e671cea260409286ef098a39cc38883a3073e47ec73884491cd5260602f8e75084a017c733898107460e9c1cf8e711cee39ac8fd8449248b228425f89f68893017c6e080570a2e4eb492283d323ce397c7378e6107c2258403d83fb1c96112472e498180be370473989810a9a1c624c0c05f13014eae03a807b1c960f6c73751fb80be018c73180bd015a09bc13682611cf239a48fd8e64a48b15542ab8e73074639c223bc36d0ad616642c789ec884b017c29c812508ee10944c0c9811ce53a663ec87d722121d64002812a9303017c6e08e98884b11dc29c812500ca) (q (ReplayFast.packedGroup 6 0x440018e91248a3954050870f0bd202141b684ab017a0194031805f076a3b5476087e110d208242aa86f928fa179c8fe87071de208844934209a48a049e3878510814300ec00180110e1e491409380a10412144626484710e3108260b48109275a000c255808506da00442f48169076a1f8443480630076491472a805f1daa1c3c2f285110b6e1c0408689cc814300ec001924500221c3c2f48085095622c445386e10e0221ac40f90c90141049e001803b00221c3c2f4808506da12ac2f2816900ae22c445386e10fc61c02050c4ab0a96228202bc70f248a018c02f80571d463ab41f082091c9e3a9401a902d252e13241c081270ead004604280030bca05a40508011235a4914011801307122724088c06300be044428885b11daa39547514511821a2702088c05f1e723954759401180060044261803b0006004438680a1010a0db4255806500c2227426288a1024a141c254844108c61fe440c854a80230044001924521921322008c0a1010a000c2558749114245bc008886a814302141b68003095605a4084813b022214e405084c9116245bc43487e113be229430283b48143044429c81690276068c922800300760194030870d024a141c254845312c21c641f280a0822305a409d8003114213140b4813b114205ec1b68003095603bc2f28023002622c43a48389113a04ac3b688150ec21d6c3828401022214423b0c6dd0dc25104453475b800605a409d88b10e922274042836d0956179403280630e0a218c43488610ff21f84860875b116e1c7c32485e1114e16b41da475b80ca018437a852109521104231474982d204249d6441f8e921c7a042c169010a04ec20f80d302f603bc8cf812a8e8b072ca284085a48a017c042873b0e8a28bc7274757a87a3a823a2c0bb015a06fc92290d08e7749148644085800600ec8d68084824f072c1308221010e518c3a781272501021692280851dfa107405d80ad07d643e428284c9037e1c3c4ab472b89ce05622abc06500c211de36284738d8212a2222c1f30b4d109e27b8158871b08cc3cd938285df032c3bd4209817e02b438786a7087e18940fbc559263504a603a807b1f0904462218744807b068c2a54011903e152a001c1690212004408885e500220e7c1d1805f00063c6c79b8169027a00ec08484fd007a22c42b4856100c6017c76a80bf017a008c00993ad0a42479c1c48ec10c321854873868d1de241c479d403d802205a409e810909663b8a001c169002204f42f2803d00050446032806109424cb42838125084e12b425989f6807b019403084a10a0e155c0884003827a0e7c077806500c2017c25085070222145c0948ea902f604ac3b2876d0ece1d343ee877d007a000a094d24507c2258405041119142049425c88b0814304240b6888c8007018403284a1074e0e7c08480bf017a018c02f943708fa3b3c44e84ad1142148400188a70b6a5204791400380be16ac1ca800306ae221478c83d71ca500f6050838d114e4de444e84ad035500460b480ef0bca017c09481111d5e05ec00883f507f63cd40958f330eca0f4c3a68f1d007a22141eb8e56802304a402f81690222220475780631dae00ec2f2805703ee0b1478882ef04123cfc1d08f1d07a60f847998e5706ae0042177c05f1d5e3cd420f88a1058f13f42b4420982f6018c02f8ed701de4824779826101a202a20fbc88102f6017c0318ed701de02f40568057108a1d940fb875b01a6032c0688f351cae3bcc1f08f1d06a600f41d089b91e7e3b9c353824d054d07de031805f1dae0984136826f1de63c447a08341252a51fc79b4111822202ec02f8169007603bc09485e503ee3cd41fa932500c6017c76b8057068e0d0c7798f1104c20354162818711021d6a0fbc05f1bb627fa094c05f02d204ec7578ddb017602b4515811189fa51ba01dc03b00be373c864403b807605a40848201017602b40df850500be373c38c403b8bca05a4030805f0026008474280ef02523c041ce83f51e263bec1048189058e3ba40888035007639440fb8eb88223111402f816900c23a1407781291e0217941ce8efb05de1d943b08f1300c63b346e780570222479c75c81cb0e760d5c77e8efe8223017c0308e8501de116c088444580be17940948f01073a226477d42c780be018474280631d9a098406a88928413082402f85e502523c041ce8efb1e260e94a3684ab00c63b3403280611e0a1554222812513ee0b1c4ad82e7062651c44fd872d0e563c2417685b50da2179c4f742c7824a27dc02f8f0500c23a140318ecd00ca0b141638ef928e21c044fd88630e5a1cac4128f090b6a27bc23b85e685df082402f85e502523c041ce8efb1e260e94a3684ab02d2018474280ef00c63b34032929f1df23bbc7828555088a04944fb947113f61cb43958f090b6a27bc2f386d108ee0bb4414895b10d20b1c380420980be04a4780816900c23a140778ea702f6034c20f924b00be0184742817b0efa06aa094c05f1b9e481c728928d0bca017c77f83fb00f605a41048efb007a0d4ca3a8f0308e6018474280ef00c63b346e780bf015a015c00881291d4e157c21f82ef0d4e1dd47748e97019a06043ab420980be373ca2e412980ea018c02f8ecd017a015c01087e70e9a1cec4dc83bd03963b7c3138eb90492092c04380cd1dd1004601a807501de) (ReplayFast.packedGroup 6 0x355243ac8750e0918e62b886550c714a6632685ff0ec94a560ea85a6a35f46bc940489991323492940c4f70241492e3269184a48b014c1f75209a01a19348fec83d23f721f439051ed870a479e0f885a6a35f13a40194e1390ca4782708c8331075237632893748f6f063406344e989d213dc1e183c70106055c11e87191c2638440188439012615941f780e500a6096a2abd3010e6500ce01984f70e322cf436c86d70066155c1e1823101060edc8d788dd1c2203a4071843b04b6079c31287b71bbd46be36c86d7047a055c019855709ee0f0c1e3823101060edc1f788dd1c2200c4029825b053e2d745ac8ad903d604b28d6c10d1489467e2d88764a2df4b64a01412d8ade18dc41d882126c204b42c85139895a12bc68c513396462c9c58e860106e6381a886c37326cd43ee36f90cea1cf0dcc9b050e184e60aa2861d02b10c61c02815c7f91072118c814c6b90c6d3f9613f86ae9e574b648064e3f83f2096a6fdc60127ed37e639a87330de6256a6f9c2fb069537ae10391ec9bcf1bac39948a18d5a1ac413f86130d1d14ee2588f028067155c27484f707860f1c1188083076e055c182823d0e321b5c36086d90e66384c7088031006603a4071843b04b6079c3128ddf0a761ede36b8df31bf215bc31b883b10421654096c37315a62cd43068b36806700cc06486d90dae0fbc0288053008e096c072829f1f3618947f28de7010e1d3c3b38deb025a14ee56a8b470c1a2d12096c6d70db218947f286c30d8204340858df90f6e177c2ee91e5058614ec0968dc28a771b5c248853b114238fa6fcc6d90dae1f8c5b447b79e561edc5be4df38db21b5c5b38b330c0a2de26f5cdfb1bf214fc6f94de79bd637b429f8de69fcb3854723853f1c81384e360806100ca12a22abc4f7078e02642ab4e1184720554063453b9c2214ec2a08e129f333e647ee853f1fc9155e0ab87190106155a7cdc27f0d15155e11e855700613e5e00188cc9c8712ac721853b0a8240ac2308f9a9c873e5c84d853d20513846708853f1c85427e17b8e2ea107207c41f4f9788c23f7c29e8f968fd70ffc3f54401891e4d320b4c5eb02d100d62008034802317b4008507581aa4cc2838c05b213d0c76134831ca05b0664956479b80fa1e6a2f2c18d0bc93e1601b80869e7719349824f3789ee4f8a799c6db28013cae2f6936a81e703cc9a0485d81a6217242dc0d110b53b8e27c8ee28ef713d43bd49ed83ba27b23a4c1990e911cae0cc872a81df036c07748838a0a220a78fc4fd27710b8e37a82e29e2717ac8e24eff89f24c5277cc0fd2541211602c884480d7038403541278b86049a778c4c3288d3bbe0cc92a69dcf18ec89c4ee382a213ba76fc1511d4b13b4369830e9d2f106413f80c69d231b341844e89850e0d3273dc8650e05395e0dc93f28ef705443bd4e558c2a1c4424485dc9ca3074c10b4e4f85620ba2726c1eb2739347637992d09457192450cc32b284927fe13a821c93f700ac00b81f893ef03d400b802d13df4cb41c449ed85aa086a4e4c1d30435270696c870493731b442f149678d3e4d5c3834549834615224b0c34326a5256e209827f0c7a1a224abc419033e1cb429b4927839e505a453c04f023d2296841908b0c5a41d2450ca41147e12cc52747cd8c021f3244fc8991a46192c69448998ca2193468e48938df622162ba85dc910322042f9860d177522065e085f71a41205679c910d1e7d1f8e3e68d190c1a2ee23e6c60f0c162f9a3dbc5eb0c0217fc690479b80be035c87d477d8ed204ba3bdc44d09d91dd636a835d0ee3160401847658dbe430c38f47618b8e50a23adc1db22651d5e06f921e8e93104427385368e77160c1e4863e8d0f2b34342c1eb15e517960af93a902b116de27f87188ab3066c19f45558d0a0314343451184820952104c6510e4221ec3db882705961aec2dd41698ada47143288a18824f1b2436186cf22ee044613a821881df0934042c04d013900ee1d48039019e0fd41a994310faa1f5c3e687f106f212c4214403580ee01740c291af28610046370856d28121c0a001c5e500060044030805f1d1e0e8c1cf8e8d28f63a22008c06100be000c01d85e5002200d46e18e7d1caa521c746812712cd00d60b4800300c2017c0428e4d006a370c442874b0ee203bc27b89611cf603c40bc814681df017c0308dc30e3102862828174810b017c00180611b8617940428a2f290d021602f80611b86481a008c01100c2017c0018dc3252d004600185e50e76521a001c011000605a401d85e500be021409d80a101de157c2ac8dc50e3103be0b485e50076000c0088085027602840328061291e155423b81690bca00ec0018011010a04ec0509299291d0286084949100be1b5c38784c3024a221c283841d28fa523408840858022000c01d8169010a03bc26481250142141ca3e40ef82124f3a050c05f0e1e130ca46889d114e168445283730bde3c82042c003010a13144584085802247ec00184ab02d203bc2f28109275a227438388630ff202141ce83f523de14e402f889f0a2e3c7c0c489ec810b000c255801123f61c1c43487e1076a05a408493ad113a0dcc45280578db24322008c003095600ec0b4836d010a00442f4870f00ae04ec1044057800600ec008870f0bd202141b684ab0bca05a405080570413515c45840a18076))) (q (ReplayFast.packedGroup 6 0x104c20380c3016646bc45081a1047a08e488b8231076e384494f8d4f16ea3fac59e9325a64a3cec59d5325a8c6354469b86e50c72142c9f64feb847208f494f82311f3a17a42d491ab023606fc7f59469235a39e27f5d47b1fd53e767ce946916be403441d883f107a202c43e8b5b16964b349ba85710dca110c0a2831310660ab41854f9d9f3a403479d864d107221349928b2a9f3b2dc4a078b5296eb2d245b1811b037e517c7ce8b7f0c962dd2a35c839286b213434d532588461a6a6a7cb7b264a355c6a08d3519e650d46a7532596ba2d442859439101621fc5bb909b16dd4a7e30a9324a1371b94328871e9c231b5c38c84fd114208f411c911704620edc84d929f14224c94a358b4916da2dfc5ba8b57162615bc9ee8443055e1ba4708532594224c9294fc5e928fe51b4a39943d1e762cac94f8b4ca87b50f45b4547f96922db494f8b38a8db51b459e546ba8fe51aca36d46d167551fea34863510762d6456c8b5f104251d62b78e4ca8d751ac8068f3b107620845a68ad7169e07ac789546ba87a35bc6ce940fa872503c31c543d8ade18dc41f943d16a5515e789869d044216ea84dc8a10dae1c6427e83d916ba2dec5a18b7716a22d9c599850b08460dcc84d4fed9fda355a992c2170bc144ce07482a89c8746bc0d086d70e3213f41ee83d51c85410637685dc9f9f2c5c8998b149c87390c1e8801b06b60da411e8239222e3f3c2d081f904b6515c1544fcf87a20da41b3801b11423e6c11e91171f9e1854a3f8e3e9f9f390c1e8911728ae3f3a809cb1b164e2c8c7f7cf3b16313fb63288d4e9f9f2c841e8801b21d20d9c4508f9b222e2c9c7e78fed0c9a3c227f6cb710caa3c227e7c70b0e1e127a721c3d1005a006c08f835b06d20d9c01188a11f3608f488b823101060edc992824b0536169c90b832328fe187c8748fcf031a390a7e7cfef1f9e2cf45ac8ad9165a182494f4fcfa02641047e78feb9fda41147cecfeb1f39411632686551a3d410615f947b28c64114820853f2029404e5a48ae51672404c5b64fef94963fbc7d48fcf28e93fbe7f68bbd1a2a180c6924feda8d639b27f5cfed0a7e3f8a7e7cfef1f9e1c747f5547f8dae1bb42f386d505624792a3dc10d149a3cec521547597ea07ac6d2547396b24a7c596546f96762d24a36cf3b168951a632686551b15518e32686551aa1517e0868a50a8af02bca28c367005a1b5c37784a928360ac409c532587a200b4992836906ce008c88b808328a202bc1918e430699514637786d70daa0ac4a1bc139095150d6328850b084642ca450c6d70dd61cbc20983d106ce0da445041a1a35e445c11883b72682068421983c108264c6438b84fd07ba0f6435686a9049617a4a1a94372882511e5908b27163a15bc31b883b1c262c928a6c70108864532a20c5a70d9e21263648848a87b202ca1cc44327c14d4e22193e10dbe4d4aa1bc6f5250950d612580b3017e08f404186170c32161ca0b54318a7e1d02a0bc6ef0236487c02a941380620ae4a04c4570da94c6620983c10866030c05f94012631430e36f90c2a53f15bc94f93f6a6331ab4a0493189093132424f481590922052a04c24d07de4c6c00b8388a63309341f79341047a445c041803102b20e1411c92490e321aa436286c70d821b0c310830b0bce0cfc1729318a8034c0494253ef88ae04d498c527ba5fe218a851c10d147940de2859470a06b014c0fc41a1a35e4d0485181a1049a4e0c23983d507a20d6c1b4824b0b4e0a7c1e8835b06ce008c88b8b170106390c58d8b1d15a22c54809c37303d640dc809853f2069228637593e288e70f44041829f06ce08e488b87190d8e0c2c93d84728343428c8d783d106d20d9c0d086d90e320f5435688a127c61b34394830a834308f48d783d1003607e40d053e38daa0c043994e438472390c06353798672155a0d0c3b7235e445c9a083d100460d9c1ad802d0036047c851823d26f2096c1eb83dd010608e404980c7266206828a6d14d27c14cc62b2871927de4cc20d0c25b01260684721d3ef031e51e418541a184624f8c0d083331c854f8e118819b2866390e58b8b211636390c58e856f0c6e20ec59292f515fd4de692483dd07aa096ca1c86b0a14746bc1e8802d06b60da41b39341060e0c140ac80af26f2093412593830b4e14ec9e783d50d4e155c58d90a3162d4f3e2d383ef0e2e1b5459086dd164a2c7456892318ade1c2630392308a770f4400d836906ce1b5c6f392490daa0f54376922d0d521c2438590e9162e2c6c29d8a3ca6f346bc1e8830706d20d9c11e937904b64ea436c86d5251a4ee637a88a0a1472c645928b27162a2c74285860506e6428a9d4c3d1273b006c0fc5383886e4afa9bcd1af07a200b40ac818d060a05141ad8369268208c41db824f07ae0f742d385570aca4dae590918b96362c645938b1d23164c8a9a9d14d0e05462e2b7918b10114d0611c8083053a4b641e88023005a006c1b3836906b64c949a0825b269a1c5c1ea86ad0d624d4c18083250daa17149165353853a08f418586cd0e6622840fc534d8e320fbc363843b24ca0c2a9a0c29d25b2020c04983dd018e1c6419193318d8e0c2a992c30502b24c160c6834ca5b310cc20986aca35f3bfc8d752ad84fa504c9a25173a2e611a2953c4af08d14a8614d825aa53f287431b4d558c96) (q (ReplayFast.packedGroup 6 0x96c4418287083a259a513ca27156e1b7ca5a402380465252513ca27294e364a510c505298a35ec51092491ab1288611c8505144249246724a218886026c28283b7249228846dd94a729663642a63c455006135ee28292491af55316450948119c927168d7810b0472026c282911704620edc9a6949d293e27145ba89db13ce430ca60923b1969530e431886b100a207c9918545286705140d18170a477026c28282310ade18dc41d883f107a2084405887d247632cc21b88830d520db42f4858ea477142c9f09323128e45b422081450caa0c4c0b98171196e50cc37c923b0951530636f809b076e526c96d92cf297f52d4282949709562acca5ec4370ac1525e2219496a96b04348ba50c3997e0edca4d8d898c6e15bc66e49e796ea14149248ceb197a2dd41db949b259e1414924809b076e279c6c49383086e0f044418719157e04341c482ff00a237da4f3c4430a1650e440388050ff62064a5a84b1157d276e11c8b75293e4d344ed89e719621b7c2828231076e52f421b88830ac21aa41b684ab0bd2430aa5ec231076e330466194bb895e27062b789c10c6d2dd6a4f829d16ea4b6401183d093cf279c5ba8cca93b7141492489e316ea33224e2d1af021608e4a4f8505013652744ed8d0b138a2dd465c4d0ba69a026c28283b70886342c9c184370782220c2b0836d0956118c1c487f700a2200c0b981452599342e221850501360edca5b94b90dbe4b6c6859496a973026c6d28d93095e503c383860717e952de221850524920edc6c88dbb2967142c9f08807100a1fec40c94b3296b151423281a302124bc2a59c4b11589276e11c949f13b62dd466254b185fe385a814c863281e20e481454a98bfe52a2a57c5ff201a52a4a56c837109552ae2829248a937110c04d8505076e20ec41f87fb10164b340a281730212119c1b68883080e526aa54c64d1c0e1a6c1b6841d1105529e282808303724f240b893f302964692a52c6e30e05528e2b785ff0dc639ec31b54a18136141420983d1005a006c9e083051bf1527e04d85050106104c1e8802306b6220c21d80c70e32052c363817103220c2aa4ec55728020c14a4dc3d102e65266016801b0239525e38288630ff2201423292cd021205140b95495817e0f42a44c36907a150f6257940f21751ce619a8738a81f1414431886b0ff2207c985534d8a0a4c6a96dc4430a0a50e440388050ff6206498552d3a872142c405887f0e3d4b2e1b68882a0570bfc6e74b7581361414041829d25c64b641e9843b269a052c0634b5fa1921b0439748fb89fa4922442c6f9093d1ce637b873686df1ffc41541a98de6179a0d0c3d106d20d6c2d0418583c607542d1410ba35e445c11883b7047206845ba92db0db203cca37810b2192503c5a1410b8db22d7ca1e94952192042c80686df107621940c28f3b25a612cc5964185969612bc96593e9169e17a437c888482172d5c47d948916c6110c59c860b08461c1c431886910d61fe4402883920561d0c40f8465259a134431b837506de1a7c2a5810b021a06142b9873901a206a2a4acb7b16a2524c8648b5ca9271b7c25792d5287150f65bc943d21922d825afc6d916fa2dfc5a986df166a12cc9698807287243245af548f8dbe142c3dd8cf2a91b17cc84d8e139c2621eaa44c4af16c5342e2598d0aa59717cca014d0d895e12cc68651fb888612bc23287ff10d647ec6d985750df252242ee51fba80617ec5fc46398dca195431c8e3f107a0c4c8fd4e3f888615c43728639107620fc419880b055a38fc9664fef888650e440387fb08ca12b4695495b85d618d60ca80fd02b103ce36c83b7290243247f78b1b162e2c9458c86352596110c2578313066a2bfc15786e3059a1c1443187f9100a119407992cc8c6b12bc11883b70c92104c4ad863507a215d441d835b10ca1684a44c5e90e0d521e35e8464a90b039c21f40f3821a03caa40c3251bf14b6e5ba81a1235e445c1db8feb25b54f8e5908b23164a2c9c9f18b1ca8ff17fc34e52db8462453427e90cb0e321b04a36947b025a2d1c5a493e3167d04b6360812d264e4b6c221947f201a1b7c4e0547f96da15bc31b883b0ff6517c232412d8d822d545b58b810886403441d87fb093e12ac23282bf025951ee5be8b4504622dfc5918b6916a61b7c2b784430c6e20ec41f883310160abc9668b0f028a51ce18f9432a8df104c345546d9686432c5bb8b7916a22dec5b384430bfe4c9c9f488630ff2292c23253278956127a8a6d14d264e503ea378b3ca64f4c9c5b18b6116b24f8c5af5327a81e50f425792db1e764c9c5b652db96ae2d3480686df0bfe4b6aa1ecb551e762e02a07d43d16fd45365a1914d16b94fb64318702a29b2ddc5a88b7b16f245345b353e38bfe403436f8e7b9cf620ea8a6c6df095e17fc8a653278ade17fc31b883b10ca1c1a8c3d41b07a13fae6fc8325162e48fc7f78df906720c9411883b708261ca41e88feb06ce0da41ad809327c61c5c1f780e904b6079c0968b1c9fdf37e41928b209fd70f4401193449f3b0c4c71fc1450615353e30a8575208134061548e3e96eb46bc45086d7034208c41db871909fa0f645ba8d4f16422c5c58d8e43164e3e747f78d012872202441e863916e134066808bd50bfa35ca7e7d3272871390e30a91869a9f3f3c5904b758dae1c641ec84fd1c86) (ReplayFast.packedGroup 6 0x445c27e9249047a042c1db8bd711be027c7f580a389fa492411890c90d8251b4a3d812d11a5027e0008033004613f411c8565263206342e7403389d24a02000c09f0db24a3404f86d90066445c11c810b00ee01d4239853b014603cc31c946f1ef623b438c80010c9a23f231cc09f0db20f7438c40f3813e00cc45080f2814714ec2398033222e042c3488001014514ee239809f0066445c085807700ea4d04a40853b1eee3dd47bc931b07b23dcc1ce89b11326142c4cb453b876e042c01993412902445c04f823928de14ec4768231049e0f6c4f085a90d9e1b4436485750bd20c2c0b087cf06264c9c47e86390caa46144f2453b847a08e403b8075253e49240b083dd1eea3dec9c485b51edd11ce04f8033047a08e408583b7060a2f5c23989cb07ba37e4a3788ed11be26cc18283070db208c429d81611a0315d4649c6f90da9237e1b38105220e0f4229dc0750a76192c7c888df11b2142c47e49cba636027a4d9c9cb137626cc79d89d293c3093c1ed85a690934b3446c47cf93764c944e9453b946238fc4f044738066027c88b80a307b211cc0618413217e1ab4354824b0c3221242d3447381460f640198307013e1b641e8836706d2169c36a824b2771028e04f803326320f441b4835b1925027e019809f07aa028c29d840707ae0f542398d6e814700cc051809e8a7749246bd40a3880e0f44648801b07ae0f5408580750e3243a46df409f80660edc6b4809f1af622848098b20813f14ec6b48033222e042c3488001263234041e880932391000604f80090002028c03b807507ba0f647ba8f771ef23dcc1ce842b0fe21f3c1bc811b03823d247b6853f235934066b48033004608e408580770462020c1db9319018e4de49b5453b9ad200cc11e8239060a2f5c648853b1ad60f746804d7b806608c41db8feb229935ae11883b70e3237e436b914c8a7700cc6b48305047a08c41db8d6b0e2e0f741ec853b005a0f4420987350d5a1aa412585e9288e00b401180830c2e44f4a0b453b9ad60f746b4803317ae0c141838023047a020c0ac8031018635ec125853b06d20d9c1ec83dd279d35ee0618d6f847a4ea412d4d6b806635a4182810b00ee08c41db8557231623b2648c0af192135a601983b704624d04a40914d047251bc708403380664a026b3c6f50da9359637685e69abb18442fc8be29ab31be42f3447b8106114423c847b06b6044c01842cd855e0b326abc5ff0c0a2cd269bc3d1080e0fba688c4b9097a2a4a66cc0c3067d326e2a291270e01324e2d3824f07dd32460ac80b3005a0f425ebc0170036056406183d097a314041c19310979f20ec41093f49357000c4d54973800625ca5e2d4490b512d7e04d8ac9895e503c38349c599ce4b6c667410b821646bc11883b7138a259c5568ab703522af465d8cbf201a20ec43291e10c16327a560ccbb196a52bc65f4abd83522adc556896704620edca508739269a32ec65a94a318e106a655b8aad12ce08c40d4934d076e2b04a4d92cf157a403466e4abd876e4b3c67486df296a2af2560ccc7199652bc66141a9956e2ab44b3823d0472026c282911704620edca50873916be4d34560844329364b3c56493dd0c6e15ac3599497095e361410b81a89593361ca1e8c929583331c560883b10ca330c66085ff095e1c1a560d2cf19852ade55689670472026c0118231076e5204a538ab715922f145e786df1e7640345608bc6979f351c5e78bd11076219485e8cf897a3141431b86b30d724e8467c886310d612e42118805103e152ca1984d6978b2b242828d5f1a862f2c2858cf50972530c85e4ac99a6e34ec5e286df201a2b0641d886527412adea37809b0046529c88b83b7156e2b04a4d8ac9201a18dc3598bd117a712bc2598d1097a3026c28294969593026c2828ac90dbe3434a4b4ac99b2e47ec0868ac89583026c1db8ac117a61b7c806883b10ca2f5c25793a117a12f5e9f4860d0c162ed25e9cd6b17b212bc30690290e0d2b0604d83b71b02359c36f84af20521c1255bc09b076e2adca4d92cf17a6403431b86b3296a2b025e9cd8725b636a255bc09b156e2f4c36f900d107620e4432884d2952456c6b14bd38a0a35c46b5856f0bfe12bc31b883b107e21943fd881f0e021ad49854ab79b0235bc6b386df29752ab64b38239013614140118aad156e492465e4ab78a0a0edca409249294e35846ae8d391e763512556d34d155a259c11883b7156e2f4ca4d8d89201a4b3c66c4bd3998e330c665856f201a20ec4108e4d17492ade11883b711423324a4d86370ade336a556c9670472026c282802304620edca409249294e2ab4a4d8ab7201a36547f7810d158d2ade04183b71b7a366469784ad08462adc0da81af018e487c26484071e692ade221809b0a0a4bc40b88109028a11948a792cc955b35fc6c18d6917ae40343268839109a340c513c4230c1e1a6a510c2af0581259e510896719724d345108967144e2ab467386df296a2a12556ca27088628844b3809b29421ce45af8ccf095e503c55687070bfe42ec6484aada176326a513ca21198a259e11c809b00465204a5389671aae34d46ad948f1a81259e04d8023294e0edc4b38a27088612bc96d940f1b722fd4306870692cf026c6bc8d7d1aca2f4c36f84af0c1a4e84431940f0f521fe435e8aad021a0b0495381e706da))))) (q (q (q (ReplayFast.packedGroup 6 0x272e5ae8b5129262de2166c2cd01e63dd47f588fb13953fae22283d10866104c44949cb8dae43444e583d52491272e1db8af30dae445c57e89cb0d523654209868f07a21bb4017836706d211cc7bcc2170bc5272e2b785e90d0e272c2c888231ef22bba7bac2cd1edf1b5c38c8cc98a0a00ca166c2cd00ae03cc1668437199213f42b28ceb018a02cc96c8f751ede2ba27bac1b9054533ae011808307a24afc00d80d92842507404e86c7061e0c2c0d892ac99ab15bc0f5859099a70d6c4e04cc9859a10dc000c0010066220c04d835b04b227060298388859b03cc1db82cd0db2270438c850515fa2bec577949315e12b2632a86e50e3d270616686bfa69a00ca166c0f3076e2b2466482cd1382317462684431eea15bc404880b107a4b3c118865718160abc37386be9383445c1db86df19aa33ac2218cd315e2434c28287190d824c9c2b789c11806358e1578857263d33ae62284af0dbe336e3828863104a2f5c6124cd5988e524c6284cd3888615bc36f94390a16201c404880b106620f443f82ad259e4c248b642cd989e31b488b83b718be315c57e90d30a0a1c6436386c1059a201c4108bd718650b3625792cd028a51cc18584a9181a0c4c09182cc99932b2407983b71842304c60a9493183d2b26564829d17492dd69ed823916e92e96019800127b52b265648ba519a603cc1db80330002026c12c81e719b63324a1c880710424d841b98cac974b2e9436f80f3076e00cc000809b04b2079c66a856f27662e9a66ac6df297e358a5d2c6df01e60edc01980010136096496d81e719862e942b793b2959333ac07980330136335466e8ccb1762110c3038ac89f2308c412c4f7f805e09227bcc80328713dbe04184fd086e3dbc38c8565018a030c96c86c7068a450c18481591eef00ac1244f75989a50e462a4f7381b202727b7c3d1003613f49c193c90139027e6ca809e9edb104c3544edf89fa52f23cac1590f2a0c32752c32507ad3a4625a93fa932b04344ca882a9c7f07ac5cc4e118de20bcc17448bf82aa0ce427686cb0e65155e417886081e722fc07984f7262a155c5744df98ada37c637091d69bdb0abc374873c917f22fc27b80f3262a2bb26f4c5a90b460e1483b4db983d62e226cad1f50d61364e90186b09b131bec1764d6f8ad6079c2d1486d8dde21b245fc4f7263622fc07984f7262a13dc9248afa939715bc2f486170b222d6c411883713cd238e0868a3e917f03cc45f84f7262a2bda45fc4f7078603cc04189cb086e15842b293150956238c45f8ae9036644fc6c486b091c710dc2b28b1d11c635ba4e5c4f701e64c5427b8d930786020c1db88bf15d22bc438c84af0d8a1b1c2768155227e272c11883091b120c8490686b09383270432b4d93a62a2bca6c4c56f0bd21c1c43188250d0e16424e0c2311381361e04893c09af71d6c7274d6f8e324f2436381b3227e031c35683211ad135ae21b85649ad309fc1844d0b886e1aa25ebc60527ed2b06375872e957b107432486a891431b844504ab7883a19243564aad89f23b7a449c6190d51178630989930bc21abc4499188888b00bc00d84449367031405989b293cf15c432a863093c303a415149db8bd24eec35449cb95e64b3c41d8afd15e221947bf49b385464b62222c36906b611124cbc5ed280526563ff8468932715d430985a292cf13cc38c48df83d647122abc3250aae1ccc27088c78d9a447a450c5ed0e051f3e19a86f70e6518e60f58ad08b9f185c820447385624cea0dec6d3061503ce27b80011dbe00ca04fc4130d1d00ce000809f222e00cc06183d106ce11ca019c001013e06a42e781bd07aa0f7412c81f10f9e07bc36c8023010603cc01983c10d5200c42cd82b9061e42fc6b386388f9f445c184830d0da60ae423981588067020c2098285006518e688b802d27de0f44062833e8b9f000404f81a90046020c0de83dd07aa095c12c829713f6173c31c87950186065c1e8912327391e560ac92688c730c2418682b717ae07e22e7c3d7067203cc0ac92850a771b3418743d79d221cca0dec001013e06a41eb84370aca1c642e786c7061e32440de43d78002027c0d483d7162d11ce29d8309061a1b340ca84a887af0004239809f26f249240d483b707ad173e0c6819106190f5e1eb8b1a8a77065c0cd9479061d11ce000847309d33dac18744738002027c0d4911702b200b415c83d106120314a0093ef067d0f5e5938b2529262c620d4c29d04ae4b641ee871907a21b1c016830f025b0c240cb8158813f13dc98d809e8217000c4ca40f38f46042c019409f810600041e383c309ee3a9404f815502ae231c3d1803301e6095412b81d707ae0c24085c2850d5903ce3d180310147026412b409f89ee0f0c0418719053a4cd436286c704aa095c276830901320554190943b018d00ce3d18795018d0006000934d006646bc0008231076e259c5568ab703522af45604033a35e445c000809b0a0a042c11883b7047252745ba949f0066276c4f390c3298248ec4df403393ba342c4e34001821608c404183b70472000427e92490066008c051809f080e0f5c21b8439018e3faca3793e300ea43241918ded1bd237c438e88fc8147015c000409f800200cc88b84fd2492042c1db809f01e63fac86486c5014503ce0008033004613f498c933101264afa04fc0010066) (ReplayFast.packedGroup 6 0x14c0f9548f897633da72ac5751ca92026403880910ca20f438186b30c65520e13f92a4934b000c4d2548188aa1b52a3dc64d229951e61b683e6a8df0064015811ca8db201c3fd91eea663310c9988bfe90a7207c4295449809a05caa23c75b05b20c22506c30f141a0c2a9e9d3d310f1363e3258d8ea8831934373871ea3af0c948eb543d89f24c6aa1dc41d0a0e150a9cdc10d273550ce0ea91e4a84352d453345a58aea1692a0ec507282f1bd48c4531189a24c4426b5129a2521c12a07c10d1535500e326869aa6731b642ba9338a723110c9c854018a563bfa9fbc37d0b4d4f269e493b2a7c712bc25984b715214d6e9ad8702a79f141400d8097070a34da9e4c4b1096a343a9e2cd47097a2aaa9e0c2b7061108263738208a77332cc25c8c9ea7672ae454d84ad1551143e05a850e9137000c44d53a980fe007498c5379a53e0c229b5c02103ca090c063536580fe009c7b7535381ce2e9264cc6df0dc61b8464c5311828a4c429a0c5710c9618ca998c64d264f1b9c89751fba3f60c2c0c8816ea64b0c241a6932184e6036c153531f8c9a1d9298cc30b061a020494f53118a0e231a985c07f01020c3296dc44b1acd4ab694f8031254f053c7b7529f856e0ae4018528f80fe4a3a94ac57b03c9475e186830b01021b348eb5281818a02cc15348c7918e462291dc3250695480e1928df2a3f705bc0b980d9038934de69b83eca3eb0fb406e843ea3cb09cc12451d7864a450c18691c984fe1cc28d7c2b1066a1bdc7f582f0a32b1064398473985621ce419a86f723170c2477386d4a3130c9439951858c9a251a8b8c6d9056e15ec36a516fa9064fa28adc5710caa4c849ba514f836a0d328a6d35923c144f632885f30d3515ce281931a8a1f03040cf9142862f193437391e1218a218c4348861062a0c5c41c874321824034318869d0d36143c2b980d50719449e0a284d6a1a70ac419a830aa18708c4855c2b1066a0c22848c031056e1dd26bdc657063e35ea752d4811d49327636f86e3193941de1248656a08307ac5c6502984ea1aaa564c50b1591404e37d85810da93fbe0f58b969fd71d6c1844ce58d9e1b2c6724f9d8a02025c1c183ee9edf0c3c185827d049139ee0f58b909bd718145d04001a5260002675c2b11e65339610a85e699ab0c4c1864c91875e0eb41d3909096eb1b4418449e7a19a1c024e2c709170522262ba86130b41178611e8258889b0ac41b4c331061106a6860916081e71b6c855403389ea1134029804f08fd008e7ce916c800300cc0008c3d0066000407981a9197100060798001138a3fac4e28001006603cc01191170106279c648924907aa178430b86a91b2a104c1e8802f06d22dd22f0d24907aa0edc2f084130d1e0f4401688888bc31aa42f485e093cf000436b90d100662c5a4e2cf6f000117866218c3b13ce20ec4108cd4880f1b5c15886f10da9000601980f3222e0edc0008c91080e1b6438c8fef03520f6427e85e1088a0f44062841325b21aa414385e910fe195c67289c519d533960f39440938b310c5c48bff1bd630ea43fc9c50491101e000803301e606a462080f3035232440198023222e020c203841307a200bc0168369111221fc21d83d51ed639ea444c0c1064209fc184830d0d8e222243fc68f0492195c43f8b758492195c35882a123ca39ec36685e290ff17a4672440781e606a464880330046445c04183b716ea101c21d83d507a21c6401783690d8e1b0473d832106121d6c43f4e7b818e0924191830896eb03cc0d48c9100661ab435482990bd22dd4672cbff0dc61c0c431882519ab30e466a8b8896eb445c1db865728e609243ad802b005e078c1e880c302b24344360887f8bce21fa0d4cb75268206a25bac29d16e921fe61c8c431cf630ea000c001006621fc6084001806603cc1db800100ae32c465f8cb30a163fbc2f08ce5196d3fbe36c928c8bc3445c2ba86130bc21684209837d07a133ae69c8d611a8a354c2858ce4800333ac21b8033000230427bfc1eb1c2d39ee36f85ed1cf6279a675c03301e633ac6588cbf197a32cc36f850b1efe107464f8605097244a49f44f7f80662c5c608888306da2e8c3038d9086230ac41884f7585720c226c8d36527e933ae0198cb499cf279c2f6916e99cb279c8ca8ac8992303cc43f8c90957b2af49fa4cc986e64fdc55ed3c5105526ce0f58b84806703cc019887f192226cc648802307a200bc1ad8abd0cea092457490d10a0a0f5c363937926ba10ec5d24abd87a200bc55e4c91864a1cd41eb84130cea3dfc1e84ba58a0a45c255ec02301061cd4397833706721b3436080c704924344648830e90ff03cc011808319922e949bc94010f45204e0b282588d7f204c3ed42cd842e179a019c2cd00661b5c35f90d115ed1afe7b78033859a1afc079803310fd272e086846490ff10dc43f8e5715ed21fe21b84fd0aca26cc675403381e60b3435f843710fe272c21b803316f2395c6724033886e0edc36f84fd00661584255809b292d272e5a88e57198921fe5bd8e5719cd1afe16680f30d7e21fa4e2c57b252921fe1db8c69189221fc4e28d9090ff314c36f94390a1612bc9a9880b100a17a443f88190e3e2af42a149c5a926319a35fc6bf01e60b345d28033053a27146be8f751b75271607983b7059a272c04d8cc5138a52da7bac4432971)) (q (ReplayFast.packedGroup 6 0x13fc0a8851b06163dbc45f8337004244eca5480c6807f07a401f934d18a100fe9a681e918b231140f4934d1a2200fc9a69137088e0ac462281e92956311c23d8c5f0a160aaa23dc1e9188a111c158934d226e1b34a5583252312141c6f981a30a8a301497a881a807f00fc281934d226e111c15882b70d9a1b4c62281e92956054477f940109e2141c3ba811508f60aae5da8c5e807f4d3422382ad188a07a401f8c5f0c5245146238c390a16110c1554629a69a31140f49145269a07a4622803f088e317c77f85070dbe1c1427c815105723b9a155c6df0e0a524c43188611072215c860862f0c520aaa223d34d088e44dc4a48c4503d2306418f86570e723ccc0f1824904e634446238c5f0dbe142c382886b103e4b5c2a24c19a69a31140f491af269a07a46229137088e252462386db0896306462f94ab18a9111e89b8949007e31140f4934d18be4514623850b0dbe111c61c51af897a29ba8a2c4af187144de0f494a297f70c948eb873102962fea18bc56f1ac617fc94c84cd062d3b9e435881f0a8a068ca4e4b898e122e220f4cc0303d130066008bff296a299223dc4ab220211ea62bd13f069d314e6038c42926f1a648c647758a0611fc1ed817283d31dd46298ee70ade07a436d89370eea112c60c904118ae43ec3028c269dcf1dd4a6b47718df21b542bfc57f0ee107a63ba8c530ade07a43ba8ee70dbe1c245c64ee7807e1dd462b4a7182a20c2a49bc77518291dee1bd847e8eeb31143bd84af097a12ac3ba48958bfe384c8c24775a54e4d9444a8a6b0db6140c2258e0908f204541b6801114e21be43ba477b8ef6311477389370a161b7c38280230d721c245c949379dce24dc36d844b183630646344ee78ef631142b78ee70dbe1c24866c6df14a652d49498b88932f142c4cb4f0b80461c12773c9371b0f1b6c8684c6d8886008e4318861100a430401184d298ab142c5dac6df14db1c144cbc86110d6430440f916d0a8a0c4c0d18df2888f21d4189830b028a111a43ac6df10e91dee622877b1292265c25e8a6c932f1dec4a48c490ef62524622856f1716260430286071769260678585908ef71dec37e8c550db6112c9c2815118251ce64c08f330896140c36d86fd26ca42ac8d789970e72078c246811508f20d749564c558ef6304c95381511dfe13e41858f6f0a5a14a419880190042361c9ae4c0da676404c956477b8ef61c6c6098151181a3bfa3bdc9370ef6304a622d29303d1306619286f523164a924a4d36512911dee3bd81510a5630362968a0c98171d6c17849978a0646bc2258e09091a1ce249bc1e9007e265c63484af126e38fc8664c07989e110c6b18c0c932f00fc62149378c0e2e620f4c1e929563154a5594d1007e24dc633856f132e300e36390d0932f52ac6368997189a110c2858c03028a4e4440387fb273629da419c2af0dce20ca601d4730616302c18982af0dce4e348b04997a95625344a4c151061e44847b7875b02a20c3c0f1830b06463bfc294913726d524dea558c1e8e6f142c9c891df22c106a628581a90fed00fe9a6803f18a21cdc01f934d126e475c0a281511292300c60286e3283a265a601cee7126d2fee3399468932f12bc2238c4692934d3401f8c38926f00fca514737807e07a6a55934d18b900fe37a9401007e07a439b893723ae46240a285071dce314c6228c030ade110c37182af228924de01f8c148e6f00fc61b41e9a9ae00fea0086f5007e25242578bfb0e6e475c8c48ee7254a01fc0a2814b0a0e14cc0f49369100e21944cb87050e0e1b8c2ff8c0683d319246248937180215bca3486e318961c2438285ff10c621a4a6788390e8607a4a5f869b0d3a03541464737895e1bd460d8c13172e110c86990ab14ce051411894b50e6e1b844318c190e0e44ac2ff8c1c97f712bc1928335172f306c6098bfb0ade110c6b14949807e52ac96a8c1f18ce15bc4a689492802313437a91d723124a940a2814b0a0e14cc9b49469100e31ac4108e4d172d4b56a558325183d302633694070d56498c3544c07981244ac6034f0b90523c2a223d2d526d100fea0086f529a230448eb8325231201fc0a2814b0e62141c2998ee717fe30f449a8933126230d4371856f28d230fc2ff87bb0e0636448678863007e07a422394d49dcf1bd48c48533064a1cc48eb814b029e01fc32b8981056246bca418ee728d2125c12480c71ace00640da8717023a4c940ba4bcf979e52fa866d0cd0e0d1cde402883909a652fc28386490e6d0e3612f838ca9b3035434b82652319535ea558c549ac71b8c6b154d5900a20e442b84d3055a141c184873529a708c43248632a9a352ac62054cf8e02433686693a4a99b1bb430b8712a8d319d489f9361a29e031a1b7c36f26c14f1e9e3884a9d2304347484feb85623fac72752a780564a9a907c083241d365e17a890e9b1f51a46c78d96971707ac5c554cb828a05ba9f5c60327d553160f594c4a993130c70454c58dce1934301871f2987471c9d242ab855618caa60c6b509a540c68188544a3fb47f4a5fc56f0c654e169c28f6ea97b037c0ba54bba7ce50d2a5cc3730c02110c55e54b78ae21ba432594b3840e16eaa57d1510832379aa54c52f078613baa53c413230d528e9a68c16a94317bc8e2549f8dd64d42a4ec16f02e2526e024811ca92f0a0ca1154958b42) (q (ReplayFast.packedGroup 6 0x51cc17d5101850208623bbc2850d1d0c76078926b0eee0c72785c4150735358e06d8d6289db0f1c1f3414d829a13b2773c113029e47ea75cc003188e241a709c6fb18b21b526fdcd230bf62f0a6ccc3592855311e6238eb89aff0bb408086d49ac731a43564d618906122c8824cdb8dfa5022646c5770c8a47dc2d14c5985663162635c0c30735124e2498487890e1b52634c0b101661a3a633c3171891311e6238ee898b30ad40184c558006241a629c28304312a465488a8d097a33b2548c4b7095e2a4220fc6df083d31269e493b3291e3512623c2211d9930f637e8457056a1b52606c50712612f4e6068bd3278930b604d93bc98331bf436982e898274ee425984af194530366978d61095a3662603c051023903e607c80fb0da9300630a93d097ff185437685e297fb14141f64b9385fe0ba25c4c0f702e129e607f84a494e71b642db4a65811e05c22d9c5b30e7925269e987209263384c4a3447b8e521b5221cc32124c90f060a5830c859b023c14d825683632ac425a8d0482b7008c255803f09fe056c0dc89490ad210dc166802302b625241e081b1185a12cc61e41b1807e13fc25581b90ac614842838569086e10744a481b10c0a12cc62341b1807e13fc25581b90ac614842838569086e10740f181b08863193489743c180460f044a48c2d172630f21e0c03f09fe008c255815b0372158c2908569086e143c2838431087225241e08c03007e302c4988c41028a32342218c3109a6201c4108dfb18d50f0601f84ff095606e42b185210a0e15a421b841d12921bbc38885e9188e06c425a8a6514f229d4a628a5283632ff46198c55264e30ba0adc023095606c41e086db05624d9401f84ff275a112c37e8f33022a11e49c2910108f60dec0ad43c18046304453384b5181d0b8e1e090f88363008c255803f09fe0b8c21b90d10ad2158436381b1183229cc506815d07d60f0695f83c1220529ce01f90d10d8e30640d881b70d8210dc3ba8525241e24c40ae90f885c7008c01f8bff05c630046038b89185a12fc5394b898dbe276c25584ff17123642603d17b186530065ff8023182212dc5334317862e12cc25b8a68862f308c25f8a6a85c700fc27f82e3095600fc27f852124ee4d3c19c833727860c5a5ffcc59183d24c61858f6f12620c3a5fdc6f90bbd2e4e25a8a72929300fc27f929086d31294939849e8047361c011415b8b0e052c0ad81e106d225225c4c36d28952af6312908693b718142ff8c2e8fd708c43f549c582a213c24a4c2ab0ad124c601093448fd70edc31b4765816202bc19f447ba6ca30321b8c2ff05d90c5e27f82ab0ac215a429292f8855b10d421e935c83d315bc31841e38c0a181c2ff8bbe80472af437f81e908f6008c15881e2804707a423d831712621a44011803f157a327461e8c49086e395c2838949055a31a44e284430e021d944318861100a4bfc42b90c109a20dc42b6916d04e21faa4e2c6071725252664e8c4908863c2c6344931807e252415c8c6688f707a41668023157a11ec6328c3d193a17fc380886325fe0dcc616447b957a07a437f847b007d0c5e01f84ff1ed624c2166c2b11afd008e01f84ff1ed615bc0f48abd0dfe252418b893103c6314c36f82cd19b6271401f84ff086e008c85d42cd8dbe15bc5c441e3a54e00fc9cf81b909fe195ca39831f0eb6052c1a68299054209240fa80190042078c9b5811d086a05d472b84110832105416683e6926300fc9cf81b9064a2e5c184834d0d820a645fd802104910c5e0f489490ade00fc0dc8abd182635fc18b8c0713b61b7c2218d6318010c5e2b78c35187e24c45ff831718a535fe953803f0372195c18f834d04e609249928c1b803204749574c13807e31140f44b978b6e00fa4edcc4b189e17fc9258d7f06263a220f4cc1103d20ac455e803f18162e5a011c44310c6008c3fc850723de0004a3c41e983d22af46088c191842304c36f942092671b7c431887913b61c020f4cabd126646bc0f48b969267306c40d9365007e24cc77351af807e44ee19a9276a26f0cd48954ee78a421bd43144c1ba26e30447738c1aa26f2af40a881e906160c4c60e8c1b0bfe492c6104d7f8c9a4d649f44abd98062af2633c1b909fe0544a4e4c4d85ea1c4a622c32524ed302e28b8efe957b44dc55e8c66979f04349fd4abd983e2524622803f0ade31046058437179e110c6188abd18d52f3e6c18c8d1a0635fc32b83730c9a18041188bce981700fc4a481b9254e13fc72b85690a0e122c246949d18160514626844309a6201c3fd91ef06e634bc4198c889817195c18f8c0a991b360c6bf8c8d0c9a44ec20e8d031bf618048a2c825286944ee72b85072882340c43c88251bf50dbe1b791eea26f00fc83bc4ff24913b9e6098c1d2972303a6f9c10d1f4d31669aa803e98ab30bc3268c32988f4cc461f4c45807e148493b83250f9e307c27f84c52796158c0db8960859b00fc21b84ff0372159428790d10d8244d404b809121fa0e24310802f20ee0b32287c14b0a1d306601f8151183200847b74c1989fe054498a830b061e44ec28c851d26892af61b9860115792ed69b2803f02a23dbc89d8021018e0f0c28c8ee290370ce40a5830a8eeb0cdc33a87308e73149439a462989fe4bf4397447b8372480a223c33723920c22155c4390862031a0f4c03f26ca) (ReplayFast.packedGroup 6 0x18644499507aa0e1aaa9add46b13fe1aaa2f9c5710c9617cc9ad551983260634463523b864a52bc6f3923b22a152061838eef231548eea40923aaa2f0a1c7ec44e386ce138c1e8551585c2085aa89c6771431395672a8ac0aa2314041c08478aa1f4f8ca878479153d336e66d8030a92b19b430994950d5151e620c9478aa1f12cc2258a9e9dc70f2c771550d8dea14d4399550b8832104495a52fd83324bf22efc6f30cee177aa84c4f709d524364868ec6835b14fc0d655079582498c8a849478a16251aa82c4f309fe05628cfc503233d38262258e0908f2014488a550397ae12cc4f344fba75a13ec260805108f1540632686328e57090418683090da2040c3958644a9ff15f49985289886e4a22a7ec665256953ee040827f291d53e62dc8aca841f09b410754c18aaa1a2420c87329007142c860880329821c7aa7bc32f0e65369e5f18da717ce2fdc2f58beea6af4d5c34f4be3a9ee53e45f285f317c530160f58c04a9f317b42ff8beca9ef17ec303860d1b39369ea7b8da70bee367aa7bc5f10c0636c2a7ac6091b4d4f369e680c6a9e70a1434554f1a4ca045aa77cec3027e39fa16fc21d04320b7c8bb54ed8056045aa75c0f9022d4a4627d9290a9d3076c2e48218a9cf132c0ac54e580a2045a959c59f2565538e37f86249ee309b43aa428d80f201dc7b841cd839a0a32a70c13b1ea9537e03c825f231d1f463e88752a59301142d081f896b72ce4596850b16552c1e5838ad9040e2d6a4cbc5750c2a168a13dc1db04f6085a080c997043a0404060813883fb4b241c88009001e07f2a6ac44b0945484613c9211094d1afe2d683950d7e1972167c05900b60b3aa5dc3cb258151ae141821ca71b0a1c34f52338dc248ca215c3f308554ace02981faa55b130c388521da71a1c8a907c6d30d9a128a8eec64d228a4e928e3c57d0bbd46960c583f72565467e2288478a29b4b64334863e8f7b115c2524799861a0d340c6948e8b7323748e38f12871b193436f857123c24314498886310d2062c41c88350e8616e402e838c84671ef411941d183a21e64119507f81aa0fdc8c74fd98ade20a441e94d50b213ede3268f9ba55a0d34143914c8c6351ac3184eb180a6483a536c061263203f40184a338b6a16bc83f4a17904a1fe42cb82bf08cd278e601830a93a3091411c803e939b063403f80e7234926ae06a921c932f45dc10d4901810201f4129890092d7020413d80c692370fec1ab838e8ec7246c3b1884492c318f47cd49218aee190247ac6670d5522de3338640913b108ca5d46dd8afa4b920dec1510379004600889728b670edc31f448b84920c22100c649083d02ee2da919e8023004437789aa80231be4001899d01761bbc37e86f50d96000c08589af00221b7400f8013040211fc23c84ab09161c1408b8eff132e2642100c0030a062332008c36d00060e0400889988177080408580bb0b664d3c28386f50dfa1bbc36e889d116e12bc53648b1895e47722d9c10b017608049a785070dba018402f801f002612f408e87051242480a05dc0bf0dea02ec100934f0a6e1bf437786cd021602b4030805f139a3ac4458810d0962480c7e4896114e206fa100c6f50df21bf437786dd0916080450b896b055e042c51989cd00ca018c00f8013116204742d989e31dfe23d22d9c10d0a164e6c2218fb71fb216cc3fb488d8a1631b2100c6dd0956042c38286ef0dea1bf4100888d29be218c3fc899713a24e6c45b54df80062642446c48b1dfd080600f8013023e02ec05681bf111a0bec1005357a6ae1c0aa6ec13b1d65536e15892e6a9af209441c91c529ab52fc0f3823104a953463338f8ca98b0a7435554578da20bc25ffc57500ca018c5ff48278ada21e443d887d104a209c3a1945687fb4b941208b74871b194437093dd0ae218cc89e914d07fa16ec0e780d5071905a63728168a0eb099483a54a38dde528a5fec09b17f9271627c89c48f37067c3cd4f85819a3e1274cc0591d3139563768e54a32f01dc8cb54b985360a5406354a98dd61cbc1428de6a9471314388549d904a165a341c6f30d061cc2a4ad4070cda44ac30992630d553026604912aa927149c2b2548f81ce474aa41c73104fe111c186810302b14bee33992faa9030d24a3cc27926e10cbe197832d018d51b60dd834c9b27364c35451618a164582a25c657063e092c1a652a1811e4a82a1ac0c101861a2aa10c07d01060fb2a0ec07f010613c29d4c135094a3c2c2514cdb98b2336a934c07f010202d405b9269275150262bc837f0b414ffe2eb86d4a7f706e495753e98886119a9e9c6fb0bc53b9e94f85031dce00c29e4c57b03de168a9e2c17502e203dc9a553b98062053c98c539188aa0daa9c2c6fd29014daea369438a6d319ac95f86aca6cb19ac32053558bf6329a831cea720c6399a99dc37f089e11fa998c6650c814c9e37c9408a64b01fc040830ea41f020c90753158a6e1d2497ec19f06154be662c92d4a5eb02ac05b82a297e318442fc8bf0a5ab114c9ff52c3a3d213ba94cc0c525314afe13982790c814ab618990c4991b15dc2d18c8d254f014c2d0519d8182467294cc0b3054549ae36881d7292925261578948a4cb00ac961524b863e0bea907c35b0061480e7478e728cbf197c3e387c4a3bf04ac0028754a3930a7412d4e8f9d1e46be09d8eaea2f7)))) (q (q (ReplayFast.packedGroup 6 0x26264c4909d073e42c24c4c39d07464282492c48909361c42421c84312163cb248ec91d25d235840f9491d87120d6c87c88970a6d246600a80292466130c1c4446b8dae087c23582de9217488435848438d62488442148cb87564292421c0110d5219a46ca86b1003a4dc4332880f102a3c9c75583ab1e2e492406984710a9a0f6410f8f251da20fcc27b853712ae06740cc8f0d1d16216474d421fa70e4ba4421821f1187006455148438dae1bc4389821913da006492b401191f6203c00881250a0e042c0328061000626bc28584a908a62642407d2eb0e8e199ca838ac10d52141c2a981248d7f112c649416d816e02ac03e80810552095a00ec01d0d7e01f403f884302da203a421c6bf004a0054421480f91964ebc461401d901e0072475c50107025082421c877022d1afe00e86bf101f203c4d386111249203e00e860d0c16242a35fc0b501564e9c0e281bf275e4c9401f86d12a45073606a81cc803b00744c4801d11f21afc43b808126160d149ed46bf803a25320c0c0b9016a020c03f92c2803b06040148025002a009ca1586ed0bd21c4c00e83bb05e90076014801d0156009400a802700fe17a49e890e910a24c6426183430682047443b93b111aa07cc45e8e61044e39922eec6ed0e21163636686d10bb914ee92f86428a2b4a5c358426b8b623cba0c0c3bb0bd2060405c80b7016a007405593cd04d5060628a91d5010201fc2f4853b26160c94187834103021b343898a1a8a772624a9885e9189914568ea930b2762145419285e91b2e253228ac515261602dc05a808100fe17a419f830f03021b3450d8713068621dc4754515816e009c2f4821704d7020403f8515061d060605b8181246602e43478027043e523c2d8826a8a2b1b344dc44cf9e9a16347ac4181a3aa0602188c08100fe0cd4188418183020eee040807f24cd060629d89190bd254c40c0826b0b62286c26783bb0e21133e05b80b9010201fc267426b816e02e4040807f04d6133e347950f2a4509ae05b8027043e020c769807f0102545476e85ad141e543c3234181816e009c10f808301021c6c0c084cf1d923b4ca8a8edd07f60d5c2d6826b0cc6280c507884324de1f5c50a86010721133e2f485b114364bac1ddc5b11406020c01480150102130c4d08389074218047708f191e46099c1fd83570c5a1afa0c0c1810b62280c4d086091239060605b8027043e02d4012818102723a020c0c0b7004e087c38d818127663b620c0c07f1d2a06040418ed306ae0fec2678515101e1f9c1dd55318d9a4c92a91c08301021912a8acec90c5a3b7229dc08100fe14ec040807f2a1e4c2c05b80270bd2178ca8a9324aa1f1b4418753ed8fae0e427bcc0b9016a528c29b49198bd23de448c53b38e5a4c2a7bcc6f9016e009c99286d105623de248cd3ed123217c42f7890a923302dc00a802727662462a47cf2f0b5e3b429f6c91d016e005401393b384323b4411181f91d7d10962808381084a37929b0cb231c9a2b424f3c9e727e94cc61268277061e065c0634e0787de0fac1b683b71c0d4a3e945823d26f14a2e01881572631491e1e1851909d548ce040808324a5479e1c391e6a08315ec0f78de49eff0c1c36a4e2da712049c3204e0f8826491a6ffc3c50c7d33b636c86d70c4931465b681eb15c92f368208c50978f07ac5714a6b808248ac12b41b78dae29ac09e8141036e383c6ff8dc505fe0bec16d9221069906de3ab81b6954f1b6436d8d3d03d62f1a0dbca6b036e12dc25f84bd0282042436b86db1b9e0bfc5e68aa719d935360a89472979b29ac0db84b7097e1b6c59441b782821b5c36d8e2d1892042436c86d70db62a9c0db82ff08c2383c6e78bcd1a9a43cc7bf4e2d821a54d20dbc6d7154e0bfc7168e0f1b9e06dc0384aa783724fec0208dc494d729ac36b86db149e04249d986d7151229dc0dc92f0954b014c0fc8aa3805e0e22535d28f2a4612ac36d953727da54c45518aa714d62a045208aa5153e12e45464f9ba9724d82552c6c30db64a2c0dc8aab1f6e3e6c552864925c92a8e25586db0e2e2a8c1b68a8d09720ea4a87843707de01046ec4aa38db629640f5933124662a8a998c4ab251e1b6c3618a8d09722a7c9458aab0dbe3644535933115494fb6259845d08c254dc947952327da523a998c241266154de36c86db154212cc549548f895654c436d8a9125162a729f6c6df142e4fb29c9c2bf24654a2e38b927722264a2c9c982852a6e523aaa2c1b90ac5550e1208656aa830984106553f8126096a9b2c6c326c954f63639324aa7714cc94251399a0e44e467755398186102c87e55378d821b140c9818f094534fe69f84bd154554d636b86db168d2ad625784b7156954ce0868b46a51f042438b86db251d54c636086c500c20194252552f8e2e54ae04183eaaa4b51e43545523aa465494a9584b3096e295aa95d5252a461b5c0868a62aa4b548ca9286070c1254aaa96c10d158554ae36b940eaa5319c4a4755278ce21aaaa92d5230db21b5ca9284b509662afaa92d5230db21b5ca92810d157d5496a9184b70db22a4a947d28f11a9548e36c86d70db6548ca928d4d0c2233baa92c6d70db6181c3048cf6aa471b6436b86db17922f343028bb2aa4315b43708708aa3f1bec17854c3a98622a2a8ec57d0c8152ce37494b2aa0f199ca8386a8aa37) (q (ReplayFast.packedGroup 6 0x22b48cb8ec8801704ac7af87571e9612747a3817b09123c2c2d580a707f23d9c3b08f65025e002c1618f5510a20bea107c2c50efa083a097c223044a3d349158f5282571d5c7a58415093a3d1c0bd8f0b0b56017c03780e302563d9c3b08ed31eca3d5c00e82c5018e04bc13f876b1ea21e2c493412b8eae3d2c7a3817b214a04aa8dfc4891ec1435606990d4a2c70e7492d5117a19210fa884c6a5087d435e06890d59e961d5c725406f80de392a85dd21f1c950ef620184051eb612247b1435587e60d541de48738506105c344421180320862098d1cd1ebd002e928812e800f0a143b084170052031a002c18700b20b14002875923961e1c0058210800b001400381308ed308443b4941e8fb743a472543d382f605f47a382e51ead0e561fb8872825709bc07183951eb6102409583d30b56065e03490d48257017c3c28789237e4424097812b058a4d0c7ab91ab032e4d147a6933d1ea10f4ea1791ab1e990e5613785b50fb64dec1ca83d31eb91f6e3ec87db22121e2c095800b0419429607190e9008a3d341108f248ecf1fc43f6876723bd427e2e69333073540ae02f80e1018d406e0be82630ea93fc61ae933e9e1f03541ce805d07e601ec3f8875908563de434c8f648fd33cc43f44c9382f63c3a3f4c0d303460d5c02e83f300f6017c9108f531ef23fc43f487f10eb205f40bf817b02f23d5c7b18f471e92406c6499027891a3d8280dc07f07e61a4434b8f6724c24cdc31383bf099618d495789569fe31f5c48d4f7984ba097c13082651ea23d3ca748f669e630e74797d42d1eb107760ed81dd0611019e0e98f4d0936019a5c6cf4d1ea6094c5c6449b9bc6077c0ee848f03b6079c05980df01c603847a9825309352e361138b8e89373d847af8f4b0a8200bc6f1839b093617342b38f65044e2e32792d2211ea53c8e06a8699085d3c6616c8f54915b01e44564f0f891a3d1a786c2211e9a3b968e78e4a9dc303440bf8eb69da7067c205805f01c64d14142872d24c2020c00e8f650d42497a1e9c3d31eb13b2e1828f5108921e343e3865d0c4e18b47ae84e7222d3ade34a82251d6e01e403b8ec99ea20c147a44eb784c2016c8c64ea39e8e12747b14e9f8fe226aa148ce9f0d2e035413282909d3f0e941fa87a50fea26aa034c01b00d13a7600e86930d2a3d7c7a9827710810e562da835308060e522e2d41f240a4d222dfc5c50b7d3a6e04781749d2b3c741ce8f3498933124548ca91153f4f8c25f84b9153d3a365208a45095e293a745c8030fed123e24784850da9126e24a849b22ed325685d8c9480ab0fbc02a85050235396651c810d15d9053627c814c9ac314141f34c9387ea15041d1842e976f006c1cd4b418a4a4a120b3c16715292a8e2648e2e952b012408f4a8f8fce0ef2546c051023d285636b94b0901f1b5c36d880e941f2ecc2578bb694071b5c84f49b98dae0bfc6fb49a1832e041a4cfc2ff2625153e14e854f121b1b5c81548878dae216617b8e32901f10dc264454f853e487a054c6ed0cca471a006c0a91d3200341c7446b861e065c184421f949204345a04011801e1b5c2a7871909ee1bbc00886ab110e1c44241848d12ae11ac10f8c4c8023087c407800f0dae153c37787110e32123424187130816004435284f707aa3de429b94fd0c7e498c0608859121926467f89027203524961118ea2843f203c00786d70dde1c64389840b002224943558341043e0f5431f86d125f9249636b854f0e321a9427b892493131b4431d830e924b435c4ab834c923b079c28844d18886458c26849198afa3592486c6d105e20bd2485c5370302031a443c7110e2619ac332848310b31b5c16f454d9cca39dc1128e62874f24342a683a70a9a3ada422c6ef25591536486822704463b2a1d3c2251d69003e42883a7001d087e985913e801f003c28384c3043e203c2a6876da9562ce22a6c54d0eda210ea558b2c8edb1aa433286490eda1f76a558a3e8edb1db438f86e50dce32145088ca68edb21e43fc94ab27362caa2a6d4ab1651087e10f913088d7515c203421f843e0e9e2a69248843f004435486691b2a1ac448c937106da12ac00786650c92141c40788ab0dde47444ab819d0986087c1d3876d0fba1c7c2358c9f25da308a3eeccaf25da30ca3b6c76d1a461ba46458a11195d1db637286e7289e3212235c8790ff225721d3ca95151a2a7454786e50e3e267c8f7400f8d62221c95186a90cca24944218859033e211423583a51e1e1ac46ca83a7110e066474e84c3043e3b542d8826d058a507c3b5876d0f161f7449382111dca003c31e839507f63cc242cc6a90cca2494421884508d60e9435883a7110e19a46ca880f0c4e130c10f8ed50b62528c29b84cb26fe0f2c7984845908a24944218859074a3a3242cce93108b1ac44928843091a0e9a235c0110d5219a46ca86b1124a210c1d3888712324dc4759880f0dae11ac78a9261033e0a7c15080db0eca130c72c82c3123a01443b18e7688d71aa433289251086221c35883a71b2a21141628edb08d63c1a422cf070d621aa4332892510860e9c00886691b2a221c48c93711e723acc0bd80d307ea017440786d708d63b6c13688591d3e066426180c70f46036c72c891d00ea01443ac8e770ece2112443c9251086242c44343a7902a0384874804713120e9c1d083a52131) (ReplayFast.packedGroup 6 0x3d6c02e80051eca032407080e31ea63d7c12f822707ea24da035c00b1ece01c405291cf1e9a01ac7a7849b18a501ae0028f6500163d9c0358f5300e2038c7af8699239e3d3411380a70fe61cfc86b82610525029e05280051eca002c7b3806b1ea601c40718f5f0d32435c20b80a7073502960028f6500163d9c0358f5300e2038c7af869921ae007402f84cf0b5617647a78261044a02943d087a50f0e1fd410681c903963d340228031014f0d641b08f591eba0eac21540a580163d9c0358f53000a3d942ec8f4f044a098403880e31ebe1a6486b828e80e3002c7b3806b1ea6105c0028f65003a1d5c7a5805f00de031c12e828304fe0a147a78f511eae08940e780710b5608343c387a10f3d01c63ab8f4b00163d9c1428f5702fa09fc7a8807900d63d4c0028f6505063d3c112805b04ba435c0cb8f5f0d32216c3d0879d0f0e1d548c883f7058a3a8a005c0051eca002c2d585af0b5a3d3c7ad80711e9a4e04058806880e300147b2800b0b5a3d6c2d78f4f0b5601c4058849b043101c60028f65001616ac2d68f5b0b5e3d3c034d0e926662eda033c2650eb1002e098800b1eb60014148400b8016103c20480b300e20fa2005c0051eca007402f84cf0016019c7a98225044e3d3c7a6804503a600c41ac83652591019e00580051eca007403780e1242a04bc7a7400b800a3d9400e806f00163d3c0338f5301c24852033c00b1e9e019c3ab8f4b09c63d5c0be91cd1ebe0fe40028f650d2a0a1c3248f5f0d5e248c48f94d8801700147b2801d041e1d5c7a5800b1ec605fc0348f57014a3d4c86b86950422216a052c00b1ec601a47ab871d0eae3d2c0bf8405000a3d9400e820f00be01bc07092171ea2112445687890f1a435440887c71ebe1984348843f0a72144a034c405000a3d9400e87571e9601bc7708f5304ee40aa005c0051eca007410787571e9601bc00580a502fa05e47ab8f491d3a3b2a005c0051eca007410787571e96029c7a990d70d2a084442d80691eae3d1c75b83bd00163d82108c05b000a3d9400e805f099e1e843ce8787258e0834a178f5d03923d341b080450061029e0028f65003a083c02f806f01c2485c8158f5104ee11247ab87890f82029c16285db1e8d029e22488670f1101a63ab8f4b099e216c3b58f56801b09841fa83a50b623c8c3f887d70f0e4952002c0051ece00347ad876100364472006c0051ece48847a98f79239a3d7c86a87571e960e3c7a3817b00b20fd41088f61001a5384a1691cf1eb23d341ce80a70eb21f5c3ed8c691e9e088403440a780f224247a882211e9e17249c4400d8eae3d2c1c78f47239a3d7c86a92211ea63de41fa817b014e3cc400640a7a4423d4c7bc838f1e8e47347af83f50eae3d2c0bd90d500123cc4053421187ea05ec09f83a3042200240064005a4423d4c0028f5b239a3d7c5c68f4f1e1a1fa2108c13f0746324a002d1cd1ebe0fe49108f531ef243541c78f471eaa08447a78e9f00f201ec03b8f511eba3d2450085ab000a0c147ab4e9f871e3d1c74f8f63001646fa74fd1cd1ebe43541fc838f1e8e01649108f531ef21d5c7a5817b0d2e50c2108cde30b9a427c4f6821106ca4e1410d438f871e04c274cc41304f240aa1c7cf25099e01bc6f1838f1eb63d5490f8139223a02cc24c82d70036172a1c7c38f1e5d1f663ab8f4b0a7e15048138f62871f0d4c1ce83f51eaa1d5c7a584cf00de04e48c982c31eae0e3c3ec87c12571324e0bd80a698d30fd41ce9240971b0fd4910942d0fb63d4c7ac87d7073a3a7a3f4cf5b0fd23d3c77285b51e9a50bc3c387a120e91fa683a87a10fae1f6e1fa921f285a44740588f5900320e741a982190b560e423c5c7571e960fd420984191eba3d8c3f48f310a7e3c8c7b2477d816642ea3b5d1931ea91d9e500928706ca18fa393c5770b4d1a4e1ac87608bb7133c0378139093a0b0c9058f628ba705fc9bb412b81d204aa148cf6524420a447a944e385023c6410b41038206041421744cf9c96005c88e400b8eae002c09f8f4a860701bc11283031ea510be2e985db0da90e562e893fe860740ac7254211805e00641cd80b30fb501ae20b806f04f240ac00a806a80d3435402d87571e9616ac2d88f650e1e50b43118f590d2201a41ce8f6312120e52095c27923a501a63ab8f4b0fd23d74208808300de01a47a980e1242a1a8c7a785b51ecd01a62d58069239e3d341108f4f243e4474058821080d31d5c7a58c9300d23de414386910b561d5c7a587e91eba0fd486a805d00be378c0f3830302563d442178f670b6a4e247a7442f8162104431e8c6909c61c9c0f0825b04910c0e208808307ea435402e806f018e0c0c7a785b51ece09fca6f8f50860701bc4b582831ea23d9c03c94d8825701e48c640a79d320e3a034d1cf1e99002e005836106b20fa4034800b882a1d5c7a58f0b091212747b08f4700163d3c2ec85cd1ece3d9400e820f014e04ac7af40a787f2029a107c06f04ba0994107412b9eca007402f806f01c646048d5896b242a16942678b8c814f05ec02c90d50a821a4c1d78767085d002e20a849d1e8e125478585ab1bc604ac7af800b21aa029c7b285c70b963d9c1379197000a3d241818f56814f002c0958f5f082a1d5c7a5806f003a04bc053825d04c2083e8158f52814f3c2c2d5849d1e8e05ec1078f5721aa))) (q (ReplayFast.packedGroup 6 0x3f615a80fc8d7f1b6c35f50ad832649e24d5c3f91355056e2c4815a8047162401143fb87f642b276cc0e91db142961fa9162a0eb093499048738bb221ca054c61701511dee280877aa06313cc92345df8afa177a813c29d04a92586209896092d7018c4b548bf805222fa809c4f5260d3de637a953a851b01d414644fb889613ea7b3c07d2a5d3d9619b94829ec7104498a4d7f856a35fa7b0c36128a10c760c1831c9ebf04f48d748bf802a49a2276c4f709d914c629888be9abb0acc8094bfb8c0a3572217c40f1402121421785cb17f53a56027916482c7013c0188117269607ec1bf919e801b066407b816300191d7e273910286a30d4474a83a3073e3c6a1a8c75f06a13d76140821c9eb7258c12d46cba4f61c1a272c287083a1a7a183c6d30d964624272911e81470c1c051929e9eb31864508466d8cda286249dc50b12753d5e14e89632391353e3768d4f287e5184728c2831ca13d5677784a48a934b8c976841d0a913d4e9a686209ea308540f24f4f8ca2209c84d4f4d89fe4b7c26a4f4b8c6a0c2a7a4d3590e053d1e27f91469e7b106434544d388864564269810929953cc62ba8de49e5f13fcaa24f25a71a0d3a791c56d29653c6620681969ad713f46b54f0f840e4172786c09305c53b9630a8a109dc307642cd92bc801f003c6c94db79dc236c432a8db69dc319343288dac9b7736d46de864b1b753b6620691089da7088406691a09d971be4252414d8a5a0532764c64d228a4fd275bc6450c7e09fc3464ea3a78e1a6a74fd5250d613a7628084789d3311d442e41c581ca0712742c4a501ea0da2725c21d05020c22708c5f7296d378e12381e49a7f18642d14c93981e049e17982b1063e049a004c2eb05da0a040044c6983ce37e2604c32510cf219c8c44b8d8a5646223e8c78f04550de62298f8a810f00e41bc87d1010d1ace2b586b32776190255ac2250d9e52ea4b1c1f523fe07e2492d2390c89248e4b186db124a0a140cf872d124605c40ba80f700fe2ad43a48c0707d92ad636c86db055621741f7496392461c6249bc6010bfe34ba392c725225a4f62492c92302ea248c85b8718835705ec0d5492389f213fc4ab42118aee08943938f3703aa012c1278210923f0cbca8692fa92131724a3548ad8de61494340c6810e5d219e1a5834928f21cc242ec05129320e2242dc3ef09ee0f441f448118c9a52fa3f9c66714311fa637987328fb7013c02581728fb303eca6347d3a45a1ddc18447c181ee05623d2cbc30c0e346a3cfc66725491e7628590308f1b19141ed82588f1714740a64789879649ba3c1c61718111df62c282248ed717fc86241498072032c8d181488eab090412c473faa0a1c62330c8250f524fe42c842238cc2088c7508ec50a7e3b02111c92504463b6429f8ed48cc33ce4759853f1e85176e19294ae8baf199c39840fda8e6195c18f80fd27120bc2289c6650db9138e14e86b0899f19ac92c44658d6a119224dc32b24ed121e3ad951e889300b400d8116885704345a243d3956a34fa1dec08308224dba1c9cf031d0a04f4733439198a619021c7c29d06910d9e79e8f410e3a3c421a8ce951e51049e36b86f1142245a470882eb0692049c243406f80c601ba181c0e921dd0b864b18ea68527112ca88429184f62fea147c36d076e2ff212ec2410c8908961e586448423027405880dd22620922107c0dd013907f636886c905d1065e1429372826343448e1406781a2019a097c0d324f9029e2aa868d08261912052c07d012e4ee2038c3c5256901be0e98ff080d714fc289400d89ba0562005c25f051d00160028e4a801345dc10c400580e216ac0048005014a3d4a002c131001201c42d5806b1eb6002c7b380051eca007402f806f07ea0e9434c812f0506031c209878b1eba1fc41ab93ec801301c42d5806b1eb6002c7b380051eca00743ab8f4b00be133c6f180b101c2038c7a98f5f07ea0e940068f4f0bae00241138f4d1eaa011472881d305aa0f4c01883951fe20d441b38f5907223d743eb8f0e801301c40028f6501c23d4c0718f5f00d63d6c1d283f50b5600247a387d9014d00260028f6501c23d4c0718f5f00d63d6c1d283f500e216ac00480a79e461fc43eb8392801301c40058f67001a3d3c2e880e31ebe03847a980c90b5601ac7ad80051eca1d5c7a58de30a7214fc7b1800904be098c7a88f5704f6255c17092d4801305ec1d283f500ba029c3e9875500120e42053c6990f3a0a4a006c06b1eb600147b280e31ebe0e941fa80e11ea6032405980b100e216ac00e87571e960c0c1308197001901c60358f5b000a3d9400e87571e9601c47a785b1014e02c405980c901c2038c1818f531ebe003413083f5074a065e3ec921303f9029e0358f5b000a3d940388f4f0b62002c7b3801d0eae3d2c02f806f014e04bc7a9812b04f23a647af80c71eba0fd41d2841906ae3d8c1c890e310b904be7a780051eca007402f806f025e1df4063412f800a3d94112806b1eb616c40058f670eae3d2c13f82851ea23d5c224878310b5029e0358f5b000a3d940388f4f0b6202947a98699026102960358f5b00163d9c0028f65003a1d5c7a5805f00de04ac13c8e991ebe031c7ae90d507ea0e9420c83571ec60e4429f90e480e3002c7b387571e960a0ca35938918a64e041e98f5100323d34874807900d6) (q (ReplayFast.packedGroup 6 0x4c3a485c003121549de0019412a4c7000ca9c5261800653da927c003292948e6001951aa44f000ca945225800653ea90bc00326f1483600194b8865f000c19749cd800627328fac00325f51e660018798a3d3000c9dc4ee780063b9a8ccc00325f110e600184388557000c15542ad80060ab262cc00318b145ae001946898af000c62b513f80064a7a893c0032631424600190909bd3000c6f450fd8006485a870c003268941be001935c8f47000c3d14f9780064b1279ec00324493c3e00192609e1b000c9134f05800644fa778c00321f9031e00180c68063000c0184451800611421adc0030dea1dd47bc90d12802141436386c3264a206c063843b01222e941f5835b07a20e242eb88b7060a49ea775c83129653ae641c88308c53327c3148e8fa9562c52466c0030dd6148426288cc96bf05448694629962a18a4a008ca5195a25cc6518ca108862d7c6074629800649dc19c83370a42444c65290d12a7a0aaca0884130cfa30b40ad433d80061bdc399833d0c5135961e584f723ea44c262ac00301364bc44418bfd139a05ca5ffc1eb0be23baa5ddc003274e10dc29387a30d5a199c78692fa96eb000c3a386670d821b0c2a785d70e5e22dc8a686ad033e09f490649af81362ff40b983b7224d2696a7e8620933b027400d91029333026c12c498d8e86545c34e4973995617fc65649078546036c0b848f591ea241c35449558c4223d248cc6070bda2eea483c0030dee5094931872e91a303fc8c948cda432444a463c0032976055c7c583cb060a249432192610876023444b489b84822dd412e487b870e505423f41bd837a27121c9c393060a52ea39fc41923d10e4e1e582250c8615f492741259f161b3c27b83cb044a0c1427741218b321b52085c003247102fe1c18478817b19dc36e40ad866e19fc3984065a3121b04463815702aa1cfa031c6f500c3048477c916a80bf19dca0240218006427c120825d0c861b44235812a8027039487040038006004c483401f906621ea009c89b017e0e4c262934f2796000c0098973003e3bc408e94a325720194030944d00421b5c05e80ad00c6017c4c6899d021a452c6b292f71e7a49b41a085b70e55017e02f8393017e4f2c2d5810a80bf226c00989730726007c778811d017e1314030805f259246644688e8e8217000c4b9839305e6511205fc3930042017c00f8013017e000c62a889b1de226644c6811d03d6043473040bf87260494283810b004225cc05f80bd00c601845ff88cd20de18647cb80031d72269462a899d1e0a0d146f382e7135e1a344aa89191e1d3e5e1c981250a0e1c3c9a748cd87260494283802128fa168a010c0030042141446649a3a73228821c9c39302164d0c99b8973003e004c17d811d134606e47cb439391364d0c99b806100be007c009853909920bec08e8392a687361c7cb53378dfa4cda99fc5071e5d4cde4b9806300c20ac418f82f09e0b017c782533384423722782cea71e0a14fc7805321a63607d2104c2070bee082297bc06300be4bdc73182211cc94c566fa8718a60f04ec6e040218026008495b8718a5ef017c73052df850e4d5a964c06323323ed2963c32b05e13a0627a92f69cff3a041108e7ea587026c12d447588ea301a4d1c06100be418c44d491980ca018c32486510c9a267448c89a29d73018c02f8eb8a577192c34d52b98a424d3a956c88b0d9e3e2a2c7c56d0bd6163a532c1b514c949f6123830ea4f70144a244c099ed6425a5f3c325261630222f7c5ef17ce367c3048d2097cf17f42f88d188bdf2f045f385ef17dd163636886cd0da6178ca4b858ca4f317a427187cca4d34e2472752678cee3952327d35b040e3b6a210c64f08421a6a92dc1d3043545c636c91712825074e2bd81d30b45496619e950ca4af1bd43ba92a50d521aac3978339244d247e48f832f2549495619a85d68f6f01fc3db47e381be0d3a3e6c7cd03c61f8c68b861117c91f363e68d2b29ea2fda3e6c7cd0fc6180c5e050b1a8c20e22465c3a11195428685090a9073a42c22e9c53f0ba54946228847e99b74e1466d52478c962fd2920c4af179548a602281f8a4331ccc2b18f190ac1229e4538a8d0b4d485619a90ab29a61cc2232c7f908c917ce37085f2a427097420992e4a40b012c0fc491d850e24728efc43d0d5908d60e78267046947562c2823f0c81427e120825680d3427c2e6802f00d202c410c51d3a14a4aec94d4e9781023a5a2e9c3f301a6174c914443f815e030c21f45938ada07ac2c951cba26250ec7c550f7864a0c22877d0ef21ed3fee02c805b1ff5471e1a68ae8a37f114c2514a33a11628cc82d442b885629326ddc19b031e0d2c8ce491b9b6e36ea1fdc3fb2432246a8dcc4fd086e1ac41f580db010946be1208920810b0fac04283e68b2717c42c951a9aa221b3c6f241e5847e16140f251a38dca142c391489d8c0222720a1c4bb0285467e95f9132a32f12c42568a3ea31b3e148d491b4a2ef12bc8ac51658cee4ad28b1cc590062161479951478dc217ec3815145966217ec56950e3819e438a8a1c39f1cd944b609f8e5aa213517c5a44deb826a041a5d4cba90c0e18446524ba99bd62ea2877cf0b28994396029859f237123a622588e8a1c70fcc42f50d7aa66293a86ad0c126e942ee17f800885a314cc16850b7a616450a78cc0e71e31) (ReplayFast.packedGroup 6 0x132490f82e301820ca4158947325fa1edc1a686a506cd0b8e00e85e91e0a549c063416f99162ea400e85e909c63e446ca86b10d520a8433780c7242a13f40d9856503321474171816f133a46e27a3c01d0bd24cc43328f050d55121e7a38486a433395c000929d227148562f48c8b17523e44271913d0bd2322c5d484e305620c7c5388af3240b18143038b86a34b02bc0598536a27b0ac418f803f090d44e6158831f090f51cc32b8635090d404e36d84511c253ede332857d25ca2ba27c8c6650d5135961988d649e970ccc1854d658666031a5e4c255240a095a3d2cbc90f49349626484a0979318445e44be98a9e46725e4c60517d1283e37f8bc92272181c5074bc98c2218142598bc89a1b1b7c285912899cf1b3c24c93d299a70edc8094caba7e2106450c495b85620c7c4ad947299171bfc3e64c558a424852534cf4b05e1215e10a93d28ee310647cd46b798b2336a2c5cc2d19a6220a1e0c7cd078115a622a877087830f0442b86b70b1630bc5348aeb007e008c255856894d3040c35b93430782215c5348d8715d52a4618992d694d32bac435881f10c6322c6138a91184629a462a92fe9917302c534c6df14d2308ca5a8c2498ab0db46b24c3386261aca2b4c1b909fe1b7c99f85690626107496f91da87830f0459a86b710ae040c9a18869078230cc4c68b329867215c1e081030d6e4d0c43487430b1630cc5988241266a1b7492e86490cf219ec92f947f08720f24143830901460c32619c8690e86218c41286511e262474a3f4aad9a4a15bc4d3c709177d0f066c381030d6e4d0c43188570b162ab44d38cf5078212ac6868f2f267e148c28f8313241a476a1e0ccf51072209497f836d17fa026c1db8c331a3e0f0469293a5259e079c7c84c339bf2339c0f387551a492ab608186b7268621a43a1886310ae162c5568c490b161adc42b81032686218c4348743155a189426482fb210d0f0692e83c0955b1b7c9cf84ff03723edc55691db050e51fc9ab8651083a15a42558c55078230cc6794c5599e230ce96592fe955b4e7c1898323064251c428382ab1cad285e34d826301aa469242bc7cd10ad0f0612086dd059a0f0242bc6b70b16040c9a18c831a2e218486088690e861b7c5978c2910ae345432688a928821a741898507050e476c68389471dfe33ea42bc99b04820b3442b8d13126f1b741e0c6790cf610e41e080c690af218486088690e86426c89e8507083a2ab472b921919f51ade0818d1b126e34b4645934310c620943718b3910ae348c9a78c330d6e433c9b393a5021215ac1b68d2925ca19ec4b9c50518a9215e2b68e4d1785162e58a8d87194a4dbc637858b12e6054437191e110c620e46558c0f10ae0c4c0de830d076e08c412092cf1951215e8f088612182431446e88a90c92329c36e8ca88b1725cc37191e110c620146558ca1193e110c1578a1710ae303c1b6858b268a1ada9b7c103195d4d7618981a325d923a626088e8a6b310dc163534f83d62f0a9a4c09b0a0a05c290cc50b1a0d472e0f39218931b19344c64d65a262472c6b286cf081a222a7a6c1b9273e3d347975345821226ba99fd33f28e126be28289ae926f040c68d89371a594d0e38191e10dc6322a99bc6790cf6031a998c679284e103c95a531985620664185530f8562361c184830b01e64e2431a82f09583199c5dd8ac0a5f70c9437b93f125f628628a9c2a122a54beea40865682074a4c0814bbb8a4a2eea97cc5fb1a254bde33386a8a593130c8b452c5a9821cc241bc823106e52fa91dc6f317cd48661b69366a42b4864397516b9a32344468341c38162070a888c14b24193a7e37b92148a6714cc063485da9de3a82340c6f50a661a02272c4e51105143e12a825906b7036c154410386b60c9408191511bce21742ed86eb0bae143c36b8e9f23ae06642958a929d3f0c949858de70bb61bac2eb877525da064c79e8f9723923d5c00d805310b51ce6293873928da47d2287c325261645ac0d792ed0a1d217674f885d16513a7e1ad832502064c2c91d92c510ba2cbc4718b3505e6247e5969197123e0abc580491fa7d62b4a42ec85d06b5040e1ad83252616040c8958f79282e543448f8f05069a039c310832526163a7a39cc2a10e713a96150891e9aaf0c94985914f123f3de448f47399e0a47d439c4103a58a31241ad885d166e0d6c42e8b2f1aae0d6c96284c910ba1bd4a0b83252a1a14ac299930b1eca031c5f3862505f6391415894730c6a056477782f12222040c07e4307860e3a94275485d864a434436386c10612206c8c487311d2e06d48a780e901222e9442e80a0a58b31141ad4a939dde056415c918a8c5352d454940658a3601921adcb1506b618a2928c03f15d1000e00192509d2f000c74b47b780061eda92bc00324ad2f9e0018be6a433000c90c4cdb8006336a8b8c00322e1458e00191629d2b000c74a523b800648ea78cc0031e313d360018f4c90cf000c4334e9f80063a7a051c0030145058e0018162924b000c49243bd80060ef23ecc0030fb14ae600194108aff000c2bf477180061dc23c1c0030f0545060019140899f000c267491f8006247a003c003000d029600180a49fe3000c7f84eb180063ac2095c0030255065e0018196a53f000c9984f9b80063e6a947c003251d384e0018e12a517000c945527b8006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48623bdc0e721591a960818d1a889f15e4352442f889e1dea1b0c361085d3b4e1308ed28f334c2c3cc501b80fa4a7a7b2c0c11ec9209e30188269a9f18546a74f4f8c063d3a068c0d1203504be0bf812e80d705fc0355241a6164a2a0d6c17f0359074613481d094db4c2c536438d8bf60e32913d30b251d486605c9262a42f4c2c90b47eb93321fac5fe4cc9aa061ad46644a81950212dc2598a7e95032a0425f8c9ea42b47844c68868a37312cc25f8aaa88ab00b41cb8454866f0ce419b906ea28b0ce497e87e8a24b0c949624b89837213fc5c493fa935f0db44d746818df20c943409121888e3e6a85dcef90619287e50f92dd140d29e653c86d4a05313dc1f783e70132024c1e18439251d3fae19287e89fcb19346d04f6d8bfe2c8a78cc535247d355e0aa8cf509de1b4c97e4cf582aa13c2669c7a3049611aa0a9c02d002e485c893823902a6031a5fdc00109dd041e15c84570266054c083458d8d8e163254cd50d23ea4a9239cc3392a191cb639687388a3b00b422ac45506d106ce0d9851c94af12dc59e42eb94ae0baa213c29d1aad0bae175842722890bae1758a57a69a109c17142eb85d6109e52b8d8714ae2a6404f84271eda1bfc1e08bfb1629321e17d8be6953317a454c4beda30a40342838cd297674d345754ba9807e2baa5cec2fb09a9109e213860b0c0a184452b85e915322f92549c19915252a662ba8bec94af2ea42ba842719ea2ecc5d48575084e17a467a85a303ce027c54c860d173a1b8c78c8a56953315d42d181e7190e1b8c78c8a9899eb18443058bcb0bd2168c0f3809f173e1b8c78c8a60976733d43068bb29edb109c7b69125185d3db621386110c162e5215fc2bf22e5109e2138ba9269a2b443088b14983b4d345744427983a109a5fdc2fb17f5109e5d489931112014c9a685e90db21c6493291f724d644841848323084d30765fd809f23e12ea660e86ff0f9a027c37f82fb17f62ea27a3c1b9007d307660e8b870c0e30a260ec6110c0a2e3a352c37d0b410ca69c483288bf303e408c45dfa41a51b2193c04b009e05d2149d38321f105be018927b270904c622b8326813f177c04f816f0db21bfc00e85e90bf20a4c225940902620e1c62c8f330af649ec47a81350dee4b1c85d4293813e44ec2ef809f0bf204c47bc9259003a0cec06386a502de1bdc36c86ff0bd20e141be891918b21ac43548f0501b630742ce9199294e4ef41758292983b17a42d18f470d9e1324193413182de177c2fc809f1ef21a942f486d924b20cec2d485a10af200742f489190d6204c442d433b867619d4a124bed870216822efc16f0db2027c2ba8c3d0dee00742f48c1d0bbe182c3068b872792168c1588ff08bbf30740b786d9013e15d461e801d249e1bdc2f4838506fa3d1c62c803100de4f242ef8bec983b05bc2ba85e90b412fb65f68c4518393c6608684b717bd37ee158915a9a3f00fc57a4bed807e2be25efc70510c61fe43d494870581027e0b78057013d2ee607d8c06813f027c5dc85f8977f49045ef4881818202bc1534329865208622fcc5f90dfe22045df85fb1a3d17e6308860b0bf22fb25dccbb902de17a42ba85a303e216849e486d9003a0df435b4bb982de1b642f48bb924e22fc677e8c8c97731bfc0b785750db22ee45f8816f0aea1bec36c82b1007e3fac890833326724b5485f4bf182de17a4a304bb985fe0ac496a913c8a3b14742b2409f82de015c04f486f85fe21ba507c6d90aee30f2499c19f0a6d0e469c4839084e709241398fe491eb08646299028865309d412a43278dfa4ea2175c6110bf22b72149d355174108061c3927a83fb1b4478c4185a39e50b42d4409f9bf606140b7934d013e1bfc0b7829318920bfc08d8fc9043e17ec568409f8dfe37ec0b7829318921bf40c2934d0db223d40fe916710c61fe41758327026e04d416b8f47013e0db42ce86d50882118c594861115a9027e7a3801d0bd2168493886cf0af249ec025820107d2027c3544201803a17a421992871e0a127c355850704010c9e37e86d9003a17a44ce85a106fa0e1462c8a0f0d6d0bae00e85e9064e0ca41a08bf083fb05bc14985e90dfe312437e86d9003a2fec1758137026a3d1c8e7918324d607f41b68ff100de4414437844109320c4c1938919126620543fc8463165107f67a3801d0bd21684938857b24f62ee402581fd064e246442d8f6d07d13d1e00e85e91bd316a41be8de885d71bf44ce82eb1e3349ac2d14dfb8dfe322e94984c897f7245400e85e906e353142718f19071d0bae176837105d52fc648c86b0977344049c38348941f074c178499d8af243ba48cc43b0866031a47acbf11bf50dc60e99100830b1bfc0b781851112264c029801d06fa31642ba86fb0db200742f49339187a01bc67383708f4b138c1ef931a830b0074444899300a60df462c86d90aea17a466d81850cad1a9600e85e90cce23d2337c53723a2121e20586a886cf1e8c358416f82de0b8a0a6c45302990b8e5fd891917f64be45dc416f99162ea42f4816f086e195c18f82b10df6138c7c8875b05e2486428b848d090d05be0b78ba90df6322c2f4831f28e64a4c1b382e3023600fc0a58f4685c700742f494c525da0b8c913436789c63e4401f811a85c70ca497681af023505be6458ba90cda1bfc949816f086e10cc21d87a5141e) (ReplayFast.packedGroup 6 0x1cca33fc37d178919f633f867d018d0cb6196868294af3a3425e8a569d730a5c13e825707c61ab244fc1a31e49086e9ee8eb91c2104562f8856f29ae3baa001c1150005074e10d889f03a543e6940902aa0f741ac8218f3f044243ac83d50a798e60d32850c5e924e20baa84ec2ab21f142661c285a6a12b04e448447d9a4e61f62849c4c91892480a82fc457092e1f668c98732841f00c43ec80f50945012669b8049041e02741f380b3291109a6134826720bd28362678640924b00a41c494208b0f2834a9143cf80620f3c492435f86be161a7f6c4191d6d3a8e10783e6941b1b3ca0e4647a2d612fc32342498182092423541cd839a1a720cdcef9141a066c185478b8f16031a6afc30908d60cfa6adca0110e218fa688cac5158e19345654909921239da278c585021634440408ea288b3054427c8459079e13c266cc0c519b1324664894631fd92e6e3698b9a902b132440a4d55816202cc3464d118aaa042c31d80b7220d32466af8d551ab5232e4658c911a2242741d19094919742844659099074a424a688c3a9073e429a559cac7158653e455f4647957e3444559440f881e191a883c5831d46441c34651b1879219128bac4110c853f963258fe49a971a746a54c7999321c0a28fc51f1cad0eb663c83aca08b18943e69044a15f0f249295045899231248434fc99f92128a753c3970b193a4e7538ed698f331e41c44c77a15e31dc83c45238a46147c78249a18d621aac21d8433050a48f44d080c6875b411474983ad075e3c6a8b9c48f0bc5446e1038a488ad34c9c2b48030a16b2804a148f8c86ef0ddc73850819cc2088473150459d263c841d48f3898830c5c62084b514ed3f26061919a9dab00b41c44a5b97c2298c25c8a5a97c312fc25d8be09d273c7479a83ab1e7d2426a6e8e928523199414894fe86e30dc448a489f84f624244904521913e1482768c50107d916c6a3b8f028b5f3b441cf8ece8b5b16b42d785b1210116b682885ad20b909ae1358ed10b5a3b72753ced507523b3a053c0a70c813a8e32086430106042a245c2990682122a74dced728ca3b0a2fcc0510bf13a0602883889b23157488d4371a75e0dc2135c5af04d53316a338ed498f30d6440a4c778c5a42d2639c0b1018206fa638c24b28652af69ef93a4913f227c55e4bbb8c9a3a8a5cdc6d106d52af68228d2c94f7192c8d849af84f21a224c0d10105d9226688794848a432264694433d8a420cf2474d27b18b23cca212c5570e05000e00184248f9710dc2f78564800723ac1c08501267634dc02580032082027405980dd07a21f2a3d4c425070241040f880028c7345648f78109135d119623284ed810201f412c44658dea3de439c87750f4654fc06344218ade36445dd93a4876715c432a94b2859f0104951825a822b0e04740406780ce045451e406780ce12fc58a811580ce361c540406780ce31e40338a85022a019c59042bf86fa13b208ac06705d61b8c38088630ff2045466b8a730ae6333c65c939b287a331208ac06705d61b8c3808bab10c61ea415781eb058204346c38cb880cf019c53d811500ce2bfa08ac06705d6045463b857318e21c1c086886308ca45d4a1e8c72822b2e6c2b781eb1301019e03386391479019e31c8ae9157a18e415f811505d61bfc03383b30dc60b3a1d9c2fd1f91019e3718067059f1c0443187a911d22c5a033c1c10dc61c0443087b310d21d0c41a87e10dfe0bf45688e11163e15d48f3911d055e0b3c4648b1b162a108451384231d4e1a7c1da83b3034a019c1a9945897af15d435f4abd822a18e459148e98dc61bfc086917314420db40f38bc48c734d3415f4013a586004c4cc42bf8c7223a417586e30e02218c41282be91d33a6c08a82eb157918e647482eb0c720454371870110c6209458b8bd7078123a674d82eb0dc61c04431882527ea0db447442bf85d60afc90c4abd8dfe0bf42608abc9d370bac08a8e9b0dc61c044318825163a15bc9b04e9b822a1bfc17e82eb0c4a421c26485031e0e279e90f804100da52f231cc11505d61b8c3808863104a1bfc17e92190c72140c3128f07243e01b406f8e9a8c730bac371870110c6209490c883913ce0afe15f8cb4822b497c31c82eb0229440e88180009f934eb4260806d1e05045608a86e30e02218c3fc86d925222c5c851871922b213cc58c4115822a2ba20efc0192239045608a81e70dc61c0443187a91442077c129d0a3162d077e371870110c61ea4510810913bd0456371870110d220d437f82fd13264a4c08d84c91f92087c5688571040e52cc82b8649043642e44ff81df04a6169c1f086ac82270454089927aa4bf4d3431c4c558992421a31cc2eb0dc61c04431882518aa2c7431c93a498ab0bac371870110c6209490c8c55057e361c65a4c558dc61c044318825243220e42b78c54a433305c4d993a49407280c86844e589ca4b0a856c42325750afe17586e30e02218c41c87f90f522a0c58e82af021a0b0415f81e713960db435c87ea99bf456c66f45338a6a14ca4f3d4cf0ade2eec4f34f4f8ae237b262ad3a527ea2eee0f3836d0fd51006168840082a700940a941b389e606ca4cec57513390cce199931887831bfc1e04bb98dea31522f7c51b17750b8e17185ee835b1b947a7406b87ee01aa069c0d3035911be2378bb885a31bd41684d1b8166)) (q (ReplayFast.packedGroup 6 0x1cfa140c0ef0dfe44d4a9181b3035e06d417d84cf1bfe4b2a0d9d1352a4606cc191828101664d0a140c3232a4610e42678dfe8367141438c86c7189e0c2c150814b226a548c2678dff2281008e01180ef0dfe162428287190c4a0bec719402381de4e7c0dc8505086e4d646b584ab03660a04383802310c50a06a4985250e5a4be20d9c09b25da248c9714023804606e49ac84ab226a35ac21b850526d2141c0dc86ff05f646f426a82a1062606cc1404955805e4e72269c58909a51dae16684388bbf19f41fe45318a6247a2297c241059903be29785df01de3db22efc0ef00ce3edc29785ed01de2c7a297c0ef00ce14bc57480bd066e31a458f433784821d5404c8093118e01f489f921708d60cdc33e83c50c8514be07780670a5e1dac2ef48b1848214443aa88c700fa026489f921719b2406a3b5cb270dc61c0c434874315d22c8c12088c711621dac34e8313050e4b9c051830c91632ba432486510dba2c7a2efc0ef15fd14be07780670dfe16242ef852f0e8e090499f851324de0ce41e289548a5f14bc07788b10bbe019c2898b2701de326438188612182019c58c8b1b0a16251c5c794708a5f03bc45880670a5e177a458c0ef00ce177c27e82410e324d943638d5e8e4709046af45df81de2ba2298c247242d0f9e28392ac81df03bc1758605003a17a42c483e707820a7427194c5086610ec335843904821e621f3d20501df03bc183c6ff249503be0778723162615bc371858918a2433a077d29301de0c1c39183e716f614c45ae8b43161a2ddc25786e30e0e21a443087430bbe2dbc2b68ded08862e345a845df864a3fac37985070e6222c432481a31d121a72298c72316f60c948958b6f1bf2079c23243e78e4631145bd4307860e1c8c1f3852f16261b8c38188630ff22d245ab8b6327362942297c4f7030204921f3c4fd1e3e1c6436386c325f50c1e192933e81df4a4c391898d01de2bf457b8aed15e212bc38386cb10c60db43fc8805060e2bbc22191772622177c1db916515e90c1e192930b09ee14c418391311e6e455c29780dd0d8e1b0422380c681df1c8c57e832526162bdc27e87190d821b1c192911f21ee111c8c48731033240b431e82ab037642741f380ef0699263657b872324c62bf2391d2db23c2218c41293a503ce4d3c434898d0e4644449d7829d204e47247ec823901261924971843307c61c6421c86c725da1edc18553618472031a96dc72325b62ddc36f858925260f045a1910d03d62b7a96dc72323c2218c96d8b5d25262d0c25793e516654b6e9a7872323c2218c3fc84fd086e432c97186491262141c0008edf25264a2427584ab16860db48f78b50a47b192436e4723a69e4b6c91e92930e454d5617d838e8e47478443090c110c61fe436f935526c2251c28586490a321c8a9b0cb3d21d22cb29aacb4b16562cec25c93e48b67251c2d993e0a69f1624949934e824b0f2c12e889b0d9e049291ed2931e3e13f438c86c30d8e48f497dc24125ce484c99a8438a5b7455c36286c3181b222c7c586491819444e12086dd0cf6357a619c241186543a61b990e8a1ab471486a88229bc70adc6f1506f8cce444a709c57d1c25146618983fc836713cc4b381b30aca1b1c28c906e9e4717c47914de38b0a378a3e5c4fd0f9504c601681309ea316047a851b18db64b6a463c5832361177e2f69392872702ac2ef4179a5f651ca092c8c707260492051c07f014505260bc8148a037036c80d534fa47a2bca9a2ce972155240600a8900a6870bec62b525f99564fc41dd8657066608e4906925f04b54cfe120872b07ad4c66813931923914cee37f8620a6330c9411c92ed2a323e5c339873525c54be678286aca4971bd464350318a221d54950807d012a316c21c92130da2042c0a790968f174e7c818878aa37b476c92591bca46304b484b51118dbe2b849188b7698b7090444d830d07fa104c8884ab7928e2adc6864bed85f60d3a5c7c3130c920ff24edc23117d918364ed8b8f0c1a316a91ed1e110c648f457693e515d52e465c785ed17214b7e37f8c66989f0bec1a444d385f64112140c8050ff251c462184d3189d087610e828106914b5e142834c879b0f3400052cb9e0a10e41a444ef80fe020c2774ce983d62faa66fcce319be33a2963c2ff24d1002609a8008a4ab1bdc92a421384260ca22d9c6490b6535a619a94251ad24b12934c6f7066a49a485552bb88d247bc0868a429bf7218c430883921822c845938dfb163d044e367811327550b9e32b947327120b9a474c65116f50dfe1c3837f11d147968f28656914f03e445342e78c6a0b9a7a8c2b31ea14a7e29593f090cf0cac37b88669dcf091c773529d88463432947c40d24594a2e070825aa4d7199c4905263864a1e7a3f1c7e3243d497e192834d221e54647cb523d947212dc5764b8d8dea2e3290cc3cb04b91e36120878c8a4f149c06351df8332031a8e0c6f924ed46e61e5888b1d6e3554206808484274e24109850ea3231f4c3d186ae99f346e467c84b7153945ae9c48c46a20f47941a08308a1d312cc8f7505f8bd24ba41754901816a02ac05b80b9281643a44804f25a3be031a775c5c12899306637b8c1920be0bc24aac7a312a924061d38900846b46448e082349d1b2804a1486428e6b10342058734906f0f140634683906e4e92006c30b001a) (q (ReplayFast.packedGroup 6 0x383c84b92fb08d6444c85f8e12966b52ac59a478d8aee1e343934c33a69a2cd2617c48522e1176e37585db23121b5c0b589af8912353a0b5c3251fe61cc48c48aad135e02c413f834d04ae05ac86e4aad9fe64b12433c2f310cd269e5568d17020634b4617809f0dbe1c0c43090c1134e30cca6d4aad820634b436f8aad1a2d3fce9a6933e9fdb019c86185f29fb3181c14241d984820a748138bc903b20adc97d4fb78d7639327d0c2eb21f51e56175947a8b1b09043ca439583e207bc018400f8c32003a16fc28305be0e542e482d50b19082e130822104153e7636a859b13f53e468a294349da7072c76982212a8126ce4d98c169f171294250845323493df67d0813b1fe53db690f911d015e005c09c4f698046019a7afc07d2a552f4636d8bd11c253d4624a85ca9e3f50a494386a89e2314149904ee7864a294499f4ee389ee48648dc4723a12e1b4412e447b8d8e0c3a142c6d9024a15dc8d7824123da231c90b913f050a425c2358723217e11ea76ac5f10ada16f2768c2eb0e053b2612581f49d47218c4308805218216ca0c9c1910326379a154c0c1055139f69018ea31ebe050473e4ea3a25a397a74cce991ffe40047b4803b1ff93a6609f90211efa407401d901e855302bc1544e8984f60e9a743d11b1475393e020921f053e096a0e2cf111cd204f4743417382ea07140b94e2f802e3b52701c0e5055137ae020928b243d092612481591edd37a613b91509b4b3d74a3591509aff10343464d69870216a2423c847069d358604f90c49a6f18f43474a2588564424328821e914b22945124c55847a3d42602d38922020c2235bc6d906fa0e142cc86b6972b4f2401881f11bd1002637e8c59001200c21c3c1f1070e2f120edc1ef03b52e462bd81ef0b4d114636791e708a12e2e285915f22b12a8e55189f097071a74a569340838b06340e24aa3a2ba456205dc11b1fce42a483591090176087a533c3cb19190d9e15a836694a700fc57e4a158aee029a506c91907d5280e1c08bc49387150c4e1909a840319448bf41138402044a4adc6f10dae00ac1c88d7e927f16842d1805319b524ce352850b19f5241e1be838518b122de3288da4913f133c354488ba26e49a2443c31f05cf0b9c37d895a8c63220c616836d076e4daa147cec9051e18c2429c64d0d05213e04980ea906f213444f854a8bcf07ac5ca440f8afa4cdc063840f0bcd16e60f58a52885f195486a93090d050f262f5884f26e90e5e2f591c50ca216e40b48823104a09b4860884d21361a6c34e850d20fd0dee224842e86d715f41cb83c906f60daa3edc54310a61a6a39dc2b10c0e35a22c1c58321dd181e158833525cd162e2808ea31da1157e50684cf048a20dc31f455d9f160f2c634443581d2031c21a82a68a4b4cdc320436788ae37aa193c0e307dd0c5e11e93c08567496419d8f7903cb24641b341db9ea20acc0ed81e485fb1b1c2db42918182030c347419f8cce4e2c2eb872f033e246207bc31f1c9d0296011806701de141407b80a50136427c0f1c54f0e3102b644390d0814b03bc37f802301ee029421b85051b0e0bf496f80ac832f15f414840ad886e1c649498aa2814b03dc01180670b1202942f486071f222e42052c0f70046019c07786ff0b1202949d382f703ea16dc36386c3142a4da4837819b1abe380c13d8e23015a38ac1628c05170502b666c833f25fa4ae2052c0230dfe03bc03380f7015a162417b81970c4253fc33289d10e76029496f8f9d03c50296332873b29fe091c05688bf0a0a0c5c17c80a509920fbca168f02862f19943b293470d59065e2c481f50dfe008c17b80ef00ce03dc05688bf0a4a40cc5e6819705f20c5c62a42f99f3a0be42984197a10a33643b28933268e4224357853f032e4092056c50527164344980879f0d864a0c45b80ad060a241a17cc37b079235820f1c8bf227e3b9c6af40f78046019c07785050dfe162417c855f013605b4533858b0c4a078c443855d25e205c419380f70216467c445458b94ce220c61683c9252227022afc7db0abd025e28280972489157e18b855e875b026c28292f1075a05c22afc02301de280c077802300ce24fc53382f90b122e2c2af92930b152e2e04d8505278a1b6c94b8d36927f0be401186ff05fa24fc26086ff0b1218940f19086927f1bfc01182fd05f2019c2c483c10c4a078c49f870710c61fe42c481f520662e2c8748c109bff4cdc0384d378a0a0fbc74c92ae98d33fb431f4bdf879200c217cc02301de1bfc2c482f91b0e4112533c09b0a0a004c4cc92c325e205c411d823f226603dc15493bd28320fba396cbdf021a299a292c72d0d9e14920d9c50525e61cb2011c0ef00460bac63481b90dfe06cc01186050b120f02634c0ef0a0a1bfc949871905f6316e2648c491c5d2e3e282930117cd2d8e1e2840d1ac1008e01187db8db6434407747718d8e134e192881b088e46243b88730875b03dc603428189920eb2011c0ef0a0a0a042698023068a4f6c96190d1060a07543ed92b680470a0401186ff0b120bec1c790449627255474a4a5198b6427a4c6d499180e34da445d3db2586075495e44d381de0a0437f802309a6026c2828171053a4bb418293da85030a04011803f01dd1cfe39d8641048e00c2140c6ff00460a04269472d87962712292c5050796222c77181511aae) (ReplayFast.packedGroup 6 0xa7427194c5081a10e43bb80dd213d03de07b832518c6059c50d8f5309c6531420684390a5e1dda07bcc6302ce03dc9aa42518472095a0b3c16716e5028e973824107fa226c39588c70d9a0c3499a841324c2129c051416798c6059c11c829527b5059e0b38db118c6348415580c302960c2c128830d0d9a363421f824108461a243988c6302ce052c186824101ee42e41288d8d06161b4c64b8db5123641a484682c5200a067498b90b30a1635d2155c16718c60f3c1558dad08ff4b9c12086d1014d0aae1e78d21055611fc6da81671b62318c50d8d8d1e7635d427c8a7102a21b4c53293170a52031a23fc16701ee2e721e7c16718c6286c7cd80b30bbe4b1436090d08557059c6d88c6301ee325c50d83b7113606f46d68d75185a10741558d8d079e10c46da87351f3510c6373850b08610f3e6d8860f17dd059e6d88c6301ee325c1898321064a36d437381671b3e0f3c6d68db7115221f43a18b730db216dc6c68bef144e34821e7c2411429059e1928db506420c4c6d88c6301ee325c50d858902ce090405386cf0da21b0c3648585061e05141e786490c862dcc2db903102a2053c6c68eb1162635d49d587371aa50f3e2b583251b6a03dc64b86e706261c8443c88251c9a2fba0b3cdb1064a36d407b8c970dce0c4c6d688a910f220940b341cd915221f43a191fd298607345dd435f82ae0f3a0b3d47517dd044e7cb91c881fb00fc976815f0e3103de37e8bef01ee079c0f58d9f16e6318c32b823d01fa0c7c50d8d4d0f8103de0b3831b01fa195c631823d063e2b0c0898bef01ee36c41188dad05821aec5b9863310762084a3a934d1b3d059e5f7831f0cae318c11e80f71b6203f4118831b1b5a0ac450d87ad105220f4a3a86331b3e15ac8f6816e8227286c084810d16e6354c281844b19d611fc089835e81ef0c7c34880f725da318a07bcc6305620c7c32b8db1271203dc1a394730dfa03f45f787f305e2065418d930f1aa654b40b3934b21e61534471871702be17940ac8d9101664a7c3e992e291c74c6c310416784b603640b385e526291fce0f381eb18c6367c97691c9263603642f24633aa0218cc9db8db484a3476c128829d18c5094663191db037213fc0b8825126362fbc6cf8da70c3a07ac70e85b68f8f503405290d68f8b355490f47bf893e128422b92368f37172414193808ec7238c594406189ee018232fc5210e3d197600c94ec8abf3aac75683a31d5d10166628ed687ab1e6c49143cd9e1e01f449143bd863600fa095c12b0832159218dd4730cae091412382b1264a550c18f80550d221fcc173831b0c7a0ef41e6855f080a0a8478287b7032a4a4c343811b03ea0b0c32e83d520223df451c465d9c3e40547fb8fab0e321d8c1ee8f80880b1ab44e6834c87ab189c161840507a9157e99292fd0e923c14792440584e21014905871d0cbd0f5613886270586386c38c84e10c6a3fd40c383190f8a1f1c2af83f907aa40f22afc271056219742d58c0511dd0f361e2831a877b195c18d8055048a0ac49929473063e052c1e29141036a031a18dc05505624c94a39831f0636052c1de8669099e3c148a743bd863644d431f431b8cae091c158805529fa3014a39831f06361b0c36482f122ae18d218dc65705620154122932528e60c7c31f86690636055478280c7069a039c7cb889686370154a7e831f0cae51cc1588247180a18d447742e780aa550ca39831f0db215dc98d934d05ce18fc64686a3069a063427b8c3d02b10b9e02a86570c7a51cc8a982b1264a0c6c0cc80552636550c22286570c7a0b9c1ec83d5243e222485a86ad2526046c1ea83d928e6138431a8127068e35ac264909306a228fa18dc5770abd0b9e02a931b0aee195c122824705624c94aa19473063e0d241a582a1031a057c26792cb26da0ef41e682e680ab400498d8d2d013e01548009543024e18740fa831b1c3a1c6218dc12700aa187480087191a5a027c32b8247056201546028245264a550ca39831f05861b0471b8e251ffe0bc4136831b0f7e1e1c1058ddf21f238a218dc09f063e38dc36186c50cae0914a3982c306320c6c0c5817d0e3630347238e150c6a31a40da83bc9a5b0154aa18127203e1b646d3861d18bb07d40e38e1c8f83383c69640f78dfa03da02ad0010cae091415893252a8651cc18f8055256a3ffc33c93370f82406c1a647c1a0ea03a41f540558cae091415893252a8651cc18f80551ffe37fc06341c79fde317202ac6572a26407480082452a8602cc057865712c20ac49929473063e1c6436d86d903ea01540ac87c10a6e06ec1558e2f069a41d40e34055816602bc0a7914f036a41d481580e902ea047460380548f831b640fa86db015e1f048108e1f1c3638646fa871d2211408636c8686a03b0f2c80e86c5203f400438c501da8e6055415890010cae0914992831f09d64ad4a85901b069a41d478683eaa03748947cb83eaa0031c5c8ab871721a20c7ca3995431ffe1c5c158932502b242fc00b802d1c261bf407e4fff91024c127fec2eb21893a9e44b909d234919fe37f867e9a5700a4753856898670c140b84b3580ae0cd486990ab16be053c7078d2d048e08f401f416f8db205ba4d3cb351a5630cc4d34e0f870a1c9c9e74d2da4f64fdc8f449a7934e0f0268bc57723da1b64092824125ca09748579217227e)))) (q (q (ReplayFast.packedGroup 6 0x491a322c44f17290c9e020921f285a0c9a31ccfc70e1e3f72319c5010f51183691087e28a373ba43878ef689e70dac5e844ef821a268c4ae421d8a024c6a032c1eb104a5282031c207008e27fc10e405f8a36018c02f806509de50042798065164913ce27993a31199018e28d87cf00c5177617f898080c7146c27980628bab2afc0f58a628b77002c88145b9a1e20d0c6f345ad8dd61f3c19a82b1091a0bc2203c407066a0ac460c45878c2a17722a8d1f305f514be66986aa89df1f3c03344eb809e53c2274d2a70b45139e2cf8b9b0729133e1588a6888f7278435443eb8796460c94343cba50e436c1b285a6878f02dc05c868e8787154476f42438b5a28ca005c4ef09ee4c84005408d8db23402005c4f7263613dc121808d00160f1c000875f09d1083671f8c5e8017002c27b84e68193071c70b400b89ee3dac00540858b7229ba005c243001610ec219808508720c22042c243011a13bc1e18ae8801713bc121808d078613dc1f5808501b2036c005945515d1002e27b83eb048613bc04683c3010a036c35686b108f617242d580c923661a4438c8dc71b9a372411081cb04c208343c387a10016372a1afc7190d8e0c22046c4f70796161c55a877d0f121914321835f02aa1b3c33584cf123213ac0468ea689cf00549cb892488f70fac6b180848787054423d8b9684874a4c27b852f079613bc27387190d8e3dbc121800125fa2ed41e19249078e1b1c97e86c71ede0064121808112320e241f78f7315d245ec62b44e789ce0002297c4f70e3213dc36286db19ea4b044e284eb02ae14bc44b83ed086610ec546896b21fa3a5c35586c30dae18848c08d5909121752297c6c525820c140ab84f709d6271467a86db152a14bc21b8433087625ac87e8e97037e16ea2eacdc1036e376a2ddc6ab069a1b0c36086c70dae1b6c3108d59093a0bc43e389b88a5f1b144e292c109de0c1427b808501b603648e344ef89ee13bc2978d5726361c649da854f0b76096c12a809304723a5c2e5c9190d5916ee29784f70e321b144e2931b276a04946ab84ef249216ec11c824f0c6516ee2a786c7276a095c18480931e1e1ab42198d65087214fe0338b248a5f13bc27b84e7078614fc38c86c70a9e4bf4185830f21c2024c21d852e8a7f13bc1e383c309ce020c01580170572490497e830f21c21e8c049825b09ee4c6c4fd44ef89ee13bc092800109ee4aa2297c25704b60fbc11e8eb0851f1934282828e839b19340e644cb9866095a22dd3370db910962958de687f70c947f943f584720c8418643d588a64ce21e8c4431d450ebe2b78e9e86a70c6c011432fa3ee2482153c64d22dd06ae10380468313186450940d7a502035a0bfc4430c71052637084250b7502ae0558bf28253473c6f5411982321b5c8688b3c8233046469e8d4501f6008c6594119a69a2cf207dccb31a8a30dcaa18c371a8203ec18f9473167a03f436c8aa71a7a109c2b78fa11a8d03ee6a0809f058626dc4dd8d4301f6351c8f087950c9a21a44988d610e86285a07dcc37137a28641958cab0dee2cf41588447224a3e447cd40ed89f214ba071c9b301c607d431282ff2065038e3068c1e81af0a9c197927e815719443268bea810f3dd40ac406b89960f4202cc11b022e03ec23c40479d9a487c02c8ecd00d602ac82780e320aa032406b80df008e3e0c80b90510912127482b8ff90a82021c3a8877f0355021e071929b20a901ae76680df202e011c8288489093a415c09f8ff8808f02ac82780d71f06038c82a80e12092011c035905d13561fbc3a6877680d70174071905507ea03b482680470192021c4ab853900d610a2076c0df202e0384824807501a21d2c3bb408781c641541a983f500ba011c26580872012139c1fd9052810f00e406f901701c2412402380c928860524043826301da03c422d904d1f5a0f540218118815750b4766406b8fe21f5c852405981c6415482c806b0a7e0162035d05901563e0c071905507ee01ac3f7874d01920222055c0d71d9901ae02380e320aa03242144059a02e037c766404781c641540598e2300d6415c1d483a3075e3b34827905120b6038406b80df06b21a4c8248f83202e417434b854104ca02ac82c804702fe172c094849900b23fe2055c0e320aa01ac82b8ecd01c241241d19051075e416c1d4904f0d26417413283f901be405c2a080d71f0601d434b80c9093a3fe402c817b0e81011e071905500d6415c1d4904f1d9a011c1d1905106b202aa035c0e320aa02cc71187ad00d6416c1d58ecd209e038406b80df06b212248248f83202e0e6c248848520b21a6429f817f1ff20164094826304ca097c826905d208e0c042ea412981c641541fb807501921d02035c7ad01c6415405981890d26171c827849109123b345008ff920b2038406b80df20a604a402c90491f06405c3bb874b0f922034097835500d6097c313871b245a411a0c4c7ad20ba1f0482c84911ff201640c487f31d9902ae055913e8fe7038c82a83f90192038406b90491f06099403a91b70eed1f0624487ad81c641547669051073a50b482747779f0a473c81740e381c63b3239bcdfd0e310a3e2b7809b1c0e107414746bba5e61572319c919112d177e2aa908a8a5f054460443cf813e51c2162c1b3007d066e0cd84a885574d3468b40f799c203dc5b94167864a) (q (ReplayFast.packedGroup 6 0xe6c785844b1f9100e6a55812111c61bbc8b480390932063c0668e86831f45a49c78711041e061c0e28a010dae09b4015802d01fe23bc36a861f0b36063a136d38f22d21b5c09c92372326030c976911707d1083e0c381c51df228041078139246e464c06080c307360d941a690b724da18fa107c02b005a49940c7c269068229b20c3c0af016648d409c40cda2d24e3c0e284990dde1c4436b80cd031e027406d8186838b005c00d8c6b0271063e8b4938f019a280424c849d024211f402d86ef0e221b5c0c3834123860a7473a8e690c3e0f2c13685671ce639bc72f8e710976174a0c3c269069a4414025919303f203fc92640cd868e063c91b80d904d206fc02b89fa807352ac090847d11c6016c3778711271e1b5c1078e7d06860d1c0e283a704c639cc72d81870072036438c88ab09fa437425d85b916b639d201cca011cde39ac00280cd0072217c87183f107fe39c473c80e70d42445a107d4ab11c645a474341218dde1c449c791690dae43641ac80b90186105410781210272128c90791bf089642fc872896304d1048622b84a301fe04844fb420f8cba014410748e38dde52ac36b892513020d644d188e329c9268ea168e62930350b437791691345249637794ab22d2260449289a39cc626860e7811a924b010403691cd124926064c0899ba43e44740598bb6930326041cd8f0b0186398c08d919b29a926062248e6292d73ecc7da83a91f5d258e1a0830a92bb48dc499c0ff264d04f609e8e9a924f0c4c10449259f6600147d891d31f5d1e4e103856d03d639344168793045523be3b0928725c5238e07a90ef01f1035e1a080d701624b123cbc25b008a258a3b9d0b913da392a344c9fb269518ee7d18fa707523e922d7c5af1dad17161ef924887871b5c38c83c3122911e68fa80c70e6209dc35643a79d063bca18ed1cd01ce39f216bc63b0d1104f61348e83027a39fa134d0811cc908de13c8de884030e2c76a41cf88963a120c1ce992046400c09d8fc0828f311c38783a681e3113c4aa4025a10e0b0c03f80810106403c83c8201200e0b7416d906b211e073c0c180251fce03c411b8147063a189c63b87730e361e1c1e385ab124d00968438201200e0b5c040907905ba0b6c1348025004e0b0c2e292752696140c2258f3308f2167495e45c5a0d6410c83d879726790806161807f0b8a403a02cc6e508460802027c381000646a402780588b1713fc5dc455b9ef2496419d80c68903027c3814049801614041bd8003070216ec02494150b15016602c84808787156c1e1477785560fec3bb47dd8fba2a6c4778a9711c6059c1a98a7e924718542b448ef8fba23ba0a9c61902a523be54d862711c6040c0b38a9d0ade3e840f5860491c74d3451f44bb897612d408c48cd821a2b52170c2e1188e181644b8a5d14aa28dc46686292956298c52d83530c0a297c6648d8714b1233651b84ff249218a451b889714ba298c3028d8714b20dcc25986ca912f4d3451b47ef9b0e4d2c60385a682ff05fc36d90d115c105fe5d6889717ee1fbc5e58ae1177e23345cf809f0e0e218c3fc88050fde35341de817f17a9233644b8bf70586008c5f2934d15c1225ea558ae08f2b189c3ca436b88960daa2c1c57d0b05215e2fa90ac901b0c6c6bd467980be2b022c0c58110ad18ce475863280e319e40384681a64a1a02245c29d091513c62be84f0872702bc1c947f3863644e23f8c31b22791fbe5d687ef25262f2a3f7cae10fde52ac5fb47ef95c231146058bf917aa1b7ca5a8a608ad315d436c93c909d247042b482b11a55169630a85a48d4b110c9df93e88c8f4d340b341a983524e6a314c42129562b4a210cbc117422e1c32386290206059c5e180230dbe4784431882510722b4c210831b1779191e04f802302ce18a69a68ad289f7059c9a68b008783027c8f041679852059c68c94ab165d059e1e08ca5053a266c352816705d647845978d8719de434436384fb0a0e1fbc68391db1cae0c8419182ac89f7218486086a522da31b41898a7119f5059e14e824102ce0adc5e441678a261bfc973862102cd13ce4fd815889830a748e49027008245aa1e0cca50782320c26081271a3113062608cef0d4a1b7c279862919f513ce1e08c83194a353459744c18782320c65286a5134e13049648d190dbe027c381886310c220e4860831b0cae276c68a44c199f6130428383c1190632949648d190782320c65286a5134e027c498864d0fe513061e08c83194a1a944d3899b0fe2346404f86fd0896130468386470a164c7ca468d15165e13cc68944c188964eb426084fb1e5e445425147f3863634523f8c3c11906049c65243c1965e0b0c1e094ab1a311fbe2838eff12651e9612586ab251e1ac2297ccd90fa64c94297443ba4664d34142440d8b3e0f948e44153a98a138c206829d275e4d3421d844f25262e543d2811b0b421b3c36889a102a51f8e3d288888f83081c3e047c9a39e393a3e0c38f1eba011a3d6c313189d1ea66b294da86c31fe4402817e85ab0b541b047898c26065a3bfc31329b5175e7bc86670bae3c6475c87a3033d1dde9a68fd88e771bac39d45df921e177a3afc5fd030a3b6a3a8ce9513bd1d3617a8c0084a30a5c1284741864a1bcc3988feb0cee14ac89e46999dde3dfa335c577044a075453392b323f23cda055cbf30156) (ReplayFast.packedGroup 6 0x2741a3923718e6115c4fd942304d1027608d8167013a02fc93989fb1c5e24cc1bb85c3060609a205fc11b02ce22145ac8457027210fc2af8f990a7a15047ef409d8236059c2e0849d126604e421f8b591f3212ec2568aa081171404704403b8dda1c4430a8109265a503201ad169271e008437684550e2218542f4914b29561b5c05f811b006a1d8c72c8129007627ec045809d06e6290473e8ef923260d34125818e813b52ac010803501161bb4388861522d2115436b914b017e17a472c803b138207ac09485971e3a3aa441581410139022e37687110c2a452c2f4916908aa1b5c05f8e59007627ec4e0938f22d21bb422a86d7011648dc1a1924921ba1794907830a811702cc07380d9266a090442d403ba71e07ac72c81290ec61b5c761803b068e03fc75e83a90116039c76040ff8712013412d403b9cb21d8c0f586d71d42050401d808b0b2e20ac04ec7ff0279022e1d4839f1d823afc204911680773a840a0829b00760e2475e8461148100ee045825a806b52ac36b916900421bb438880bf023607ac01a942d243e44748e791cd0eae02bc00b8fa70c763e5409c81210fb900d6a558021022e1bb438885e903d619843c7822f05120a2c14386d722d2452c30a80bf023611547308e7313f627047359249115613f404e803b026639b48a18e5d000a474c01a81031ce2437c73a409da71e1b5c8b486ed22961c4430a8117017e046c0f58e61249213f445589fb0bd219843c7822f05160e642e38e790d2e39c407f9485087e001472f809d02b2022472d91bb1cb9045e8b486ed0e22452c36b8117017f112c9968501039e02fc09fc5c129d5045e4d38a4d03d63a445a2405181f2045c0288e9c827b290447d88ab148a465c95d410780b63dc204ece61045e27ec143820e80773be47aa84a080731bbc192933f084a3d949624021a95645a436b86ef0e2200e4084803b013a473c083813d08fa087c46a876301ae081c74985af08122804943918312aa00844368a4b0856445c0b5864b1aaa3b7209ec59f00a607d47ab861e820f027408486ef0e22012c083859f12aa27ba083c09d239e00ec084916908fa087c3b180d7040e3a4c07fc3e32491035e51d810d1605027608486ef0e2217a49c78107027e02741438341053a0a5430f80d7043e10ac07f85a70e4e292c962864b22121a74426884b10724304368915a81ff0f94924409d820e042404e80d7a9920f9423e409d813a00ec08380411d3645a410f876301ae28ec25a8b0281af048c3778711271e01042f486d7040e1ba406b834d0626464c164845701fe1ed43dc86d500ca20d42b5940d0b7a16641c585ae81af036447d90f4813b1bbc0838109013a087c3b1813d1062019406b940c827b1bbc084809d043e45a40838041007604f451d86e9055e081c3b18183069a0c4c16587b500ca5034436899d0856169c70883e11496356c20241838dde1c440838109013a087c06c81830c3e035e4ce80d72635060e37787110c320f2c100940c827f04249968e58820f04249c78107068e488409f81831cfa28e20c1c13f271e041c1a086ef0e2245a477c830d06161b4c36880ff056e0da4500818724da4db209fd38f020e0d04377871122d2472430f8259027e3be411e830b0da61b4407f83690b4e07146cc413fa71e1bbc38891c90c3e0964118829506820a1c08485e9013a087c2158755155a292c5128b82820f096c3778109027e4e3c8b4826d0dae45a4377871103063be404081090056005c01680ff020e3dbc93b8989048a15dc2e5861e83074e3c8b48183033b3be40c7c30f11a20c320c1c1090dde04fe72c809d889645f423e403ba71e45a43b94039a71e45a43b986ef0e2252ac8b486d711c600e44d0813f007602740c18369094a03fc0c74183a3861bbc38886d70da6115c2258183026745a49c7924904da45a437789a10dae12841f183770fba39f406c90dc813b00ec8b4938f0dde268409f8269068202741b486d302661284777830a826709a49c7834122d20d9206bc3e50b4d027606d807d22d21bbc4d087110dae005c22b87bd013a127c099829d052a09342998f0d145e187c50a92ef06a2148473c403ba2d24e3c37789a1027e1474388803b068e0d0498580d70c3e1a9c1508a99033a00ac00b8a6d0f7906761b483a708a6112c0ce40d7a2d24e3c37789a1027e00ec1a083470dae21b406b829b07fe0da41d384530896030ca869117033b3a1c73e819d1cea159c5ad8b0709763e621ffc7bd01fe0d9677c830a81af21b48b4938f0dde268409f803b06824c2c1a386d7250222041d384570f7a0d9424f8ef90aee035c38c83ff09b64b021ffc0570a6d0e9e09c83a686cb115c53c403ba2d21bbc4d0813f0e221b5c134803b07960ffc250849f0da60d921ffc6ef22d2268422485b924ca0ffa2dcc6ef0e22166c2cf91690a3a1b5c9d88b9103e249da224d16913f60ffe93983a687971bbc8b486d721ba1efa1d3ce7d1d0d0d9636b86ef0e2245a49c7818f08ae09b691b820fa3260d320c7cf9d06d100ee4d08269015e00ec09c845701fe3e7201dc269000a1294369844b03063a1c18e8e6b1cda39cc01d8e708307167c9af413fa44250b4020921f223a473c8e680af01be005c09c8e87030608847ca8fa7024304fc7c940398dde52ac8b480cd133600e2066c4490236))) (q (ReplayFast.packedGroup 6 0xad4165931b07f6201413684f713b909b603b807b04d90b2e0398a0502cb0c947738241267e0c340b2835e856b218c14682ad00ea008c43090c100e60ad44af8a0514161b8c12088e505960c4c04d8a5085971c8446e86492a3a058215ac28d10c60ab49a688ed0d2201cc3bb42b38eee1552156c075004620e403d8079201a18dc9a093030d7205843248d1d14161b64402807700f6135c4f4945311f90a3603a802310c620e403d8079051a40349a0930302c219241568d1d14150ab69a688c0851b250c03b80750046218c402807b127a15dc1468de5126a4b34460943d12710a36431880500ee01ec3358939259a4a4c49a426990c620e402f826925ba201403b807b051a0c6c6a6828a851b017c431826910724b7418d88ec84d3218c156826910c60ab436c880505660c6c15a89f312ce0a3215ac31b100a01dc03d9323263a2772159c6d90d2201cc158865728e60c7c18d8a2914321bdc9f88447298215d44a184d30d3109a641c880500ea01cc03b807b00f217cc134930302c2192450c894f0562195c18f823d267211444e992cd11fa3bd44f442ad90720c6c5028269260628ac505405f925e017c464426980ea01ec03c8f2b0781017e156805f130a01d403d80790566218c430883921820ad44c5900d1306536c1898d6111ba09a215ac2b310c620e440282ad00be261403a807300ee01ec158860721562d7c4c18fed047a25ec96e8161259a25fc4bb845126710ace03a82ad013e01cc38383c10956262c2c5929312fa12bc4bb42ad925e0b2c03a89530dc6019c02f898500ee01ec07785ff0e06218c40280ed12f64b34949897680bf01d4156805712fe029415688c909fe01cc02f892f0e320bf4361854f229a427c973808f1ac9017e156805712fe14e4464807500ee01ec4c192dd107620fc6c38865101625dc1e092cd00bd0ab615a82b3055a25fa15ac075056a260c17582c905970acc4bf42c9a74a287496e42b592fa232403a82b312fe029449782b124aa03b4973898b12f60c4c28583ce85674d3446442ad83d62412146c07700f60a2e4ee826da59a4a4c4e342018482425c97384e106264eec3214075840201d44644269a47a0582117cb7521a1080603a94ab130d01d603a820120ee01d4100822f004212ac36b8967111e043499488d8845f01d41008021098e234a100c8f700ea01cc100894b045e288c2db86c324260956120876a845f252c100831300ea13fc0dc807b00f20c94191831f064228d44b686e7241228b438c829d0d8e132c156808f27e60f34356420180ea13fc0dc8079040228d44a592ed263628b44948a090c0607ac10788531445083e2db86c725cd080603a84ff00e6252c98087710b6d01d603a8201041e22cc03a8201041e27941179293139d08be08684b12651083e107822f00421b5c26190d111a508be03d8077259a201c3fd86d727364344447420f8dae434446c420180ea27e44ea80210956130c08c88a3021a4ca203ac8ab00e906f6466860480eb080451188f709f22e3451a807700f600fc0a88d4d07ea29944b686e700ea28b438c8bfb0d8e382c97e8411121501d60a88a3500ee01ec03a80790d2219349048313013606f418689611ef5080647b807308b205444a582412062425c146804b227d07762e48c5280bf25ec4c5805f12f9075e9d780b8839f0c8485341c58db6316a05cc081010602dc05c853a831f1b9c5dd4133802a04ca0c3c021293d060e040801d114905ae8ff825a82832c940778b1c827f24ac0d5896e8267009c9198132827b0a7431241358dfa04d41b3830505e104ce0fc84ec8263020c5ef4121a916418c3ee4117826a0ad401586fd0bba267a07fc6d9120e167466d40cd90fe1bdc12d8b9103e20ac419a87cf02de0bc42468130817f0cec188924f017e496448c855b019a036c35686191ef23e5c37b82b1066a51545c981dd18a503369a680bf06220cec92c891924aa3de437b86d905621f3c005918707d2434c85585990d3102fe188833b24b224647bc92f705661ac47829250804b00742648c49004902766fb87188117075c0ea812d2245016608d8817043e39d2028c27b13fe095201dc0b1240100e611e8308806b1a540bf4021804252ac3778711006a18a4436861515ba05fc5668057007222ac56c8ae515ae142c02c40358c0a45a4377871100764cb4466803515aa2b6c31484b506e63f4a01ac60522d21bbc388803b265a23341b68035159e2b5456d8add055e1ba42b688ab0d4a2b5a01ad38f0dde1c44a16860522d200ec9968455006a014473e4035a71e45a4377871100764cb4717813901821f648a580c3006a0da436784550712006410b8d590d161814466942d13823984369801525f61a1a01ad169271e1bbc388803b265a11543148605119a50b42e080511cfa127401a85c509763e6456c405193820d1c07f8acc80771bbc36b811b1342112c74e8383027e03344d04035a29645a436b895d126604e493980af0186445c2b3402180421bb43888615295645a401a816700760144910942d243e01b488e91cf239a02c400c863b042e25ac1108fc11f7a0ea47df40518dda1c4436b808b1dd6027422580512659027601d86ed0e2218540b3811b013a39cc25a8b3e813b1bb43888615148d022e47d9169271e1bb4388803b0116046c30a914b0dae) (q (ReplayFast.packedGroup 6 0xac47b78efd1f1901be2e68ced03fe1bec40682b10bd2079c9329395239e01bc2d884ab0e0e21a43c8822b17090eb637d880d183d0e9e37d880d181d09b60f5862880a3272402841c3819a4d520c9d51d01ed024e0c994ab0dd6070c04987a30dd61b5c058867508f2454413e920704ad024e3d18919018e213c049879683871e8c0e18f971232067c949825b12aa270442d41938dd62d043e585ef0cf209b49d381932952031a1c5c0410f2d0e0e010935086ef3ca43878f2c86d301b47ed4367a07e47347634365a2f2130c01082f486875464a2a433b80ae4942190c675052e1aaa181c06502061b648688b2a85fb13cca3941b1a2760ef40bc40659a0a06c45ec80651b0618443838863104a0bf46b881eb274a35f41a98cca85fb4d345ab406599960bf40328ee5004215d430a86ed13d6390c2748d4f06b230ba17ecd7117b22ac40d881eb179e34ec5ab85032491019617e8d7117b235dc1818c8f040e17f403281eb0fa10c0e0938cca85fb0c0c66580210e1e183417e8ccb060600843878ab106420cec2bb895b259234ec0868b570fde399a19dcd811aee35f42aa864b1e110c866bb8bd900c6323a185c51b1de50c0e1818c8f1422332a181cd7717b2081c161925b0ebd0bf65ec8d770bfa18640c282fd0586193a17ecc8f1eb2332a0d8c1b1252634ea165c63d07d10b2686b809f0f8d0ad60b59228851b3b6c79685b51e890a2e65a8cbf035a32da10dcd3103d626d410d8d391bf232c461a8d331676008c18d86fb056234d4269856f1f4234ea10dc6d721a22cea107c40b23bd05a6191814b13c505765be8b790c9a2e0203bd293149e29dc9a6815d155201dc55c8169158a2afc1078ac7043618b444e8a9a84372a2404d850502ba0edc1f683ad035e068c1078ac7157e30b420e8505151201dc55c8169158a22d410d8aaf05162b2c192930118061cd4890428b9022420c2a3421b813614141f6932f08de2712107ca8902ba0edc14e850501364b0c1f6816b206905760ae8231155205a45628605149e4d3455f92cf03d620ec41090e7153505760ae820f0ba905760ae820fa69a293a0aeca7702d22b1455f8a890c0a293c32b8a7d05f60574563860304362af407b923b1a210576813829d122a2f2412b815d224501de544816900ee293c53b81b909fa4b0c865809b25424bc414a8b890f16361c4c640779512083c52784fd037201dc978420f83ea1b641454169949e05a49a68abe82d305a45658a89116a29dc52783251dce09041eb83fd011e0c340cc867c82d3017c38d8589051a2b1c54488b5115e29dc5278241063640c41668a7d03ce0ab407b8ab302d20c4c103820f072e2ae2156c241126d0a4e3d387af2182207c8b08a910a890a3653b86051512144c18d80f714fa0bec3e0428b8b6e293a136c43d01260a4a134c5f111bd078e28281e327b5073e02b8c48832f0ecc4188835107221f48ad416186c218c440c930c80f731cc79e4077a526046c04d93c480eb0f145b1863e80e7015c05f405f80ea073c039816105d6017c13494a512bd017e03a816105d601ec03b81cf00be008c16483c104da28a20b0c05f00ea0d4c03b8073039e01d4134828b141647842f4819702c2451c48b428b80ee498c02f407b80ee01cc02f807500f6008c1458a0b24c601cc03a805f00f6008c4af86e3039e3b42145c05f00ee01cc03d80750046073c8f085e905d6065c0b085fb122d01ee03d826884db19b417e426980ea073c1e0809f00ee01cc02f8a0b0cda0c0a03dc1e703d601d40e783c100ee017c496931911fd01e60f5817e80e701dc02b81cf00ea01cc03c8161249e4d3403d8269136242f44fe426980ea1b7c1e082b480f701d449683c1055901e637f86e1228e1c1444b8be1084101de03b81cf00be01d40bf80791462269c62290bd13e901e603b81cf00ea0a348f0407780ea073c16580750dc2058436f86e30d6a09a402f807700f601e4136895912e23fac1928507254a1364324867705d620244b2426d80ea1b840b086df039e017c04f870706360ac4145826d1172282c25b8bd713a50a2e03a86ff09364a4c624426980be01d414582690dc61b7c5c6897084d301d413481cf05974e84381860b0c5109a6145807504d2073c0bf89690dc61c0c03a828d8c22269a145c075039e0f0414682cb051624b48a382b107aa0582181c7030dc20582165c07500be0d4c16542fd91420582165c075039e0f0404f805f253e09b64968a2903d60b22134c1cf00be01d4134809f07820a344d8892d217a27f402b828b03d60b241a98a2884d3073c03a826d0db2015ca2982ad05961b8c36f82688597073c15ac0750e06451c2f482eb032e0582156c07515a6240c48886e3265509b603a805f0046073c0b3895f0dc609b43088916851b4a7c02f428b80ea073c1e0805f253e282a136c70300e909a60e7805f00ea01cc011897112be493c8a38160839f017c431883904d2073c136800b10c620e4402807500ee01ec14692dd06a60a2a146c07700f6275c9669293137d09b603a8a0706a6287a0e7c1cf269a002c9498863100a01dc03d884911a5073e9a688f081fb195c63881cf25c1033602b86d928e60b9c18f80fd0cae0ac414e823925da06348878d911f2e1ab435891c90c261e6c2cf80cd0fa509a6431805f00ea09a4011828d055a) (ReplayFast.packedGroup 6 0x15a497e91910832224c9a680f10832105401693c90db2015c0038073016a15a4602850705fe090c07b82eb00ce4a4c37e8c490176123417640b58102005401480b7077602d2078c02d27921b6407883bb056224fc2bc857502a604fc1ca4153805a16a41c280f1005a0eec36c93c9056224fc2ba857924f604fe78f93ee81e3001c039802d01e2264c2d186cf0da21b242bc8f1f033503c6039802d027e4ec42b48153047203c49d881f1000e01cc016913f0a5e485a0a9c02d00e604fc9d885690f4a00b40f880732792001c36c80f1016904fe0f8802d2792001c36c82970496357c36986cd0da2168405a83590952156485d40b59abe1b443669277242e02d419f4073805a0c8403986d10d924c940cf813f0e660ce40f2413fa64a00b419092fd03c901ce0a9800700e6019c016832100ae0bd439c8f79034204fc0bc8957261607920bcc90f0306495a09fc02d00e6001c17a890f1ef21bd439c83212792085c27485a10db21ccca0380f7027e05e43d192770d620d7406e830104ad070e10781991de1054e0168073287a001c6cb853e822f0d2463c402d822e00b42cf86d902a6092c12781c31f1a4a3435641c38d420b2a0a9c117005a166c36c864124a61a8c38c83dd04ad045e08b815306924d34309800700e637ea0a9c0070c324d345924117a69a001c08b92330509045e30c8007269a14fa000c00b0b760004a0d86f51ec500b600386130c32045c3c6806702a62e4419482f7008e00b45d74117800e4d3406681530b4e1e342bc85bb0d92184c5c883290c3213b400584cf1aca10cc1f48099022e49ea0a9c2cf07021864003805705fe073c2648f02819b0a7ca9f402d81ee081c63e4007819a054c1b8861926aa001c13e802d25c64ebc191891882b30bec423402d8c320bec0ac829d0386001c309802d0d421b641c78915060a1c6418087230fa6105c206948b21e606fe02091c882b319240038613271218642f481c30b1218a427d8159071e011c189820701ee431469141598c320bea016c27f25b234da003c40503864d341d3829d04ae015c36c9335240e1c6435683dd24a60a440168007037e4bb2016d31d03860a7436c840504ae481c35683a70e320f749298291269a00b40ac9027275e139c187402d853a1b642028257240e1ab402b81c3263a0e9c38c83dd24a60a448e8821d269a186401688ef05720c3c31a8d24880b0a7412b86d9240e138a1d3c6130fc503369d780cc83874ebc0a9832503850dc617d837085ab10142ba82b10776052636c91ed19b502fe16a8445081232f41a48863104a027c6088b17013602fc1b6859727ea079c3aa8cb8817f02fc65d8445081232f41a488690e86218c412809f1822052465b888309ca10740f3869b274a10420a4c14905a90a2e06a83f7074d052622282c3017e32ec2b685eb089232f41a486e11bf21c24434874305160524a3f869b01aa082c13091a085170a2c65f80bf19761114608864b0c0e32e2224c28b197e111405f85ab0e763042145c0bf197616242d5871b08aa11241458ba288ab02fc65d86e50ca24dd44138ba2889302fc65d86510bd6112422a869a889302fc65d86510bd6112434e8455909a20941348ba288930fdc0c58445058625d413180d525620e9a16ac2d5196911162048cbd05aa029465a44258bd61e4a208c6490dba32e205fcba305aa32d40f580be85ab4d3458b40bf817e02942048cbc817f0b5465b856d017e37c465e40bf882232e416a8cb7174617c415880bf085e32fa208cc1105aa32dc2128cbd174617c436b856d082204642c8882321820ac492a94db0e3232fc18986e523460804658442585aa37e465b44119746104465e8057196a0b54a908cb688231b5c2db8b1685ab0b54895833512f20b549278cb5014a1e0c65e42d5882232e42898c10815315f4a7e94ff0cca1b5c8a594cd0152173c16a827a882330443138cbf084a32d42b7840908223e8465e442592f2184c2b4441183d62e8a204d4ab162d02fe4bc80bf24b23044049cf790dae455c04940bf80ae02fc30c890f010e054c17a4179833e031c8fa86ab04ee1cc2090c057020a1b6401f817902410cee23d86aa833f19cc2439284810f021c090c1050675021e02b8087020b48cc33392390aee04842d38f1102090486a68844524d615dc91986d90dea0e141239276820b53442229233249e199c935857700ae1b6437a879f017e3de478c872f04fa24649318f0b033e0bdc1809149205646c46b38719079e125c1ec812080df1bfc0378104880b07bc62a43ff89fe2c521fdd04111d615d436c91e708a211cc80943e5a39e50b42d343d789720f5625e87dc86934a4c04f87070692304c89d809f23c20d2438383d5096e2a2a1eac09f23c232fc1a4c34909021b8404f870723c21bfc5e983d3065654346338a5705621a021a4c09f23c2126c67c870683774e9c76f93590a4606ec8ec8f0f0691021e37a941723ae0c945c6803f1eca14d40ac8f77010d0f3e36c88a6820f247c594405f80be041a1cbc05f072d034602f80d0825f017c09743cd80be41fa1e5c05f0e890f0602f9070875b017c3ac43a780be1d72115c05f231d041637d880d05620ba41898d89267215d424c90c7184101be1d683a700de0eec31283ad178a0e142e1867f05621bec67686d50b9208540188105042a))))) (q (q (q (ReplayFast.packedGroup 6 0x4160b38105269a2cca082c0bb0c8e2c5400a8b3902ce02ec0828ba90c8e2c5400389a7002a0bac8f0947b0c9a21a41438ffd12621d0c9d88313280610745ad82bf20520e14913410580ae059a05ec24103c502ee6568b37017a269c05d934d0206059c69781051a4e00fc3e6828e820b4d340818d2f02ce02f44d380bb1a1e26b44d4831b191230c41209031059a079c15680f7084a0e5a05dc0bb191204141928d2f0dce0c4c05e89a7135a30c4539862902ce1f3410481eb298603dc69382550afa484a082c4d505f602ee0dc84ff02d202f44d389ad05620c6c32b831f28e644ec69391db029e361c697864d20ea05d408e801923ca02ec539813d02561f3472485b6817b26b40828cad063e51cc59b814b017a476c14c829d1e0a10d428f40bd995a041418f8b37017a340c68783bd1b0e312421392ed19ee34bc0d1940f154504160828cf71b0e2cda082c105020634bc05e8d030242343c2858629186232b414e8c89055e1b9c0b3844317fe03dc2898d270ade1eb490e4121820a059c31481eb195a32241578c31020634bc37380bd1a064a4467b844317fe03dc2898d270ade1cf4411843724f24e92082cbb3018f001c21d80b4817b30c465680bd1dfe2cda05ec5170a5214ac2968b3702a213e41fa8a65121502ee184839326c102b60f58420810f02940b3407587861c3c28a402980ea00a4043858901060d244318839002a031a043c0bb010e005401492510dea00a405e8083015a0cd41588447155902f604180b5024102ee03a80ba805301d400a86ff017a01d400a802924661ddc57440f1802a2ba2056c075002a02b40788677235e2ba2078c0ad010e005404182d524a102f605e8140815b01d400a80ad01060d244318839018f2c841d78b1c815b01d400a80ad017b181c57440ad8dfe005403a814081230adc93e407580ea024405680150dfe4d3407140ad8106005437f934d017a18745f180ac812301d4041822f002a02940418029182d01d603a925501e101d607880150dfe181c07180f12156021c4e885770db242ac12390d3029e0ac440d83110dea141459a8ff100ea031c0489353278903c6043801524a2021c00a8c1301e2005437f82ff111503c600a86ff01e20b5496340f1802a02fc00a80870692218c5af871b06c20c0c6608cc727ce330a043d13b010e03c4082817909fe020c38c8015017a4c6c37f813e82f313fc04180bd26362f8a09fc61b10b1041689d80a5010e29cc00a8c1681e303c4837808281e30c4419e8087802a2ba489d808701de02ee00a8b1c810f005404180bd03a61bfc17b8aff163e06ac5684083802a019a03dc6c90d9a01ea03ec03f15f501ee973872925c900a633391af020900561838029002a001c37b832b0562111c16a8aac80c31b8c3708b0a80531bd45f380150db206c48f840158052005437f82fb171d01668ca8732805344ec00a93f1005206bc50c81b5268900a6014801514324fc41958cab10ee010c7cd8199269100a61de8015971a018400a8029064a4cfc37a8f652249010e13c92d68053005402c84e3053a531419083250f3251541a19224802b00540118af2802b126c00a802900864fc4195807b0699010e24d80590dfe010c00d810306f644741404043820601640308cab09361bfc1cd807d223a50b40219491119501f602c809f1bbe06c2014ca1904f2126c76c8015065632ac37b806100b2040c37f8029003200ac017839b1d4a4b14440902b22c62052014c6f717ce0c6c1589106802b126c50c806100b2009c00a802900fa020c0fd89011db20fa41c485011ebd01865c680610fe6021a030c061115a0cb41928feb26160e4c293406180c2021e37986ff190d01865c693f10e820ccc17e925e80b34ceca7183252255003e02c80bb0c32021c0078f590de21c44008806101820cec078829080c302ec04386d922ae04fa007c6ef001e1864626400f80b202ec04386d9004226bc98e813f0186003ca2e8060827f016430c80570cdd018605d8059263a186400881fd0b521684932857b226a092202cc179004204fc05d8619089e07f40d081890e1a067c02c84a90d9e13a469f91f70611016698d81791eb2186401080bb089e07f402b813f033e353c9ad829903124df40cd8629030a1b6428284930aee01640618433027249941118b2c80b3066c0bc8021098614147ac80570c3204fc05d844f03fa067c6a781890e1a01849ad8299010e06143478b5b00b1066e30c8179027e066c0d0c3411425066e0c481791eb202ec30c81fd089e0614010870d033e353c030819b018610cc87f83852956449c77c90bf0951066e0bc8f590042186405d844f03fa067c6a780870db21c640d086cf0b420f7c0cd8d92834305e40108619017604fc36c81fd0e1a1b542bd85770915067e30c8f1f090a02320cdc0bb0c321b645f8418384d60a320bcc0bb1839054e36c857522e504fe30c86b124920f7c924813f0176021c30c86b10d5616a444485a124e249941f586cf0d920a44a1b413f81763d642828ae881e302ec30c81fd0db2390c4c98575070a07cc247858081771b6438c80bb0aee02d205dc02d0b4202d41ec825c816b00b49e480070db201cc05a80bb0572191205dc0f125fa1b64003802d279201cc05a85690176102c3d187d30d5502ee01693c90db2001c03980f1016a) (ReplayFast.packedGroup 6 0x218c412826902fd007637082eb0db600a436c80870ada027405b804b2556007205bcf6905d60b0c71382751c4a1c2411a409d8db600a404e814d003902764748b76809740ac6ef401d8db21b6c0148087003a110c0254087916e368a025c6e105d63da42b6834910c21cf415d90ce803b35f43288d78802f1b0c36d854f0176005c00e9523016e00a41e3894512a2250432a8e48802f02ec04380e10e2e012c00b809d205643f413b835e813b031468d810308ed005e04380e1009602ec2a791cd21da365444f8019002e0a8c13986570271012e36c86d70c42021c38b86d90dae1b6c02591a7013a279c1648e328097153c083919d00961b0436386d70aa1041e36b813705f636ea082c7c70139040e42084170d51021e36b86d90a9e07d404381c71b8d021e04380b881771b6436b8620810f1b6404f86d7010d02e636b82fb1b9d02de2a786d71299012e0258094815b1b6416e82e5091a385c71a8e2b1c621c7410640958db21b5c17180878c42377a025d2230221011e25881208087010c47d80868087010c6c380ba8087012c1618043008e328a021c103008602e49b740438096021c0218127193d010e056804b0086025465040438096021c05b8127008502de08a80868087041402189a7020e02dc31441218a16058205bc10302ce180c05b4043820e010c0258087299a452c17987dd095604347e78b8b076e10746168b14820b010c04380a90096021c0828115824e2c52082c50b020e010c91e804324ba040c0b3804b134e041412094db011e095c1898724820f012c64980868087010c0258107010d040e0258043010e040c083c127194d040e0438587010e265c0258e430c2a3b9400786f10dae040c0fe816d120d040e029857502a608540f9816d127d02ee58a80b9812a012a056c04b012a02e458a404b810e02ec056804b02ce265c72181e706da13ec3ee8021095613bc04380ad0096059c30a8845131e248c611404b810e1b5c86880bb010e0084261862903d612ac025876315d62c0459c8b2d020e28844d3800b053a2d6c1498b2a81772c5405d84450a06492404340bb98de328c0258caf015a4d340b38c0f055e1b9c05d87ab020502ee05d88070172328422194390e7a0edc411826d0b2a0db45fe41038dce303c05d8821106609b422f8a20817715ac2b78ca901da1b7412e8ca10c920edc96940b7851e32a2056c043194e010c642804b015a010c598804319e2021c01084ab1a46342437386d728a633f428587dd021a06a49cd84d115460c4c3fb83b703464304615889b25da197a056cd870159012e021804b194e021c081804b0e9902b60218b308097010c02580ad1855012e0438103001e390c6a78e5524ce3004a168873009502b60438103001e176c010404b810e0084375810306ca18a436b8e43135e15d49a685f90fd21d8c09f4047810e049c6404043828e010c5998629009619540a38121010e049c58080bb0042010c05b85ab00a2081c023870f015a059c00789a70bee155483940ad809619540a38121010e049c58080bb0be20454056829d134d051ea55808681733e2404340638b56018a021c043009702dc3b68086808702ec0258087249202dc0a380b90b56056c1898241014611fc1fe830d02be010a0adc147134e237443c88250ca202ec05b816902b5012e0a389a70ca202ec02588dd10f22c54412934d02b7059c789891d0791012e0ad8147017602dc2d583130a72021c120847f07fa226c18680c104f21d24288909f00963d8490b416981721dda0adc08711f6210c0434147817602dc043800f028e075c0ec4075853a008436b8074828f021c36b80bb0e32003c0b386290be2051c0f386e5238a208c860815b29b60ac41ff83130402328c8d18ca082b720bc3d98087001e059c05d8c6f1e46192428c9154828f18a4043800f02ce02ec2d586d7028e09a458a8823249241dca2982412182328c650881319aa468a0a3c087001e008414e902707164e240a340bb810e1b5c05d40b782064d3458a80b7269a040a05bc08715d6040c00780210b5602dc2ed413f80420d04387854c816f003c3758867065602dc91992c482433a3c04341058c0618a205dd0d115d502b605686270d221c6c2d585550b12193404381ad0c3e062c2ef877320e6081c101820503d60c641198682815b1b9432681cd104e4dd204ac127010f02ec0908087069221848608863104a056c09f871b020a02b405d88bf04824d340b3808729b6023c18987550d66079c04f8590810f04149a680870175023e047809529b60ac46b290972426053c085415b817604fc36f8105015a303c1a98167246615dc5398c2702b63094285816922ce44a443a83d1083a0c4c17c8c2282d304140568c0f01760d4c0b38a7307aa309a0adc105015a303c05d8353287a059a09fc10502424d349b74121820a02b405d83530c8d041605d80ad162a2bac46783530636059c0638776815b02b40908b33017602b40908aeb020a3da458a8657047208c4a39831f0692218c41c882505d64fd49d28811259e0db40f389a7076e03349769289221e1eda056c0bb020a3da41a48863104a162408182eb1a5202b49d24121817604147b4834910c620e441282eb024215bc9fa93a506da079c095c7eb02b5048605d86df020a3da46548d4d19fe4a4c67994b50fb9)) (q (ReplayFast.packedGroup 6 0x12e00b90d10e3213f45ac4017802e1c5c1934025a35a046200ec3a90085005e00e8017086e012c0124017804a010c00e80170d621ab46ec83a3075237543498dd2804b376c02c86db0dae01e46ea8043004a374c1ce805f1bb100966ed8059004a12346e14025812a1b6436d8ddb00f2375402d8087154a36fc02e80171b9a0164283801d0db21b5c36d8dc704b600941138f85038e377c3a580290b9208346f091d910ea1b7c2018bcd01a2326a02dc5ab0db21b6c00b8dcd00b200741f0804d07b61ac43568dd90712375c20c86710b92016c1f989551b92371c1e5817702f63e5c6e240878db61b645528dbf002e373400e86911b8e096c8c6826104be09946e48dcb1bc219943ad40798912016202fc5530991016636086c500be128c02c880f0039017e02c86d70db6017c6ed84c9086e007202fc0170dae1b6c0db8dc101ea526c9a5825b1882010a02ccdcf00f2370c02c8ddb0922375402e8dd91bba0fdc02d86d700be374c85287d705f60b6c16e80871ba1017e02c8ddb00f2370c6ec8ddd07ee016c00e86910e2e1b6436b86db099238bc29c8565232610b49178dd10fda37240c5805e810f005c0c583c1075a098c71040798246007400b86ad0d621b6436b84770b8e188202dc01701aa373202cc71709561584025c6d70db63122012c0252666371a012c0171b990076676804b1bbd005e012805b002e1b6436186d70112009400e805900f204dc00b86d90dae0e6431286a71ece3c12012c01d00b21b1c02d86c1010e0ba41a38079026e005c38b86c30dae1b6c2f18399092212742b18c49004a3914782804a811335643518624810f016418f801c80f3016c02c801d002e1b0436382ed0682547a02dc059003a005c363805b0b9a01e40448087002e1b14765922108ee007438b86d90dae1b6c6e18dc5260e046c9e186250a461322044c05b00b2007436c86d705ba022470b813d03e9022602c82dd003a005c02d85c914321b6436b81e7027a18940e280ad037501e602c805b0bd207fc14386d700f201dc30291eb0691021e1a38345262501e602d801d0db21b5c09e808480b701640ff801d050e1b5c02d834705ba01e470a8e05010e01dc302834910d21e4411640878e2e04ec6ef90eb0e6d01e602c805b05ba00741a386d90dae027c03b804b0a9e07d40e38e0d1c0204ec6e390eb1be9016e02c86d90dae38cc04f805b0a9e1f3202dc6d90dae07d406440598dae0bec02c80b90e2e279a02cc7170db21b5c36d811b0209012e36c86d70f99007602580590a9e007202cc6d705ee1b640fa89b31c2d012e0258be90551012e36086c70dae012c13b82751725012e00e854f25324bd4815890c803b1b5c36c86250f9a021a00bc6d90dae005c30e80170db21b5c6d380891c660d1c70a83411c6e05f436b801d01ee005c361809d052a0164061950d0096129c0538e49271241d403c8e251bde387402d8037019602ac32986591b7902ae138885e80b3022400e809d1c660d0400b953d0d821b1c906805925ce012a04ec6d90dae3172044c0170db21b5c6d3808785fe38ca025c6d70aaa246c724401d802e00740258087013a1b0c36d80290e2e045c43187f90112354402186bb21d235ca044c017003a012c04386db0052045c43487430d864afc053809d20ea37bc055853927123894313828728fe1a7c05b80cf07f209bc044874f0e961d4c3c387e50fea198c21486df221a07aca1740b78db602da055c6c30db600a495f80a7015602de1208c3a815702941a486db00521c5c36180ab1b66362c1e886bb1ae502ae052834910d21d0c36d80290d864afc05382870d3e0f4c20e87170d960db483a83ee813b005c00e804b010e1b6c01486d90d861b146d08d49022e02746c283d10aba35b204ec04b0db22d9436c86db0052368436f8d49157652d46058d6c810f1b6400b86d71b4d012e00b86d90dae369c36186db0052005c00e92bf014e012c4b08e49271238942da8a011c7501e636c8ec880971b6436d8029002e012c37086c3003a4afc31382870d821b146348eb71c7a18fc1f886491afe105c7208e3b093e0d5c25580790e021f5443188690fce1fe43a183bf06aa47bc6a5404b8d861b6c0148017003a4afc31385ed009639246bf868d082e104c1f88e3b1c7a0d5c03c8a8f0fa901e671d8e41214a377c9518e38809717b437086c30db600a400b801d257e029c143871700962284431882500f219449ab858f083a0db41f7824d188501e636d85ed187e092c03c8e1c809717b436d80290096218c08b404b8bda1b0c37086db00524afc05382870e2e2094025824d0496387403c93570b1e10741b683ee8097209436186e10db600a438b804b0d76312ca5a8a7480971b6c01486d90ca20834789401d8db600a400b86d905d61554724801d18e23874025808703d602aa043c0870caa192c6d4404b85d61b6c01485551c921b64025809d1b35012e1758c711c3a08c438b8f690692218c412883919d24fd4967836d076e41d41f6401d802e1b6c01482eb0aaa3924648953d050e1b64713801d0096366c6d78dab0dbe4d5c630841d16de26648e5888280971b6c01486d9009602767f28d9c80971b6c014804b05d618ac7b4834910c620942c881e727ea0db441c812a809729ec5b8401d8db600a436c801d0caa192c6d48f690692) (q (ReplayFast.packedGroup 6 0x1bfc0049109015646b407d4009814a0d24431809f00461bfc33081e704820ac43aa90970a26231c17f809907760164092846b217e0022055c77f015504f611f877c816f1eec02140ab86922184860809f1ac245b481b86490331008e01180ab019e2bda055c353016d015609e805a804702dc011834910c6209404f80150b124e941068055016e008c04f834910c620949d28861218220e4158915b019e1fcc73d4055801602dc011834910c243044318839104a027c1618015033601542b793a51c7e1b7c3268895102222a40f48507031607441db873d08821334a84805a80ab02dc011805501562bda02ac0b700aa008a0cdc0b700460d244318825013e179c9d2805518c902de0cd80b715d1066e949802918422ba460880a5182a49441a482b1111a06cc02d419987ce016a0cbc4c50041064e192830c8313033c5b541818016016a068c0d100b505f6175893082f711342874179856207bc11e92950cae084a07cce8108ea15dc07c4175898a43c4010913b05e9059e1a88042802f12c40868b8a8003005c0004161802e45ca0afc0170d31056e00b8a2e82a7005c16f414f802e3d420a6c0172519002600b80088297005c7094147802e364209fc017152504f600b94528277005c66d4137802e16fa096c017091d040600b81008257005c9c24123802e4b52090c017233103e600b80f8822f005c8c54115802e4242088c0171ab9041e00b81e08207005c1b140ed802e4d8a046c0170da9020e1dd94db04821ea4787917480e336e461c404f8dfe0384041800305f6013c8e78f0300ae1322027c6ff05f6010c0278003095612fc2598a9f1e9a2902027c06101c2013c0339233000600a4155404f800600a4027808303ce02fc076872c809f2a04001c083239e361c041806101c21bfc1c08501214201c4001804f223211b417d808d0c463c1a038c017070249c42bb862300e20e1c31986f929d501c6038838105f60dec0219265020e040c2d881f72915041e00b88eb2216112c3a84083819e020a07ac0170e31020e07080610086020c00b905f0aee3794014872706fa0db484c9233055601645768afd0966478443191c10ff23b8c07a408381c2020c7988d690dfe0184311408381c2010c08884b300c21bfc5e2836d20be020c33f8385020e1c1c43187f923de016c27b80570302118c220913f0119044602180e10222015c54f411180c22d14070804300c2020c37f8bc506da04445a4801720be0a9c21190c9023104465a1905f0106327438188690fc212cc5bb805716ba108c1da41078106038482f80610dfe188c64c85a30ad6041c381886910c220d43d98b77161a2dec56f8b6f2966455438e948c820f020c64c80e120be1c0c2ab80610dfe03845e286230b461b440418c9920be010c08380570222045414391e304b504567a493570846363a088c17f161e2dfc1d98b70820f417c0418c990e06218486088631072015c063410589ee016a063ca5315ee456c68f406180c2038405a82eb25264d340218057153e0414444836d0016031c383410581c2018405a9293269a010c02b8acd153e0bac0148c990e0221a441a8af715fa2bd41d98ae6818f218c3fc8a9f020d018607080c701c215dc9498029269a010c02b8a9f020a17a430980610e020444108805b15da2bf41e88af08223010c070805725262a7c0828613269a17a4030870110c61fe41b6800b020f016c8f78aec820b03843c480e12526010c02b8a9f020e19240148c9924e20db402b931d0e0a016c43188610ff2430408241078aee13a419792e8820b00a48f78119128e310a081c04305f616c4275949081eb47bc02d40ed8dbe1b8c63f40e1814a035694980d500861bfc0148067196a050460b84b301da038402d836110c503be076805a81ab03540778023002a2bcc62f86df14de30e4a5a805b18160b12077c0d50046361c57940e1a2ce325206ac0cf002a008c5b6804301c2021c06780d501de03cc02d40ef8972459c43090c10046343494e8947083a19249718b6881c3021c067802316b103560118b59153e00540118b6d22ce21ac40f886121822c24068805b13e2458494e81a306264bb45b440d1802e455a067c01721a1016e00b90d100b5032ea4580428193182402140c58bea010a061c08f0ea902ee04d82510a0a0ac41dd8a0d02963d2a05cc3190f860a2a05bc0170b6d02b6307804281570c7c01f84d523b63d1c158865728e6441c83a814f1b0e306a04ec6490ca2064a04ac37300850246288833704821d54458844d06b5012605a8048811307549328248810f005c8644079a466283c2bb844b0a0221ec8b14065a3aa04c2031c6f517cd01762fb819680b701745aa8b1914862bbc02d806315ae00840218b4d03d612ac5e792930435018e0108b0511b6003c2ed8b5300ca2b5c02f8b510c9a248c2aa8b4f00a2018c10385f70e1e41ca02fc00f0042176c0b4405d80b62c6446d8aef002a03bc5a680c700ba0aac5a8405d95de016c0778b4d018e2d4c58c801500ca2c1437188d70c4e1e5432682eb12623ff4381818b062a21a43a19403079a010c51380571695016e58c831b024e2d445aa805d002a016c032405d969a2c6400a835300ca2d4436f856f0e122b5a02dcaef06922184860886310720ac48ad82d5169d01662c2802b048e0adc04882250259) (ReplayFast.packedGroup 6 0x1bdc37580090281014e039807d005a014c398833901160c94049405380fa1a84029846480fb01f4039807f0d5219cc35887390f4501f6040808700fe1bac97b807c8103021c03f92f724a201fc358877525ee0c948eb918905424c2c0e1407f8e7201fc37a877480ff2464043807f01021d1c0c9925100e71d1c03993b4814f04fc39840a58dea1cca045c0cf0149014e05a93b5001627ec4aa808b0b7600c404c805307d1020e0668337010622c2052c06f0013021c004404b87c603d2003c007009606fa004c009099231243e480cf00f2046c73940099b0e02949488008814b0a7400380a50d5a1ac431085c701ea0e2c02182fb28b611c4a4540a5853a02940738bec814b0a740ac80f4801303d4003865728e60c7c11c92ed0012443c0c68112800300045e3409f8002062204ec001013901f6000807c812f00040ae4077800201da047c00101ed02260008afa80f3000486b406f80022c92033c00111f101960008ae280c300045b0404f80022df2019c001170100a60008b10802b00045a34003819e2de4000c0330002361c014400180660054001804f01c20c6c1dd80010482030c047844d13f6427c0f180a72266025c2784001809e0384158800306361bfc00a80610d9216146028b930002013c070801500060c6c37f80e30c420cc419d400180c21b24367804f01c20ac4001831b0c92045c189800080c3000c02780e106361bfc158801500c2006460280650c920004189886e80cb013c070801500060c6c37f80e30c420192030c003009e038418d86ff01c60054310806100cb1904122833a80c300cc001804f01c20c6c1dd82b10c920004189812b0a6100060008d6119b9013e9a6803380c200cc00a86ff009e00b4311404f8006018493892e900664f242bb91ed246603fc027406180020354001800106362c72025c04124560ad2019cae9000600cc18d806080672be40788afd0d220054001800115e6015c2bb8af515e23b8c079948c802b000400a803301a901262be827b042e19ec32040338562000c2be81230d7e1bec0468441000615f402d8029069221848608863100a005400080cf16da16cc02540238afa548c05880c10476149200ac057000648cc02780430692218c4028a0f0df6027c161857d0b560054974927109d20dfc54f844f0c8a03fc483814b024232348fb81c9042a05842208ce700b60edc803907920d6135c1338768802b000c0278a0f0afa00548f680230b8e076c507923300621adc0989390804701947c640158006013c0118029002a01bc001804f0dfe0b9c17f402386d601e200ac0030afa264c30994ff09d2144c8fb4003817202dc0118015014a000a011c0b700ce15cc0018067002a02dc37f80890cae51cc0ab80330092008a019d397006607548fb8031000e188ca0440898006019c00a80b9016e1bfc32b83bb011208f42288c8b2a2102260018067002a02dc158865728e60c7c44394470c6a0bc436480891bc9000e0018067809e02e400a80b700ce0296158857505aa048c3f84067802a195c1589325063e51cc07e8067017202dc0929389018e029436482f1263a18d2063c11b0692218486088631072075406381f1026a05ba052c6ff014903f69a680b68177108c0214067816e4d3405b8125002a001c1a48861218202e407e800b1326016c57b8afd15e22b2457a4015802a02e405b80b524a1005609280b7002a02ec084934d00ce0b545938b21071a2c7a084c0b701760494033834910c24304431883905aa0ac466f40f38a16016a05dd2510173015c05bc0b7019e000457940b7816e0494067800116d902de06780b700022d9a05bc087019e00045ac80cf016e0bac8f0886b103e000405c947102fa192405d9293167d02ee1898001095e152458e40b98a16060205bc2eb23c2218486088690e861b7c0678001002a02dc07082c3017646143ca94031152143414488e1017102ee067800116d102de067800116b1008e37f8a02802b02dc00a80231731005601180151709008e0118109269a02dc57280290c0e000a011c109016e02d405d800305620fec0bc8c0500462fd437b8335269a03cc26740238176000c1a488690e8604241fd8043016a05fc0118857269a2b7205dc109016e4d3405d40b782124c74084813d0dbe008c02d850b028602d405b817e8287016c28591af0c920f5c20f413d804614e4866805b058a2b32092d2930051042600080fb819e2b6a05dc02915c902ae1bc805a814b188c2d140238002008c0438bda80474d3402b8ad8801351cc27a944b031a0bf2000c0230dfe029404f834910c6218443587f921821dbc021800905624a4c01480ab010e002c54f800100b602ec87480fb02120a7418f92ed156e068c8848143155504269f280be801302941a48863013e008c2c4800903ce1984a4e810906da27ec09280230562181c1a98241089a11ac4b9858c824b04f479b809903f10246158800b048248c2004c023001204940484009824a4a4c06780870011020e1dd851304821ea404188c71d1a0f1433484330835049601185890dfe02ac14e91c901ea0f8c1ee89a50d6102ae0678087252600a4052809f004602ac2159109242a094c1a98a4a815702941a48863013e19840f58ad9014a0d24431809f0cc207ac56a80a50692218c3fc917701a1002601480a50046)))) (q (q (ReplayFast.packedGroup 6 0x503403b40258046002494981eb004a033c52040258002008c0568009252601e408c80bb000e008438783670002008c0568009252601e408c80bb0d22001c17980210e1e1a244fd91cf019e018421f88992129008e0049293019e2b5200ad29300e1002600a810d0052000400a8007021a18149498087021e1a44010870f05e61c340679249004a235406b8105088600f4a06860317fe087c02f8a4b00b20904004802300924cc45e493350a7601fca2f840f08720d1c1ee850b02ee1cac4c882ef1f1d017e000860503d60084255809506dd00f6000800705e64a4c06780d7055e2354302805f1246292c7438a490bee1ba49eb4015807a018c00a806f019e4a4c08d80778002001c010870f025201ea037c001000e4c6c179807700de033c45e805f020a248c56f939b08862b747a787f680df000401084ab011e021c02a89130886456449187f710022f743d8806e811f000401080070e1e528c56c40778002001c17980cf159d00560678063007a000401084ab00ee272c3fc88190ffa1d0c04380f5020a000400392930236008438784ab025201ec45d8ad915b602ec061854b0a861a6c34f81a7034a142400a407b815a39da03bc44301a1018e01e80cf00c501be0008021000e1c3c5108d6f1bd9018e00080070c0a0bcc010870f09564a4c08d8a3b11220abc9f58a4712461dcc7438a490bee3ee201ec079007a016e0678af0807b000401080070e1e4a4c05d80cf159a046c056803d239a39da01ec001000e008438780ad00c201b47f04029819e28e2003c09f00024a4c06781bd0052021c037803d00f62bb448a800700ee0e3c8878aa512aa06441cd8147019500f600080cf2526018c46a806f001e2894576860d05663c22014c00101264a4c0678021098a027c0868025005202ec04c800f013a025451c8077154a023a014c001019e4a4c049809f00421314012810d0dde1c4c2f484ab00b600a4007809d03d6527451c8819007a2452014c00100c6033c949910900421314012806f043e12ac014405b8002018c0679293013e442401084c5004a01bc10f810d09560254a06800f0053293402d850b0051027e0679293023601bc04bce67285a473490f911d1f863f1c059801b01ee0e6c7e24093819e01bc56e80cf012605fc56680cf2526046c0de80071ccd024e0679293037a046c03780630d2203147e5861f159a22f457282b30ca23f3203bc4c100df0004067929302365334037860d012501be00093d10bd2033c949806f012e027c03b8ad4813f01bc067808715b1025e000806f180203ea037c06f03d6025c00081eb1802000406793cb16b1025e00081e727a217a46008063019e02ec04b881d0e862bcc34f869b18a20a1c326851116cd025e00080bb024e0084255854b03460d3c1a5832300020c4c9e885e91802018c0678af311ce3144584829b031e116c5b3406f80de033c949811b1f3e473c733406f819e4a4c0438025012e000405d9293024e4f442f48c01019e027403b91dd15da2d0c58186dd0dce1924037912e813b4a4ca064099a52610aa04bc00127a217a4600929300c6033c5b680771691024e06792930856399a047d1cf1df5022607180f71fc101e60cb800080ef000405d80210956025497f8819106d019e0008a111eda1bbc9498575020244d476d821f040e035a032c3df01e901860568f3880b702ec4e1404f800202b4064842b001e5032019c0e31e4d00b601680ed01e63c5a016cf2101ee3cb2014c1052491007e7db93ea802b09941154001a526000406780788003007c08980ff0002033c014808700c2019c02780150066090404e80770536019401686dd266e0c8c04c830d04b2051402d81e710061e9c510407781fe013c0438015019e00cc120809d0226000401486e704ae144404c81e706262522027c1130212033c027406f8a0e142c055401f819e0224037806300020bea006c0c723dd002609981648007033c88740018562049c06794730cae0c7c18d80770df6000400f80f523124b448a2800d0172057ca7385d10269000609380cf00ee024c1dd865705620c6c11e8231001200042ba81488003027c000800280ef0c7c32b80cf28e60ac406893892526046c37e813505e20654a73401f8226195c11e83bb0562007c0fc85750275007e089865703ce033c118800903e2000e04f80030f9a045a00ac1130012033c019809700c2007ca3981452526005403b80d11d164e6a00fc0cf006600a403081130012025c0019293002a023c0688f3b0a16110c317801f2881023e067803300521b9c033808f107a21f438f850b01a1023e4089341013e023c2b485e9017610c40684117812e1a0a04cc24106120adc15c889b013204c2089c0cf00dd042600480ff819e022207ed13f0119010e1d8804281ef0e7402140f3874a010a078c5fd008503b61d5804281c70e8402140e186ea010a06ac4b5008503361cf8042818f12b402140c38c02010a02dc15500b5030626f805a8173137402d40b782a2016a05ac4f900b5029e229805a814703b40a7407580ea0022049d13b24bd022e1dd80c2810309fc16b407f8cae067203ed249001101ee37793d480e70c4459a4053aa461cfa016c691011e249c051400b819e00b45749263005a475c192800b0dea029c8c4402d805a01ec3a385d701e900b603e802d00a6) (q (ReplayFast.packedGroup 6 0x8403080f30956006c0998071012a11a43fe8829003d00ae8d59395230649940228031000b077c9498004803b00ac01380190216091c320400580ae02cc017801d0736003c461816701ba001401c8053015e00ac00c80f51eb6013c90b9127048e00fca7380cb0182041a027c0b3005e00741cd8057000a00e40058121019a013c16d8f8a80af038c00e861f00ae2e4401e405780ca014c002815b01d5014e07180b3005e00741cd80e901b6059c94988c3001e167c2f08074807310f4163401d803a009c01580190afe0324017805318b201ac01c808d252603740748215003201ec01580ed066a02846728073019e047418e809c807300740298215003200bc0138c59005615fc07680c92a3e023424b8073014a339403d802f004e006401c81f500ad028605994f31bc6427c0fa406b803a014c03d929311862e9400e807b2526230c0b3806b00e71264088406b800a00ac9498019023e39f404e4053803a01ec076800500a601ac24c85cd014201d403940a1805e01ac0298495003a1d8491f8121062d01ce01281f505c101ae00e807b00d64a4c461406b82ce03a406e816b0079015e05980b10b92378c345403d819e00f2029c02f0032009c015857f019203f200ec0c901ad001607180b3005e014c1cd80d901ca039c06f85cd00f64a4c461816b0b5607d40338e9b000a007475e8e531dda3b4c7674005800a01c42308f1a80a7038c02b80a300e602cc05880e701be059c94988c3001e1a3400c8027005649ec06c802f01963e2c0898c59011a028405393bd00a601aa089c02b015e04e202bc0e701be059c94980571185028e07380df02ce00bc01580270032032403d88c308960452039c0e701be03fc039807b0146059c461844b0222044a051c0b3005e009c00c8761247e44fc051407381fe000400580e701be02cc017839b0c3e059c2cf811300e60282002d293000900ce0198f1a800b0014067811a806700cc79c400182ea00020a7c2370001001e003817a815302a4000400f801e00020a5c30b000105261bb8000828f001c0b94145a99a00020a1c407000105062d68000827f001c21d413d800e380a09dcda5000104d6003816c8027001c0094133800e2c72098c0072145004600880008257001c9084129800e1dea093c00722650496a5180008247001c94c4121800e1d9208cd4af0001045e00391fa8227061c000410f800e3042084c007163d04060038b1a81ff4bac00040fba7fa0002079d38f000103b68a5800081c7214400040d78e220002068c70b00010336378800081971bbc00040c98dda0002062c00715fd030e0038cd6817f001c46240b9800e3332050c0070381027e0038a82813b001c51e4099800e2a1a049c007150902460038a8a811f001c6674083800e338a03fc007175501f60038b2080f7185400040798c2e000203bc00718f501d600382a480d3001c5d340638e1e0002027c715000101360038c168083001c63a4037800e334201ac00718fd006e0038ad0800b00dc0008063006a3f8431c870f1fa203347388fd7008200148a58a0107d10016738911d000201d47df80351fc218e47e88e71008200140668fd700d23ecc00d80450ec23e947f182211da605fc2d5865107360b440274035809a00d47df8075a44239c2026cfd71ce2038ca168fd0806f50b47384035806a3e948e78e70806b000400381e7044e00d401b8e71223a006ca1481290b4a26ca01bc227006a079c2f4887100ee17640268fb3000a09840e5803700e900d614385e90d5e00d47f1407786b221c494990b080eb001c0319243041500de01b87850f0e1e043d081ed018646d2038c007017d01be00080631e721c3c79a4067800e2e12031c0630eae3c02031c0072526018c7e3825300c63c0402080a080c701b47804061800e094a02fc007164d00e689f803880b3001c610404f800e2ec201ec00715d1009600382f480470e0c0004021800e2c8a004c007012227ec04140078002001c94980cf0236008c010870f05e612ac02c800900be002c03a84e3298a01f48e6829d004a046420e8649007a153406b91090dce04143ce935d127500260008059000e4a4c067811b004600843878009001e138ca6291cd053a0094032803d0a9a503402780951e41002600080cf0012001c011802105e612ac5268b0f00c22da40f5809509dd018600080230012001c06788f3252610ac02c811b00421c3c0c28e7701e2248c5b840598002033c0048059001e2be202fd293019e00245a24059819e008c342805903ea4a4c067811b0046017c02780ed1cc247347d2405f8002001c0fa9293019e046c010870f00c101660fa804900be50b402c40619cb23ea202fc001000e4a4c067811b004600843878fa3009e40e202cc001000e4a4c067811b004600843878e61009e3b1a024c0cf0d0d00f6000800705e63942012c001053a0084003870f09c6473401182f31d12409a011c00129560004004817f001e2b6c566929315aa0004003800902fe008438784e3239a01f494981bd02360f7c04a8e6a801300249a680228013000401e80072526046c0128023001201e408c869100421c3c02480bb015a06140308065113216840338908809300f4949811b001201dc576403d80124a4c56a402580464d3400492931481008e01180092526009461c80cf0236) (ReplayFast.packedGroup 5 0x11c0384013a52601c400a84b1002203d405d8b8b020900269498047013602dc0048013022d005602d9293004a010403480370022040400a80b90c060a3c04d8505011e427c0458689028d00569a681008023018c067805e801302dc05a8170800f4a4c013810e8007001c001804f0096008a003c003009619442d586490022001c00e8039001e00240fa8017002a021400f802c802b194400180070022007401c800f01aa005432485ab002e07d4004804b005a014c02b8e2d1d762174356871d02523b1201cca7501aa4a4c03840178562005a00fd38900ae160c320401d8022000c02585e90b56192400e80fb12423e342bb83e52712280476b85b5003d0076003801100061924004804b0bd216ac158801d002e007c2da8ed700ae160c1c84017809e1d9c08186ad02460e6a004d1cd24421ab2003c011000e003c05e8008800f194404c8649000600448ea804b29b646bc97283310482001c0228ee1179229ac09e8e7c800f090400340118caa01fc0089293002d00b675a85b51d7d005e049800f018601c404a80d5132a164a008c6510caa020a001c6550ca21924001860502fe01fc354841d0022342c9498069002e01c2001c6550ca216ac324802d0006026404987670d51000e01685ab1336032c019929300e2035401680f10cb616ac79f84891e861c7478a8053007201140818ffb024a0e6c943800300de3acc097877901a500b6949807101e2009432a86510b56010c03b80830132033408680d500d616d409280731e7e3b6c73b946f2932086407c803b005901cea16806d239a02247ea406b86d2007a021d29300e2010c06a800f01e201ac039801f0f920122035d293024a003c03886550c9216d404080c30172004403580f7002f005c055408181e202540f5949d0fa101ae00780f10b561aa48e6806b1e42230c47a4043801e4a4c03880f10c92032c06b809f095607ac04a86a90d56527420e82870f1e1f7c11485b5008501ce00f91cf207501ae2d587670305018e0028032803f052400f405785ba007a029c2d9003d013e068801e8097018c00f404585b6007a01cc2d3003d009600f82c30049009e086802880274d343448012801739cc06a810e800b001401c80ff00160ac419a814302324a943678137010242aa002c01f007203fc16c92a50506077401380a5000a14ca01cc01f008a050416c803909060292022c01f0912100409682d3014900fe005814f024d00e600f82d902a64a92019c025003d00b600f816700c600b401940318096095a017c0cf0035007e0679293003e006c030800f0042046c0568fcb00f6025a00fc01f00c2046c04b401f828a))) (q (ReplayFast.packedGroup 4 0x15c4368921b079e11747dd401380be0006949800b001e00bc004804b000a081c1618071000e16ac000813b0042040498d80bf0176031c8338013007e2264032814d07c6412c0189019027e041483090651f0e0a24182807d01c20ee4a21900a8017006c0994005803604cc949800f0012012c03885ab018a001404e80610236017c06a80031ce61f147f44007800e00cc0028058800f019c00f801d00061c6c0039293001e002402585e900ea16ac01181e70052035400b801500163d0474d946f18a5008e0149293001e002402585e90b56035400b801500163b0ca379265272a058a00fc01b00990076949810e80374a4c0388063003a006c0868090803b006c0868029003e007400d802f03d617c415886e5021a0af421789d90126110c077401f8262006a00ec025018a018c00d802f004a15b415e8269006a015441486e50886215200dc02f03d609a4415882d0ffe1ec416086bd012a119a00cc0cf0265005e00b812b24423d0200bd07d0f8a052a00ac06d252601c40178009009600ac88e8029243e006406a80b11be60884025802700923ed403d82188027013c2f492a50e66192428387da8023031403e810900ba006a004c0cf013a4a4c004810d00e100260929293007a005403880110066004c01082b1002e02d40044017a526) (q (ReplayFast.packedGroup 2 0x33c04a807d06de0602002c079019e0082000c001019e0422001c02f252600640388095019e4a4c00c8691001217a40f5859710561ffc03880f5010e041400681008003033c949800b001e00bc004804f009617a40038005040e1ba415782c300e216ac00080130006008409a805102d20acc03e801120da) (ReplayFast.packedGroup 1 0x1800f001201ec0004003a52601c400c8003005e07ac00080c9000a002406b80a90956)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37074 : (runProg 6 (evenMask 217) (s37074,get4 s37074 0) p37074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h100 h102 h107 h118 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37074 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,Z7243,(R u1 Z4 1)⟩,⟨Z919,Z4675,Z919,Z919⟩,⟨(R u7 Z1995 7),(R Z5214 u22 22),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2678,Z6178,Z2678,Z2678⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3895 u76 76),(R Z7753 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z4828 u32 32) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2188,(R Z5447 u100 100),Z2188,Z2188⟩,⟨Z2868,(R Z6751 u4 4),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4124 u22 22) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1484 93),(R (R Z4954 u14 14) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z5684 u100 100),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6843 u4 4) u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4451 u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1755 102),(R Z5056 u14 14),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2548 121),Z5836,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3489,Z6958,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,Z7439,(R u65 Z26 65)⟩,⟨Z971,Z4714,Z971,Z971⟩,⟨Z2036,(R (R Z5246 u22 22) u32 32),Z2036,Z2036⟩,⟨(R (R Z2716 u84 84) u100 100),Z6406,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4022 u76 76),Z7813,(R u7 Z306 7)⟩,⟨Z1228,(R Z4862 u76 76),Z1228,Z1228⟩,⟨(R u107 Z2237 107),(R (R Z5590 u32 32) u100 100),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2910,(R Z6779 u4 4),Z2910,Z2910⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4178 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1581 93),(R (R Z4987 u14 14) u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u107 Z2433 107),(R Z5700 u100 100),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6861 u4 4),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z754,(R Z4496 u100 100),Z754,Z754⟩,⟨Z1821,(R (R (R Z5115 u32 32) u84 84) u100 100),Z1821,Z1821⟩,⟨(R Z2607 u118 118),Z5856,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3547,Z7086,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,Z7560,(R u65 Z62 65)⟩,⟨(R u93 Z1058 93),(R (R Z4741 u14 14) u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2083,(R Z5275 u22 22),Z2083,Z2083⟩,⟨(R (R Z2767 u118 118) u125 125),Z6682,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4055 u14 14) u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z4893 u76 76),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 Z2269 107),(R Z5625 u32 32),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u121 Z2949 121),(R Z6801 u4 4),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z559,(R Z4236 u22 22),Z559,Z559⟩,⟨Z1637,(R Z5016 u14 14),Z1637,Z1637⟩,⟨Z2472,Z5770,Z2472,Z2472⟩,⟨Z3328,(R Z6880 u4 4),Z3328,Z3328⟩⟩,⟨⟨(R Z807 u76 76),Z4570,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u102 Z1898 102),(R (R Z5136 u84 84) u100 100),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2642,(R Z5958 u4 4),Z2642,Z2642⟩,⟨Z3610,Z7124,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,Z7608,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4765 u76 76) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z5303 u22 22),Z2151,Z2151⟩,⟨Z2850,(R Z6734 u4 4),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z366 71),(R Z4097 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1378,(R (R Z4918 u14 14) u84 84),Z1378,Z1378⟩,⟨Z2330,(R Z5645 u32 32),Z2330,Z2330⟩,⟨(R u57 Z3020 57),(R Z6821 u4 4),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z683,Z4350,Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z5040 u14 14),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u128 128),Z5788,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3413,Z6897,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z854 65),Z4639,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1963 102),(R Z5176 u84 84),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2662,(R Z6026 u4 4),Z2662,Z2662⟩,⟨Z3656,Z7165,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R Z7322 u28 28),(R u1 Z14 1)⟩,⟨Z928,Z4687,Z928,Z928⟩,⟨(R u71 Z2010 71),(R Z5219 u22 22),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2682,Z6258,Z2682,Z2682⟩⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),Z3955,(R Z7766 u28 28),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨Z1189,(R (R Z4836 u32 32) u76 76),Z1189,Z1189⟩,⟨(R u107 Z2220 107),(R Z5452 u100 100),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z2874,(R Z6756 u4 4),Z2874,Z2874⟩⟩,⟨⟨Z440,(R (R Z4143 u84 84) u100 100),Z440,Z440⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z4960 u14 14),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2403,(R Z5688 u100 100),Z2403,Z2403⟩,⟨Z3105,(R (R Z6847 u4 4) u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z723 7),(R Z4464 u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u100 100),(R (R Z5063 u22 22) u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2560,Z5841,Z2560,Z2560⟩,⟨Z3503,Z6978,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,Z7463,(R u65 Z30 65)⟩,⟨(R Z992 u28 28),Z4719,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2052 u38 38),(R (R Z5252 u22 22) u100 100),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2731,Z6526,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z317 7),(R Z4031 u76 76),Z7828,(R u7 Z317 7)⟩,⟨(R Z1233 u84 84),(R Z4866 u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u107 Z2241 107),(R (R Z5594 u32 32) u100 100),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z6785 u4 4),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z514,(R Z4183 u84 84),Z514,Z514⟩,⟨Z1585,(R (R Z4992 u14 14) u100 100),Z1585,Z1585⟩,⟨(R u107 Z2438 107),(R Z5704 u100 100),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3255,(R Z6865 u4 4),Z3255,Z3255⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4505 u100 100),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1829,(R (R Z5121 u32 32) u84 84),Z1829,Z1829⟩,⟨(R Z2612 u118 118),Z5861,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3564,Z7093,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R Z7578 u28 28),(R u65 Z66 65)⟩,⟨Z1072,(R (R Z4746 u14 14) u76 76),Z1072,Z1072⟩,⟨(R u57 Z2102 57),(R Z5288 u22 22),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2825,Z6710,Z2825,Z2825⟩⟩,⟨⟨Z334,(R (R Z4071 u14 14) u32 32),Z334,Z334⟩,⟨(R Z1362 u28 28),(R Z4902 u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5630 u32 32),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 Z2955 121),(R Z6806 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4246 u22 22),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5020 u14 14),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2479 u64 64),Z5774,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3341,Z6885,Z3341,Z3341⟩⟩,⟨⟨Z811,Z4578,Z811,Z811⟩,⟨(R u102 Z1903 102),(R Z5151 u84 84),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2646,(R Z5978 u4 4),Z2646,Z2646⟩,⟨Z3620,(R Z7133 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3862,Z7626,(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1143 7),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5309 u22 22),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2854,(R Z6739 u4 4),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z370 71),(R Z4103 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1389,(R (R (R Z4924 u14 14) u22 22) u32 32),Z1389,Z1389⟩,⟨Z2339,(R Z5651 u32 32),Z2339,Z2339⟩,⟨(R u57 Z3033 57),(R (R Z6829 u4 4) u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z691,Z4359,Z691,Z691⟩,⟨(R u65 Z1704 65),(R Z5044 u14 14),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u128 128),Z5821,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3427,Z6906,Z3427,Z3427⟩⟩,⟨⟨(R u26 Z873 26),Z4647,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5182 u84 84),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z2666,Z6066,Z2666,Z2666⟩,⟨Z3665,Z7169,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,Z7402,(R u1 Z18 1)⟩,⟨Z943,Z4698,Z943,Z943⟩,⟨(R u71 Z2018 71),(R (R Z5237 u22 22) u32 32),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2686,Z6334,Z2686,Z2686⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z3976 u14 14) u76 76),Z7798,(R u102 Z288 102)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z4842 u76 76) u100 100),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u107 Z2224 107),Z5495,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z2878,(R Z6761 u4 4),Z2878,Z2878⟩⟩,⟨⟨(R Z462 u14 14),(R Z4163 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z4964 u14 14),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2423 u43 43),(R Z5692 u100 100),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨(R Z3118 u128 128),(R Z6852 u4 4),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4482 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,(R (R Z5068 u22 22) u84 84),Z1788,Z1788⟩,⟨(R (R Z2582 u54 54) u58 58),Z5848,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3512,Z7035,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,Z7499,(R u65 Z34 65)⟩,⟨Z1023,Z4727,Z1023,Z1023⟩,⟨(R u102 Z2058 102),(R (R Z5256 u22 22) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6558 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4042 u76 76),Z7844,(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4882 u76 76),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2255,(R Z5609 u32 32),Z2255,Z2255⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z6790 u4 4),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4213 u22 22),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1590 93),(R (R Z4997 u14 14) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2443,Z5762,Z2443,Z2443⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6869 u4 4),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z788,(R Z4511 u100 100),Z788,Z788⟩,⟨Z1839,(R (R Z5126 u32 32) u84 84),Z1839,Z1839⟩,⟨Z2623,Z5866,Z2623,Z2623⟩,⟨Z3570,Z7100,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7590 u28 28),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z4750 u14 14) u76 76),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z5292 u22 22),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2830,(R (R Z6721 u4 4) u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z342 7),(R Z4082 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1366 u28 28),(R (R (R Z4908 u14 14) u32 32) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5635 u32 32),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u121 Z2962 121),(R Z6811 u4 4),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4252 u22 22),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1659,(R Z5032 u14 14),Z1659,Z1659⟩,⟨Z2484,Z5780,Z2484,Z2484⟩,⟨Z3376,Z6889,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z828 1),Z4586,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1923,(R Z5165 u84 84),Z1923,Z1923⟩,⟨Z2652,(R Z5994 u4 4),Z2652,Z2652⟩,⟨Z3641,Z7147,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3868,Z7631,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1149 7),(R (R Z4779 u22 22) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2173,(R Z5433 u32 32),Z2173,Z2173⟩,⟨Z2858,(R Z6743 u4 4),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z392 1),(R Z4111 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R (R Z4930 u14 14) u22 22),Z1393,Z1393⟩,⟨(R Z2346 u125 125),(R Z5667 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u121 Z3048 121),(R Z6834 u4 4),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4367,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1720,(R Z5048 u14 14),Z1720,Z1720⟩,⟨(R u57 Z2518 57),Z5827,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3441,Z6920,Z3441,Z3441⟩⟩,⟨⟨Z909,Z4655,Z909,Z909⟩,⟨Z1977,(R Z5186 u84 84),Z1977,Z1977⟩,⟨Z2670,Z6098,Z2670,Z2670⟩,⟨Z3691,Z7200,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z7419,(R u65 Z22 65)⟩,⟨(R Z966 u84 84),Z4703,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),(R (R Z5242 u22 22) u32 32),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2703,Z6366,Z2703,Z2703⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z3998 u32 32) u76 76),Z7808,(R u102 Z292 102)⟩,⟨Z1217,(R (R Z4846 u76 76) u100 100),Z1217,Z1217⟩,⟨(R u107 Z2230 107),Z5502,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2897,(R Z6771 u4 4),Z2897,Z2897⟩⟩,⟨⟨(R Z488 u76 76),(R Z4168 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z4983 u14 14) u32 32),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2429,(R Z5696 u100 100),Z2429,Z2429⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R Z6857 u4 4),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4490 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1808 107),(R (R Z5072 u22 22) u84 84),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2589,Z5852,Z2589,Z2589⟩,⟨Z3522,Z7078,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,Z7544,(R u1 Z42 1)⟩,⟨(R u93 Z1051 93),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z2071 102),(R Z5271 u22 22),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2745 u61 61),Z6622,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4047 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z4887 u76 76),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2259,(R Z5613 u32 32),Z2259,Z2259⟩,⟨(R u57 Z2945 57),(R (R Z6796 u4 4) u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4223 u22 22),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1595 93),(R (R Z5001 u14 14) u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2454,Z5766,Z2454,Z2454⟩,⟨Z3317,(R Z6876 u4 4),Z3317,Z3317⟩⟩,⟨⟨Z800,Z4562,Z800,Z800⟩,⟨Z1885,(R (R Z5132 u84 84) u100 100),Z1885,Z1885⟩,⟨Z2634,Z5870,Z2634,Z2634⟩,⟨Z3577,Z7105,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R Z7594 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z4758 u76 76) u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),(R Z5299 u22 22),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2842,(R Z6729 u4 4),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z362 71),(R Z4091 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,(R (R Z4914 u14 14) u84 84),Z1372,Z1372⟩,⟨(R Z2321 u61 61),(R Z5640 u32 32),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6815 u4 4),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z647,Z4339,Z647,Z647⟩,⟨(R u65 Z1689 65),(R Z5036 u14 14),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,Z5784,Z2491,Z2491⟩,⟨Z3385,Z6893,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z847 65),Z4631,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1955 102),(R Z5171 u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2658,(R Z6010 u4 4),Z2658,Z2658⟩,⟨Z3647,Z7155,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,Z7683,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z4783 u22 22) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2183,(R Z5439 u32 32),Z2183,Z2183⟩,⟨Z2863,(R Z6747 u4 4),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z421 65),(R Z4116 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z4934 u14 14) u22 22),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2384 126),(R Z5671 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6839 u4 4) u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4432 u32 32),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1734 u38 38),(R Z5052 u14 14),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2541 121),Z5832,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3469,Z6929,Z3469,Z3469⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4667,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z5191 u84 84),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2674,Z6150,Z2674,Z2674⟩,⟨Z3708,(R Z7217 u28 28),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,Z7244,(R u1 Z7 1)⟩,⟨Z921,Z4676,Z921,Z921⟩,⟨(R u7 Z1996 7),(R Z5215 u22 22),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2679,(R Z6194 u28 28),Z2679,Z2679⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3903 u84 84),(R Z7757 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z4832 u32 32) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2216 107),(R Z5448 u100 100),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z2869,(R Z6753 u4 4),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z430 65),(R Z4131 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1485 93),(R Z4956 u14 14),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2393 126),(R Z5685 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6844 u4 4) u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4455 u32 32),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1756 102),(R (R Z5058 u22 22) u84 84),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2550 121),Z5837,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3498,(R Z6961 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,Z7440,(R u65 Z27 65)⟩,⟨Z974,Z4715,Z974,Z974⟩,⟨Z2047,(R (R Z5248 u22 22) u100 100),Z2047,Z2047⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6410 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4023 u76 76),Z7815,(R u7 Z310 7)⟩,⟨(R Z1229 u84 84),(R Z4863 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2238 107),(R (R Z5591 u32 32) u100 100),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2911,(R Z6780 u4 4),Z2911,Z2911⟩⟩,⟨⟨Z493,(R Z4179 u84 84),Z493,Z493⟩,⟨(R u93 Z1582 93),(R (R Z4988 u14 14) u32 32),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2434 107),(R Z5701 u100 100),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6862 u4 4),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z758,(R Z4498 u100 100),Z758,Z758⟩,⟨Z1823,(R (R Z5117 u32 32) u84 84),Z1823,Z1823⟩,⟨(R Z2608 u118 118),Z5857,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3550,Z7087,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,Z7562,(R u65 Z63 65)⟩,⟨(R u93 Z1060 93),(R (R Z4743 u14 14) u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2089 57),(R Z5276 u22 22),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6690,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4056 u14 14) u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R Z4896 u76 76),Z1341,Z1341⟩,⟨(R u107 Z2271 107),(R Z5626 u32 32),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u121 Z2951 121),(R Z6802 u4 4),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4239 u22 22),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1638,(R Z5017 u14 14),Z1638,Z1638⟩,⟨(R (R Z2475 u46 46) u64 64),Z5771,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3335,(R Z6881 u4 4),Z3335,Z3335⟩⟩,⟨⟨Z808,Z4571,Z808,Z808⟩,⟨(R u102 Z1899 102),(R (R Z5137 u84 84) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2643,(R Z5962 u4 4),Z2643,Z2643⟩,⟨Z3611,(R Z7129 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,Z7615,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4766 u76 76) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5305 u22 22),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2851,(R Z6735 u4 4),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z367 71),(R Z4098 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1379,(R (R Z4919 u14 14) u84 84),Z1379,Z1379⟩,⟨Z2332,(R Z5647 u32 32),Z2332,Z2332⟩,⟨(R u57 Z3022 57),(R Z6822 u4 4),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z685,Z4351,Z685,Z685⟩,⟨(R u65 Z1700 65),(R Z5041 u14 14),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u128 128),Z5817,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3422,Z6898,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z856 65),Z4642,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1965 102),(R Z5178 u84 84),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2663,Z6030,Z2663,Z2663⟩,⟨Z3658,Z7166,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7328,(R u1 Z15 1)⟩,⟨Z938,Z4691,Z938,Z938⟩,⟨(R u71 Z2012 71),(R Z5220 u22 22),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2683,Z6270,Z2683,Z2683⟩⟩,⟨⟨Z285,Z3963,(R Z7768 u28 28),Z285⟩,⟨Z1201,(R (R Z4837 u32 32) u76 76),Z1201,Z1201⟩,⟨(R u107 Z2221 107),(R Z5453 u100 100),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z2875,(R Z6757 u4 4),Z2875,Z2875⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4144 u84 84) u100 100),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z4961 u14 14),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2404,(R Z5689 u100 100),Z2404,Z2404⟩,⟨Z3106,(R Z6848 u4 4),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z725 7),(R Z4467 u32 32),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R (R Z5065 u22 22) u84 84),Z1765,Z1765⟩,⟨Z2570,Z5844,Z2570,Z2570⟩,⟨Z3505,Z7005,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,Z7464,(R u65 Z31 65)⟩,⟨(R (R Z994 u4 4) u28 28),Z4722,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R Z2053 u38 38),(R (R Z5253 u22 22) u100 100),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2732,(R Z6534 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z318 71),(R Z4034 u76 76),Z7830,(R u71 Z318 71)⟩,⟨(R Z1234 u84 84),(R Z4867 u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2242,(R (R Z5595 u32 32) u100 100),Z2242,Z2242⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z6786 u4 4),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4184 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1586,(R (R Z4994 u14 14) u100 100),Z1586,Z1586⟩,⟨(R u107 Z2439 107),(R Z5705 u100 100),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3256,(R Z6866 u4 4),Z3256,Z3256⟩⟩,⟨⟨(R Z780 u14 14),(R Z4506 u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1830,(R (R Z5123 u32 32) u84 84),Z1830,Z1830⟩,⟨Z2613,Z5863,Z2613,Z2613⟩,⟨Z3566,Z7094,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,Z7584,(R u65 Z67 65)⟩,⟨Z1103,(R (R Z4747 u14 14) u76 76),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5289 u22 22),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2826,(R Z6713 u4 4),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4072 u14 14) u32 32),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R Z4903 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,(R Z5631 u32 32),Z2295,Z2295⟩,⟨(R u121 Z2956 121),(R Z6807 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4247 u22 22),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5029 u14 14),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5776,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3372,Z6886,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z814 1),Z4579,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1905 102),(R Z5154 u84 84),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2647,(R Z5982 u4 4),Z2647,Z2647⟩,⟨Z3632,(R Z7135 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3863,Z7628,(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R (R Z4774 u22 22) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,(R Z5310 u22 22),Z2164,Z2164⟩,⟨Z2855,(R Z6740 u4 4),Z2855,Z2855⟩⟩,⟨⟨Z386,(R Z4104 u14 14),Z386,Z386⟩,⟨Z1390,(R (R (R Z4925 u14 14) u22 22) u100 100),Z1390,Z1390⟩,⟨(R Z2342 u125 125),(R Z5652 u32 32),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u121 Z3045 121),(R Z6830 u4 4),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z693,Z4362,Z693,Z693⟩,⟨Z1706,(R Z5045 u14 14),Z1706,Z1706⟩,⟨Z2507,Z5822,Z2507,Z2507⟩,⟨Z3428,Z6913,Z3428,Z3428⟩⟩,⟨⟨(R u26 Z879 26),Z4648,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5183 u84 84),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2667,Z6082,Z2667,Z2667⟩,⟨Z3668,Z7170,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7403,(R u65 Z19 65)⟩,⟨Z954,Z4699,Z954,Z954⟩,⟨(R u71 Z2019 71),(R (R Z5239 u22 22) u32 32),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2693,Z6338,Z2693,Z2693⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z3978 u76 76) u84 84),Z7799,(R u102 Z289 102)⟩,⟨(R Z1207 u32 32),(R (R Z4843 u76 76) u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 Z2225 107),Z5496,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z2884,(R Z6762 u4 4),Z2884,Z2884⟩⟩,⟨⟨Z473,(R Z4164 u84 84),Z473,Z473⟩,⟨Z1553,(R Z4965 u14 14),Z1553,Z1553⟩,⟨(R Z2426 u43 43),(R Z5693 u100 100),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨(R Z3119 u128 128),(R Z6853 u4 4),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4483 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1790 u43 43),(R (R Z5069 u22 22) u84 84),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2584 u58 58),Z5849,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3515,Z7039,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z35,Z3787,(R Z7529 u28 28),Z35⟩,⟨(R (R Z1044 u22 22) u29 29),Z4730,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u102 Z2059 102),(R (R Z5257 u22 22) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6562 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4043 u76 76),Z7847,(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z4883 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R Z5610 u32 32),Z2256,Z2256⟩,⟨(R u57 Z2939 57),(R Z6791 u4 4),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4214 u22 22),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u93 Z1591 93),(R (R Z4998 u14 14) u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2444 107),Z5763,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6870 u4 4),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z794,Z4559,Z794,Z794⟩,⟨(R Z1843 u4 4),(R (R Z5128 u84 84) u100 100),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2629,Z5867,Z2629,Z2629⟩,⟨Z3572,Z7102,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R Z7591 u28 28),(R u65 Z71 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z4751 u22 22) u76 76) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5294 u22 22),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2831,(R Z6723 u4 4),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z343 7),(R Z4083 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1368,(R (R (R Z4909 u14 14) u84 84) u100 100),Z1368,Z1368⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5636 u32 32),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u121 Z2963 121),(R Z6812 u4 4),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4319 u32 32),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u1 Z1663 1),(R Z5033 u14 14),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z5781,Z2485,Z2485⟩,⟨Z3380,Z6890,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),Z4587,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1951 102),(R Z5168 u84 84),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2655,(R Z5998 u4 4),Z2655,Z2655⟩,⟨Z3642,Z7148,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,Z3875,Z7632,Z194⟩,⟨(R u71 Z1158 71),(R (R Z4780 u22 22) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2175,(R Z5435 u32 32),Z2175,Z2175⟩,⟨Z2859,(R Z6744 u4 4),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z398 1),(R Z4112 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,(R (R Z4931 u14 14) u22 22),Z1427,Z1427⟩,⟨(R u126 Z2377 126),(R Z5668 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u121 Z3055 121),(R Z6835 u4 4),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4422 u32 32) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,(R Z5049 u14 14),Z1726,Z1726⟩,⟨(R u57 Z2525 57),Z5829,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3445,Z6924,Z3445,Z3445⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4659,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5187 u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2671,Z6110,Z2671,Z2671⟩,⟨Z3694,Z7206,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,Z7421,(R u65 Z23 65)⟩,⟨(R Z967 u84 84),Z4704,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2024,(R (R Z5243 u22 22) u32 32),Z2024,Z2024⟩,⟨(R Z2713 u100 100),Z6390,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4002 u76 76) u100 100),Z7809,(R u102 Z293 102)⟩,⟨Z1222,(R (R Z4847 u76 76) u100 100),Z1222,Z1222⟩,⟨(R u107 Z2232 107),Z5503,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6772 u4 4),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4170 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1575 u29 29) u32 32),(R (R Z4984 u14 14) u32 32),(R (R Z1575 u29 29) u32 32),(R (R Z1575 u29 29) u32 32)⟩,⟨Z2430,(R Z5697 u100 100),Z2430,Z2430⟩,⟨Z3211,(R Z6858 u4 4),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z748 71),(R Z4492 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u100 100),(R (R Z5089 u32 32) u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2590,Z5853,Z2590,Z2590⟩,⟨Z3524,Z7079,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3805,Z7550,(R u1 Z43 1)⟩,⟨Z1053,(R (R Z4736 u14 14) u76 76),Z1053,Z1053⟩,⟨(R u102 Z2072 102),(R Z5272 u22 22),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2758,Z6646,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4049 u14 14) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z4889 u76 76),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2260,(R Z5614 u32 32),Z2260,Z2260⟩,⟨(R u57 Z2946 57),(R Z6797 u4 4),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z547,(R Z4230 u22 22),Z547,Z547⟩,⟨Z1597,(R Z5013 u14 14),Z1597,Z1597⟩,⟨Z2459,Z5767,Z2459,Z2459⟩,⟨Z3319,(R Z6877 u4 4),Z3319,Z3319⟩⟩,⟨⟨Z804,Z4563,Z804,Z804⟩,⟨(R Z1893 u38 38),(R (R Z5133 u84 84) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2635,Z5871,Z2635,Z2635⟩,⟨Z3579,Z7106,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R Z7595 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z4761 u76 76) u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2136,(R Z5300 u22 22),Z2136,Z2136⟩,⟨Z2843,(R Z6731 u4 4),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z363 71),(R Z4092 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R (R Z4915 u14 14) u84 84),Z1373,Z1373⟩,⟨Z2323,(R Z5641 u32 32),Z2323,Z2323⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6816 u4 4),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z679,Z4342,Z679,Z679⟩,⟨(R u65 Z1692 65),(R Z5037 u14 14),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,Z5785,Z2493,Z2493⟩,⟨Z3386,Z6894,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),Z4634,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1957 102),(R Z5172 u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2659,(R Z6014 u4 4),Z2659,Z2659⟩,⟨Z3649,Z7156,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,Z7728,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z4800 u32 32) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2185,(R Z5440 u32 32),Z2185,Z2185⟩,⟨Z2864,(R Z6748 u4 4),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z422 65),(R Z4117 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z4935 u14 14) u22 22),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z5681 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u121 Z3059 121),(R (R Z6840 u4 4) u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4439 u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1743 102),(R Z5053 u14 14),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2542 121),Z5833,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3470,Z6931,Z3470,Z3470⟩⟩,⟨⟨(R Z915 u90 90),Z4670,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z5209 u22 22) u32 32),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2675,Z6158,Z2675,Z2675⟩,⟨Z3710,Z7225,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z7286,(R u1 Z12 1)⟩,⟨Z924,Z4679,Z924,Z924⟩,⟨(R u7 Z1997 7),(R Z5216 u22 22),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2680,Z6226,Z2680,Z2680⟩⟩,⟨⟨Z247,Z3915,(R Z7761 u28 28),Z247⟩,⟨(R u71 Z1175 71),(R (R Z4834 u32 32) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2217 107),(R Z5449 u100 100),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2872,(R (R Z6754 u4 4) u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4139 u32 32) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1487 93),(R Z4958 u14 14),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z5686 u100 100),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6845 u4 4) u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4459 u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1757 102),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2551 121),Z5838,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3500,Z6965,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R Z7451 u28 28),(R u65 Z28 65)⟩,⟨Z977,Z4716,Z977,Z977⟩,⟨Z2048,(R (R Z5250 u22 22) u100 100),Z2048,Z2048⟩,⟨(R (R Z2718 u84 84) u100 100),Z6442,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4026 u76 76),Z7823,(R u7 Z315 7)⟩,⟨(R Z1230 u84 84),(R Z4864 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u107 Z2239 107),(R (R Z5592 u32 32) u100 100),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2914,(R Z6782 u4 4),Z2914,Z2914⟩⟩,⟨⟨Z496,(R Z4180 u84 84),Z496,Z496⟩,⟨(R u93 Z1583 93),(R (R Z4989 u14 14) u32 32),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,(R Z5702 u100 100),Z2435,Z2435⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6863 u4 4),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z765,(R Z4502 u100 100),Z765,Z765⟩,⟨Z1824,(R (R Z5119 u32 32) u84 84),Z1824,Z1824⟩,⟨Z2610,Z5859,Z2610,Z2610⟩,⟨Z3551,Z7090,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7565,(R u65 Z64 65)⟩,⟨(R u93 Z1064 93),(R (R Z4744 u14 14) u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2091 57),(R Z5285 u22 22),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6694,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4069 u14 14) u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z4899 u76 76),Z1358,Z1358⟩,⟨(R u107 Z2274 107),(R Z5628 u32 32),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u121 Z2952 121),(R Z6803 u4 4),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z599,(R Z4240 u22 22),Z599,Z599⟩,⟨Z1640,(R Z5018 u14 14),Z1640,Z1640⟩,⟨(R (R Z2477 u46 46) u64 64),Z5772,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3337,(R Z6883 u4 4),Z3337,Z3337⟩⟩,⟨⟨(R Z809 u76 76),Z4574,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1900 102),(R Z5149 u84 84),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2644,(R Z5970 u4 4),Z2644,Z2644⟩,⟨Z3612,(R Z7130 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,Z7619,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4769 u22 22) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5307 u22 22),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2852,(R Z6737 u4 4),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z368 71),(R Z4099 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,(R (R Z4920 u14 14) u84 84),Z1384,Z1384⟩,⟨Z2334,(R Z5648 u32 32),Z2334,Z2334⟩,⟨(R u57 Z3029 57),(R Z6824 u4 4),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z687,Z4355,Z687,Z687⟩,⟨(R u65 Z1701 65),(R Z5042 u14 14),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2504 u128 128),Z5819,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3424,Z6899,Z3424,Z3424⟩⟩,⟨⟨Z859,Z4643,Z859,Z859⟩,⟨(R u102 Z1968 102),(R Z5180 u84 84),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2664,Z6038,Z2664,Z2664⟩,⟨Z3661,Z7167,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,Z7373,(R u1 Z16 1)⟩,⟨Z940,Z4695,Z940,Z940⟩,⟨(R u71 Z2013 71),(R Z5221 u22 22),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2684,Z6294,Z2684,Z2684⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z3974 u14 14) u76 76),Z7790,(R u102 Z286 102)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z4839 u76 76) u100 100),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u107 Z2222 107),Z5486,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z2876,(R Z6759 u4 4),Z2876,Z2876⟩⟩,⟨⟨(R u26 Z456 26),(R Z4150 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z4962 u14 14),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2411,(R Z5690 u100 100),Z2411,Z2411⟩,⟨Z3107,(R Z6849 u4 4),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z733 71),(R Z4474 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1771,(R (R Z5066 u22 22) u84 84),Z1771,Z1771⟩,⟨Z2576,Z5845,Z2576,Z2576⟩,⟨Z3506,Z7012,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,Z7465,(R u65 Z32 65)⟩,⟨(R (R Z995 u4 4) u28 28),Z4723,(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R Z2054 u38 38),(R (R Z5254 u22 22) u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2735,(R Z6538 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R Z4038 u76 76),Z7831,(R u71 Z319 71)⟩,⟨Z1235,(R Z4879 u76 76),Z1235,Z1235⟩,⟨Z2253,(R (R Z5596 u32 32) u100 100),Z2253,Z2253⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6788 u4 4),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4187 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1588,(R (R Z4995 u14 14) u100 100),Z1588,Z1588⟩,⟨(R u107 Z2440 107),(R Z5706 u100 100),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3257,(R Z6867 u4 4),Z3257,Z3257⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z4508 u100 100),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1832,(R (R Z5124 u32 32) u84 84),Z1832,Z1832⟩,⟨Z2619,Z5864,Z2619,Z2619⟩,⟨Z3568,(R Z7097 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R Z7588 u28 28),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z4748 u14 14) u76 76),Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R Z5290 u22 22),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2827,(R Z6714 u4 4),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4074 u14 14) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z4904 u14 14) u22 22) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2306,(R Z5632 u32 32),Z2306,Z2306⟩,⟨(R u121 Z2957 121),(R (R Z6808 u4 4) u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z629,(R Z4248 u22 22),Z629,Z629⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5030 u14 14),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2481,Z5777,Z2481,Z2481⟩,⟨Z3373,Z6887,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),Z4582,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1911,(R Z5155 u84 84),Z1911,Z1911⟩,⟨Z2649,(R Z5986 u4 4),Z2649,Z2649⟩,⟨Z3633,(R Z7136 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3864,Z7629,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R (R Z4776 u22 22) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,(R Z5312 u22 22),Z2166,Z2166⟩,⟨Z2856,(R Z6741 u4 4),Z2856,Z2856⟩⟩,⟨⟨Z387,(R Z4107 u14 14),Z387,Z387⟩,⟨Z1391,(R (R Z4927 u14 14) u22 22),Z1391,Z1391⟩,⟨(R Z2344 u125 125),(R Z5665 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u121 Z3046 121),(R Z6831 u4 4),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4363,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1712,(R Z5046 u14 14),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z5823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3430,Z6917,Z3430,Z3430⟩⟩,⟨⟨(R Z887 u22 22),Z4650,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5184 u84 84),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2668,Z6090,Z2668,Z2668⟩,⟨Z3689,Z7171,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,Z7410,(R u65 Z20 65)⟩,⟨Z958,Z4700,Z958,Z958⟩,⟨(R u71 Z2021 71),(R (R Z5240 u22 22) u32 32),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2694,Z6342,Z2694,Z2694⟩⟩,⟨⟨Z290,(R (R Z3982 u22 22) u76 76),Z7801,Z290⟩,⟨Z1210,(R (R Z4844 u76 76) u100 100),Z1210,Z1210⟩,⟨(R u107 Z2226 107),Z5498,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2885,(R Z6766 u4 4),Z2885,Z2885⟩⟩,⟨⟨Z484,(R Z4166 u84 84),Z484,Z484⟩,⟨Z1571,(R (R (R Z4979 u14 14) u32 32) u100 100),Z1571,Z1571⟩,⟨(R Z2427 u43 43),(R Z5694 u100 100),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨(R Z3120 u128 128),(R Z6854 u4 4),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4486 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1791 u43 43),(R (R Z5070 u22 22) u84 84),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5850,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3519,Z7068,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,Z7541,(R u1 Z40 1)⟩,⟨(R Z1046 u22 22),Z4731,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2064,(R Z5269 u22 22),Z2064,Z2064⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6566 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4044 u76 76),Z7851,(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R Z4884 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2257,(R Z5611 u32 32),Z2257,Z2257⟩,⟨(R u57 Z2940 57),(R Z6793 u4 4),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4215 u22 22),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u93 Z1592 93),(R (R Z4999 u14 14) u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u107 Z2446 107),Z5764,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6874 u4 4),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z798,Z4560,Z798,Z798⟩,⟨(R Z1844 u4 4),(R (R Z5130 u84 84) u100 100),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2632,Z5868,Z2632,Z2632⟩,⟨Z3574,Z7103,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z87,Z3833,(R Z7592 u28 28),Z87⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z4755 u32 32) u76 76) u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5296 u22 22),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2836,(R Z6724 u4 4),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),(R Z4084 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,(R (R Z4911 u14 14) u84 84),Z1369,Z1369⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5637 u32 32),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6813 u4 4),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4322 u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1666 1),(R Z5034 u14 14),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,Z5782,Z2487,Z2487⟩,⟨Z3382,(R Z6891 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),Z4623,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1952 102),(R Z5169 u84 84),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2656,(R Z6002 u4 4),Z2656,Z2656⟩,⟨Z3644,Z7150,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R Z7650 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z4781 u22 22) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,(R Z5436 u32 32),Z2177,Z2177⟩,⟨Z2860,(R Z6745 u4 4),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z415 65),(R Z4114 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z4932 u14 14) u22 22),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),(R Z5669 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6836 u4 4),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4429 u32 32),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1727,(R Z5050 u14 14),Z1727,Z1727⟩,⟨(R u121 Z2535 121),Z5830,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3446,Z6925,Z3446,Z3446⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4663,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z5189 u84 84),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2672,Z6114,Z2672,Z2672⟩,⟨Z3696,Z7212,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,Z7436,(R u65 Z24 65)⟩,⟨(R Z968 u84 84),Z4707,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2030,(R (R Z5244 u22 22) u32 32),Z2030,Z2030⟩,⟨(R Z2714 u84 84),Z6394,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z294,(R Z4010 u76 76),Z7810,Z294⟩,⟨Z1223,(R (R Z4848 u76 76) u100 100),Z1223,Z1223⟩,⟨(R u107 Z2233 107),Z5505,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6774 u4 4),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4172 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1579 u29 29),(R (R Z4985 u14 14) u32 32),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2431,(R Z5698 u100 100),Z2431,Z2431⟩,⟨Z3231,(R Z6859 u4 4),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z749 71),(R Z4494 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,(R (R Z5090 u84 84) u100 100),Z1819,Z1819⟩,⟨Z2596,Z5854,Z2596,Z2596⟩,⟨Z3545,Z7081,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3806,Z7558,(R u1 Z44 1)⟩,⟨(R u93 Z1054 93),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2076,(R Z5273 u22 22),Z2076,Z2076⟩,⟨Z2761,Z6666,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4052 u14 14) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z4891 u76 76),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2261,(R Z5615 u32 32),Z2261,Z2261⟩,⟨(R u57 Z2947 57),(R Z6798 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z550,(R Z4231 u22 22),Z550,Z550⟩,⟨Z1598,(R Z5014 u14 14),Z1598,Z1598⟩,⟨Z2461,Z5768,Z2461,Z2461⟩,⟨Z3321,(R Z6878 u4 4),Z3321,Z3321⟩⟩,⟨⟨(R Z805 u76 76),Z4564,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1894 u38 38),(R (R Z5134 u84 84) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2637,Z5872,Z2637,Z2637⟩,⟨Z3608,Z7120,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R Z7596 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R (R Z4762 u76 76) u84 84),Z1129,Z1129⟩,⟨Z2140,(R Z5301 u22 22),Z2140,Z2140⟩,⟨Z2848,(R Z6732 u4 4),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z364 71),(R Z4094 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,(R (R Z4916 u14 14) u84 84),Z1375,Z1375⟩,⟨Z2325,(R Z5642 u32 32),Z2325,Z2325⟩,⟨Z3018,(R Z6817 u4 4),Z3018,Z3018⟩⟩,⟨⟨Z680,Z4346,Z680,Z680⟩,⟨(R u65 Z1694 65),(R Z5038 u14 14),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,Z5786,Z2495,Z2495⟩,⟨Z3388,Z6895,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z851 65),Z4635,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1959 102),(R Z5173 u84 84),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2660,(R Z6018 u4 4),Z2660,Z2660⟩,⟨Z3651,Z7163,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3884,Z7729,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z4811 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2186,(R Z5441 u32 32),Z2186,Z2186⟩,⟨Z2865,(R Z6749 u4 4),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z424 65),(R Z4119 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4936 u14 14) u22 22),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z5682 u100 100),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6841 u4 4) u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4443 u32 32),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1744 102),(R Z5054 u14 14),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2544 121),Z5834,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3471,Z6935,Z3471,Z3471⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4671,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z5210 u22 22) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2676,Z6162,Z2676,Z2676⟩,⟨Z3712,Z7240,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3737,Z7288,(R u1 Z13 1)⟩,⟨Z926,Z4683,Z926,Z926⟩,⟨(R u71 Z2007 71),(R Z5217 u22 22),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2681,Z6246,Z2681,Z2681⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z3927 u100 100),(R Z7764 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨Z1182,(R (R Z4835 u32 32) u76 76),Z1182,Z1182⟩,⟨(R u107 Z2219 107),(R Z5451 u100 100),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z2873,(R Z6755 u4 4),Z2873,Z2873⟩⟩,⟨⟨Z436,(R (R Z4142 u84 84) u100 100),Z436,Z436⟩,⟨(R u93 Z1490 93),(R Z4959 u14 14),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2401,(R Z5687 u100 100),Z2401,Z2401⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6846 u4 4) u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4463 u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R (R (R Z5061 u22 22) u84 84) u100 100),Z1758,Z1758⟩,⟨Z2556,Z5840,Z2556,Z2556⟩,⟨Z3501,Z6967,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,Z7459,(R u65 Z29 65)⟩,⟨Z983,Z4718,Z983,Z983⟩,⟨Z2049,(R (R Z5251 u22 22) u100 100),Z2049,Z2049⟩,⟨Z2719,Z6486,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),(R Z4030 u76 76),Z7825,(R u7 Z316 7)⟩,⟨(R Z1231 u84 84),(R Z4865 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u107 Z2240 107),(R (R Z5593 u32 32) u100 100),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2923,(R (R Z6783 u4 4) u28 28),Z2923,Z2923⟩⟩,⟨⟨Z499,(R Z4182 u84 84),Z499,Z499⟩,⟨Z1584,(R (R Z4990 u14 14) u32 32),Z1584,Z1584⟩,⟨Z2437,(R Z5703 u100 100),Z2437,Z2437⟩,⟨Z3254,(R Z6864 u4 4),Z3254,Z3254⟩⟩,⟨⟨Z776,(R Z4504 u100 100),Z776,Z776⟩,⟨Z1826,(R (R Z5120 u32 32) u84 84),Z1826,Z1826⟩,⟨(R Z2611 u118 118),Z5860,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3563,Z7091,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R Z7568 u28 28),(R u65 Z65 65)⟩,⟨(R u93 Z1067 93),(R (R Z4745 u14 14) u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2100 57),(R Z5286 u22 22),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2771 u125 125),Z6702,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4070 u14 14) u32 32),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1361,(R Z4901 u76 76),Z1361,Z1361⟩,⟨Z2280,(R Z5629 u32 32),Z2280,Z2280⟩,⟨(R u121 Z2953 121),(R Z6804 u4 4),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4242 u22 22),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1649,(R Z5019 u14 14),Z1649,Z1649⟩,⟨(R (R Z2478 u46 46) u64 64),Z5773,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3339,Z6884,Z3339,Z3339⟩⟩,⟨⟨(R Z810 u76 76),Z4575,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1902 102),(R Z5150 u84 84),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2645,(R Z5974 u4 4),Z2645,Z2645⟩,⟨Z3613,(R Z7132 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3861,Z7623,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5308 u22 22),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2853,(R (R Z6738 u4 4) u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z369 71),(R Z4100 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1388,(R (R Z4922 u14 14) u22 22),Z1388,Z1388⟩,⟨Z2336,(R Z5649 u32 32),Z2336,Z2336⟩,⟨(R u57 Z3031 57),(R Z6825 u4 4),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z689,Z4358,Z689,Z689⟩,⟨(R u65 Z1703 65),(R Z5043 u14 14),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u128 128),Z5820,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3425,Z6900,Z3425,Z3425⟩⟩,⟨⟨Z864,Z4646,Z864,Z864⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5181 u84 84),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2665,Z6042,Z2665,Z2665⟩,⟨Z3663,Z7168,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3752,Z7393,(R u1 Z17 1)⟩,⟨Z942,Z4696,Z942,Z942⟩,⟨(R u71 Z2016 71),(R (R (R Z5235 u22 22) u32 32) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2685,(R Z6310 u28 28),Z2685,Z2685⟩⟩,⟨⟨Z287,(R (R Z3975 u14 14) u76 76),Z7792,Z287⟩,⟨(R Z1205 u22 22),(R (R Z4841 u76 76) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u107 Z2223 107),Z5487,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z2877,(R Z6760 u4 4),Z2877,Z2877⟩⟩,⟨⟨(R u26 Z460 26),(R Z4162 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z4963 u14 14),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2415,(R Z5691 u100 100),Z2415,Z2415⟩,⟨Z3117,(R Z6851 u4 4),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z736 71),(R Z4476 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1787 u43 43),(R (R Z5067 u22 22) u84 84),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5846,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3509,Z7034,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R Z7491 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z996 u4 4) u28 28),Z4726,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z2055,(R (R Z5255 u22 22) u100 100),Z2055,Z2055⟩,⟨Z2738,(R Z6554 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z320 71),(R Z4041 u76 76),Z7838,(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4881 u76 76),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2254,(R (R Z5597 u32 32) u100 100),Z2254,Z2254⟩,⟨(R Z2929 u128 128),(R Z6789 u4 4),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4203 u22 22) u32 32),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1589,(R (R Z4996 u14 14) u100 100),Z1589,Z1589⟩,⟨Z2441,(R Z5707 u100 100),Z2441,Z2441⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6868 u4 4),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z787,(R Z4510 u100 100),Z787,Z787⟩,⟨Z1835,(R (R Z5125 u32 32) u84 84),Z1835,Z1835⟩,⟨Z2620,Z5865,Z2620,Z2620⟩,⟨Z3569,Z7099,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R Z7589 u28 28),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z4749 u14 14) u76 76),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z5291 u22 22),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2828,(R Z6716 u4 4),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4076 u14 14) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R (R Z4906 u14 14) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R Z5634 u32 32),Z2310,Z2310⟩,⟨(R u121 Z2961 121),(R Z6810 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4251 u22 22),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5031 u14 14),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2482,Z5779,Z2482,Z2482⟩,⟨Z3375,Z6888,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),Z4583,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1914,(R Z5156 u84 84),Z1914,Z1914⟩,⟨Z2651,(R (R Z5990 u4 4) u28 28),Z2651,Z2651⟩,⟨Z3635,Z7143,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3866,Z7630,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R (R Z4778 u22 22) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,(R (R Z5431 u32 32) u100 100),Z2171,Z2171⟩,⟨Z2857,(R Z6742 u4 4),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z389 1),(R Z4110 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R (R Z4929 u14 14) u22 22),Z1392,Z1392⟩,⟨(R Z2345 u125 125),(R Z5666 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6832 u4 4),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z701 u94 94),Z4364,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1714,(R Z5047 u14 14),Z1714,Z1714⟩,⟨(R u57 Z2512 57),Z5825,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3437,Z6919,Z3437,Z3437⟩⟩,⟨⟨Z897,Z4654,Z897,Z897⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5185 u84 84),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2669,Z6094,Z2669,Z2669⟩,⟨Z3690,Z7172,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z7413 u28 28),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),Z4702,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2022 71),(R (R Z5241 u22 22) u32 32),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2697,(R Z6362 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R u102 Z291 102),(R Z3990 u76 76),Z7804,(R u102 Z291 102)⟩,⟨Z1212,(R (R Z4845 u76 76) u100 100),Z1212,Z1212⟩,⟨(R u107 Z2228 107),Z5501,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2888,(R (R Z6769 u4 4) u28 28),Z2888,Z2888⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4167 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1572,(R (R Z4981 u14 14) u32 32),Z1572,Z1572⟩,⟨(R u107 Z2428 107),(R Z5695 u100 100),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨(R u126 Z3205 126),(R Z6856 u4 4),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4487 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1805 107),(R (R Z5071 u22 22) u84 84),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5851,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3521,Z7077,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,Z7543,(R u1 Z41 1)⟩,⟨(R Z1049 u29 29),(R (R (R Z4733 u14 14) u76 76) u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u102 Z2070 102),(R Z5270 u22 22),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6594,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4046 u76 76),Z7852,(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4885 u76 76),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2258,(R Z5612 u32 32),Z2258,Z2258⟩,⟨(R u57 Z2941 57),(R Z6795 u4 4),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4222 u22 22),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u93 Z1594 93),(R (R Z5000 u14 14) u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2451,Z5765,Z2451,Z2451⟩,⟨(R Z3263 u125 125),(R Z6875 u4 4),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z799,Z4561,Z799,Z799⟩,⟨Z1871,(R (R Z5131 u84 84) u100 100),Z1871,Z1871⟩,⟨Z2633,Z5869,Z2633,Z2633⟩,⟨Z3575,Z7104,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3835,(R Z7593 u28 28),Z88⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z4756 u76 76) u84 84) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5297 u22 22),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2839,(R Z6727 u4 4),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z361 71),(R Z4089 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1370,(R (R Z4913 u14 14) u84 84),Z1370,Z1370⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5639 u32 32),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6814 u4 4),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4330,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1672 1),(R Z5035 u14 14),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z5783,Z2489,Z2489⟩,⟨Z3384,Z6892,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),Z4627,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1954 102),(R Z5170 u84 84),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2657,(R Z6006 u4 4),Z2657,Z2657⟩,⟨Z3645,Z7153,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,Z7663,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z4782 u22 22) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2180,(R Z5437 u32 32),Z2180,Z2180⟩,⟨Z2862,(R Z6746 u4 4),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z418 65),(R Z4115 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z4933 u14 14) u22 22),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z5670 u100 100),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u121 Z3057 121),(R Z6837 u4 4),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z705,(R Z4431 u32 32),Z705,Z705⟩,⟨Z1732,(R Z5051 u14 14),Z1732,Z1732⟩,⟨(R u121 Z2538 121),Z5831,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3447,Z6927,Z3447,Z3447⟩⟩,⟨⟨(R Z913 u84 84),Z4666,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5190 u84 84),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2673,(R Z6130 u28 28),Z2673,Z2673⟩,⟨Z3707,Z7214,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,Z7437,(R u65 Z25 65)⟩,⟨Z969,Z4711,Z969,Z969⟩,⟨Z2035,(R (R Z5245 u22 22) u32 32),Z2035,Z2035⟩,⟨(R (R Z2715 u84 84) u100 100),Z6398,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4018 u76 76),Z7812,(R u7 Z302 7)⟩,⟨Z1224,(R Z4861 u76 76),Z1224,Z1224⟩,⟨(R u107 Z2236 107),(R (R Z5588 u32 32) u100 100),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6777 u4 4),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4177 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1580 93),(R (R Z4986 u14 14) u32 32),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u107 Z2432 107),(R Z5699 u100 100),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6860 u4 4),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4495 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R Z5099 u84 84),Z1820,Z1820⟩,⟨Z2602,Z5855,Z2602,Z2602⟩,⟨Z3546,(R Z7085 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3808,Z7559,(R u1 Z45 1)⟩,⟨Z1056,(R (R (R Z4739 u14 14) u76 76) u100 100),Z1056,Z1056⟩,⟨(R Z2081 u100 100),(R Z5274 u22 22),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6674,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4054 u14 14) u22 22),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z4892 u76 76),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2262,(R Z5616 u32 32),Z2262,Z2262⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6799 u4 4),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z553,(R Z4235 u22 22),Z553,Z553⟩,⟨Z1604,(R Z5015 u14 14),Z1604,Z1604⟩,⟨Z2463,Z5769,Z2463,Z2463⟩,⟨Z3326,(R Z6879 u4 4),Z3326,Z3326⟩⟩,⟨⟨(R Z806 u76 76),Z4567,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1897,(R (R Z5135 u84 84) u100 100),Z1897,Z1897⟩,⟨Z2640,(R Z5954 u4 4),Z2640,Z2640⟩,⟨Z3609,Z7123,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,Z7601,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4764 u76 76) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,(R Z5302 u22 22),Z2145,Z2145⟩,⟨Z2849,(R Z6733 u4 4),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z365 71),(R Z4095 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1376,(R (R Z4917 u14 14) u84 84),Z1376,Z1376⟩,⟨Z2328,(R Z5644 u32 32),Z2328,Z2328⟩,⟨(R u57 Z3019 57),(R (R Z6819 u4 4) u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z682,Z4347,Z682,Z682⟩,⟨(R u65 Z1695 65),(R Z5039 u14 14),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,Z5787,Z2498,Z2498⟩,⟨Z3390,Z6896,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z853 65),Z4638,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1961 102),(R Z5175 u84 84),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2661,(R Z6022 u4 4),Z2661,Z2661⟩,⟨Z3653,Z7164,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,(R Z7752 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4826 u32 32) u76 76) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2187,(R Z5442 u32 32),Z2187,Z2187⟩,⟨Z2866,(R Z6750 u4 4),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4123 u22 22) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4953 u14 14) u32 32),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R Z5683 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3071,(R (R Z6842 u4 4) u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z714 7),(R Z4447 u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,(R Z5055 u14 14),Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z5835,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3472,Z6942,Z3472,Z3472⟩⟩,⟨⟨Z917,Z4674,Z917,Z917⟩,⟨(R u7 Z1993 7),(R Z5212 u22 22),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2677,Z6174,Z2677,Z2677⟩,⟨Z3713,Z7241,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37074 ok37074)
