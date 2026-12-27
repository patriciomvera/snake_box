import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s40860 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571944390680) (lf 999913477626265638) (lf 90117)) (node (lf 87971467526284) (lf 8634112137980363456536) (lf 87971467526284) (lf 87971467526284)) (node (lf 1035937878814244998) (lf 1053944579600760886) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1630363545428901930) (lf 828750301493461000) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 684626317392527492) (lf 100064618856502) (lf 936857579513495620) (lf 684626317392527492)) (node (lf 56628540153895) (lf 109961632792648) (lf 56628540153895) (lf 56628540153895)) (node (lf 13960323212) (lf 125356808634454) (lf 13960323212) (lf 13960323212)) (node (lf 206716307161176) (lf 8781325796003048243212) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 9731940489) (lf 128649974693899) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 125356808634408) (lf 16040468655) (lf 16040468655)) (node (lf 14295908500) (lf 109959619477576) (lf 14295908500) (lf 14295908500)) (node (lf 3195179) (lf 8781505944386189901844) (lf 3195179) (lf 3195179))) (node (node (lf 18143619768341) (lf 954857689203769368) (lf 18143619768341) (lf 18143619768341)) (node (lf 855786745484361882) (lf 119859251085402) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778806307) (lf 125351842578518) (lf 6778806307) (lf 6778806307)) (node (lf 3440993) (lf 7010555469509138186272) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597573) (lf 128653330571370) (lf 7305766433879904206896) (lf 1597573)) (node (lf 14966579351) (lf 119857237147688) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035271) (lf 8486457137089800208438) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438324327) (lf 1044926382142177288) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887797105876965343236) (lf 125356808634379) (lf 999913479773749318) (lf 9887797105876965343236)) (node (lf 22542605918217) (lf 125354795368534) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 125356808847460) (lf 16040714439) (lf 16040714439)) (node (lf 3383707) (lf 972878683977744396) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 1053967664244621323) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1026932871938015272) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 981896877006602316) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522871) (lf 6493974572352735019030) (lf 3522871) (lf 3522871))) (node (node (lf 119307280507029) (lf 954865385785163800) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819308705) (lf 109962706534472) (lf 12819308705) (lf 12819308705)) (node (lf 195719848542276) (lf 1026940569861783642) (lf 195719848542276) (lf 195719848542276)) (node (lf 3441003) (lf 1071944679626932256) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 9060679720) (lf 122058542874686) (lf 1409392645)) (node (lf 2617548835) (lf 128654404452458) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1053942375879884854) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723713584) (lf 972852292208853000) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 253969) (lf 981894678989979720) (lf 1071978771064406096) (lf 253969)) (node (lf 102816082649251) (lf 125354795581540) (lf 102816082649251) (lf 102816082649251)) (node (lf 941365585509941392) (lf 918844283602698312) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260687) (lf 828744804740546580) (lf 3260687) (lf 3260687))) (node (node (lf 117108257235091) (lf 128651317035019) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578662) (lf 8456421416) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311240331416) (lf 981901273039814740) (lf 119311240331416) (lf 119311240331416)) (node (lf 3293511) (lf 8781442895090918227990) (lf 3293511) (lf 3293511))) (node (node (lf 119309428007049) (lf 7822338305145354944536) (lf 119309428007049) (lf 119309428007049)) (node (lf 14161600707) (lf 116559776251988) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 1053967665184194660) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424633) (lf 828755800930730020) (lf 3424633) (lf 3424633)))) (node (node (node (lf 319495) (lf 11543707659) (lf 972891881070067792) (lf 319495)) (node (lf 1351717) (lf 12483526742) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456714) (lf 112162668986444) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 135255098540210) (lf 5903624713299868942348) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1695879) (lf 112158642372619) (lf 1695879) (lf 1695879)) (node (lf 95119165653132) (lf 11543429160) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916739) (lf 981894677983346760) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 6494001592850987663380) (lf 3195163) (lf 3195163))) (node (node (lf 47832447000599) (lf 85772108496920) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 128651317035048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489179290) (lf 1026937271729553492) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391829) (lf 8781587010278994346006) (lf 3391829) (lf 3391829))) (node (node (lf 120407194820755) (lf 1035911484024733720) (lf 120407194820755) (lf 120407194820755)) (node (lf 1630279) (lf 125355869274212) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 5903624711100845686792) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 9060024331) (lf 828755801064947750) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 155655) (lf 12483526667) (lf 8781623047872106397734) (lf 155655)) (node (lf 4228128799) (lf 1053925883742339096) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 900819986804178998) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 7969714090555602108424) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 900803498022609030) (lf 112162668904455) (lf 1071965570347876420) (lf 900803498022609030)) (node (lf 88859811120682653817520134) (lf 1035940074951065676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449747535) (lf 12483231830) (lf 7449747535) (lf 7449747535)) (node (lf 210015244697662) (lf 7305631306099873546252) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10805715081) (lf 9060728918) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 12483231784) (lf 12819226791) (lf 12819226791)) (node (lf 65426780905495) (lf 954875278705459276) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326251) (lf 1071938082557165588) (lf 3326251) (lf 3326251))) (node (node (lf 48930482233367) (lf 1053936881006100504) (lf 48930482233367) (lf 48930482233367)) (node (lf 1432179319744348190) (lf 12483657840) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15504023779) (lf 126451354222678) (lf 15504023779) (lf 15504023779)) (node (lf 3375461) (lf 891813892027105312) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204363) (lf 10470121592) (lf 936845484885573680) (lf 1204363)) (node (lf 2214846489) (lf 10469900328) (lf 2214846489) (lf 2214846489)) (node (lf 128106595147913) (lf 954863185017077814) (lf 128106595147913) (lf 128106595147913)) (node (lf 110620845065368920025317422) (lf 7969786148149640167432) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112709673787525) (lf 128655343837290) (lf 8781623065464292442182) (lf 112709673787525)) (node (lf 1333088032240467976) (lf 10469965910) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7583965263) (lf 126456320475238) (lf 7583965263) (lf 7583965263)) (node (lf 3260681) (lf 1071933684510654476) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 125352782102539) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 112158239719464) (lf 12550856883) (lf 12550856883)) (node (lf 5973385241) (lf 1026932873280389196) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 7969714098252183502870) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462601) (lf 1035930179077980184) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564833) (lf 1026932876770050124) (lf 1564833) (lf 1564833)) (node (lf 15571132642) (lf 1035947769519194202) (lf 15571132642) (lf 15571132642)) (node (lf 3309935) (lf 8781541979780278698016) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630683653) (lf 112161729380359) (lf 111063023042628) (lf 4630683653)) (node (lf 3422871587) (lf 918834390011314230) (lf 3422871587) (lf 3422871587)) (node (lf 113813212455107) (lf 100064014762038) (lf 113813212455107) (lf 113813212455107)) (node (lf 974931) (lf 7969885227341442498568) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 109960491827272) (lf 130857454780526) (lf 647215)) (node (lf 6862972516324592599178) (lf 126454307209318) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912656949392) (lf 8634031099575349706824) (lf 114912656949392) (lf 114912656949392)) (node (lf 3195157) (lf 828750302298767380) (lf 3195157) (lf 3195157))) (node (node (lf 117108257235077) (lf 9060728944) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 119854821228584) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 116555749441620) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195211) (lf 127555698081814) (lf 3195211) (lf 3195211))) (node (node (lf 7969822186296669536392) (lf 8486421091800106762264) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1017928978064261315) (lf 126455380754518) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407277777063) (lf 125352782266468) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539321) (lf 891813892295540772) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1368199) (lf 102266796335158) (lf 122060287705176) (lf 1368199)) (node (lf 125905692565667) (lf 128655343976554) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 1053954475473846348) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 6493920523659648335884) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842271574581133446) (lf 1035944471588290644) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 128654404042792) (lf 3288719399) (lf 3288719399)) (node (lf 981901281160872082) (lf 1026930673720262728) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178785) (lf 8781397857995132813332) (lf 3178785) (lf 3178785))) (node (node (lf 84022336846697872777953286) (lf 900803493189976088) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 102266796605494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967062686) (lf 1035944470984310868) (lf 14967062686) (lf 14967062686)) (node (lf 3359063) (lf 127558248218646) (lf 3359063) (lf 3359063))) (node (node (lf 8043492070650799079562) (lf 83571340132376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 56630687948871) (lf 126455380901990) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608659657) (lf 828743704423596040) (lf 128108608659657) (lf 128108608659657)) (node (lf 9060614155) (lf 855785095410728998) (lf 9060614155) (lf 9060614155))))) (node (node (node (node (lf 286739) (lf 112160655638539) (lf 936849888971980842) (lf 286739)) (node (lf 10805829787) (lf 83571340410904) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 900819988549009462) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207784521898) (lf 7969732104954111623176) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 352267) (lf 116560715898964) (lf 127557308121156) (lf 352267)) (node (lf 127005875298467) (lf 112160656048204) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 1053962172055240794) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 7010555458514021908492) (lf 3195139) (lf 3195139))) (node (node (lf 14027071633) (lf 1053962166686400523) (lf 14027071633) (lf 14027071633)) (node (lf 62125695688745) (lf 109956934729768) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777753) (lf 1035940071327055948) (lf 1777753) (lf 1777753)) (node (lf 3309873) (lf 7674755343157132083220) (lf 3309873) (lf 3309873))) (node (node (lf 48929945329673) (lf 7527091320773662916632) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325103) (lf 954873083708735560) (lf 12819325103) (lf 12819325103)) (node (lf 15772475619) (lf 128650914381910) (lf 15772475619) (lf 15772475619)) (node (lf 3506533) (lf 1071957877122252832) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597587) (lf 100059182333963) (lf 7969885249331675054128) (lf 1597587)) (node (lf 10805829789) (lf 12483657884) (lf 10805829789) (lf 10805829789)) (node (lf 128107668906121) (lf 100064014549046) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407344877774) (lf 936849886690279432) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 95118293049477) (lf 12483354744) (lf 999913480042184778) (lf 95118293049477)) (node (lf 1342097980609806346) (lf 1053962170041974874) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5436448785) (lf 12483231856) (lf 5436448785) (lf 5436448785)) (node (lf 3195149) (lf 7969930265536739541004) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 126451891093515) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1053958868151468072) (lf 12550824083) (lf 12550824083)) (node (lf 8120901705) (lf 1035940072535146572) (lf 8120901705) (lf 8120901705)) (node (lf 3227973) (lf 999889287296352278) (lf 3227973) (lf 3227973))) (node (node (lf 101715631349909) (lf 102264782962712) (lf 101715631349909) (lf 101715631349909)) (node (lf 1450145) (lf 112161729740876) (lf 1450145) (lf 1450145)) (node (lf 15571132580) (lf 119854821408858) (lf 15571132580) (lf 15571132580)) (node (lf 3457393) (lf 999917875270189088) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074084997) (lf 11543830614) (lf 15570763844) (lf 11074084997)) (node (lf 12013838499) (lf 1035927980323160118) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 109963645730888) (lf 129206375243971) (lf 129206375243971)) (node (lf 679987) (lf 1044949471886704648) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 954875276826345479) (lf 1302673) (lf 1302673)) (node (lf 8633913991695749628042) (lf 10469965936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933443) (lf 1026930672914841672) (lf 5704933443) (lf 5704933443)) (node (lf 3162391) (lf 7969714097152671875092) (lf 3162391) (lf 3162391))) (node (node (lf 954848893111279762) (lf 85772107841560) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 135802102669479) (lf 125351842578472) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558295504352788506) (lf 8486484175180238897236) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391821) (lf 936831191234412566) (lf 3391821) (lf 3391821))) (node (node (lf 1270031589404983306) (lf 918817895323631640) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 46734412161093) (lf 1026940573351444570) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 126452293828710) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359103) (lf 122058140057636) (lf 3359103) (lf 3359103)))) (node (node (node (lf 22541666230281) (lf 981884783385329718) (lf 130856783380590) (lf 22541666230281)) (node (lf 1026915284114751620) (lf 918844285615964232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920104516) (lf 116560715497556) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8523800631) (lf 7305577262904345001996) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 116557293224020) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 1026920777309929512) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 1035937872975020104) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162407) (lf 7305703368091958116372) (lf 3162407) (lf 3162407))) (node (node (lf 100615582834835) (lf 1035911484024356888) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911276715) (lf 1053942379906416694) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973352481) (lf 116556286525524) (lf 5973352481) (lf 5973352481)) (node (lf 3359067) (lf 127555698114586) (lf 3359067) (lf 3359067))) (node (node (lf 88521223397525) (lf 981868289167409176) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768226848774) (lf 128654404206698) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638249672) (lf 5903633718300100444168) (lf 15638249672) (lf 15638249672)) (node (lf 954846692946640920) (lf 936849888703545382) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 1106053) (lf 125354795368459) (lf 972878686393663536) (lf 1106053)) (node (lf 10671579287) (lf 109961632350248) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 8633995060882726027318) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574827) (lf 747672309497905160) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1400971) (lf 12483387478) (lf 15571075140) (lf 1400971)) (node (lf 1035927981061849222) (lf 116558702444628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 1035953271103864932) (lf 13893198023) (lf 13893198023)) (node (lf 3350935) (lf 101164465553420) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 119856096542810) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 109959216431144) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106603545) (lf 8412697194487219961932) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522869) (lf 1044953870738587668) (lf 3522869) (lf 3522869))) (node (node (lf 10330573015638421438472) (lf 819738702581776408) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015911309487) (lf 1035937877001551944) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772442787) (lf 8456699990) (lf 15772442787) (lf 15772442787)) (node (lf 3424615) (lf 891800691847757856) (lf 3424615) (lf 3424615)))) (node (node (node (lf 872488965) (lf 128649974317067) (lf 1044953872617635888) (lf 872488965)) (node (lf 10805813393) (lf 11544002646) (lf 10805813393) (lf 10805813393)) (node (lf 1044953874296258696) (lf 1026920778652483638) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131407076245678) (lf 1071957875511640072) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 12483280907) (lf 999917878491414608) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 1035953269090599012) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553901283135817486237712) (lf 8486421118188385828936) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326221) (lf 1044953870201716748) (lf 3326221) (lf 3326221))) (node (node (lf 5704458261) (lf 128650377510923) (lf 5704458261) (lf 5704458261)) (node (lf 303125) (lf 125351037157416) (lf 303125) (lf 303125)) (node (lf 119311307448473) (lf 1053954471447314508) (lf 119311307448473) (lf 119311307448473)) (node (lf 3162439) (lf 7305703369191469744150) (lf 3162439) (lf 3162439))) (node (node (lf 119309428007061) (lf 8412616101106624823320) (lf 119309428007061) (lf 119309428007061)) (node (lf 5033730115) (lf 1026937274816561236) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 1035953266137808996) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424627) (lf 1071978767843180576) (lf 3424627) (lf 3424627)))) (node (node (node (lf 738671712145571973) (lf 128654404042759) (lf 127556637884486) (lf 738671712145571973)) (node (lf 15235080355) (lf 100066028142646) (lf 15235080355) (lf 15235080355)) (node (lf 129207314800843) (lf 109963645943880) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023603) (lf 127558248103944) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1053954470104891399) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 12483657768) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 109959216545864) (lf 5839151123) (lf 5839151123)) (node (lf 3293463) (lf 6125057704176870785044) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 85772108218392) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 126451354222632) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 981901275455766612) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211601) (lf 999907978994302998) (lf 3211601) (lf 3211601))) (node (node (lf 102814874558611) (lf 954846691940007960) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505150469) (lf 119858311135322) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805726941351) (lf 128651317149802) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473791) (lf 999917875538624548) (lf 3473791) (lf 3473791)))) (node (node (node (lf 79791760605864921497911300) (lf 1053942377423388726) (lf 999917877283455038) (lf 79791760605864921497911300)) (node (lf 30239321546787) (lf 1035937875927810120) (lf 30239321546787) (lf 30239321546787)) (node (lf 13960323274) (lf 1053958873520357460) (lf 13960323274) (lf 13960323274)) (node (lf 16577781943) (lf 999880490532110348) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 126452897726550) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 112162668904488) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 1053952272021405768) (lf 119311307530389) (lf 119311307530389)) (node (lf 3309863) (lf 972878684514615316) (lf 3309863) (lf 3309863))) (node (node (lf 819738705199775878) (lf 83571339755544) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 104466155454634) (lf 109963646435400) (lf 104466155454634) (lf 104466155454634)) (node (lf 1859683) (lf 119854821228630) (lf 1859683) (lf 1859683)) (node (lf 3490139) (lf 828753601639006240) (lf 3490139) (lf 3490139))) (node (node (lf 720662262378037388) (lf 8634103130781108699160) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127007486189767) (lf 900822192269885494) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076604459) (lf 7674521149379438624776) (lf 61030076604459) (lf 61030076604459)) (node (lf 83570400100359) (lf 1071957877524906022) (lf 83570400100359) (lf 83570400100359)))))) (node (node (node (node (node (lf 155653) (lf 83572212826136) (lf 8781587019075087368230) (lf 155653)) (node (lf 1302559) (lf 1035911484695953432) (lf 1302559) (lf 1302559)) (node (lf 1035941177416278150) (lf 102266796113974) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1630361895557480490) (lf 720650711733633032) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7379382255801213173892) (lf 100064014286859) (lf 972886377069330500) (lf 7379382255801213173892)) (node (lf 56628540203047) (lf 954875281658249292) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 126456320278614) (lf 1695823) (lf 1695823)) (node (lf 25233924184) (lf 6272586616372495335436) (lf 25233924184) (lf 25233924184))) (node (node (lf 10805715085) (lf 9060614230) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 126456320278568) (lf 11745452199) (lf 11745452199)) (node (lf 14497259668) (lf 954875276960628812) (lf 14497259668) (lf 14497259668)) (node (lf 3244331) (lf 891794094777991188) (lf 3244331) (lf 3244331))) (node (node (lf 13745439023113) (lf 94568201240600) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 125356809224292) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 125352379449430) (lf 7181492323) (lf 7181492323)) (node (lf 3473761) (lf 792721499911225376) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1204359) (lf 10469900299) (lf 7674701315354766327856) (lf 1204359)) (node (lf 14966841503) (lf 125354795368488) (lf 14966841503) (lf 14966841503)) (node (lf 114912455614601) (lf 8634031089679745056822) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076833839) (lf 828759097586614280) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9887797105876965343236) (lf 126456320548966) (lf 1044949476047454278) (lf 9887797105876965343236)) (node (lf 26940786663433) (lf 126454307012694) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 1053968769125007462) (lf 16040845519) (lf 16040845519)) (node (lf 3178761) (lf 122058139861004) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 125351842578439) (lf 12013707411) (lf 12013707411)) (node (lf 450611) (lf 1035940071326973992) (lf 450611) (lf 450611)) (node (lf 66526426882073) (lf 981896877409255500) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162431) (lf 828750302432985110) (lf 3162431) (lf 3162431))) (node (node (lf 88520954929289) (lf 102264782635032) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564857) (lf 954875282731991116) (lf 1564857) (lf 1564857)) (node (lf 195719848542244) (lf 1026940570264436826) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457387) (lf 7453376406470775062560) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 9060728872) (lf 127556101013566) (lf 2483134469)) (node (lf 2885984291) (lf 11544002672) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1053942376416755766) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792661942320) (lf 122054918045704) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647185) (lf 1026930675263766600) (lf 1071984268622544976) (lf 647185)) (node (lf 129204361715875) (lf 1053968767111741542) (lf 129204361715875) (lf 129204361715875)) (node (lf 941365585509941392) (lf 954873077937373256) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293455) (lf 7969669061156398088212) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670547) (lf 9060679792) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 1026940568519524392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564262040) (lf 1026937269984608340) (lf 14564262040) (lf 14564262040)) (node (lf 3342663) (lf 891813891356016662) (lf 3342663) (lf 3342663))) (node (node (lf 6789122479188201341064) (lf 918817892639277080) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235342531) (lf 116559776301140) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 1053967665586847844) (lf 128108608643239) (lf 128108608643239)) (node (lf 3449251) (lf 828759099465662500) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 11543863416) (lf 122059750834256) (lf 581639)) (node (lf 55528088969251) (lf 119859250954330) (lf 55528088969251) (lf 55528088969251)) (node (lf 8634058123378647646346) (lf 981896881435787340) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 116557292945492) (lf 1433759) (lf 1433759)) (node (lf 96768634421388) (lf 119858310889512) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916691) (lf 981894678385999944) (lf 14295916691) (lf 14295916691)) (node (lf 3244315) (lf 828753600833699860) (lf 3244315) (lf 3244315))) (node (node (lf 47830836371475) (lf 85772108546072) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 8053981224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410617757850) (lf 8634112170965712289876) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424597) (lf 999917874599100438) (lf 3424597) (lf 3424597))) (node (node (lf 120409073901723) (lf 1053925882802651160) (lf 120409073901723) (lf 120409073901723)) (node (lf 47834058006599) (lf 125355869323364) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076843046387410583718) (lf 6051198663690790535176) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 112159246352395) (lf 828759099599880230) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 155659) (lf 12483526795) (lf 127558248349734) (lf 155659)) (node (lf 2080595991) (lf 1053925884144992280) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 8412616117599299239990) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857656139978) (lf 999887087333539848) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1138699) (lf 112162668904459) (lf 936859778536783940) (lf 1138699)) (node (lf 88859811120685952419553286) (lf 1053954473460580428) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 12483280982) (lf 5302214727) (lf 5302214727)) (node (lf 210015244632126) (lf 999887087601975308) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 11879456905) (lf 1026940571136852058) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 12483280936) (lf 16040452263) (lf 16040452263)) (node (lf 12618104419557713788998) (lf 954875279242330188) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3178801) (lf 7674737328758622568468) (lf 3178801) (lf 3178801))) (node (node (lf 48929945346057) (lf 94568201453592) (lf 48929945346057) (lf 48929945346057)) (node (lf 1432213954964602910) (lf 12483657848) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15772459235) (lf 126451891093590) (lf 15772459235) (lf 15772459235)) (node (lf 3391845) (lf 972878685319921696) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335435) (lf 10470088830) (lf 972874282441408560) (lf 1335435)) (node (lf 2214797329) (lf 10469965864) (lf 2214797329) (lf 2214797329)) (node (lf 128107668971721) (lf 1026920777310191670) (lf 128107668971721) (lf 128107668971721)) (node (lf 110621361578709332299202606) (lf 1044931879700398088) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 95118293082253) (lf 12483354736) (lf 127558248611910) (lf 95118293082253)) (node (lf 1333091880732508168) (lf 10470015062) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5436448841) (lf 128655343616106) (lf 5436448841) (lf 5436448841)) (node (lf 3293449) (lf 7674737324360576057356) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 1053968763756265483) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 112158642372648) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 1026932873683042380) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 999887088273063958) (lf 3547567) (lf 3547567))) (node (node (lf 119307280507017) (lf 1053944577587494936) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416589985) (lf 1035940076024807500) (lf 12416589985) (lf 12416589985)) (node (lf 127558718603428) (lf 1053962167089184858) (lf 127558718603428) (lf 127558718603428)) (node (lf 3375473) (lf 7969930276531855818784) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630814725) (lf 112161729380363) (lf 114361557975108) (lf 4630814725)) (node (lf 6644097059) (lf 954863187030343734) (lf 6644097059) (lf 6644097059)) (node (lf 120410416455883) (lf 100064014827574) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 999907978054778888) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 109960223457352) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 128653330350186) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 954873079682203720) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 720657308803399700) (lf 3227925) (lf 3227925))) (node (node (lf 117108525670533) (lf 9060728952) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 119855223881768) (lf 105015777091751) (lf 105015777091751)) (node (lf 190221619183690) (lf 116556286312532) (lf 190221619183690) (lf 190221619183690)) (node (lf 3244363) (lf 1071957876451164182) (lf 3244363) (lf 3244363))) (node (node (lf 7969822190145161576584) (lf 8633995044390051610648) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734143692867) (lf 128654404042838) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805324288199) (lf 1053968764158951526) (lf 135805324288199) (lf 135805324288199)) (node (lf 3187075) (lf 909828290805055524) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 900819990092513334) (lf 127557845844056) (lf 1630343)) (node (lf 125905692565637) (lf 12483526768) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 112162669199436) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 828743704692031500) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 1035944469373550603) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 11543642152) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1026930674257133640) (lf 1744981) (lf 1744981)) (node (lf 3211553) (lf 828759098391920660) (lf 3211553) (lf 3211553))) (node (node (lf 84023517438318590189256710) (lf 83568655400984) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 918834391085056054) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610177917086) (lf 1053958868554301524) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408215) (lf 1071978767172091926) (lf 3408215) (lf 3408215))) (node (node (lf 8043618172539944263818) (lf 8412697165899917639704) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 98530627489893313900199942) (lf 126455380951142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541542600) (lf 7674512142180183867400) (lf 128108541542600) (lf 128108541542600)) (node (lf 9060679691) (lf 101166210383910) (lf 9060679691) (lf 9060679691))))) (node (node (node (node (lf 548883) (lf 116558702633044) (lf 127555698245674) (lf 548883)) (node (lf 10805829783) (lf 11544002600) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964745) (lf 900819989085880374) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071985919098699946) (lf 999889286356828168) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 614411) (lf 116560715481099) (lf 1071971067906097220) (lf 614411)) (node (lf 127005875364007) (lf 116558702231636) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448519) (lf 119859250593882) (lf 14027448519) (lf 14027448519)) (node (lf 3227907) (lf 792710504794947596) (lf 3227907) (lf 3227907))) (node (node (lf 14027202705) (lf 119855828041818) (lf 14027202705) (lf 14027202705)) (node (lf 1369121227842846736) (lf 1026930672914726952) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5973401685) (lf 1053954470104973388) (lf 5973401685) (lf 5973401685)) (node (lf 3391797) (lf 7969930269934786052116) (lf 3391797) (lf 3391797))) (node (node (lf 48930482233353) (lf 8043600154838469885976) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819325087) (lf 109962706206792) (lf 12819325087) (lf 12819325087)) (node (lf 15504007363) (lf 128651317035094) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 855771894694527008) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597603) (lf 109960223064104) (lf 999907980739133488) (lf 1597603)) (node (lf 10805829785) (lf 109962706780232) (lf 10805829785) (lf 10805829785)) (node (lf 1044953874766045382) (lf 981884781841825846) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131407344877742) (lf 972878683709308936) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112710479093893) (lf 12483231755) (lf 999917878088761418) (lf 112710479093893)) (node (lf 1342130966160039946) (lf 119857237327962) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 7583965257) (lf 12483281008) (lf 7583965257) (lf 7583965257)) (node (lf 3244301) (lf 999913475881435148) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 126453166309478) (lf 1220629) (lf 1220629)) (node (lf 837769598262853778) (lf 116555749425192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973286937) (lf 1035940072937799756) (lf 5973286937) (lf 5973286937)) (node (lf 3260741) (lf 828753600967917590) (lf 3260741) (lf 3260741))) (node (node (lf 119307817394325) (lf 7527172385566955733016) (lf 119307817394325) (lf 119307817394325)) (node (lf 104465954111648) (lf 112161729790028) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892455) (lf 119855224062042) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 1044953871543894048) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 119858310889483) (lf 936857586492899398) (lf 10000375941)) (node (lf 15235063971) (lf 1053942378832674870) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 981894682412531784) (lf 129207314784459) (lf 129207314784459)) (node (lf 1666396739890462770) (lf 999917873659576328) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 954875276826345483) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 10470015088) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 1035937872303800392) (lf 5704933395) (lf 5704933395)) (node (lf 3211543) (lf 999887088138846228) (lf 3211543) (lf 3211543))) (node (node (lf 954846693886673028) (lf 94568470216728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802102669463) (lf 125352379449384) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558295504352788506) (lf 8634058127770183745620) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440973) (lf 1071939182068793366) (lf 3440973) (lf 3440973))) (node (node (lf 10404368998033136959498) (lf 954846689658306584) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530505183301) (lf 1035947772606201946) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 126452293894246) (lf 131407143526567) (lf 131407143526567)) (node (lf 3383707) (lf 127555698196516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926082057) (lf 1026920779659116598) (lf 130857454469230) (lf 40134926082057)) (node (lf 125355399856260) (lf 954873082634993736) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920104460) (lf 981901279482298452) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7986798679) (lf 7453151215494289850380) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 116556688949255) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 100063074762792) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 1035937873511891016) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211559) (lf 7969786154746709934100) (lf 3211559) (lf 3211559))) (node (node (lf 100615985504407) (lf 1053925882802274328) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911276699) (lf 100067101769782) (lf 105015911276699) (lf 105015911276699)) (node (lf 23623041104) (lf 116556689178708) (lf 23623041104) (lf 23623041104)) (node (lf 3391835) (lf 999917874867535898) (lf 3391835) (lf 3391835))) (node (node (lf 88521223397517) (lf 981868289704280088) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 11543707760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638233288) (lf 6124994647185017716744) (lf 15638233288) (lf 15638233288)) (node (lf 83571944112152) (lf 972878685722574886) (lf 83571944112152) (lf 83571944112152))))) (node (node (node (node (lf 1138821) (lf 126454307012619) (lf 122058140155952) (lf 1138821)) (node (lf 12819095707) (lf 112160655638568) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 918834387058524214) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574823) (lf 7674593206973476683784) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1663115) (lf 119859250413575) (lf 130856782774340) (lf 1663115)) (node (lf 1035927981531652230) (lf 116558702510164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 1053967669613379684) (lf 14966972619) (lf 14966972619)) (node (lf 3482023) (lf 891813890684928012) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 119855828156506) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 109959619084328) (lf 11879702701) (lf 11879702701)) (node (lf 5973401673) (lf 8486484170782192386124) (lf 5973401673) (lf 5973401673)) (node (lf 3359031) (lf 8781623037976501747732) (lf 3359031) (lf 3359031))) (node (node (lf 88520954929301) (lf 819738703118647320) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911309471) (lf 1053952275511066696) (lf 105015911309471) (lf 105015911309471)) (node (lf 8634112179769926238370) (lf 8486529214475047567450) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457383) (lf 936836688792551456) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409359877) (lf 128652189450280) (lf 8781623053369664536624) (lf 1409359877)) (node (lf 10805780625) (lf 119858311430234) (lf 10805780625) (lf 10805780625)) (node (lf 1044953874766045320) (lf 1026920779055136822) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1076488969238724782) (lf 7674701293364533772296) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7526974222789667537028) (lf 918844284475113544) (lf 1044953874765119568) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 1053967667600113764) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912858317001) (lf 8633995070778330677320) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162383) (lf 1071978766501003276) (lf 3162383) (lf 3162383))) (node (node (lf 5704425477) (lf 128650914381831) (lf 5704425477) (lf 5704425477)) (node (lf 169328146415636) (lf 126450683002920) (lf 169328146415636) (lf 169328146415636)) (node (lf 14564360392) (lf 112158240014412) (lf 14564360392) (lf 14564360392)) (node (lf 3211591) (lf 7674638250666331865110) (lf 3211591) (lf 3211591))) (node (node (lf 101715631349897) (lf 8633977029991542095896) (lf 101715631349897) (lf 101715631349897)) (node (lf 5033746499) (lf 1035944474071318612) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 1035953266674679908) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 128654404280426) (lf 936859785516154954) (lf 1105927)) (node (lf 12013887651) (lf 109963646304328) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 109963646009416) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859795) (lf 1071978766232567816) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 1053954470104891403) (lf 1695883) (lf 1695883)) (node (lf 792728653582860428) (lf 109962706092072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586627) (lf 109959619199048) (lf 6107586627) (lf 6107586627)) (node (lf 3326231) (lf 6493992585651732906004) (lf 3326231) (lf 3326231))) (node (node (lf 47830433718291) (lf 1035913686403563544) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015642742935) (lf 126451891093544) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 8634103163766457532500) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244369) (lf 8781541974282720559126) (lf 3244369) (lf 3244369))) (node (node (lf 120407060603027) (lf 954846692342661144) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021381) (lf 119858311184474) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143297191) (lf 8456700016) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506559) (lf 1044953871812329508) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79791760605869320014209030) (lf 1053942375476805643) (lf 1044953873557159998) (lf 79791760605869320014209030)) (node (lf 56627600613411) (lf 1053952274437324872) (lf 56627600613411) (lf 56627600613411)) (node (lf 114362968260748) (lf 116560715710548) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577773750) (lf 1044916486805815308) (lf 16577773750) (lf 16577773750))) (node (node (lf 3288604689) (lf 126450683002891) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 116560715481128) (lf 11879702699) (lf 11879702699)) (node (lf 14497259730) (lf 1053952272424058952) (lf 14497259730) (lf 14497259730)) (node (lf 3326247) (lf 122058139926548) (lf 3326247) (lf 3326247))) (node (node (lf 819742003801809030) (lf 102266125352984) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 104466155454618) (lf 112162669690956) (lf 104466155454618) (lf 104466155454618)) (node (lf 6913040483) (lf 119855223881814) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 7305658338692754096160) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575444) (lf 1026904285441196056) (lf 87971467575444) (lf 87971467575444)) (node (lf 127007486173379) (lf 918836590779400246) (lf 127007486173379) (lf 127007486173379)) (node (lf 58830516477995) (lf 7969669054559328321544) (lf 58830516477995) (lf 58830516477995)) (node (lf 83571944325144) (lf 936839987327434790) (lf 83571944325144) (lf 83571944325144)))))) (node (node (node (node (node (lf 286725) (lf 83571944439832) (lf 999917875672842278) (lf 286725)) (node (lf 2214846491) (lf 1035911485635477528) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177349128326) (lf 102266796179510) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962027) (lf 7305631303900850290696) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 900799099506311300) (lf 109963646132296) (lf 122059078811716) (lf 900799099506311300)) (node (lf 88858040197222780681601030) (lf 981896879422521420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 128655343566934) (lf 5436465227) (lf 5436465227)) (node (lf 210015244697710) (lf 8781343810401557757964) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 11879456909) (lf 9060679766) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 128655343566888) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 8486457149184428113996) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260715) (lf 936830091722784788) (lf 3260715) (lf 3260715))) (node (node (lf 48929945346069) (lf 981879286968041496) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216672815) (lf 126456320852070) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913024067) (lf 125352782102614) (lf 6913024067) (lf 6913024067)) (node (lf 3490145) (lf 7305703374689027883040) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335431) (lf 10470088824) (lf 7969849220534656024624) (lf 1335431)) (node (lf 8191210140627843104918) (lf 126454307012648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906183) (lf 954863184077553718) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826438324303) (lf 792708305771692040) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 86321394720901) (lf 126456320278539) (lf 999917877820325958) (lf 86321394720901)) (node (lf 26940786647049) (lf 128653330301014) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 126456320360550) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 127555697999884) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 125351842578443) (lf 14161191059) (lf 14161191059)) (node (lf 417827) (lf 1053954470104891432) (lf 417827) (lf 417827)) (node (lf 5973385289) (lf 8634103159368411021388) (lf 5973385289) (lf 5973385289)) (node (lf 3277119) (lf 720658408315027478) (lf 3277119) (lf 3277119))) (node (node (lf 101715631349911) (lf 981886983549435928) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819243169) (lf 112161729462348) (lf 12819243169) (lf 12819243169)) (node (lf 195719848296484) (lf 1035947768579670106) (lf 195719848296484) (lf 195719848296484)) (node (lf 3244399) (lf 7674737335355692335136) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630618117) (lf 12483657739) (lf 1071961177267748926) (lf 4630618117)) (node (lf 3422855203) (lf 11544002680) (lf 3422855203) (lf 3422855203)) (node (lf 99740291179273090748661770) (lf 1053942376819408950) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723467824) (lf 127552476184584) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 385055) (lf 1026930675532202056) (lf 127558248759384) (lf 385055)) (node (lf 129205167055019) (lf 126454307094630) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912791199888) (lf 8412670170690432434248) (lf 114912791199888) (lf 114912791199888)) (node (lf 3326223) (lf 999881590580625428) (lf 3326223) (lf 3326223))) (node (node (lf 86321931657349) (lf 8053981195) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512780695877238806) (lf 1053962166686400552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311240331416) (lf 1035944469373567060) (lf 119311240331416) (lf 119311240331416)) (node (lf 3490121) (lf 972878684648833046) (lf 3490121) (lf 3490121))) (node (node (lf 7969714099905612644488) (lf 8043699234030272217112) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14161633475) (lf 119858310889558) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 125352379547748) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473785) (lf 7969786163542802956324) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122439) (lf 11543756811) (lf 127557308973136) (lf 1122439)) (node (lf 6778298403) (lf 125356809093220) (lf 6778298403) (lf 6778298403)) (node (lf 8634058124478159274122) (lf 1026932877709574220) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523817079) (lf 6124985642184786214924) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695903) (lf 981901276059746388) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 125355869110312) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 8486529204579442917448) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 7969741118750436147220) (lf 3277083) (lf 3277083))) (node (node (lf 47832446984211) (lf 94568200863768) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 8456634408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967062734) (lf 1035944470044786772) (lf 14967062734) (lf 14967062734)) (node (lf 3473749) (lf 1044953870872805398) (lf 3473749) (lf 3473749))) (node (node (lf 120409073868947) (lf 83570400608280) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687899719) (lf 1053968768185483366) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 6124985639985762959368) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9060401163) (lf 7969786164642314584102) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 286731) (lf 109961632866376) (lf 1071978768245833766) (lf 286731)) (node (lf 4228112411) (lf 83570937692184) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 8486403093894271664182) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857656139946) (lf 1044923083607244808) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 106507) (lf 112162669420620) (lf 972891874627551300) (lf 106507)) (node (lf 88859811120685952352403462) (lf 112160655933516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1026940574290968666) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 8781370831999322030092) (lf 3162371) (lf 3162371))) (node (node (lf 14026940553) (lf 1035947770123173978) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 918844280247222312) (lf 16040583343) (lf 16040583343)) (node (lf 12618104419557713788950) (lf 954875279644983372) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211569) (lf 999907978860085268) (lf 3211569) (lf 3211569))) (node (node (lf 18143619751945) (lf 94568201519128) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732696719070564040734) (lf 12483657854) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789635) (lf 126452293746774) (lf 15369789635) (lf 15369789635)) (node (lf 3424613) (lf 122058140024864) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597579) (lf 10470014987) (lf 122057602400304) (lf 1597579)) (node (lf 1297054836638023696) (lf 10470015016) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 119311039013001) (lf 1035927976699150390) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407411994831) (lf 101164197117960) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112710479126669) (lf 12483166219) (lf 1071978770393317446) (lf 112710479126669)) (node (lf 1333091880732491784) (lf 1026940572277702746) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 62127843418185) (lf 128655343681642) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326217) (lf 7969885229540465754124) (lf 3326217) (lf 3326217))) (node (node (lf 12013756563) (lf 126451354222603) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 116554004594728) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 8634112166567665778764) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178821) (lf 1044923084546768918) (lf 3178821) (lf 3178821))) (node (node (lf 119309428007063) (lf 102264782848024) (lf 119309428007063) (lf 119309428007063)) (node (lf 1515697) (lf 1053954474534322252) (lf 1515697) (lf 1515697)) (node (lf 127558718603428) (lf 1053962167626055770) (lf 127558718603428) (lf 127558718603428)) (node (lf 3408241) (lf 999913477223612448) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9463472261) (lf 116559775956999) (lf 118759604551748) (lf 9463472261)) (node (lf 11208532131) (lf 100066027814966) (lf 11208532131) (lf 11208532131)) (node (lf 129206509478091) (lf 918844287629230152) (lf 129206509478091) (lf 129206509478091)) (node (lf 811091) (lf 7969930263337716285448) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 109960491892808) (lf 1187979) (lf 1187979)) (node (lf 8633913991695816810634) (lf 128653330415722) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5839167571) (lf 954873080219074632) (lf 5839167571) (lf 5839167571)) (node (lf 3277077) (lf 7305631310497920057364) (lf 3277077) (lf 3277077))) (node (node (lf 702645114753925252) (lf 8456699915) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015777091735) (lf 1035953265466703912) (lf 105015777091735) (lf 105015777091735)) (node (lf 190221619183642) (lf 116556688965716) (lf 190221619183642) (lf 190221619183642)) (node (lf 3342667) (lf 999903580947726358) (lf 3342667) (lf 3342667))) (node (node (lf 7969822190145161560200) (lf 918817894384107544) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 55530505150531) (lf 11543707734) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805324288167) (lf 1053968764695822438) (lf 135805324288167) (lf 135805324288167)) (node (lf 3219847) (lf 936849888569327652) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 954863185621057590) (lf 1071975470918910040) (lf 1122313)) (node (lf 94569074278532) (lf 12483526776) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 112162669264972) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800679) (lf 7010429357724455305228) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140957193) (lf 116557293158484) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 11543707688) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 1026930674659786824) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244321) (lf 7010555462912068419604) (lf 3244321) (lf 3244321))) (node (node (lf 84023517546408279848181766) (lf 981868287690604568) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416639129) (lf 954863188104085558) (lf 12416639129) (lf 12416639129)) (node (lf 14966964382) (lf 1053958869091172436) (lf 14966964382) (lf 14966964382)) (node (lf 3424599) (lf 828753601236353050) (lf 3424599) (lf 3424599))) (node (node (lf 8043618171440365453450) (lf 8486484142194890063896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 128654404092010) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638249700) (lf 7969660047360073564168) (lf 15638249700) (lf 15638249700)) (node (lf 83571943735320) (lf 891813892429758502) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 548899) (lf 10470088790) (lf 8781541985277836836906) (lf 548899)) (node (lf 12819112095) (lf 100066027552808) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852101) (lf 900819989488533558) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 1044925282630533128) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 12483354710) (lf 122060286918724) (lf 1155211)) (node (lf 819750800901554310) (lf 1035944472997576788) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966989007) (lf 119859250659418) (lf 14966989007) (lf 14966989007)) (node (lf 3260675) (lf 7305703363693911605260) (lf 3260675) (lf 3260675))) (node (node (lf 7674638256168252833928) (lf 119855828107354) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914795094032) (lf 1053952271081603112) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106603593) (lf 112158239801420) (lf 48934106603593) (lf 48934106603593)) (node (lf 3473717) (lf 8781587009179482718228) (lf 3473717) (lf 3473717))) (node (node (lf 10330573015638421454868) (lf 8486322012608304431128) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819292335) (lf 981894681473007688) (lf 12819292335) (lf 12819292335)) (node (lf 15504007331) (lf 8053981270) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 7305766425083811184672) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7158066364012550996100) (lf 109955994943499) (lf 8781541988576371720240) (lf 7158066364012550996100)) (node (lf 88521223381137) (lf 112161730035788) (lf 88521223381137) (lf 88521223381137)) (node (lf 972891882211819656) (lf 981884782781349942) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1076488969238724782) (lf 122058139828232) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112711552835717) (lf 12483387512) (lf 1071978770661752906) (lf 112711552835717)) (node (lf 10994736874783047434250) (lf 119857237393498) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436416017) (lf 12483281016) (lf 5436416017) (lf 5436416017)) (node (lf 3260685) (lf 8781587004781436207116) (lf 3260685) (lf 3260685))) (node (node (lf 1677893651) (lf 126452293746699) (lf 1677893651) (lf 1677893651)) (node (lf 417829) (lf 116556286296104) (lf 417829) (lf 417829)) (node (lf 8120901657) (lf 1053954470507790412) (lf 8120901657) (lf 8120901657)) (node (lf 3293509) (lf 999890386807996438) (lf 3293509) (lf 3293509))) (node (node (lf 101715094446217) (lf 7822320290746845429784) (lf 101715094446217) (lf 101715094446217)) (node (lf 1597507) (lf 116559775973460) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 119855224127578) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359091) (lf 8781623044573571514400) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 125355869110283) (lf 972886383511928902) (lf 11074117765)) (node (lf 11476983971) (lf 100066028027958) (lf 11476983971) (lf 11476983971)) (node (lf 120410416439491) (lf 1026930678686318664) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023651) (lf 1044953869933281288) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 1026932871938015243) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 10470015096) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1053952271081717832) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 1044923084412551188) (lf 3227927) (lf 3227927))) (node (node (lf 954848892909928580) (lf 900805697582202904) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 125352782102568) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 981901274516242516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457357) (lf 7674737329858134196246) (lf 3457357) (lf 3457357))) (node (node (lf 102815008792731) (lf 8412670144302153367576) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042054213) (lf 1053962171115716698) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 128650914431082) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408255) (lf 1071957877390688292) (lf 3408255) (lf 3408255)))) (node (node (node (lf 79790579942186610048679940) (lf 1026920777309929483) (lf 7969885257028256448574) (lf 79790579942186610048679940)) (node (lf 125355869642884) (lf 981894680399265864) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495239061920055308) (lf 1026937275756085332) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7986798647) (lf 7674512144379207122956) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 116557293273172) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 100064014286888) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 1035937873914544200) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227943) (lf 101165002424340) (lf 3227943) (lf 3227943))) (node (node (lf 6715326495144419672198) (lf 83570400231448) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911211163) (lf 100067101835318) (lf 105015911211163) (lf 105015911211163)) (node (lf 23623041056) (lf 116556689244244) (lf 23623041056) (lf 23623041056)) (node (lf 3440987) (lf 7305649331493499338784) (lf 3440987) (lf 3440987))) (node (node (lf 86322065875085) (lf 981868290106933272) (lf 86322065875085) (lf 86322065875085)) (node (lf 113812943986883) (lf 11543756912) (lf 113812943986883) (lf 113812943986883)) (node (lf 1925227) (lf 828744803935240200) (lf 1925227) (lf 1925227)) (node (lf 981868290710913048) (lf 122058140074022) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 1204357) (lf 128653330300935) (lf 127555698294832) (lf 1204357)) (node (lf 14966579355) (lf 116558702215208) (lf 14966579355) (lf 14966579355)) (node (lf 12101460473106039095364) (lf 918834387595395126) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826572574799) (lf 7969741112153366380552) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155085) (lf 119859250413579) (lf 130857453862980) (lf 1155085)) (node (lf 8486322024707295297670) (lf 116558702559316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 125356808732772) (lf 16040714443) (lf 16040714443)) (node (lf 3514795) (lf 909828289194442764) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 119855223881739) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 954875276826345512) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 8634058123372137234508) (lf 8120901719) (lf 8120901719)) (node (lf 3408183) (lf 127558248202260) (lf 3408183) (lf 3408183))) (node (node (lf 84122774184073) (lf 900822190256619544) (lf 84122774184073) (lf 84122774184073)) (node (lf 860289795624386718) (lf 109962706419784) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876069) (lf 8634103167064992415834) (lf 1876069) (lf 1876069)) (node (lf 3359083) (lf 972865486348386336) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 7516520455) (lf 127558248431664) (lf 2483101701)) (node (lf 725166411895472272) (lf 125355869569124) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1663051) (lf 1035927977907241014) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 891787497708224520) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046280383705464964) (lf 954873077803057159) (lf 8781623070961850581072) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 125354795466852) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724066449) (lf 918844282663174216) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211535) (lf 1071984264059142156) (lf 3211535) (lf 3211535))) (node (node (lf 10182981044251920580612) (lf 128650914381835) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 7516897320) (lf 1499191) (lf 1499191)) (node (lf 119311240331416) (lf 112158642667596) (lf 119311240331416) (lf 119311240331416)) (node (lf 3227975) (lf 7969786155846221561878) (lf 3227975) (lf 3227975))) (node (node (lf 119307817394313) (lf 900803496411463704) (lf 119307817394313) (lf 119307817394313)) (node (lf 6644359235) (lf 1053958872580833364) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219110) (lf 1035953267077333092) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375481) (lf 7969741127546529169444) (lf 3375481) (lf 3375481)))) (node (node (node (lf 73735) (lf 128654404042763) (lf 122059348181066) (lf 73735)) (node (lf 15235113123) (lf 112162669559884) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 109963646058568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 5534689831825006821388) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 112157702848523) (lf 1302663) (lf 1302663)) (node (lf 96768634470564) (lf 112161729380392) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107586579) (lf 8634058121173113978952) (lf 6107586579) (lf 6107586579)) (node (lf 3490073) (lf 7305649324896429572116) (lf 3490073) (lf 3490073))) (node (node (lf 30238650343447) (lf 1053928084913078296) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 126452293746728) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244874) (lf 1026937270790029396) (lf 122060489244874) (lf 122060489244874)) (node (lf 3342673) (lf 8781559988681230073878) (lf 3342673) (lf 3342673))) (node (node (lf 120409073885339) (lf 981868287690981400) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926090784102505085681668) (lf 1053967668673855588) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 5460866824533992112136) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 83571943604235) (lf 127558248333348) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 110511187370117) (lf 100064618807350) (lf 8781623061066245931070) (lf 110511187370117)) (node (lf 30239724216359) (lf 109961632677960) (lf 30239724216359) (lf 30239724216359)) (node (lf 114362968260748) (lf 116560715776084) (lf 114362968260748) (lf 114362968260748)) (node (lf 206716307161176) (lf 8781316788803793485836) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5436088337) (lf 126453166162006) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 12482953256) (lf 11879702695) (lf 11879702695)) (node (lf 118761551708308) (lf 109959216758856) (lf 118761551708308) (lf 118761551708308)) (node (lf 3457321) (lf 127555698065428) (lf 3457321) (lf 3457321))) (node (node (lf 819742003734659206) (lf 900814493675225112) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155389082) (lf 116560716202068) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181475939) (lf 1035953265466703958) (lf 7181475939) (lf 7181475939)) (node (lf 3375457) (lf 999890387479085088) (lf 3375457) (lf 3375457))) (node (node (lf 87971467575436) (lf 1026904285978066968) (lf 87971467575436) (lf 87971467575436)) (node (lf 927851487757353094) (lf 954865387798429750) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1630363545429098570) (lf 999881589775319048) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 83570400100363) (lf 7674737338654227218470) (lf 83570400100363) (lf 83570400100363)))))) (node (node (node (node (node (lf 548869) (lf 100066028216374) (lf 1044953871946547238) (lf 548869)) (node (lf 2214846487) (lf 1053925883205468184) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 7822320307239519846454) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 7674566185375712411656) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 900803497552822404) (lf 109963646165064) (lf 127556636950596) (lf 900803497552822404)) (node (lf 88859811084653856798556166) (lf 1026932875696308300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 12483166294) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563640382) (lf 6493974566855176880140) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14026940557) (lf 8053768203) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 12483166248) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 8634031101774372962380) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309867) (lf 972858889278619668) (lf 3309867) (lf 3309867))) (node (node (lf 18143619768329) (lf 1026915283241828376) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216672799) (lf 128655344107626) (lf 69823216672799) (lf 69823216672799)) (node (lf 6913024035) (lf 1053968763756265558) (lf 6913024035) (lf 6913024035)) (node (lf 3514795) (lf 7969786161343779700768) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 10469965835) (lf 999903582692556848) (lf 1597575)) (node (lf 1318945) (lf 128653330300968) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 954863184614424630) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438291535) (lf 7674638242969750470664) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95117487743109) (lf 128655343566859) (lf 1044953874094030918) (lf 95117487743109)) (node (lf 1333091880732508196) (lf 10469900374) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465225) (lf 126456320426086) (lf 5436465225) (lf 5436465225)) (node (lf 3227913) (lf 972854491232108556) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 125353654681700) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 112157702848552) (lf 3691405347) (lf 3691405347)) (node (lf 8120901717) (lf 1026932872743518284) (lf 8120901717) (lf 8120901717)) (node (lf 3309887) (lf 7305631311597431685142) (lf 3309887) (lf 3309887))) (node (node (lf 119307817394327) (lf 1026922979823222808) (lf 119307817394327) (lf 119307817394327)) (node (lf 1564849) (lf 981896880496263244) (lf 1564849) (lf 1564849)) (node (lf 128108474425509) (lf 1035947769116541018) (lf 128108474425509) (lf 128108474425509)) (node (lf 3285391) (lf 999907979665391648) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 12483657867) (lf 108863999754308) (lf 2483200005)) (node (lf 2886000675) (lf 11544002686) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 100063612108854) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 7674737322161552801800) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 1035937874518523976) (lf 1071978771601277016) (lf 647199)) (node (lf 129205167022243) (lf 126454307160166) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912791167120) (lf 8486457146985404858440) (lf 114912791167120) (lf 114912791167120)) (node (lf 3178773) (lf 1044917586854330388) (lf 3178773) (lf 3178773))) (node (node (lf 117108525703317) (lf 9329115248) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957927) (lf 119854284357672) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1053958868151484500) (lf 1794139) (lf 1794139)) (node (lf 3162443) (lf 122058139942934) (lf 3162443) (lf 3162443))) (node (node (lf 7969822190145161576596) (lf 8412634115505134338072) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15235375299) (lf 125355869110358) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 125352782200932) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506553) (lf 1044931881579446308) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1237127) (lf 102266796302390) (lf 1071971072872398928) (lf 1237127)) (node (lf 6778331173) (lf 126456320720998) (lf 6778331173) (lf 6778331173)) (node (lf 1679437) (lf 1035940076964331596) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 6272559594774731063308) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695919) (lf 1026937272333533268) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 126455380754472) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 8634103157169387765832) (lf 14698569875) (lf 14698569875)) (node (lf 3293467) (lf 999890386673778708) (lf 3293467) (lf 3293467))) (node (node (lf 47832447049751) (lf 102264782258200) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 8456699944) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177917086) (lf 1035944470581657684) (lf 122610177917086) (lf 122610177917086)) (node (lf 3490133) (lf 8781623039076013375510) (lf 3490133) (lf 3490133))) (node (node (lf 6862900449933387776138) (lf 83570937479192) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 56630687883331) (lf 126455380836454) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 6493920521460625080328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 126452897726475) (lf 1044931881713664038) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 548875) (lf 109961632350219) (lf 7305703380186586021930) (lf 548875)) (node (lf 4228112407) (lf 83571340345368) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852103) (lf 8633977046484216512566) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857655943338) (lf 828752500516749320) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 221195) (lf 116560715481095) (lf 122059749982276) (lf 221195)) (node (lf 100617059360931) (lf 112160655999052) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731143) (lf 1035947773545726042) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 828753600296828940) (lf 3187075) (lf 3187075))) (node (node (lf 11879587985) (lf 1035947767908483083) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 954873077803057192) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713690646) (lf 1026932871938097228) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3244337) (lf 8781541973183208931348) (lf 3244337) (lf 3244337))) (node (node (lf 48930482233365) (lf 94568201568280) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819325111) (lf 918844286689706056) (lf 12819325111) (lf 12819325111)) (node (lf 15369789603) (lf 128650377510998) (lf 15369789603) (lf 15369789603)) (node (lf 3457381) (lf 127555698163744) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335443) (lf 10470121598) (lf 7674737344151785357360) (lf 1335443)) (node (lf 88521357631641) (lf 100067102130230) (lf 88521357631641) (lf 88521357631641)) (node (lf 128107132035209) (lf 100063611895862) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411994799) (lf 891813890416492552) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112711552868493) (lf 12483387504) (lf 1071984267951456326) (lf 112711552868493)) (node (lf 1400875) (lf 1035947771532460122) (lf 1400875) (lf 1400875)) (node (lf 7583965261) (lf 128655343730794) (lf 7583965261) (lf 7583965261)) (node (lf 3178765) (lf 8781541968785162420236) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 126452897874022) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 1026937269984591912) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 1035940071998275660) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195205) (lf 828752501456273430) (lf 3195205) (lf 3195205))) (node (node (lf 88520954912905) (lf 102264782913560) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515681) (lf 112161729675340) (lf 1515681) (lf 1515681)) (node (lf 15369781412) (lf 1053962168028708954) (lf 15369781412) (lf 15369781412)) (node (lf 3441009) (lf 8781587015776552484896) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10000343173) (lf 116559775957003) (lf 14899675204) (lf 10000343173)) (node (lf 11476967587) (lf 981884784794615862) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 954873084648259656) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 999913475612999688) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 109960223506504) (lf 1187975) (lf 1187975)) (node (lf 8633913990596238000266) (lf 128653330464874) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6107603027) (lf 954873080621727816) (lf 6107603027) (lf 6107603027)) (node (lf 3326229) (lf 7674566191972782178324) (lf 3326229) (lf 3326229))) (node (node (lf 7822122132367603810436) (lf 9329164408) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 1053967664244621352) (lf 101717107859607) (lf 101717107859607)) (node (lf 190221619118106) (lf 8412697198885266473044) (lf 190221619118106) (lf 190221619118106)) (node (lf 3375437) (lf 8781505945485701529622) (lf 3375437) (lf 3375437))) (node (node (lf 1269787) (lf 918817894920978456) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 11543756886) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 126451891175526) (lf 128108608413863) (lf 128108608413863)) (node (lf 3416479) (lf 972878685588357156) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541666164741) (lf 100064618528822) (lf 15571075256) (lf 22541666164741)) (node (lf 125355869642914) (lf 12483526782) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 112162669314124) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800663) (lf 666609715228344332) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731789) (lf 116557561593940) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 11543756840) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 8634112164368642523208) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277089) (lf 792714902841458708) (lf 3277089) (lf 3277089))) (node (node (lf 84023517546408279781031942) (lf 1026904284635398168) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416630936) (lf 981884785868357686) (lf 12416630936) (lf 12416630936)) (node (lf 122610177917086) (lf 1053958869493825620) (lf 122610177917086) (lf 122610177917086)) (node (lf 3490135) (lf 122058139975706) (lf 3490135) (lf 3490135))) (node (node (lf 8043618172539877081226) (lf 8634058094784834912280) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 98531217821732469624815622) (lf 128654404157546) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542600) (lf 1044916486537379848) (lf 128108541542600) (lf 128108541542600)) (node (lf 102264783036440) (lf 909828290939273254) (lf 102264783036440) (lf 102264783036440))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119857237549146) (lf 1071978768514269226) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 12483526696) (lf 14966595743) (lf 14966595743)) (node (lf 44535120437257) (lf 7822338321638029361206) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929895) (lf 828753600028393480) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269899) (lf 12482953227) (lf 127557845057604) (lf 1269899)) (node (lf 1035923583015338118) (lf 1053958871507091540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 119859250708570) (lf 16040730831) (lf 16040730831)) (node (lf 3318163) (lf 7969786150348663422988) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 119854821228555) (lf 1204243) (lf 1204243)) (node (lf 1369155862660497424) (lf 109958679560232) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526426882133) (lf 112158642454604) (lf 66526426882133) (lf 66526426882133)) (node (lf 3506485) (lf 999917874464882708) (lf 3506485) (lf 3506485))) (node (node (lf 10330573011789929414664) (lf 8633895965198249279512) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819292319) (lf 1026930677746794568) (lf 12819292319) (lf 12819292319)) (node (lf 15772442819) (lf 8456634454) (lf 15772442819) (lf 15772442819)) (node (lf 3408231) (lf 7674701306558673305632) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1089541) (lf 116557292929064) (lf 999917876343930928) (lf 1089541)) (node (lf 10805813401) (lf 116559776546900) (lf 10805813401) (lf 10805813401)) (node (lf 1044949476249747592) (lf 1026920778115612726) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407344681134) (lf 127555697967112) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 112711552966797) (lf 12483354750) (lf 1071984268219891786) (lf 112711552966797)) (node (lf 102816082665643) (lf 119857237442650) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965201) (lf 7822338331533634011208) (lf 7583965201) (lf 7583965201)) (node (lf 3293453) (lf 999917873928011788) (lf 3293453) (lf 3293453))) (node (node (lf 5704425491) (lf 128650377510919) (lf 5704425491) (lf 5704425491)) (node (lf 417813) (lf 116556688949288) (lf 417813) (lf 417813)) (node (lf 66526426767385) (lf 1053954471044661324) (lf 66526426767385) (lf 66526426767385)) (node (lf 3342661) (lf 7010555464011580047382) (lf 3342661) (lf 3342661))) (node (node (lf 119307280490633) (lf 900803494129762328) (lf 119307280490633) (lf 119307280490633)) (node (lf 4765294659) (lf 981901278542774356) (lf 4765294659) (lf 4765294659)) (node (lf 65428391780423) (lf 8634112179761805312100) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391859) (lf 127558248300576) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074183301) (lf 126455380754443) (lf 122059079745606) (lf 11074183301)) (node (lf 12013854883) (lf 100066028093494) (lf 12013854883) (lf 12013854883)) (node (lf 129206509461699) (lf 1053952276450590792) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023635) (lf 8781623031379431981064) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 1035940071326973963) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 100067101294632) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151171) (lf 109958679674952) (lf 5839151171) (lf 5839151171)) (node (lf 3277079) (lf 8781370836397368541204) (lf 3277079) (lf 3277079))) (node (node (lf 954848893111279748) (lf 954848893110747160) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015642841239) (lf 1053968763756265512) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 981901275053113428) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178833) (lf 7969885235038023893014) (lf 3178833) (lf 3178833))) (node (node (lf 120407194837147) (lf 8634031073187070640152) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042086981) (lf 119858311069786) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 128651317084266) (lf 135805726941383) (lf 135805726941383)) (node (lf 3441023) (lf 999913477492047908) (lf 3441023) (lf 3441023)))) (node (node (node (lf 79791760533807327459983364) (lf 1035927978913873974) (lf 8781587032269226901566) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 1026930676673052744) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 1035944475010842708) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 7969660049559096819724) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473609) (lf 116556688949259) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 109963645616168) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 1053952271484534856) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260711) (lf 936849887495585812) (lf 3260711) (lf 3260711))) (node (node (lf 711652314142883974) (lf 83570937102360) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 102816351084699) (lf 100067101884470) (lf 102816351084699) (lf 102816351084699)) (node (lf 193519952724000) (lf 1026940568519524438) (lf 193519952724000) (lf 193519952724000)) (node (lf 3473755) (lf 999889287967440928) (lf 3473755) (lf 3473755))) (node (node (lf 88521223348365) (lf 8486529178191163850776) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007083520195) (lf 11543756920) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076801099) (lf 675614715459846152) (lf 61030076801099) (lf 61030076801099)) (node (lf 1035911486239457304) (lf 127555698212902) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1335429) (lf 128653330300939) (lf 1071957878195994672) (lf 1335429)) (node (lf 12819095703) (lf 10469687336) (lf 12819095703) (lf 12819095703)) (node (lf 119311039013063) (lf 918834387998048310) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826572574767) (lf 999890385868472328) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1206973497100812292) (lf 119859250815066) (lf 7969930297422576746566) (lf 1206973497100812292)) (node (lf 26940786663461) (lf 119857237147734) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972615) (lf 125356808798308) (lf 14966972615) (lf 14966972615)) (node (lf 3547567) (lf 936849886958714892) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 1035953265466703883) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 981896874993221672) (lf 97318457409680) (lf 97318457409680)) (node (lf 5973401625) (lf 981896876469731404) (lf 5973401625) (lf 5973401625)) (node (lf 3424567) (lf 1071978767037874196) (lf 3424567) (lf 3424567))) (node (node (lf 101715094462613) (lf 918836588766134296) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819308721) (lf 109962706485320) (lf 12819308721) (lf 12819308721)) (node (lf 55531981545509) (lf 1026940569324912730) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391851) (lf 122056528658464) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 9329049640) (lf 1071978768916922416) (lf 4630585349)) (node (lf 1335331) (lf 126455381196902) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 1035927978309894198) (lf 50033081294923) (lf 50033081294923)) (node (lf 202317723713616) (lf 936823494653018120) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7527046286980775231620) (lf 109960223178824) (lf 127558248693840) (lf 7527046286980775231620)) (node (lf 129205167038635) (lf 125354795532388) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912791199944) (lf 918844283200045128) (lf 114912791199944) (lf 114912791199944)) (node (lf 3244303) (lf 5903633724897170210836) (lf 3244303) (lf 3244303))) (node (node (lf 86321931657363) (lf 128652189565034) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307581975) (lf 8053768232) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564360344) (lf 112158642733132) (lf 14564360344) (lf 14564360344)) (node (lf 3260743) (lf 999895884366217238) (lf 3260743) (lf 3260743))) (node (node (lf 119309428072601) (lf 900803496814116888) (lf 119309428072601) (lf 119309428072601)) (node (lf 13624729795) (lf 116559776186452) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777123) (lf 1053967664647323748) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408249) (lf 1044926384021225508) (lf 3408249) (lf 3408249)))) (node (node (node (lf 188423) (lf 11543642123) (lf 127556906319946) (lf 188423)) (node (lf 8338730055520019054755) (lf 116560716070996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634004080183119200394) (lf 954875283671515212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1728691) (lf 5682263784414951669772) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 112158239719435) (lf 1433735) (lf 1433735)) (node (lf 96768634470540) (lf 116559775957032) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698586323) (lf 981894677446475848) (lf 14698586323) (lf 14698586323)) (node (lf 3162395) (lf 7674584206371291693076) (lf 3162395) (lf 3162395))) (node (node (lf 47830836387863) (lf 85772108431384) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 128650377510952) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489244826) (lf 1026937271326900308) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375445) (lf 999913476552523798) (lf 3375445) (lf 3375445))) (node (node (lf 102815008776339) (lf 1026904284635775000) (lf 102815008776339) (lf 102815008776339)) (node (lf 97926681079912863791333380) (lf 125355869208676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 5534689829625983565832) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 10470121479) (lf 1071984265669754916) (lf 10470121479) (lf 10470121479)))) (node (node (node (lf 110511187435657) (lf 100063611633675) (lf 1071978769856446526) (lf 110511187435657)) (node (lf 56628003282983) (lf 109961632743496) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758972044) (lf 116560715825236) (lf 13758972044) (lf 13758972044)) (node (lf 25233924214) (lf 5903633720499123699724) (lf 25233924214) (lf 25233924214))) (node (node (lf 5436219409) (lf 128651921014870) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 119859250413608) (lf 12819243183) (lf 12819243183)) (node (lf 118761551708308) (lf 109959619412040) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162411) (lf 7969849205141493235732) (lf 3162411) (lf 3162411))) (node (node (lf 1253401) (lf 918828892184739864) (lf 1253401) (lf 1253401)) (node (lf 102816283967642) (lf 12483657814) (lf 102816283967642) (lf 102816283967642)) (node (lf 6778806339) (lf 1053967664244621398) (lf 6778806339) (lf 6778806339)) (node (lf 3408225) (lf 7305676353091263610912) (lf 3408225) (lf 3408225))) (node (node (lf 86321998758028) (lf 1026904286380720152) (lf 86321998758028) (lf 86321998758028)) (node (lf 8486430125394151096454) (lf 1035930181091246134) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630363545429098538) (lf 1044917586049024008) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 83572212760600) (lf 999907980068044838) (lf 83572212760600) (lf 83572212760600)))))))
set_option maxRecDepth 524288 in
private def p40860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10842e78402a4631edc3cb522f877648628d4d1a9019545e61779178a45b1cec3a4c7cd0e9148ae04c82fb01d1118604d84608d77017406586bb0f961a8c03c8005242946ae06591ab02d5119604d846496b32d645af862116c948a603482fd01d1489e106808f244d1be619f86f8a44f047419f91d6a43f487c23240a38072028a911c48500ba0eec911522580ba488e20883ec8d7f1afc06552218eae12e290fc02701d11afe35f86a700f11b1636280caa43b01740c3816aa437047c0aa52198bf2111a376c1870dd9485e35d80caa42b09d414347b78f9e1edc32951b980ba0a8401e8074a313061c07a82a305d21be602e91b90ef61be41428011000a46228dcc05d0d561b648dc51a9a3520a2a392c7a70e49463600b80cb231a1a42909c067044205da373c20d011e1b9a398c7bb0e614846139920f849e0b7a3a1c7290e851b9e1c481d10e4e1dec373520d80aa0b5c905c24f04d91af635e80caa33309348cc520980ae4782903c05d01da027c03b92058d4e1aca901c11d02d145be034916ea403133c27842b181220ac28ffc6fd0f891bb602e80f5040e08b40b486d50dd91c1e383877b0d6d47f63328720a39f025408282d9239d47ee11b81faa3f3257409c8a96a3ef0bf414a46fd8f661bf28bac0cb22ea01da8d9c0d101ba46ca8b0c4cf0a5e45828b7c2fd22dd13262648574a3eb199433f51f38faa1dce3e78772a3e315d48f7c4c90d011f063e187c08d871b0c06551ed8ede1e1c3ed47618f9e1d828f5c66f0d1147a610d839ca347040c8d147d18fa61f448ae46c98d921f3435251e78212068c04051e5892e03a28f1c4a30ad5471e08091c6a3c30934136517381a2035c8b951df80ce087c1a681748def018436086f70196189c14646ff8f961bfa88ec0512239477612385b905191bd63dd86f4a3b71bb4353c7bb0d4d474e03082a323a547660c3822ca3af017c06591ab02dd4756072839ca3a700ec03a46b18f9a1ac28e8d0d90f1146062d1865323021e228e7c055017147363e68700a35346a437a51bd80c246f28e5c2052393032c05086bb0f961aba8e3c095009a02e28d2c61915911bc6026804f03fd1a6630c8be68d2f1d0c06586990d891a3e37886f90d1e1a5c35187412349471635f80caa34b469403c51c3876e470606583ed0d7e1cf63dd873ca37f1be43bd8740a37b091c14351bb823a469a8dcc075000605a28dbc05121ed46d604f83130d621c363e6870ca367013c04051b1813646be24880e8a35b46ac06551a7a34e032a36ac7bb0da946ae36a91a98f761afa8d3c6c1222205a218bc3170e231a5c38851a5800e0fb28d1c09503ee45ca368c7cb0da146860bf8080a33f017c01e80f5030e467603a919b819645d68ba86a2a3330c24034834b05291b963d386e4a32f1ce43745185a30a1bc28cac20b02d1464e2f48272a3231f2c378518f80ca0202370c7cd0dc11ce63e58738a31b1f3435e518b845a032c8ba86e883d7025c0f546d78dae1e9c37b518982d201d48c3c6d1230b1f2c35151838f9a1b228c0c7d30f69441e04d9106a2ff1a5c37c517d8faa1e7e3e7879ea2f703f411642758df2032c34b86c284df09bc00f827483df025c0f75179848e0a120f7c12703dd45de18980cb0e1645d63e586baa2e7014c05c517180d20c248b7c24d0529021e0328086a2db01a4184824d052d1ec63ec86410d371a6c3d8516b8cca1a843435169804200cc136516782160c7a8b2c4a508f1458e04b81eea1b7199486d47218a6212cc895469f8d3e1c8212cc25704b219828b0c4f30d3b1d9c340869d0f8d1a8635087d0a2bf02b4240515d8cca1a228adc7bf0e271f3c38946a18d421ef434051598c3242f28abc6650d0145568858034a2a71d8c27951518ce21a2238dc7d30e35453e2b987610f9e1dfa8a6c14703f5452e26a854ca293051c27e5147899e13ca8a2c32305020d023dcc7b90ca51d8e3e187628dbb1a7436e47718fa61dc28a1c6530eea1f0c3dc51418ebe1da63e98768a27f0dec1be832f0595166e01780310b3544f611c80ad03f944ee33b851f227305842865137860a0b2289ac303059544ce1ee80170e5a1f2c346513188a611e2897c6850c7e44b63e887d30f5544ae33e91298ae613263e087c30f0112fe25f80d50991449e28a9125899a13c2891c251049e0dfa890c37b06fe026412783050595447e032810b010144760328431010d446e091814c8ad30efc2b45119813612641df8464a22f047c0a65115829a00bc13947238f961c8a889c0d501ca08f21fec06b07f944463d386d6a21f0ffc2e0c5c10b961982886c0db01c200d2885c25104a61982884c06b09320ff2883c49b08c944160328111037a10b40415103894603a2880c12509d143fe24a90fc9d8b3c5c76285051e1943f610b8566a1f7042410981a3047943e608480650376020287bc065085e021287ac495098d43ce032810b010943c618086388ad3026c24c845c8acb15a40728564a1df19ac876c5350d0143ae18382cca1d3095416450e788821802872c67f0b46438e3df878b8f9e1e2a870c65f0cae086410d8364a1bf11042a850dd8bb6433286dc67f0d0e1ef486cc7d30fa1435e33485230d01435609781e89a9314742938d48a1a714c434150d18cd61a02867c4e109c600d2866c25506060a72865c4d50a95) (ReplayFast.packedGroup 6 0x1efc3de87610f3e43642798689099619341c1856306f6048c197803508b6180c49553218a4e15d298fc7bf0d014c760a58500a637163c2c68034a63312942b953178a4e13cc09993158402120411384a50aed4c4e26f855ca6231544487530f857e1832986c1b903f54c2e15f8378a6131d543bb53078126023498053058126024497c53038f821e82980c4af08e54bfe8a592fd8eea4bee3e08680a5f315f430152f7899e15428f4c30506ea47a297ac0610e821cf48bf91c5001a0a1a979c093091a1d1a978c01d04d94bbe89e80e9012a07f2918d2310b794a4e1169293013d4bb602b82729e9b082c1068f4ca5d71ac439d5027a04e083c79f52e987da48e403c4e9185da0be47485243842e044492152e78082017c077809f0f6a4b9636886aea5c70bac1c452e18b22182a96fc2eb25bb1b0c3938388a5b703c4236804501414b6601f840d07da4b5e91c8076a5ab013405d52d38432049c0f352d18aae4352967c20f067e05a2966c121042207c40f3470785de091c383528781e6011494352cb83ce07ac097855ca59301442188084a58f1a8c03c525f885a02222ebc59924bd17462e885d70cc10f0e1e183c10cc14b168c28286a587124c1ff52c18f324afe3ba854aa57b133c2a551b9848246e48c28284a577109c04152b9893e101295bc039082e11bc95ac0772567481405052b1844205d28efc1a923be4abe00e918ea55b162c2d4526f809e49ba955c301063d4aa621881c6a4a3019c92852a785e64712952c2f10dbe1bfc952801105694a9610681d0a5470ca41bf52a1872603a294fc2ff0446491294ec22322054a6e31c8637253316443085297876e0faa94ac11f02f94a4e35886eaa523128c93a435d86ba0d5c3305103861a440a947c58b0c214a3636586b2a517127c1fe52898dbe074a943c46f014143de08690f6a50b124c1fe52838b8e1012940c6d7051949fe8888016a4fb124c260527b8206131a93cc5630add49de3a386c50d461d0c03c800707d548863a39220a4eb0c3431c527389de04f2938d12304d949be0da918ea4bb1a9c03c525780a2463a923c3b707d948de2498404a45f09b41298610a44f1ad4377822c8e0f027c38382b4a44b01d48c39194835f04240d7921d809e463a90cc7850ae5485e267921587a213c2903c425080547760c3919486d307dc92e436186c219641b451bfa37e0fb28dac08d2369472604691c8a397018490a51a980c246a237bc2f70ded467e07791caa21f01ac8875189891648da347c0630d1d4456103919e8fa70bac18c47cf812648623e6c093245d1f2e17a92268f87018c8ee47bb811a481a3dcc05722291ed610392568f6701ac92347a9840e48723d3c20723111e8e243922481470234051479d80ae09b203cc05d00f101d602e807480ef017403b407b80ba01ea0e8c08f03a10a16030828483a7023c0e943ef80c60fba1f6c06307d9027e046809e888b024c22243eb80c60faa1f9c06307e50fc603183f085130184144428d80c20a32143c061050d0a2e030828a82df017c0b7416b80be05aa0b6c05f02d905a602f81688887024c22140a1811a028215ac0910569111e049844685670244159408180ce02023ccc7c30f711e363e187988edb1f0c3b6471f8f861c7a3c3c7c30f191d463e787508d271eec34946cb8f761b2a3a3c7cb242d1a363e5868c8e571f2c3a347198e561c623c2c7870f091de63c387788edf1e1c3b747678f0e1d9a3a2c7870e891e6e3d987a28f2b1ecc3cd47558f661d523c7c7b30f1d194e3e986528ef71f4c3ce475d8fa61e52394c7290eb91cde39487368e5f1dec3d446ef8f4e1bba348c7cd0d211a563e6872e8ca71ed432940178d2a005a349c693002d1a4634880168d1b1a3400b526d841a0bc41c4517980c245e28cac11d00be4652930c20524c149ae080804d231d48ce2499232a3ef01a48fb51e780ca479a89ac099226944de04c9136a237015c88d5269822243d222ec09b08b902fe04a80be817b025405e50dd80d2437214ac0690529117e04d845e88c7026c231429d80d20a7214cc06905310a5e0348296853701a414d42d181320b42164c09905910b2e04c82ca859b026416650e9813243a2167c099059d0ffe03583fe82eb019c0ba417b80ce05ea0bec06702f9020e03280828113019404440bb812a02ea05cc095017105e6033817882ef019c0bb408580ca021286ac09721a907a604b81e883cf025c0f341ed812e07b2200c06b0801100e0358402a2130efc88450f380a243ca8dbc10d236d433603490cca4cf019c02691e6a4cb019c10981a502e9498e2c683c8a4c3023c08d81d0a4bf165c01a51d381ee474a92ec1030479496e0338213034605d291fc2eb01f60c4a386c0670426068c91f47018e1a1c028d0c04d020201948d05203841a018419f9202880b01ac20247278ef61c9a3a6c7290e994966028911e8103013c04046df8f961b7a92bc119030205a292ac097043a4912929c26721c9494610980e8a49f093413950eb813243aa926c3070c75492e032805101091b0624f85e681971b04065524980a243e2923c429010949160899243892a03a291fd23f02e949060d1806702ee48fe00e91e68103067404046cd8f4e1b3291ec63d097148ee04891d6a4731ce4351523780ba024c34b9222a46b44642f3523380d2)) (q (ReplayFast.packedGroup 6 0xeec2215489882210240328e2ca90f06042ba54858f0a15d2946c0a1251a04f2a41d47f1c5d520600a800525d13b2603380651d9151fe2088417208d51f6037918ca8f704e427b52d9876e4b62714c29f054238a2a3cc0e101ba15b2a3bc69507b951d6035806700ca394c6fe85051c953c8e71981891be93b267608ec91bd2019c03281811be93b260338ec100ca3802760cec9030e06347604ec99d92060c79146d7851a1b5c0b75473830e3e3277dce351e8e060c77d5471a01651be85585b9219151b60359056a8d71a2490cd2190fb538ae14f8e2aa8d307740fd5463a8c644eaa33c1871f113f0e15182a11f85519603580690b12178aa08d411123d518e3b4877ca8c3038406784c6a2831334a3091412275518609c9342a8bf10c4044545d803e0a52a2dc6a90e7e10441f5800700ed4b8e10492e2a8b30ba48e5468f8d1e0a1aa2bc65b0cbe097a096c12d024607eaa2ac2d128a70ca41bd5451843206ac0bb544f876e102c1f5544d8a3a2a82a25c24128930bdc143544789f6054a92ed25d0eb5511602681010105510e0108027005a00cc86784fea883110c1ee943f8e621d2aa1ed10d07fd50ee25083fea873164430954378b9e4ed2a1ac259052950ce1e386608337066c0bb543185de0a32a17c101010950b602b85aea85707f4a14c2010242458aa13c79b0eed50960348297005603a2a11c7bf0f161682a10c6670cf948de21c92370875507e0278086a83b193c19d541b8afa16828adc3d30b411c5638a878f0b46191c327867f22b60cea38ac7150f8a0cec325867ea833504c3268649282f17f4a0ad17d0d09504e9a9854a8e2f099c19d87150e2e1e3c3b385a30c9a13caa08c52507aa235aa07c1fd03f6014c05e540d88a611fa9fac58927e9502e2c582b90c1950262be87890ef617f2a03c6170b0617f2a02c0b705bd4a6604d80992531500e1878640a803385c7f5840d1fd94ffe7f08fef0bf23fe29fec7870f5d4fee099833aa58b4b1403c53f9a7b6227a9fbc7690a194fd62f485a8a7e712b431f53f18136025c2b053ef82c23d1a9f6c76709e14fae04a80290036025c0a981fea7d3110486553e78c2a1a1a9f2c09500360264015827305c121a604a809905bd202e45a8869108e202c9ea826127c604cc191833b0e321f249f053e3812a025c0ff53e18cd619fa9efc57d0b454f762949146a7b7026c04b93d68a33133428c84f2a7b3110430153d789be158a9eac09501320b829e9c03900e94f462df8660a79f1a6c31f469f803600ac13943438cd60d0c340869f0f914f36263847ca79700e495a53c9812a025c0fe53c7812a025c11b81f8a78b1e643eb53c381b2033418f53c18606095414b53bfa30e05a29dec2fd27694eee5978b1d07a62c3a12dc25b04ba19829dcc7730efe15d29dbc09105ce1b0a9dac24d052d4ece2b680d10989111e24583bb07e648b422353b1822613129d7c06104821a329d6c053274d4eae0c5816ca75342542b88f9ea74f041416a80bca74b086c1ba81e6a74719b434353a1821e4e7e10a80e8a73b043c9cdc21701d14e66826841720c14e5e2508402a72b0bec1699393849e0b229c8c10924ad4e3e75280411df91f463e887bca71b133c2a6538b8b4a4e26871867ea70f11ac2348e6ea70b4c0c2ff53838c824e0634d87c4a5af4b5c1f5537f9cee062c72e537da3e615329bdc111020639d29bcc05702a54dde2fc84448d6b1b9435a80a0a6eb481404f5273809249ca9b9c099060a03a29b8c60d22314dbe18482948d93106427786c900ed4db608c811d1cbd1b26364813ca357017c8d5536b8b264da633c8660a6cf03540698636a6cb0c7405782de8e030b9c189870105614d8e173824305694d8607380d5052e007c042535f8c7a0c629aec219024e05f29adc49f08054c5624c9314a35b081c8d6816ca6b30dd489b53578bfe4d561c182af06f14d4e3bc87db0eee1e6c30c85fd26a3191c342534f871e0ca41bc534d816e08029a5c4690ae51d7e9a1875f269343643425347895e44ba9a2c57b0b454d0e266851309e54d0630d900ca67f16f499ec75d0f114cd62669334a6771e2c2d151818af6460299cc51323d615d499bc7850fb54cd628991eb09e61d8c3eb41578242079a0a8c157003a0542999c6190d0d4ca699484faa663137c27d532f820e131298ac3bf07fd24c63c387a08fcf1f9c4984935820e02f2496c65d0b5d23ae26f84fc91af1d843c585a10c9a13c2452c4cd10af1d84278481b89be14023f3c8a50f7e1d443f388d7260e24b23f3c8a50f7e1dcc3f3893511d6149c3e3878510ae206c05b9314a65b02dc988c1dd03fd24d69888500925724ac99148a5926a19944528680a65714742ba53298cb616a2992c2bf06fd4c8e30c8600a643162c30551ef88a61572495c77b0e9d247e3bf8572921f14d489548fb83ba157a3f3c7e7114b147447d47e7a3de23ac09989350cca1f9c045808f012619f43df87bd0e261dcc3cf90d92622153c344890f0706206c0a1814b114a07742b1837b06421974197833b006a098422d892b260a16bc48f5311811e024c26584df262147be49a86650a4e47bc0998527264a243c990932310354c9e3e38680a64b023c04992f722a7133c8a98774a64722941138527126a19940ee81fd00a61a0409989350cca1f9c04580930122) (q (ReplayFast.packedGroup 6 0x4e82a7fc2170ad953f6089831e8aa713542a952b781e64adaa7dc2f105611f4e07d87d28f9f12343e747cd89161f323e1c2f30f851eee01c87baa9af095ca6b5375890a4dd28c1c1bd230540be10e902e91db0874476528d80824a320cdc213033551460939450a3bf042c8ef47b580be1ed23d9c10b0f65028e07680a29f13170c7c4542f809a50ba968c21d25a143a618190e8a9d753aca7b80bca9f3206c23054f7803e0084a7ac2cb01ce117aa79c5b90d1d53c60ee8560a9df0774a76c55f0cbe0dfaa75c0d301aa0b2c019845ea9d3128c18380e8a9cf12bc2b94901812624048658910a9cb0774a4454e3849a0a52a70c32906c5537e13385a2a9bb191c30154db85fa0a6aa6cc02f003a09caa6bc347053153561268298a9a7117494754d1a6061a02a67c64527021a0aa66c0f70d1d532e32f8366a993461c03b51e180a247821f7c3b707dd4a560bd92950399520624e83070c0e18d2347d4810d1d50c61239430a98f015c0aa4ec19d8238caa62c6730cd219bc6e94e019d8237d476081891c01530ea608cf50c2e33eaa60c61b0c3233baa5fc6790b121772a5cc3d707aa2c328e9c03923a5440e0328101220552de026842f285d52ae12082f505094b5608092d4a94328d451e83d7146d527e1278270a913137c2af545f843a055aa24c0f309124722a11c595006938663328e18a6eb0ee42348442a67f0dfc1ce52e38b8e50ea949c10d085e020a89ac2552269474e076937500e9460e084945ea05f126c8cf4ffd8b2e11443054ffb9426099c51e46338136019c1af835904b219841e380348c6318c407386329f470afc16e471f8c361a1c3eb871f0f1a0d0432785bc9f3715ec9a2861b267d3e2632a865b04b23dfe17e82969ef710542378045090e0edc28f944f0e761a5429483dc9ea3023c08e820b231938ee085945e9c37022404380d51bef00841fe4df38cce15eca11867e9bd7149c28e88e289a737ac33f43cb8b725122067c0cf079637cc0338df7081a10447a843e38812393a067c3e309a6033a42bc4cf10ad386635086849c070904a504df98a8e159a476c55903d1179610380fb235512d613685ae87c737cc1e583e300ca386c6fc80cf11da179425a8e19037e380c0bf81191c764b3c19f86d90e4e4b8a71dc065074638ea7bac0ef2525386e1d688ec9c3301a40328e1b1c310f8e6f983cb082210342f280cf11da06fc0bf80691eea3fec10380f5081a104408c805b075a40a48e982a305d21a8c35387e1238a1b441f187a89eeb10340358f9a9eab0a8c42040cf880e038406784c71eaa52ac1e54f558796527c2828531120938b632b865f06d523b603294891be638c41e58697881238b21e5d4b7079601ac203869687970ebc1e547e3837e150a1e5c06b1eaa3e241e583ad1f090f2e2f28f55296e01ac0338f27023204cc47680691ef6474c35186a523061ac407b803b00b604f47fe8fa51f320f441e580a1296a3a247bf920d1eea4ebc04987e308ee3e8a7fec06b094a105c7cd4f559be652e4a5b85e5031a101c035806900ce12d47fe8f55205e04648e986a30da21ea428d909f0232063401d86a5230604f4275853aa97b1aac3888312a9730eb4a5c54bb8cd24c9e285876f264d52e66f9806b096a414aa5bc06500d6101ca3084b51c8d52d604882470d214a3607780a09c4f04f436586e29c4b0104077928c9c0f16a4702c65b0a01380e03580651c06381c2048e049c37102470d4df99c4a10247134df780ce01946fb84091bf152ce9c0863ea9630cfc3d354af8b1216a23a2c7c50d0510763a2841ca08f52bc7178419208d52be209840b1c5952b63348680a957103420994a988224232a53c0f705460ba43a391ab0d46000c03a54a5848e472a8dec2ef237946e615091b8a9471f448fa54a1853e5162a29c1dd28a53e6e7cc84111f351a5ea3f86968493092c12486529c5719f46f5c6530f79179620380e1019e019425a85e51c56131c6f554958e7e1cf488891c5001605aa715d4951c5612d42f2840701c2033c03284c70a863932715c4b50bca101c07080cf00ca38ac0dc85e5293f019407080cf080e12d42638e4c9c57131c7184e219c5638823a2c7450f8d52762f985f1293716242d7519f8ab215aa782c08f233d179678285e5080e52240dc8542a9331d24379549785ea1be22f2c5e50826103425a840701c2033c263908c8bcb3c142f294958a62149429988f11002524e0a388248bcb12d420380e1019e01ac263909e8bc3179432a85e09e0b12d420380e1019e01ac78284c71e153c1625a8407081a51847825491a2521a0aa47c40d2095522625a84070d2e10348258df3880e518234bc06b28c2414a25ac4b50d2e105c035947921092526368816891db01ac0338f2703063b323fdc6650d091fa6229860a8d2f12d4032806b28f2392a269c4070a85134605b8480896b129c25a84b3081e104420489430d061efc3de87c70ec243643c2948f291223b489384f709e215d432484d309a21a5c0c094910ff51a5e3f4806900ce019402d8df312921a24342820905ea16e434b83f2a92305fc203820702d61b6c3a183f30b6617c2a44d489081e10242089491292606e407080dd00ca390c28084df0acd524e0328e40a923103c2048411080e01942a18e40a91f102420880651c8952362648682a917) (ReplayFast.packedGroup 6 0x18642578bc50a3a43b690c87fa931319944c490ef0c32506439087fb08822e3c3eb96530f8243b44bf50ef975e1104b19964d20ba2ebcb1590b1095643bc5ce562b897e43beb29836e93132fb4b158bad095e59245f2964d16e2594c4c48535225243bab29c1472ca314e4281564fa0ba413c2368ea2ac9b57349a7867903aa076489a9646ac931994b2455f5828e57d2b25d5e708f21294332964b0cfe1ef43e390d90f0a57b43fd85730c3214c45f393f51739592e3328bed2c564fd45f296498c3644bab23c38f06520daca70836d02ed59160e790deac871ebc3e0867eac8357349a7838f03e658fea9382fb076558f69c191f4ac77186c31f56398bc6177c25083fcabcf026caf3849b205e15ac89fc0e3044644fab1bd08f087a579caeb8bbf176e50645e15635a96647d2b19d4192bee2f9aaf3d4e52c662fdcaf38b770cd62f6c21e867f0f7e1dcc8658bceac675394847963317b22f5c30c843d23ea1efc3e2879f0d3653d431f8bd309664fd45ca5633a9ca10f4a0c8bf32bce2dccafb8be70b120c8c2d7826123ea1efc3e087132bfa0cec32f9606ac4b147470c541389aa504ab0bd10b04d9579e9a7961708c2579c2315617ab9a4d3ca9380d301ce11941e283c709f6585c2d495ef8856131aa8bc1cf0aa1423e8478a40a9d7089c0fd508fabde545c5de962529d60f1447d846117da12445ee8bad095e0f5c8475625aa2e216cb1281dd29de112c2af913d0cbe0dec1c99372ac4b10f4b128beea9d7118ca7594eeabdf2904aeb95172c6610f46b68dad2bde3762b19d517087a58965de8bd52aca2fc2a8bd6252a2d53de9a7838f29ed545ea8b8beeac631dd43b6913aac5f1db43ba4c458cca19ac6225517887a545c27d851117aa1a0c3df877321962f2ab16c4b30ae5545e21e865f17aa2fc4a8b95fcac572fb45f891fd173558a602980b8ac4f423c850840d1c9d5896a728a40ac4714742988cd4ac43051c2a1561f8cf21654330561d84ce2bb2b0dd13506f1583e32d86572c1d58660598480ac2f12040fa8500ac2b0dfc1bd83050595584e2558572ac2319442a5560f8522179ab06c0e503d1582e32e8378ac13438c33e4ad7a4a62b5ab03c1330a01581629c84fcac071e843c685bcac03137caffc0570a0157f63ba87d70a9e554eaa9915ca2fb1884a7a917d2745549ea9382caabf744a48ab55f9a712506aa87d50f29e957dea7a917d2bd94fb6a0d93ed0f215696ad2867cabeb08dc10055f38cb20a542f355f187ae0f5465d55278b1e549aaf7d56517dd57b6310866d0d091d4e97d875308e138ae1918e2aabd70f5c46b55e9855e0b82af3c0e700660b2aaf2cb77179e05844c755e3839e0df2af0c32106fd577e7018e64abbb0abc9a755db84ce2bbaaecc75d0f7954ee2bd866721c91dbe3c2876f0ece19bc266953aabaf07742af865b0cbe575689085aeaba719e41b355d18ab61982a7bd13529c150ce1e29432a9eb160c31085fca9d753d4a7b94eb03ba07f40ff823702a5573e24e80e8ab9b0ca41c7837aab97195c2af54f5805e00c4a7a55c980aa02eaae3c26716cd571618782dcab870c3c16f55c184ce4d12adfc49108bd56f61338b30ab77144c6c155b987ae4492adbc32926d556d61df849908bd56ce32f837aab630dfcad7c379043607a2ad6c0b505bd56ae1e2812f221a1192ad4c49109f6138426f8464ab4f568c26855a58f7e1dcc86555a38922131aab4c0d301aa55a24f5d0cb13d5568686784faab3f11942488480ab3b053428049b98a6214d44dc559b80621192accc66525f5565e090814cab2b033c4675593819e232aac8d49d0b61563e27d85010a720532ac6c2372699247e3b9891eab1700c40108152ab1302dcac3c527262e1a0aac2c02f22c5560e09c958186460ceaabfc4bd01d155d60139574a2c304e48b0557d8ef61eaaabdc3770cc155e611780e8aaef07540fe557581c21192ab9c3c708c94c5e3df87c70ec21e1498b5571a57a1de43ed868489a7160c33384d2aadf1d9c3c8556da84e1542ab5c25d049e16aaab4c2d100661192ab3c66729a2501aab2c6650a4e4bf495e5563aa965586a8b87d6aabf0d94aaec219024e07a2aadc65109e5556608884c6aaaf127431b55558f7e1a0aaa9c383039e0dea8a9d153257955463cf954f8f5a18faaa6c4b30c7d552e336861b0d0955262be94deaa8f4d143209545853e16f2aa0d5411ad5550e1cd8364aa83186c6b1553f8c321884678553d8c3218846b249638272258a661c51d0a62330aa9dc4f10a1610242b9553991ae1efa910c0ff244154de2be9252aa6b4e6471955338ee21df2a98c02104e513de29384f6a52b4a540e5552f827226aaa96c31d05c554ae30b8d688fa31f4434055298c323862a93c24f0b5d54961ea9126aa471d9c3e39156aa43530467b516b8c3245aaa8fc4bd09011a8635091eaaa3b4c8c30c951b8f361f64343551984d616baa8bc7c123e9545630d93a2aa27084407451ad80be46b2a88c36d06c1543e9819420aa1b14942938ceaaa17149c2898904aa1319948725507a6064c8aa82c25506060b42a81c5250a4e144c66c4e019c0227644e9c51d13a554061838636a36b03c48da545b81f2516a9afc0ff26bd1d7e337875ea76712549d9518981f24622881c095220552d603094b4a8331864a0c53a185fe)))) (q (q (ReplayFast.packedGroup 6 0x7f40298152ad2b0c2ca1a569381aa15b2b48cbf7266a2f32b47c53319995a3621e9406a5ff19a497f568b825605e2a31d4630ae55a2607284c4a2cb10f48b245198a32521ea43850cad0f1864b1e5685887a11e2b3fc79f21b22622b3ac3d1095614945cd563f8c2e34cab19c4af0956332aa59d14b1a2e59ec6a65353a26a4c361a5837896d706fc9864783870654523a9c4af2c7d0b0616087830ea60774ae68b6b17822fbc5d88bf717e62dd42578baf0fb61e142b98be78a262f325d7c6190ce21a125b5c7830ea60774ae682c12966149c5d68baf16d619ac34087bd0f8e43643c296350ae612bc5d94b6b96d643b45bb4baf975a4d4c5b98bf5175e19ac34087bd0f8e43643c291510ff657b42b983830c2a2f9c255837d06f62e7489a86590bd2177a5d6cc4517da4d2c5d654b3977a2f0c5d194b3177d16b62f485aca9bb126c22f512787a2449aa68d63b270250829eec1cf29d54d2e257912a90af04e49ee475385821d4c42b8bd8930b0c2c14a485797622fdcb198bee8ea71e0c3a98857176e2f544c28b6f064619ac29386810f7e53449a542b184861a4c38182b0a9a313345e2534b8f6e160c97ed3f517a526163c18bb70a4e2f54194934f17b60abc89a8665130a132c326936917a61884a6885fe930b19942938681071e1efc3de876109e604e419b89850ca60db42c194e10cf22f4a97dc24f2cad215e16088572ce94afe346872d07bd215e29384cf25fa5a1442b84412aca2ddc33592fb257d215e2938c4517e24bec34087810f7e4d2c42b52fd8a4e133cae6934f039e0abc97e8bf11766110486f87750eee4bec3cd94dca697149c9a59564abc30abcaf05675acea1e0c5de8441178650645df56758f062e8ab24c11b2d0158fe335912a9737453c900491f923e152a3a9d63f05821e0cb3f875317b22fbc5d89649173d1d4e293875316de2e545d3866b2ce91d4e293968517362ddc5d08bf10cd60f4425584410ea52e6e29386652aca4bec22087812c262e6ab42c4cf0a4e2dac5d98bad064619acb41d56525f61a043eb87bf0d0a17dc3db568183a21b9400b567f97862e8c5e08b912cfb19942989675895644aab24c44107a212ac95e9309a61211c2b1fc2c12c921e0c5e095cd2c7e073c1b6963717b22fbc5d89675173d59e60fd81ff020602f2b24c2c12c9257340e79678ac7f4d3c89a95cd03b207541c7836102ee08dcb1f52fd8a4e4bf2b3cc5270d061efc3e287730d3659e45f88bb317b659ee26790deacf34e345ea8bd7174e599625795e2a5fb199497e56498f060b04ae681cf177a2edc5d18b91088212ac2989532a6d316249b456418882559297ed2fd271958de294916aa70b4e1433f562b804202ccacf55d78a62333aabac32f06f11c7e338871ea79b149460953538cba163cb0a516b937a14944ec42c185820774aeb908f1d933b242b6513fa3d64544617508f81ae44fa764c495089611e2760c49b0ad9380604a809b019a036c9e64cc3aa06330c76047f1acba0de2160c7831c024fd425a959f2cf6025405982c122d64d3c29f867b211e58ac011806500d6054c21a84a506de09b42d7865d2c2a073c0f98ec90fe61fd43f885132ced45ae25a959f012a02cc160967b27ea08dcb20867b211e58ac03280672aea11e48b583a32c920de28b5c1cb038610ac0fa85a90cba5852847d59f2cf60254059962b2cc93b066a5851b1999380625a8e00987f19943358667187d3806b3c87832b3e025405980ad288a0b04b3e934f2cca5974017837902a605e41d183a91d82540c7004ec1ab3e025405980ad2cfa5994160965d06fe073c1bc83a907460e0c3c1967b2c56198cb3c934f005e05e40a994450a763b048478479094a44ac4f9967713cd423e2b2843d2c6e423c8b589f3142228349a992f6a2d719f43df877325ee27d48b589f0acfb0384aba9527898e11e2160d52701be0b04b32567b8cb6197c27485af03b24482b3cd679096b00cc010858d096959e63c1853b2b3e025405980ad2c8259e423c84c701c2039c07296652cba549c017858f06f20dfc0be85a90b5e0e8c0fa91b7039159e6acf964101660254aba84652cca597407380e5005e549c0be837906fe0e8c0fa942f039159de48f914aaceb11042559532ace7135489d56718b06185c2ff55338ae654cc2a7562189f6588428054138882504ab37c21503f559b617d966b820a0c7ab20c36d2c8159a61bd837d01325972b33c09701320df24dbc5350a3a14c44db5665acba00d4b31c1d92c29598606a8566acbf2f648a58bccacbb0cbc1988034acb7039c06a831eab3f567c23f5659820e131ab2bc2fb059559561e48034ac9b039c2b347838f06592e26f81dd0ac6539424d93db227e15b2b24c65d096943b630c84af21d958d630c87faac671104a0c8bf2ac570cbc2c786608f0715943c150ef888250623c1c78317ee2fc4b1590ef17ea2f6c5d984af08822f3caf3c91f219543beb1595e70d061f1c3c290eeac57144428e85350a06051c4f451bb80be46eaa59c619095e58d29abd4b322ad26262c1862126ae4e8a3c1c98917b22624af38bef0f062fcca0c844117611e0e23c90ef094a1e0c34d8bf32bc7186431f55d58c920e0c2ff854d055e578a877c47908fe12942b9851109f6140c32d865f03ea57524c4d5e72c9626245ea8bd7174e) (q (ReplayFast.packedGroup 6 0x51e4a3282bf0b161844306849d284e592c32f934f013610f430a8d4108ba009c950837d039e0754074831b05be02740fa85012cc61d8c2a887770ef21d543ed96832d5e4c046ed56af96e61a12b41cd1516e234fab31cd791a4236d46d8866f268d519615f858b0c22183424e94272c96196404d80b72a325014228965d21e251942f494ed898e12026a0cd41057e162c308860d093a026c21e845d004e0afc9a7942725420df40ea80e90c5e30fc18d82df0cfa1efc3b9809d039e18542a78c3f0cfa1efc3b9875129da386469154eda60238646cb52a187224a826a0c2bf0b161844306809b1a8251e6a1381dd29da0df49bed479253935069be82bf0b161844306849d087a330c9fa96631a815a060ea837cacc74d3c61f927506fa073c33f87bf0ee6153ab25c09b06fe0de40ea81dd072203a4013845d2a9f0e9ca02542781560c7416f537d8a22162c15f860d0c2212749be865f09f54df61bf837903ba0e9ca0282df08ba07d4a2153518c3244ba5eecbdd26654ce69298b329f97197c98e81dd1f9544fe332866b1891423e157908ea27307742b1508f887a180a7e5c65f27b65abc2b14fc19f823f542fc8fca97df15f42fe4bdda6aa5ac25eac6790bbd2f3e30c938322ad2f2e26a91388f330f5c3cc4bbd8f16553a5d6c66f227e1a125b9c66f0ce230ba5b8c66f09aa4df4342479987aa32fa3b1c4cf09aa352a350d42721bd0b06160876317ba0b0435083210cbe1e643b1908f16e62dc4288851d0a6a13f40a389de96e32f445f18bc70cca1a0426a87bf0f7a1dcc3cf87b721b22dc48654b738ec60b04350865f211e1e645f1885917a20c845dc8bc7099a1994b414b718bf617dc9a846a185821a84b2587990ec62dc428e8bc696e32f445e3866909aa598c5f1485b8a3a216a350c76305821a843cc885917c62f44332868117722f1c2668bd295af146486b46a185821d8c3cc885903ba0dec1c18be30cca1a845e3485b8a6a277a42cc5270a3a350a3ccc2c117c21d8e56b865f0ec62dcc56b87990ec62ef442d8329188a2f545f8885d10b22dc434087bd0f8e43643b487850ff645742ba8573070a0e1c07e848901961bbc11696731795216e194865f03ba158c280814b27b60cc4197885b175a113c01a4bbd8f322fba3b1c7990ec62f3c2938bbc979f2b5c19487630f32311499c8bd517e2217442c8bbd16e2133c71586810afe16043df87bd0ec21dcc86c920109e64e348ae83db026e2f3a99ccad70cbe423a5e7c20d2d012ed617c811b0dcd2dce28884fa8f331e6456b83290cbe423c5b78bb50afa2f3c332952924a62dcc71584d515c12f3e5e784d526712dbe5b78bdaacbf17f4a13854e8f331d8c2be8ad706520c8432f908f16ea2f345ec867709aa1edc3cc876b0eea44ecb2f898d23f7073c0a391faa847164ca1151ed83ba0dea89fd1ed0a192b5e89f8bb515ad53aeab09634976b14d4298851d176a2e4cb29898295af2b5c89f94eb2d7219943408bd30c9a494c57456b997e253ae89f857d29d61994a94925315d5598e5e98680a9d753ac89f55d5a5fe2f3aaa9c4cf17a71efc3de877321b2554c2a645198f7e1ef43e387610ed21e1428c4bc5839e4bfa3a2c7450b452b5e89f8ad72c962f145b7cbd50cca2dba5e2d13f15ae592c6d78d7b0afa19a49298b4a96df15f49298ae295af44fcb3195d515ae2dbc9a795cd226a0754b23867917aa3504b5c8bd296df2f546a0857d176e2dbc5e284cd1c555ae63108e1895af44fcaea81dd06f62ed4847838309962b5c5e59599a3d656643eb4ad783ba5734332857d1c562b5ab0dc3830fa319943e84d418a3a149c6a04bb58a3a149c5da53f7a7ee1ef289fd61b0a8e598c89f934f2b9a44d40e781d52c8e19e45fb96b90ef2597ab5cc7db17de57b45f4513fac362fdc89f81cf2d7144fe1bd8383227e1f5c5f78b75179a15f426a9690ad732f342a384d52d71586e3b1964b17b14bfe28e92fe93bb147429a89dcabab1d8c5e18bf10a4e53aeaed90e2a67338ac5bb4763ad922f045fb8bef0afa1d8c32f832916ea423c5ec84cf2d221dd43d087d72baa2fca3b1cbef17ee4ce45ec84cf29d6073c9c687750eee1de43b1879b0fb6215c4c4898d17d25a445ba838f06da19e4b0d5691864619c43cc54ebab9a0dec5ba8383064619c49e29150a67307741bd838317ee5a445e6813329d64ce2b65d38d23e64542b64c2c117c11c0607f8700ad8f1cac35747458f1e1d12871d0e30d0538ae3358e2aad735ae42be8beead73597c5ba96b90ee94f769ee8574ad8b19f4871d0e327bd5b0e1eb83d519795b061578602ac5f1354b17854cad7f12542b3561b8652586ca7056bd8cde13549be8688acc700bcb3156bb8166080290fc09b243d5ae619186770f315ade0e781faa8231494a085351a6a217fab5ac6490a9957562be86190d16575434256b38afa537c4bc4d979b66452c6cb551baa365ac62be85fe8d33188434c508f83ba23ec2b1908f1d815abe227965ca82312cca0856ad82120802b55c5830cea185cb54c2810b795a9e1fa83c8ad4b067c0d281faac5f58bc28656a3893a50cc232557f897655fab50d4270bf95a7e01984e8a7af07749eb569d888211c24b9c26712e558c626a963122955a6e1e18404aadf0f5c900956f0b494fb61eb93ecad3312b4238569783f6) (ReplayFast.packedGroup 6 0x51c0e140dfab96038406e856d07d2019c032802301be204c33c87f706da54441c1838f03ce08dc0e18133112a4cd444847f780d601a40338065004600640a9853f200a3d8c72990a51e2e060c8ed87f69027195cbb0889111f6204abb0c65715ae465ebb0889495af19ec2d986630d02146626687bf0f7a1f1c28c876121b21da43c2876f224a45743fd850b0ae615d41db8209091e465a06fc663121223d426680df15ae19ecaca88810b66101c8a086812eba1efc3de87c70ec21da43c291250a1a142c2b983b702ce121c8cbc0fd045a465c1f64ad7899a544456b880481bf195c06f838f116d037e06f80dd2ece0e72ae5c0e101ba15b4ae5551180d2019ca88576b80d6019472585b91cb51db603480650eda387a442c1c50a722212b02c1472c095da645b976791f620aabb2c06700ca14fc47a93430266070c11b882aaec323ec40a5749828e20529fbc1870ae94d0630a8e18a3b716e470c51758fa20cfc800d3f7295937d6033833f1e8d250e03380650266070c11b8824925f04ec465c0f50edb08b48ed807687d30fa448288f1099a5d1c3f5866301c20374034806500b615b44a58df5122a4d040bf88cb0a76101c4a1842b2e921a2434282f91e5e1dfc3c087610ee61db49a1938d0a961434285813b0416122c4978e1f200203e48ba574980ce01943ea87db0ec21dcc3c29343271a15d409981cf044e20945b581c2919701ac034806700ca40147b190a5125e1f6c3c2876f0ae6232ca3ec4a508694d0607080dd0ada2414ba388f10046006440081530a7e04e478b492f8cc61a24342833f0b7221f433c892e9beb038406e856d0cae37d2797c2f90ae615d424480fd0412462a6fac82511f622c24a1c06b00ca250c3ed87852e9215ca4a1c66300d601a403386890d0a0e0c30a85e12a2219ea1f4c0e101ba250c1f4856d2ea90fa64a18841019e232c033806507d2200429c949303910fa606788cb00ce019400c802507d237d4bb082a110fa3cbc140827327ea24ba1f4c9050fd6038406e806b00ca016c0b0815b02be21f433c892f0ada09ec13f8e3507d2415a4a1c0cf119651f432b97651286038406f80dd00d219e4497856d129618e49a0547d9286033c46588412ece24143f580e101be0374035806500b65da443e867906da24bc400856d129618e430d827b04fe056c0af90ad1cb60fa61f383e900e251f2bb4c657067a5d92bb3c6572ec25d961b797638a7213eabb0c0e101be0374035806900ce19e4497856d1e6a3d642dc86391ed55d7e113975d8a4e47c2badc7bd2eb34364aa557578396072411b8154aeab01a47fa57538a724cc2ba8c18303023832717ce170b7238ba963c03d275e4b1aba7c32926155d36b588261055e0b72452c8a50f7d551e2bd87d50fae1f643c5878d0d36551a702ce050b5d5d2e98782bf2c155d262528436ae8f37ac28988f0ae8b176cb474f9b8cda3e6a9afc2ed26bd5d0e05b847ea207088c881419b823e066a8d3c05f234d4b7e10492dea92b017ca4a545b8b7246fc1e552d7882e00fc03b47a9830e516c20891110f52004c00192d6ae8301448aa573f863a0c6c074573d809e020ab9dc78b0b495ce630a863eae6f04448f2539d86024e72b9ac5270a623322b99cef91c66060c7a2573185c60b8418d82d0ae5f0b4c1cf837caa5b02aca96572d81c6039431b572b8c1a43a42f35729ae0a0c7ab93c095013611fab92c6570cb204c2b91c10101795c362c685a8846b034411a970cae43197432a8364ae3f1b8435245d98bb219829e6c6790bc5301e60393ccae3b137c2719162ae37163c13485aaaad755ac16857198422458ab8bc20103fa04849bc54c5806a0764b3451d39c663f3c8e982a11fe53506a628d40ae2b0f946cc571389c21402b88c09701320dfab87c14500b15616ac282c8ae1b458c0fe570b84460deab84c5612e0f12542b6546583b65192b82c2fb06021832b81c21902ed5c0610c812702e95bfe10d9162a5e300bc97856fd854640dab6fc5272dbd5bee2c685ae9bf737ec7688ded030e3b0ab7cc11902d53ca629389a09bf738246fd818d1e5138260c081831c115bde18282d0adeb17e415a56f3878a1172b78c36706c6087c0bb56ef8cb616ba603c531180d592e34491512c955bb6719901905463fcab30c0d12cc15bae1848296add33b042b156e7861a18ea3d3cfb31caa40e47b287a7200d403681f8fb9201a396c3d38f6aadcb113c23c56e382ee0d827e1c4e703b63f0cb70d4dd0ac53f0e2ae855f08be076c8864c07980e149c6094e238cf25b543304e0f9c46383c7e18fbaadbf14c462756dd86ce5b6e0958660adb35b541b156d78a4e2e42b6ac32b2da914965cf852517815b3e11081ca9c475b3c71156d5865a00d2b69c49509815a3e1858296936b149c29a89b4a94f0184a5356378c9213c28b5d6372d1e45aab68c1db0ac55b3e152829f1c2d08be0eb822f03f55b3647a851312115b2671b901d2cc70a8c7fb44fda19e00d40a184fcabaf598c29395d6ad7308bc11256af816e11f28e9ce3323a63a82b41c65f06c54f369e68c2697fb149c5fe56639a0214946ba564b8cda30f2711cfe31f86388aabcc1d70ac5048e09181250cc12dce3328b72aac308d4abc5479815607f2a32c4e70abd35063338d8c8eab55843fd40278b160afc30686110136))) (q (ReplayFast.packedGroup 6 0x16c0dc816510fa059e1b38329116105960dc81330a2209244a581d1266a09f419f975480b7200400c80e101ba15b434e81bf0a2201ac034806700ca016c4a587eb2b2614e447883e904fa1fac067806b00d2019402d836d10fa21040b38165067e387c4978ee682cb059419184cd266a04ec13c427d899a19bc035806900ce01942868bad1bfa3cd47ac876b091e16e407a876125b2449213cc1671196392c70f81670cde0cfc13e827923d651ac3ea80fd090e1edc1de918c87d3382c7698f7d1f4e3cac01d813707d11a7640080190a22019c03281c3044e0744124c72511e107462ba877f0ec2250c9a1401981c203742b6806700ca00640e881c904922414400851f2e6509260338065039209243f985352e65092628e906883a3006407080dd0ada01ac034806703a21a7433287e522ae1ef486c87f523d651d485290051ec63b1443382f50a0e476c08c820f030605a412492808fef45fc14647f58d3a07443f2801901c203742b680cf00d601a40338065214a40147b18e531e2e38643e891db091e0fc408c820f03061cfc888816a8fcb1a7400c806700ca147429a87f3038a08dc40a469d8d3a241428f8513100223c4ac9965310491a760e8801901c203742b6890500d601a4033806500b619bca3a90a5200a3d8c76287eb0076141c0c181191002071411383e911e223ac48a85750efe1df43b990d90492432c8a591eb077649fc90143e98a0e19bc2ba877f0efa1d8486c8249224a47ac1db927f259d074600c806700ca07440e282271296033c467890900d6019428e94ad0f8e1e1434e41d19212019c03288050a3e0ebc6fd4019803224240e883e90fee20144a5890901c203742b68067295a1f1c3c2947527ee3d8a1f4c51d1295074600c890902665b3447a93430ece1f1c48494ad129506c60ee95b2803304cc07080dd0ada01a40338023003200940e8815302fe0fa4a3a9747200a3d8c83481b1019e3ec407a87e510ce0bd4a5891b9206e3f6413682d90f763ada3f2c7d1266a23c21f4c023003207440a9815511c6038406e856d00ce0194a858905117e08dc437836d0395074607080dd0ada037c0e8890507d21f923f7cdf51fe91f963f287d087d30fa443788670fcb14d440643e980d2019c1f487e507060dac19488948fcb1f4429a836d0fe50fa6034806706c20e0ca5141d18fca038406e856d03a2038406e856d28ea01a403383e92926200428f90051ec6061c7d883ab1eaa40da1f4c06b00ce3d1c834850520ad0746337851d00d240140338f6300d64294283917501ba008c00c83e9029a07a40bf8f73041604748ca86d30dc207421f4c66f0a3a01a480280671ec601ac852850722ea51d40a387ef030e03d410387f50a3a19bc3e882f507d11fbe28e866f23e11f9607080dd0ada204ca3a84df0abe037c03387ef104a1f948a481f11ec620040c38fb08fdf51d4337806b00d2019c28e90a5200a3d8c283917500d2137c2af80dd00ce008c3f7914903ce201c194961b06d51fbe0338f63004600640a688fb03e23ec40c387ee9027137c8cb47e58a225d1c28f914910011c9629c95928d3b51f42bb43e98d021f1c3c287bd0ed21efc3b984d525fe432c2b9850d011e12148dd415b9e8e51cc71a40df87d2037c34e815b1212246c40284d521ae4bfc3de81cf0ed244ec44095cd116d056e34e881301be038406e856d07d2198c02d815b0fca22143f985430d021f4470c87c705f21e142ba8573045208ac24480cb0d8a1c943a18843067a0e22421c4070cf616cc1f8836f28d9056e331884321ae1f4470c87bd05f21da4436867910e22f2c0ad487180ce22ac438486d8fa2386417c86630cf60cf40ad890d0c36244a0add0d70f7a1da426a92ff0a1a056c37348438cb2210c3fa486b887a182a421c7d125fe0e0c0e7837b0fdd1a7640980df01c203742b683e90cc6016c0bf886b118214ec203869d0cf621b42d986810f8e1e1412587d11c32210c3f28f2e9087198c32c851911ca22443b6c4d517a5092e34087c70f0a1ef43b487bf0ee61d8402d890911ea246c4219343099a5d74865914b0ae604ec715850d0a1603f410383bb09161db4125827d1ea11a76435866306da54441c187d112121a74bb248c180ce01940118019117e21b41b6975690db22044368ad710dd22fe0328e5300d2401443390690fa241e41cf96fd108521ae07080dd0ada195c45f976301c203742b6866300d2019c0329595019e1a0470c87d111821efc3de87c705f20e0c26a92ff0ee61da43c295111e9a432c286850b0ae619ec43585b3067e462470f48bf9212221429c80cf117d22160358069200a42948ed88f90cf221bc43387d090270fa428e86570a2237ac29a87f32292205206fc3e901be144428e85351bd623ac406d7490fe5037e07080dd0ada195c06f97688fef051c41540df81be572c07080dd0ada0fa43fb881301ba019c0328023019e1f4440681e7046e051c442480d8cae008c00c88fb101a563c435480d90ce14e4406486780d2019c802833f1ec5204e3fb80df1026038406e856d00ce219c44a87ef11570dbc9f7481381c203742b686570046006445547f781c203742b6865701be572c1f486630046006433c87f70d021ef486c8813115723ecace48139146552c45547f781ba019c032802306da54441c781e7046e) (q (ReplayFast.packedGroup 6 0x158c47c855cab2b5824a0d5593846e051c9a6556daada0aec3f8556d806a0794b345551889e11fa7e5c1dd1f9607f41d4837aaa470cc49bc55118b1600c415f8331261e4a3c1bf849d03ca1172a86c09901364a3aa85c2bf1f4654061708105017553ce2c782690b5d535e05b84d12e8656a4a6b959f2e265c340a3842b0a85535e2689743092202dca7281dd29fe07f2a66c44d08f1524e186860ca8fb127493a5475895e273a902d205014551ce226860aa8df156487e546d9582517e1338a2ca8b7099c515543f83ba57329fed2390779130e23b81070922130a9fbc2bf269d4fbe358928ca78b1a8c03a539d8e721cb29c2c20f2df14dc607c92d6a65f54346af4cc5aa1a3312972c139153509260248248a59719e41b552c7a58e1104873864d2ad94b1e220965ea56b16443064271857e0b1c13852818cea5aa293fcff71e920cfc821525f8b06185c9c2523d887a4b823c7c30f0f1d47ae1e2855508c9476e0918034a3a30d8c1b3821f2dba05da8e7c56328be15728dcc8d7263d45d633085e704b245d28d7c5f50882118c845519785760dfa8bac30906aa0a527f3c4a327393f1e22994f09f7f128c24d92e09c430874b854e159f7e388470a4fbf9f7e0a8c1508fc69f7f3efc1528fe6a22f241415294bca1af19a4895507987721114a1f83de9fff0134b91493580aa24d27d8cb8304ce2b627bec5ed20793dce30c85fe9eb357441bf4f5580ae446c0a681e506f53d4630d866d225d3d3604c83072e6d3cd622783c89e5f195cb414f2b849a0d6c9b74f23891e53ca786c0ed00f13b9e10480fd0d893b4e18382d09d8b124c2014e839fa6407414f8ff69c5743643b896b50d09387e7378e651ce2123c12083b70816516a705c40b09de29ca6fed6430c89241601e89049beb00f403b4deb861a18da5decf230326061c7a24ad7a5e205324c0c02f029905ae08e816a9297048c0a649438c5e0b0c306492f84360dd4965491b840e061c465491584aa172414b49138a8e07a2486c25b226d24262e18660920b0a9403a49038776122c1f648ff807201da47cc21d03cd23d6110817a91e30d6c1a783b291d302440478e8291cf12242478eaa8d731cdc35c48e5821a497a471c0510b5209ca467d1cf05aa097a463c25506060a52461d4e300a2034c8c748c1842607ea45fc1272e0522de02791169163013c0a948ab89320efc20248a3a5ea0fb444ac00f002a472a448cf89277a16ba442c4890ae52206229856290fb18743424879823e05e243bc30b053521ce24284b890e31474acc486f899a145ca9184f290db196c2af8563078e5372433d3c50d11214624d845c908714d4293898090832f04294898c906f18645de93de906718fc9fe85a0905708cc412c397076520563ca87d8883b107433e481388b61572406d51523a24d12403c5db087120161b6823707651e3e2be878f0f365d342d14801aaa217f23fac477265d1fce0339669024e00d23f7c5b920b11fae17494cc8fcb1e2c3b085a5067213d23eec2c5056e0b023b5c211012e04448d7472581fe48f2364c1f503d11afe02e86be8d3b096414c45b58076046c07a81d32e3e01da1a8d4d7080a5a6c0198351053114662438505289d142e1df911926e2164420243e981320c0c07443bd89160eec1f5427d883211b495a4279824e23b2125c03b0d9109261db840b09de0f720e8d28d25ca1ed20b3c42d021a5b4a070c6072a01037e2c5860c81bb03dc03c405b85424b1a00cc16701be006402d81d10492038406e83bd0a2252b40678e190c2a09e206ec0e101be006402d81d104921444a5687bd21b20374035806900ce008c1b79647116e47ac70c83830c2a0dac32e85e7114503860b380df0032016c0e8824901c203742b680690046092c2a1836f2c8e22dc28894ad0f8e1e143de876921b219a4035806900ce47ac70c83830c2a0be4313836b064209f42dc946f2ed63d64285842b041e136485080f927ee1f748d3424b8492144407080dd0ada05fc0dc81bf07d24d0412543e984920ef61b688808497033c034806700ca38641de8f351efa387c1258ee6877b01ac03385b92ed63e9c7ac8f0d049703d43da803b2991059e06f801900b607441248511295a1ef486c80cf0cd2038406e856d00d6019c191824b23d6386430a816704f209f419f85b91eb109f6035806900ce3ffc79a85b50a0e194a13cc6690a2201ac034851904f220cc46385e70b1215e492988c284f301ac0348539106e23a42f385890af2494c473424b81be006402d81d10492144406788cf04f220140dc8539037e20ac0678669116e51a407080dd0ada092a13cc511295a1ef43b4866901c203742b6816104f25da4b39891a84f3132c28642498a2252b43de90d90f7e1d8406780e101ba15b403382790492233cbb2853927de201213cc51101c203742b68069004609e44409647116d09e6a5687bd21b219a4035806900ce47ac70c90571fea0e0c30a91db06c221dc2f385910b1215e443c88730c32494c579424980d21fbc8f541d180b60064288890922ae1ef444a90d910a2386430a89032c6a552c47f88f902cb1644987405b920a016c07080dd0ada037c0b281d110fa22c406e80690046591a0e8c17f02cf0cf41b7416580ce05949f7887c82cb01a4033816680b7006407080dd0ada037c03480671002) (ReplayFast.packedGroup 6 0x198473697cf0406083473c8e5f0aae55d48b15249882203e4243806305fa5e8c03b817f117e397c04791d70b6617241f68e7d0e7a49041ad8e6d05f208348e25241852a00bc0bc51d785fa4ef414d97c51cc543f624283b9088943e63868e6108625eca386ce7b23ae39c4bd091831cee1c342438e791cea10bc934470d9cde43e473292411cfa245487e944f24921d0472e917f0e1a068c19e93912f3a398a8ebc42923ad5e761208285053e5e828ebc1092f391b5e107805f067e1b5c8e291d70dea004414646d78016003436b52218c7a4882bf4c2db054a2b6abf2c207041239741ad8e6cadb704a4b6d4df5822639d4bf480eb021637740878e612fca39940698df51ce25fac14b4df5821e39840858ddd030e081c048805d022639d407584111bea39e435186a70e8e5f3c1798e6d2fdb4a4473e57eb8066035420257e9890a121cbf3ce73115639c2bf2c187040e0a84a4b91dfa3be39aabf1c17f030e5f860ba8e5cafbf0b9c88b57ddaf2a4334bedc5c91cf549e6111860724f15f66bd48e68afaf39ac8cc8e62aebb5d7473757d5885e39eabe9c065021603a2be6c06d2f995f3e04882f1238946168c297c72f9e5f460d28e6aaf8f06b4735518583564612b6cc4970ad946160d196d9230a39d2b6cc1a900ce121c24284891ce239cc73e809b077e22ac88497c70cf2176c03e96d8af9f120c0e683530692461473a8e7b090e12247388e7d0b8e5a6a8c2d185021a5f361b681cca30b05cc033817f067a39dcbb08ddd039a0d3c1a983491cca461473883c32f974a14be4c4211cf5461606180c90906104c245848f1ce639f404d80e9060e0c047338e69048e0a8c142918500f55f1e241809b090e12247388e791cfa0efc1fe807f25395f161508e6b069e3992be1c1a724255f0601f8e6eaf7f083cbdece6b069e3972bdcc203040e081472e8e5f0356049c0bb57b1af725ec473457bb894618dabdcc5711cee10c4b6e8e6aaf635ec473c57b78c7239f2bd8d7b1040e081472e8e5f2ec222fabdad78322395ec648a80630126121407e86bd0e925eccbc197b0af6715c473b57b18862022473780d101aa5ebe6fc9374abbf4d6c2d985cf2bbd245617282e705d20bb47338e65122a39f2bd6c1ab1ced5eae73482a526bd5ea61cf8e6aaf375e6c00f97a7810a10a473d579b803e00ccbcc8109021a39dcbc48e74af33109c1fe80d50109492687c8e6505d204248c18e771cde39ac0dd92490112398c2178241053e39d428c874122fe0a14bb3c33f2ecd43e69208e7d0616172414b801f21f14906bcf8e692f3604248c781091cde490424780650042014473197991cca460c0448e77080e10bca278e750e761cf431e80ff239a1d6c25c84671e2239e410b849b29ba0fa42fa93631ccd5e6614f975d0b721d048bf944aa483490428297991ced43f6bd290fd248339741099240a1fb141473b8e79037a10c487e881b0a795e962518e78af4703e403c57a19cd25e7e1d58e6aaf3b0224bcdc1bb1cd543e687c8e6aaf33460c73d53b7881239ba3d2d78d1cca093407f87a50e7a1cbc24780632ee216cc9e093b51cce0c249db8e6d041e397414c9797869e39aabb8d7710f455e561a58e6aa94b0244a5257938122024c7338e7309224dca9e2c28b2352464400093c4af2346dc73d578f853e0a8c73d8e631bba5e348db8e74af1b39ecbc08ddd1cd65d5c924978b9cee5e262b88e60af0f16e4247873d0dea0fb400a83caaf0b39dcbc1c1c11cd55e0607f82f705461044791577f8ab24462bbec62908ce17d422f52c580020034962577b8b8e39ea37cce5d26fe1be2bbcd2911cda08348178e5eaeeb121cbba87a50e7a5ddebb883ecaeeb126c04d806904060bb431e84870c5217d4bba83ed0e7a1d6c392846729ba40bc0188e5f041a08141058e6d1cc23974184835b01d208ec0ba5775876a441c2ac8e5f041a081473683a91cc15dcebb28e6aaee30edc737576fa782399abb6c21f2ed705ec7359769835206b46ee84131ced5d96bb28e6124ca049c72f820d2ecf0e847365765840a4d7472f51df873e39b28dfc3ab1cc1239e73d9765080e39bc214842f1ce2239c2dc83b7237e477abb2c10b2c135d8404451df9cde042c04882f700c216e43e1848f076e0cf43868e611cd6477c0d48e6d0112101c21783ed2c1239d2bb0c1a91cd55d762dc83b7091e0fcababc1c122394f462e293d0a95302ac1004e41aeae52a4720575788121034726516ba2d626d629889b4aeab15c47bb50d1a1a230ea8eccbf70a4e2f0a75fc18b0322064c75f484381ea4762420c84310815d364a98139146d3c46ba68f1108da39d2ba6c46f08d239ca92ec0f924ba21caba2c4a12e8a176c0198404ae9304648d353cb81da4f2a0aac05302a95d1e23488730bf21d643a4844490e711a44395737a356525400983eaae673f4c7fb82a11c6d5cbe1bf821b06f15c8e4ad813915295c7eb7e8e14ae1709847d157038ad6590c07456fd83822392b7cc10d2e795b7608581c101115b4e04b836d2e5e202ab66c4af0aed5a8622096a10a955ad6434826ca873026c04c9438ad53196432e85dcad074a6c30752a38132025c951565f8136026430856438136025cae58560ac371cf41f656098e863b9aae5c0db01ae15b2ad9c03300620ccaacec4cb0a01566601884e511f3))))) (q (q (q (ReplayFast.packedGroup 6 0x4e1c01f91c50e620f7c73d859d0be509fe12b8e6505ea0a0c13f8e6d2fde5fcc1a85241b01a39bcbfd838d1cea095c7328061040600fc96b92410d460a043688747011e002c72f816904323972c06c7cb1ce260162128e7aafff01dc00383eca52f102494b47cb8f9653f2bdbc5b32f6d1f2e1c68e75090e095c73282030f9639dcbff8e6101fa39e4111821d1cda397c9b682f5067e023c8d3817f030e3774c029807886239eac02c0d101111f2e1c68e75090e095c7328505300a39843868211042a377472f8e6d01f21f2ac02d80d071b39ec1c68ddd2ffb10bcbe257f5835202221c6d801071a53f672e82211cf1480e263842b1ced0e3673d80e501a20e34af797fa871b095c732838d24061bde72f821d1cf10e3612b8e65067e0bd410180e501c61b64888872722fe5fd415082a31cc639a473594fd07560b4c7308e67071a03d4048824728621bdc2d990f11cf95fd612b8e65067e080c0719497295645e407b8e631cce39a416994fcafe7461c03d57ef842a087c73081871cb95f16072979981a2131a920d7fb04ae39940308203233a023c72f821904364902bbbc25b05a14eaebe08078a4831be4736520781f603dc88ace610e1a37721a8c215043e086c73097ef1cb9095e12b83511bba5e5cbcc435184ae038c1a8817f240e39aa1a8d7c104ae084c73080f5043e39b41a880e300ea1a8c37f9115052a231c11f94fb1ccd4456bcb825786a2397412b8e7d2eee37749d58541222a4902bbbce5d01a21c347308e7b2fea5ddabcdd7951cd95ddebcc82571cfa3974bbb97c51ce15dde071979b2db3173c14b53ab84ae39f472e83510406038c6ee8541248203d4b6c8e7730224eac88886a900f601d4209803d1cf639c4a1b8e6284af6014068801f04ae463cbc1980684af095c6ee8e5d044e061cb6c81c52ff9095e126825504ae0d447308211042a0e0473583ab05b62b62b6ccddd06a203d40c397f31cfa60141268e63007a01d435587112db25ddc73657f39bba061cbfc9813007a5fcc7315813830e0d4488a80f50406604c03a800b277d604e2a0805d06a2080c07a9115244a467472f82f9043639b2c08cddd06a2038c73b97fb0a0a39e4738821d042e5d1472f8e611cf639f407a9437222a489401e8e62b01f039406884271bee0212c03d7990e1a5fde1b681c6af331c341a880e3052a231c12b8e79044608740fc8381142d0d4606880e32f323974bfb8351300e0a5400f9761aec2463ac03d7992f795fdebcc8e5d01a2038c0bf97f71bba463c00f979705295fdebcc8e5d01c6150473e8e6b2fee0d3ca715799af32601c6ee8351030e4902c05c6db0e860fc2bccc0d101c60a5400f824d2f3205fc8c78ddd0a825fdc73e579981c60a54019801f01a20d4438680851cc2602cbcc84231cee60362b88e74b017038c14d97db1ce2038c14a801f01a20d4404288c71cce02441018e7d091e0bcc73d84070e1a3984218842f1cee39d428280fd2e6d601ec03870d1cc2034473d85c90b9e39f473897c52feb05fc0c48089086239dabe2c0d1067a1c3473097f51cea10bcbe28088afeb03f4bfa9800b0130144139858911c5601e06880e3052e0a6c00f918f2f8b0db4735435181c637741a893b50536398cbe298071cb90d4673d8ddd0b6617242e78e7d1ce2123c1a88e5d0426398407a97f086a339e4111821706a1601e6ee8e6b054a39a41d5839f06a30d44730580581c6600ebed829687df0fbc73757fdaffa600673682231cf15ff66ee824d2fee095412b83832ffa3984108838112cd5ff66ee824d2fee398c01e80f500ea1aac3889777a47e5ddabfbce63054a5dde73d97f71cd11506bfd854124835ffc730454182fe038c0c38e5d1cd615047329207869e49022a0c0e502fe5ff473d81871cba150473880f50406017410f8e6d05f2086472f808f238a1cf49038543080e5dda2a0c42507fa15041e08500a40f16cc2dc92071ce15ffe10b8e78affb5fe4bfdce7904424dfabfcc48f091212347388e751ce65f5620f9108a22b0cf44638e6705e602440718295049a398c00f829b040603447359115231e0214bcd81c1080e39c473b848f0a0a5cdc07e97d51ce944566ee91151cf6123c2e78e7086a337740718351067a538c7358e63054a0eb473443519cf6377407a8e6d01ca5fcc73182a51cd239acbfb8e7d2fea39c42e78350afef03442e492ab27820b82bfac20305f2123c73c821d1cbe4db404791a6afe739ec6ee80f501c650dc9da8e710b66172473e848f2fe34b6473757efa3ba397a8f5c8c70122399a0b1c33d0529009612a8e67012209347318e5d2fde0c2473c8223047e16cc03696d91cfa123c01291eb1ce6058c73a937b0226398473482a5222947ae148825504ae0c2411196610ab24cfa39dc60d23d500967318e5d0a0a39dc73c823f0056009400f80e9092a126c73a8e7302c63774bc1918e82c70eec031803d2446462439d81630d215b66bed82551cce0934731802b004a39e4251929d044637d4a7f96d902295fbe12a8e67049a398c015802505e639f4bce929d1cf15fae2508404af3b0bcc73e82e71cd25f6c6fa5391843e05f2924c2eb05f239a473e8113092e48a21afc8c71ccd0d6e7c4848705fa03e4208835b2f8249221adc0630d461a9c39c83ed0b664f0414b829b1cce00bc12b835b06be) (q (ReplayFast.packedGroup 6 0x20c0738031042a1aec73885b92f0e46a419e976a8d7710141fe85b3080e1aea451c0e7060a399c12383cb226d09c604180e701a6049c72f812b02520bbc018802300520304102820d1cf23984736929d0e1a4e841848e7d1bba39a473282a3114639c47919781080e131c73a4083825604a4018808304e244de73888a3880a170473d4271a44639f4bb280290046085404180e901d609c473691371cca049c72f82ef0b72123cbb68e61040a228abb6c0eb0e1a4dec9db8f231bb9228e04791a911460cf4bb65765810609c473691371cca04ac09480311cf65d94738910f08521c12bb2c2711cda44dc73292232ede39f2911c0831cf604ac09493d10c711c166ee82a32fb1020e04182830e09020e1388e6d010639ac1a697648107120c1388e6d226e399403081271cbe023c177801d0d8647148bf873d2f4a39f49118499092239c473a85b9010600541e5976faf1e5f62041c48301aa0fb43d18407081e3774bd68082a447049c72f808f05de120c89b8e6500c25e9473e91c50e7a03541388e6d003a39cc73c849f092a39c473a85b90776488c1f68ddd080e5db40b8808284e309c4bd28271025604a4bb79789a7a239eabb7c63904e15d162af846484e3008c014821504e25156075828301d21c1673a84951cf109c673e87051cf25bd401892b91ce239ac89b8e650b7201840938e5f011e0bbc10691c50d4e1cf413888f502fe06a4bb497ff1bb909c689b8e650b7201840938e5f011e0bbc10686c322fe0e0c0958129003a00bc19e835328620a348d486611cce0904bc794551cc639a42c5827127295bd6247848d2fcd1c1673e87051cf23efca7dc2150ad91c160938e5f041a0e0c89b8e6500c204a4017961b1cce091ca7d808f05de045c38291cd0dca1af40e9848f091a151c73891191ce5586e1bd82d0a26f5e5c89b55df8b8639ea93cc02f052d44de017829485df0bbc172802f052a0bbc89b8e7d05f25e6a89bc2ef05ca00bcc0145d98ba61762177c2e51cca0bdc73e95df0c6e39941778e6705ea39b489b83752bbe0bdc73e82151cf249e4273856ea26f39941748e69042a00a417295df05ea39b401180e905de399c017831d226d577e73282f729fb5e9473e54b5873e39a21d0c3a11cc14ef601984052457127c73c51df8226131a8ebc33f23bd3e2610786a700be0a0cbe78e670d46002c3a382f51cca5f6c9e04df7841e017c141818706a21a8c35387390da205a400580131bea39f4ba28e71090e1e8cbe785b32edd0d461418350800f083c02f82830002001c001803d02d2398c36d86d5277a1d0c2d987a31ce2176c73e8df589120be48e2473b891e16e41f640dd85460372319c5b31bed0d6e7378e71076e121c031809b080e0a0c10a849b23ae39f4bcf8e6106b6019408597d3245248ac17f8e651cce39b42dc82092c365f3a1adc09b0936475c73e979f1cc239c47378407094a08546ee843706b616cc2dc8e65277a0bf49148f891cc601649e094db052e399c0178df50e7618cc72e435b876e121c031828325b20fb40bf81870e8639ac72e835b11ea22fc732834d1cbe0bdc736808f1dcd475e24d8e711cde101c252821506025f4c21b91d72f3e39828ebc21509360c04be98ddd090e0a0c8eb85b325b205fc0c38e5d00ce484c47a801d006204ac2df8e22a3af00fc1db848700c60a0ca4092911cce39b4048820905e21afc8e286bd0d4e4b5c0bf81871cba475c9098e65022e52d2a64c70d2f1152562d98e7b086217c270fce1f2f091ece21787b31cf1479618091e4a70f0a7cbc88e62a6db0edc247840b0b660fb43a186ad007e4b3c730936d1cca5e7cbc78e68a6db00fc1db848f081616cc1f687430d5a1cf4031851126da39a407b82a500ee398c9bf9199069e39b446397652f9e399a9b6c40b007e46fc967c0f5032601da8e1c4092385490617996f49bef16e43e5d3c11cc91ece08690f48def52541f54541a516008473d90f700421ecc734870d1cc20efc73980931cea1214bd9870d1cc203ecbdc95df2f6a398a253ce75071b1c34bc54257a2fe50c210ac20304ae39941c68e750506085473c82210446087472e8e6d1cbe4db417a833f011e150425391a68a8315046ee8215080e1f2c73880e501a205fc6fb80828a8308541c68e75082e39ba10ac38d1cea0a0c12b8e651cf20884111821d042e39747368e5f1cc20cfc10a8ddd030e477413fd1110d520d4210ac38d1cea08542428e730f9639c413f8e77084e442213fc38d1cea39e410b9788842b60041c68e75050609fc2a08ddd042a3984a7e82571cca01841c68e7505061bdc10182f5238a1bd43e58e71067e0a34008980f234e062473b46f7811e1bda2a0c2151cc20e3473a828304ae39942a0808f0002002c72f821904363974736818729924b3a2a0ce7b04ae39942a082f5300115063e58e710a8239f42e38e6f071a39d414182571cca018410191c50d4e4b5cbfd84250be115061c68e750506095c73280610406150417b9115a38a1a9c1a8d2d71cdd08561c68e75050609fc12b8e6504061c3410882151bba397c736808f05ea1aec15197a0850703e407e911484ff16cc3e58e71071a39d413f8ddd0e1a398414184272f650a0e3e58e7101ca100a13fc5b30f9639c41c68e7504ae3994030820301ca09fc92083ff262a0ed47398e6f0126) (ReplayFast.packedGroup 6 0x1b642dc825684eb01bc96b8e6500e239741778117061a0c1c7368e67041e0cfc91d406fa5ae399473c88e71ce208540378283240e48a473a8e6901ce443c18082fb0ace39f473385b92862526496e406f91ce39c40388e5d25ae399473c8023005201bc103820f1cc239b438692931bba39f413a92431cea5e041d28e6884eb039ca7f406fa5ae39944738e7100de39b413a82ff060a0c347348e671cfa024412385b92f1e516213ad2f500e2397496b8e651cd601bc73688e71ce2141473b8e7904ea09eca5a8e0305460f2c731427ba5ae39940418e5f00e2397402f82ef294a472c733824106ea398c9ca91771cd109d62d985b92fd901be4738e7100e239742828e7725ae399402f82ef022e0cfc13a92591cfa1f0c8e286bd234e1a9c37a817f28aa0f941f38e7b00de52ac35d93a11cc501be0bf92d71cca01c472e805f022e007413d869100de1f4c6ee545580e239741778117234e05fc02f91c50dea1cf496b8e6511ce39c48d4828d002a090473d83ed1cc601cc9d0d11d1bb9496613a92d71cca39e40418e5f11ce39c40388e5d00be0bbc08b80230b724bd48e291a723521cf437a817f2f1e0a347348015048249541f68e631cea104492c8ddca5eb39e40418e5f004600a410a80931ce6126c2ac966101d109d673c80831cbe085407382750126467c739427584ea39a406992d71cca01c472e805f05de045c00e91c5234e1bd40bf92f51cfa0c1c73391790546463c6ee52f591ce39c417785b92f1e0a2a13ad2d71cca239c73880711cba017c177830105f639f473385b9012209d4a1852d79cf24b5c1818e67061639f404882ef05fa39a490380711cba017c1848e6d041e1b143a692dd01ce08542b352dd8106397c4738e710a8e15643e68e72a5af020c72f812f006200740118029005e0a5414b95df1c454a4e25194fea4f3126ca37526d881a39ba914c02300520854075828301d2125473a51d7874a39b23e1c0831cbe00c401780910126399c3e18e72912b05fc0c48e770fa7601c04347c3893a181c16881e508c91b8697a889507e50f2e6ee97571cf5020e0418e7d042a39e40b1c4a30ad9020e0418e6500e23974105808f11ce39c417785b9091e058c1e58e69240e1f4c9368ddd067e48a473643cb82c6039c4738e71010639940388e5d0416045c10a82fb05fe399c736833f0f8639e437986e11bf2074a0b1c16311ce39c424780831cca16e40388e5d0416023c02f82ef0d861b148bf874324da475c734978f0fa60f2c6ee8015000a0fcc0b0919ca3af01c472e80831cca475c936c8e71ce2123c0388e5d04160bbc047805f0d8a1d0c361917f010639942dc8117234e46a4146978f002a090473483ed1cc6101c03990f31bb9058e0118029042a5152041c02f02c6020c9038f7f1cd1020e0e78163252600bc93c83030612399c736808324d949e60b19278a527239c7388071004600a401782150906123c73e8e7906160a74074832d0262139cb304163805e058c18481a5af2a0a520b1c071039e5c940178e7b02c60a0c9038e751cd247dc3d9832d06ca06946ee41639cda39ec2e48e7d02c6239c738848f00e23974047820b05de017c96e526d80e23974047820b05de017c361872724d9058e4738e711cfa123c0388e5d0416023c02f82ef022e00bc10a833d02c639a490382950d7a039c37081d30a8e159c73c522985fe0c147348e67240e0a8ca5245418a8239e2911d7d91cd946fe244977b1cf909c62418270a26f39b49b98e66a21f01c472e80230052085494f81131cda48a419f8e64921339bc96b8ddc91cf48ac138472389c6140235dc6bb00f1037615180dd0d7700141424271a9f639e20b1c2fd005e058a041c33d053101c601880711cfa1aec04197eb1ce1020e00e808301a601c473e83011cd20c2c732890900c2049c72f830d1cda0c1c7338247240e09c404782ef022e39ac8878ddd11ce05fcbb4807b0d461aac37f87230dbe1d1c388831907160ad40e9848b2831239e04180711cfa0c2c73288e7060e399c00e80d3060239a44849179067a08540bd510f8352463a484c2a32ec23772473c08300e239f41858e6500c2049c72f83071cce091c1808e69240e09c4073808f05de045c01886f30dea473437091c5056a074c24585f512111aee0388e7d025604a4bc4407184e2020c0938e5f011e04ac09482ef0d7639a417d82fd1cce3994887807111ce37747358e7b226e170473851379cca018424786bd034b03d48df4071a21e1bcc04186bb1cd20bf47328061024e397c17f82fb1cce091c094838104e2023c17796f50d7a44dc73885b90796239c7358ddd01ea01c473081a5135144de04186bb1cd20bf4732806104e2049c72f808f05de443cb7a86bd050639d407380312f920ffa887c1271cbe020c35d8e6905f6399c17e8e65048e09c407382ef022e00c48e686e1056a074c2fa85f91213151c2328e728d771aec732802f025204ac73d8e6b069e0a64451c5cd12111aee04180d3003a1aec151978f1bba5e9c73847d3a40e16e47018e632f1a5e4473a46bb80621aec244848f1cea5f2c73846bb84ee018490382710106039c0938e5f011e04ac09482ef00620074361871122fe228c73686bb1bba1c3473087d30c7a39ec73a91b7085e4a4c731910f1c3d1aee1388061024e397c04782ef238a))) (q (ReplayFast.packedGroup 6 0x377410a834b1ce2121c31a85b30b9217342e18e7d05da18f435d85e5054a398c73587a52332538c1a786291cda0d1c72e85f50cc2083c73c91891ce6126c2aa921e8bcb0a0c6ee97c10bc91aee1418ddd0d461ce4bb84635869639c4041830f0506377410a93b51cc600f415285e50d561c44bd594fd28490d2e2e7834a8bdf09ec73045e588225e8a2a0c4a5082e3c4492e83b92f46185c351872b08890fbebf18e6087cf17e4252848d007e105c78890790b3a17ba1c6c17f02e9096612c829685070a0c73d435b85da4712141c7b31cea0fbc73e82831ce210a49718021010e5324bc2428387de39f41ad8e69122a1ecc73a82830e1a39841c68e5d040e017c243800f1cee10c41f3817f223a39bc73184090a82471439e94950c65150604888351cce0a7c73285c927810f9e3d98e750e1a3984bd88e73004639e41f3808f1cbe080447643e78e1a39841c68e5d0f6639d4141835b1cd224540078e770862121c103805f238a1cf42a085e512d20f9c88e8e65053e398a2f2c35b1cd224541c68e5d0e1a39843d98e750506003cbc245418f664edc73a400f890e081c0c4840f0a0a18d4007973687df0d6c73487b31cea1c3473085412f6639c43d98e750bca3994bc783ee8c6b062420786348a8310a42a044a78852173c9b0840286b739ac25387b31cea1c3473084291ce25ec473c835b1ce5129eb6e87b3094d0e361c68e75085e0434b04438d80460e340d592131cf118d610385050ded1796bc185e48c67121c20492468bcb10c43868e612f6239cc2438e3b0112021c1f38e6901a60354737801f00421d0439e82ed0c7a102414b872f0eb61c942d9977c87df39c41f78e652f1a16e4731944b0dea1c3c9af43ef9cf610c49af870f0e7a5e0c1f3c4870112021c0698e6f003e10241db82970b660fb21e5ce7101aa39941e58e632f4a39f4bc08ddd1cf643e470f808887975e34a7e434ba77a5b62177c215093e0d2c17e82ef28490d2e24f8e69069610121d2c28306120c0c1858e6d1cce39f410780911be90d2e1a58e7708360a0c01983b5077e39bc739848527825a3c7338e7d0c7a5d1a1a5d80526b50bfe17f97e501ea39ac73d834f1cba0d2cbe080771cde101c2068e711cf2173c9ad434b8d521bbc42142ff830e5ef2177d4db021e39840898e7504f739ac19e834f069639746fb8e6c84eb0a8c174920700ba16cc96291bf0e8d095e72e820f0df104462478e7705da481c20981111cce024412b8e652f1e3c8a12bce7708264664a6a8e6d069e39749bf8505041e5cda088c2ed240e04449e0978f1cc906b62c585ae8223104c79187ca819f06b40bb4071819e04346ee80711cd239ec24b81111cca0a8c174920704ae16cc2e38e7104e249b43474257819e125c06986388223034c2e48638819f125c73d821504ea39ec24b92031cf639ac0388e690222095c6ee82e900c2033c7309207092e0854288819304f601ec35587111cde00fc177923f1cda0e9407482ff012e081472f43a580ce07143f642ff892e0854074979300de4672177c30d247e39b212bd0f72dfa10bc0108e772fea39bc9718e5d1ce2102c2828b108223125c10a82571cca0a8c9c38ddc819f125c10a870d0222377406782a304eb399412bc30b0b925092067c2ff1cee04449038497019e0bbc73386a30dfe09d4732830b04ad0bfe08884972bdd0bbe3868ddd275609ee20c8e6e84eb008c8c89179067a4994bb38e5c819f1c346ee8111092e085404c83071e9a494403580cf1cba39c413d8e7726fe141403d923904e909ee215946084eb0ef473994810b660fba12bc21500d217241f493b50c6a399c73185f526c5069617e81a482df0eec246873907da16e473285b30e561bfc0b78e670f9a17e42a382571cd20bf414b823f0569095e37f821526c6398c9da964d1cf105be1dd848d0e7218cc1f640dd82264792041ce6900e30eb4735406f804600ac00d802d013639cc73d848b1ce2171c210943c8047239c73880831cbe008c2458e79205e39ca011c0831cbe01c472e82ef022e008c01482151cf201bc0b782571cfa1f0c25180e901ba39d49bd9255021a39847348ddd030e179206ec0dd04ea398206ec27b02de095c73e87c31cf248a403792d71cca239c73880711cba017c177802300521c347f393b71bba39a493b82ff0e821d0c8bf86ad01ba057403d42ff91ce39c496b8e65276e00a401182571cfa39e47f38e6904f61c346ee87eb0b6601c472e82ef00be01bc0b792290f8649dc1de97791ce509ee12b8e7d25ae399473c8023005209d4730870d1fce37741518e6884eb05bc12b8e7d0f8639e4914806f11ce39c40388e5d05de045c00e82070f5246ac44a8ddc84af39e40b7922900de020c72f88e71ce201c472e82ef022e00740118029042a095c73492551cea09d473082070f523774be9810b0936463c739817f012646aa13ac16f1cf2095c734806f00e2397496b8e6524520bbc4738e710b721b5c8eb425791ce39c496b8e650b7239e40b7922900de01c472e82ef004600a4bc786e1040e398438692431bba5e0473a416f80de4b5c73288e71ce201c472e82ef02de09d473e85b90dae39b417f83051cd2399cbc791bd0df61d0cbae416f81ce01bc96b8e651cf2239c73880711cba045c0608283240e39d4734910f06020bec0b78e7d1cce) (q (ReplayFast.packedGroup 6 0x18ca041c06701d60a0c6ee805d1cea4dec0898e6125be39a203cc0670506377408785ee80df0cf40358e5d1cda083c03380eb0506377402e806f292e0a8c73481131cea01c688a8067022639d40358e5d01d60a0c6ee800b04fe05a2037c33d00d63974736820f00ce03ac1418ddd030e39849bd810f1cd20a8c737803f02ba105c35f86a3001a4644142406b80ce01ac7388023042a05f40bb918502fe0354069806f1cca01c42dc97b680e3019c07582832fe23772037c023042a5e5c0be406b804608540bb97c7004608540be8177230a05fc19e806701d603541418ddd00d639d49bd81131cc20734734834f069a0d4c1a48e651cda5a6c15182e9041216cc9e2406b80de01ac734406f85063774011821502ee05f4033810f2f9901ae14184a5004608540bb8067061e5f4408a406780ce39c491580671ce20a0c6ee808300f23994151824700de39741078e6d0416397c04b806b1cf24a7473e80711cea18f4174920702de1aac388831480df01c473a806f00ce39c4035808300f2399417482831bba0a8c011821502fa0cf40b786a3232245e4142828b1cce00142d98099115603a47398e6f060e150473e416f80e239d41418ddd010601e473282a302dd091e0388e7500de019c738806b010601e473282e9050637741519207042a091c73380991cde00fc20b815d0d7e1aac04987111ce61264074830726be39f2123c0711cea01bc04180791cca0ba41418ddd0546481c02e8091238a1a9c0b7ce6f02bb00fc20b97a280e301c40338e71092601ac1418ddd010601e473282a3240e085412b82ef04ea4dcc7338e6f007e05bc3a586a70dea01d40ae917882df095c0338e710926091c2d983ff076a05bc7398e7d042a01ac177827526e6399c2fc806f088a119c93e42ff840e3982123c16f1ce639f40338e7109260854035825705de09d49b98e670bf201e4732824701060ba41418ddd054646f437991cd05690bbe0b78e730126019c738849300de01ac04180791cca0ba41418ddd0546481c10a82ff294a0bbc89b42ff810601e473282e9240e05bc73980930506377402e806f0d8a1d3473e92f30e16019c73884930546095c2d983ff076a0c62177c06f010601e473282e905063774151920700ba008c10a91cb2352001419e833f233a0e3472e42759cda082473c92691cc1095e03385e482df019c1778e7080df05bc0378e7482df39e404180791cca0ba490382831bba0a8c0b7827504ae39b40338e7100d612242428e7d1ce6026c94e406f80ce39c40378e7d091a39cc177d7c9221101be73c808300f23994174920705063774151816f04ea095c73680671ce201ac037929c84eb5fe473e80671ce239bc13a8e75083e5dec9cb42758506377401f80c700ce39c404180791cca0a8c24284172f4639cc3518275115505be011821502ee008c10a918502f9057619e8023042a05fc0ae97e08223069c0bb40678506377493680671cea020c03c8e6505d20a0c6ee82a3240e3c8c067c0711cf9019e1f0808300f2399417482831bba0a8c90382152f020f2c20884871cfa1a3c2d980cf1cce026418380e900ce397408887e100ba1d1c8e286bf24ee1a8c37a800500f605841424111841e0442067c0791cca0a0c6ee808305460ba4243920708221a3c2d997811cfa033c088ce6d252239e2067c0791cca091c048848705063774208808305d20a8c903805d004608540678747238a1a8c37a807b050a05fc19f81771cb9033e1418ddd0822020c03c8e6505d20a8c9038023042a083c72e80cf050a4644351807b02fe05da067c20f1cba0cf4bb940798106481c1418ddd00ba0d2c172830b060639f4733809100f239d4244863d022239c420885cd1cc61e9406785b30c5217e473c8e732eea470c73740cf9cf6033c2f84111819e01e473a834b0606399c1858e7d0506377473d85cf1cde4c541f38e72819f01e473a8e7b0222033c7384111850637742e782ef1cf1033e73782831bba020c735920706960b9420385cd1cc601e473a80e707c20edc21a80cf29aa0bfc73094ff1cf1033e1418ddd00ba008c10a85b30f46033c39e83a51cb901e61a5830b1cfa0b940419207050637741f484070b9a398c03c8e7b1cd610842158e711cee39bc9b6811080f3101c1818e6701220c24736830b1cfa0b9490382831bba39ec2108e711cde123c01f80790d7e1a8c106820902de39e472f8e6124f239ca2f2d7c91ce1173601e82a5297a01e21f4ce7b07d248cc73843e985063774737840d07d20d2c1818083061e1734a6a97e91cc517361418ddd1cde103401f83e906960c2c73e848f0606399c04883091cda0b9404182ff1cc217341528e631cd61f8c08845cda40e0a0c6ee97bf0d7d0fa61a5830b1cfa123c1818e6701220c2473682e50106481c1418ddd0b6639bc01f83b7081a4ba42d9848f240e0a0c6ee805d004608547358e6f081a4db41f68e770e7a033c8e2820f1cb90d2e0348083240e0a0c6ee805d042a0d2c73a91b11ce6024c2e68e7107d2122c1dd82a500e2398c7358e7d276a4664a71834f05da16cc7368e5d041e471439e926d07d917361a58e7500d2085424980e9005a39ec2e7842125850fa61a58e7500d2085421e8e79092a0fa40748e6700e239f42fc80710c1e20ea18cc2ed0632185c25f846708890d2e73d80830506) (ReplayFast.packedGroup 6 0xc1c31c4367858e097a12cc36506ce0c2412c47d39ef23ccc0c38e168d43110435085fc8f9b3ffc0e147cb895e2e3a078c4b101e211ca35cc04507ba1ae405047c38af2191c9f3860c8f671474b6247b18a3a52b23d4d21104dd1e96b618ccb07a634223d1c7b10d151d7e0a596548eb7121c3d445b5831a16d203dc58b019e06b4a06824f00aa0b5c03d47578b9221da392ceff1de63b0c6f68ed129623b920f6c1e703da08742ae400d891a0032387c70f0e4a2c823a5c3c307f91c969dd870f07a22c4a387d4b927751c3630c96b08e1715a421a849108b91c1608d824a8df707f402981fa8df3015c02a81fe8def0afca8880272b611bb692696e706f11b862d492ad0b1a567a36bc12103d11b26090821103d1040e08186c580a602ea35fc3c308011aee9a085e68d6b0774a3493ad03f90b3e01982c9059e0c1c7fe46ab8b32033a347c04501de1ad40e94635836e5be2314c051010d17be3378685175a1d7c3ed81812909179615f82e08b9b12bc31f45ad8f161c4ca0e85a28a8357349a7838f024e4f041b5451782e60ca4aa144038cfe47fc15443ff87ae16821f7c5890b590fa61338b4a832b1a0c0ca86dd0f8d0f9e25693ce8797192427943a5a26a4b2a1d0c031004205321c6c13915310d465f984af17610c2e29a835080d3026c034830b2b9d0d7e248847708c10d6e04d849b27350d4628f85291a950c0e1a689d90a26279a12ac3650606095433c8296869b149c4e9434b9382149c4e74349a22615b218cc6570cbe0d9218ad68f0c190bfea7a85832c050bbe7b58e5b03063c7a145c8bf06c90a1e72084171c910a162bd88328507110498493e884ff185c31f41a58652069213dc45b0c1509d60ec837f05ae07e2138d007067e3d9212bc43d2e85091e28b95b8842b4ad416e86152805069647d91391c423b020b7c2230ad9057615f8610819f114c308407b8172034c0839131059501d623c847f00e3041c05c406f816611fa035c65d0caa0d8a033c30d273d00f609086c8804b03ec1ad4023809e4aea006c3b926ed002e3188639093a1842002c0950009001e8b58ef8800b02cca624003889a4b82000c005067a0034732806b1cba0004033800322de398cbce835e8007001419e800d1cca01ac72e82831bba002c73081870002032403380eb1cd20b9c0018e671ce243342d997f0800b0a0c005800100ce0014734811505da033a002c00d1cca00040358e5d00ce001c73680051cce5e74731824d034900160038e6d001a3994002806b1cba0a0c6ee800b1cc2061c03380eb004609540128e5f244a00dc01e8e6305a609b2003c067022639d40068e65000a01ac72e82831bba002c73081870002032406280eb05f2001c73e80750d463e244a44025a74a52a49ac400d9cd6000417a8e6d05d252d2002c001000a399417482f5244500160058e610002032403380cd0506377410a80051cda0bac9248e691cea09ec037400580020324002400b8002019c0878e6905d639b41738e6705da39f417497dd1cc9000e00082eb1cda0b9c73382ed1cfa0ba4732979521b90006138800b000239940018005af2a01ac72e806701d6034c1418ddd052a0a6c8b88e63054a39a473d8113021e173c73a8e611ce200943d44003801601ac72e82831bba00140358e5d00060bfc033800300d639741058e5f00160004732800d00e239a407582831bba008c03d8e672fbe5f5a03dc2392749000e00580011cca00340358e5d00ce03ac1418ddd00ba4674001803d234e398c19e816e801b019c0118091011e399c72f8255274a4d641d494a88003002c1418ddd00d6397400080059cd6061c1d04001801a019c075815d1cd252f4006806701d60a0c6ee807500f60004002407b80ce01ac72e82071cc24dec0758283121100160ae8e69001a01ac72e806701d603541418ddd00ba1d1c8e2919d294e1a8c37a800500f60a1c20383e50b66100c738415daf52002a038c06b1cba019c0878e61040e03ac1418ddd00ba5f048ce400d80160a0c382400b80d6397403380eb0506377402e8e6d041e00347348113021e39d473081870016399419f807080170034734800b1cda01be1418ddd00ce01ac72e810f1cc2061c0898e75041e03ac02e88c71cce5f3c3538350801b002c1418ddd001a0a94151815d1cc60934732400d80ce03ac1418ddd00ba01ac72e8e6d041e00343a386a3001601bc737416f849a019c041c0d3052901be1418ddd007e020a006c00b1cda01ac72e806701a60244000800d1cce01bc731824f1cde057404186a3232205bca718e6482df0cfc142415d80ce034c1418ddd05460a54732408380ce03ac1418ddd004608540ae807526f60fba037c00b00d6397473682831bba0a940378e65067e20c2037d1eb001739b40378e65001639ba03cc169230e2412005c0790016000419e806b1cba083c03380eb050637740418e690226043c73a8e61082e061c9df8076810701e40478e5f012639cc0488e6700160cf40358e5d00ce0a0c6ee808326f61bb4730408381061ce473d825500ce034c9e096d902dd020e1418ddd082e019c06a87571cf64f0473585c90b8619e41a38e7d0cc21c942ad84672de501e619e806b1cba083c03380eb01a60a0c6ee805d0e8e4714351873d010601e47348e6f02ba0a9473d8e63286e4ed40b7ce710b66)))) (q (q (ReplayFast.packedGroup 6 0xd547b5919905da035406890f30ade406a740c2ed05f23a447c0902525ce06dc776434f80fe18a4879834f05f20bb47408f271e5606ac8124f2780a201fc04280d3276a0194066824d010648cc2e1867921e63cf479b8f21a2ea433c29d4e81869e0bb4028807f010a043487990fd0a223c8417682f900fe0144042810d21e643f479590230ae23e021a7c07f21e63a047a0834f203d3a0603f862901920bac7a58e811e560d3c8224e81a02e014403f808501a64ed431480cd049a020c91985c30cf216cc08690fd285e3d847408f4f081e46641aa81c7237e3cec1da8f5d1e4e4b6c7a94f4b835607047a550179ece3cac83e435980a201fc04280d3276a170c12680830cf203340328359202b19848678cc2a01f405481a82f3201d405617382ed20293e5e916816c9eff081c1078f969eaf023c8dd4f3b813619841e291be8aab155424d96f29e3f42242378eae8bab182c908407f80fe014412691931e3e175412696eb1efe3cea03fcf1f0baa06d403f8159049a3d5ca6a96eb23cd18ae24482ed0c7a18aa78fc24d23825a3c9e094d500a20a5c069918f02fe0b9407380e3067a5bac7bf807f02b20db4402934f0766479c8c1842f094e15b45359247204e419c80b903f1e3e41fc856809101fe04641078505090e46aa813c15920c618f4813923b02da1b6c3a1902d0a3240ca923d0c7206e18f485c523f9b7e36046cf93e91a4d3d363348f4c9e7f433c280430b876e3cfa181c30b060548ee2829032a383093402891931ead238e6e48dc51b8250646d0407f849a175403f91c130120934028806529aa0a5c0b8827301b24c6c47151c180fe17548e094d5049a5bac1b691e6a457185c5b051e7ae42238a8e0c07f1ead3cfe031848f2381230e3f684fe80ff0934461829700fe38f607380e30ad901fe2ea88c323ce01fc964842f049a5a3c14b94d51efe0db471e84fb1e7d479e12688c329aa3dfc02891e711e13cee0d7922a9187014446147b38cd21eca790cf3b1e4215c479e5211aa0a0b7a7b5c6611ec7139c91d4f3f9ec63d7c79f92111ed548ee2728034a47341b431e9018a3ff149c5994f57849a6022461c24d23251756028918f01a64ed412685d50ba717242e988e28bab230c25385d49187230c028918f01a64ed412691fe9e4f1acc39e83ed1eae15c479351ffa3fe09ca2eac051231e034c9da824d0baa238a778d2e71de148ce12694bf04e5484631e9210a45b123cc05522b836a0eca1a7c1a9069e230a914c58b21ae1f82912d4c70b5d0f2e3b083caa447199c92f522182ba1274987521f80aa09ca90bc30f2e1548466a48d950a2635c2903c599057a1832901c2bf05bd47fe2f494bea3d74bac94351e5813253a28edc4110fd5475e23485fca3974c6489851c3a8424c0cb384083810602128dfc065009e476a8dec13f03f11fbe83987ef1fed0c161829492871b0e344af51b9891248828d4c0db08b215842b1929d0cb6184a8cec65b0c15464607180d1063d462624792d8a30b26dc28f89bc906720d4419517f9de648b41de5179857e037a8bbc9b713ce14cc66c516f816e567a8aac45325c144de271814ca25b5bbc27d511d843a07aa88ac4af0c89443e2939146a1fb04249254fcf9f9e406414f8ff2a1f3160c94050f7893a11726efc1891bbd258e4b18a9ca1bb00a40a650d78c5e4b82841c4210b5138f618c83091c79420607693d2a0c34b944b050538c3617327f3d0d927453b5676a97511e593f0e32e825885eb149c62f42f185ea0bc47f04f9182524e427c4c66909aa4c9a7a6c66b0cca30c2791cb730cee312a141c4ab05053c4633486651af51fb60a0814900691dbe33687ec8a2b14543b74541865a15022dac2050b690d3629a834c801f03f40074f0d8cde1a1277fc44f2b31142e24c850a9cef00bc73b4ef38916522a772c46921f9270629c89c09da3121c94b4ec385aa59b2011c1b7004504461098110916f067445b49438b2a250a47fc0ed11fd3b0601c8f0c8feb12443fa40e1893a0382415c36d1055040e0fb81028c6b10b431a46c983e21b22474c08d11d107be10c81ee9cfb0194ba04e7ba2ba592a73cc0fb25bd39de00e8fc2979719bc5e54e09830a38226a0c6651a8139d6195961e9ce7156cad54e718152547a737c05722a905ae105816a9cdb0b64b354e4784660eca720c37501a2034cb7f9585024252a271fc21b26e538f632b94ca850f0a1c7208413081e102c71f4287850e38f420c84151c8d38f6840841b1c790a1e14390829cd7520c82946bf8caa197435f4e698296050ca114e67885e1342732ce33236e418214dc3090535398e1eb8527237139862b991650a95397ea9c86829cbb133498b4e49861e12943224e3b8af6161c95f419582c2065270fc51d21ad380e21584d09bef12bca484ded86ee56b4b2e4ddd80d616ba5d6c42525c5132626494ac962712bcafd4349842e0d224ecc7430c65274e26f96049383052427f4969845247224a4c29104bd245630d95472a9524269c1867e920b133c8a3854d02665ada473c61b21b520ee204883a8c871a1c8968642912b14ac90b48438af64a0241dc57b0b750a1e143909e84a7094c2d392ec906b20d46e786211ba920d630c861b1b9920ce6e98ddb0c2e3762418cf911e96061c71c47ed8b0618842de47e384121f423f0c6110c16) (q (ReplayFast.packedGroup 6 0x5582781c019254113f600c84fc9def0064b6a4ef5803255fa778c0192cb93bbe00c96689ddb00649b94ee180324bba76bc01924853b3e00c929e9d9b006492240e9803203a201ac01900693b2e00c90ce9d6b1e7c3cb4e97a7be098474b4eb38bae4c3a3b5c019016e4d3426897430ed607fa758c26715ed3abe32683fe9d5b57ac98f4235815a08d2755c0b72e8607fc21e95169d531644b954ea781c6034418f882a9d3702dc170478f8d361e3c3204e9789a25d0c2e98e958226568a749c02f2d3d3a46af595549d1b0afcb05815c9d1700640ee93d708b659a2744d42d0a013a1e0298500817f02fc02a81ac836306c489c4e818cbe44e273fce7f06ea220273fc453019e183c2c89290925f47bc7e3865b125d33360ee837c925f114c067892f0ac11e66666879919d5204e00c8f63102600d2732c6610baf00642eb4e3ba30a45da70ec1d92379379e00c94ef11f60aec7b14bd5ae3208020aac019012a56840aa407981ee01e20f5c37503d527661488bd491e3047c0bb47cdadb605da3dad6910fad1d661db83dc832b148c0ca472f8a6a539a38fc3a306d51b6e1b783b28d630a0438f462b9dc2379c1508eda8bc7151c22e45d58cce185c48444c98a3a13222e9c0b705c515be8c3816a8acf3f242dc8fd4894f161471d448f854a3872244c23928f111d6163837e87e3137c86a4359a5a6049c9ae82192c8d0c2e25583d308e905b632e86590cbe178cb4a96a882d305a462684af18b105a625584b318d503269ae87cc818b475c31f40838b1e09342d5407f812e544a02fc493098d0006028824d00fe021406993b50002129cc04400fa12e429c20490ba80030144126807f010a034c9da85d3049a014403f8083010a034c9da85b30c52043406a80d121fa50bc91980c500020d6402f80c9001e05a42b88f2482d30fc42b88e7e801f003c288856d1d160fc49d440c981aa0344064856d1f5903260bf80eb01aa034419e856d1ebe43047598505091e02348d6405f80a201fc042810d01aa034402f856d2141017e03f8001285e43f402f85711d11017e000805100fe43cc04280eb21fa017c7d48f851f32122431e841508de0114032c4b90eb21ac4050405f8ae2000603f86290002017c0da81b720a9017e000807f285e18a402f8ead03823a6a02fc16900020324062805100fe021406993b500ca18a4066824d010648cc2e1867902fe0cf407590fd011a017c7668fa9023212248d3820f1f2a17547d3405f82d20004064805f00a201fca17824d010618a404280c502fe0cf4075820702da3c3c781848908de01148e4416d840e023408c81d1234e122478f416980020324028807f010a18a41268083067a043487e942f1d56427c7d281b725ce3c2a000c0c900a201fca17824d010618a404280d3276a48cc19e810d21fa00040b4816d03823eac75892e71e2505b6028807f010a50bc08680011d3e014403f808501a64ed40328629019a0934041923321fa03ac086833d0cf2170c06280c9000205a40bf808d02da3b3c7d78119091e469c7bf85d51f5905b6046807f0c5243f40bf824d00a2020c19e8085021a03aca17830b091e05b2185c207234e046477b416980da06d40db8e6480030324062805100fe021406993b50c52093404185b301d643cc87e942f0616159c2b784090c661cfc3a091110e5e00040da81b71d4100062d9817f067a000408c87b502d23a34107863d0c561f4467e456f8ace01fca1786291d4e070474c4567849a01fc02880830c5243f404280eb01a64ed42d980c50192121c03280cd2466170c33c817f067a02341f88567036e07042b78ecb0232469c1078f931f3e17561aa8f6b2cc115be2438207234e046477a4567890e05fc19e8f9d040e469c08c8f07036a4132185c0510ace06dc81d8f871d2e40ac103808d08120c2a2b3c17f067a09cc2ce856700023a1c74986db0f69159e243808d069e3e0c77782072e910d3e237804508120edc319939d07bd032603f86290192070487990fd07660194028807f010a034c9da80cd049a020c91985c30cf23c82064c0c900a201fc126808321fa18a4bfb81b51e890326028807f049a020c87990fd11e10316028807f0c520934041833d21e643f4a1780c501920d3c2b78f2b035641d41759030869f0d3c1768eaf21523ea497381b71e1d0d3e8188f851d2a06dc77840c980fe43cc062900f00a2021406993b500ca033412680832466170c8f0867901aa0344a178511019254142ea834f202a5b5422d8567215a0be417690208adf3d6c1768f38869f0934028807f0106021406993b50cf243f43148f2b23320d5479d81c6819303341949014818b0314028807f010a034c9da8629049a020c2d9817f067a043487e942f069e15bc064816d13b23ed40db8ed702323e8436d816893b301fca17862921fa0144042810d049a020c19e816d01a64ed42d989d9036a06dc83649d9867a3a0497387b51d521b6e4ec86da9d03000478483f1a3d618ca0b6d0bd1f5e3ad40db92e71e29032606480c502fe0cf4282816d0db61d0c1f8944f081e424a2b7c34f00a201fc04280d3276a18a41268083018a16cc0bf833d021a43cc176856f0a0a3e5c207840b205115be1a7805100fe18a41268083067a43cc87e942f1d02014403f8085019a093403280d3276a020c91985c30cf2) (ReplayFast.packedGroup 6 0x15c28150499d965d8c0a68018a08b3d5440d503f8a4e351e28e8d469a9b149c6a6503583c640d42b0865f1c4140d60f1856283bf00c400e87f11dde0adc0ef80e8a067107c1e450318cb63f2478a4d698a4e35a2610c5271841275629a89d4a05b2dac1b7502b8a4e30a27d2cfa505b940a60738294a04f18543fd50258a22452471d40c9828e08dc10080c903f5408e97f8da283c33cdc0f08562a043047c9094297a7820a5a23ec0af08f9405e02a805704013c1e7838200a02b0ca44c4500f970a0b0451f4fd594860b045c44fa98d021efc3b087132ab60cea591d33316b21a1a12cc4af1645087e2d48e070caa197432d8259023e05dc071821f1f513e9e905934e852f3e9c14b4fcb81a6039c262439b8a4e0e6a7e4c1430a010c569e083149f5f3c542d44faba41a07fa7d4c58f052e01aa7d3c2fd05b905ce1b6839702e60d82638c51d18e1353628e8d4c9f4b572416f41c982e209620e3c1c921fa071a7d0d70d1c0e16a42c787ec8b37166c09149d58a4e27527cfd48909363e5a7cec19b06c13e6611881d7281d3e5e26f91ce874b0ca41c782c107493e560689692874b57349a7955d07493e4e89082c107e13e1e26f86609f0b49ac2404f839d96388a7bfc30f19e92cb60f1837a86c70d8c0d4836a87371474596439987320e6c0744f4f816a567a7a5c4fb1e7b13843f685029d63127c74bc5650ada398610e8562815311f42ae80a91e6d0a2e194828a99eb0b7490f82de99e3147429a89e899df0ca41c7955f2b99339632f931d1ded332629a851d13c9305618085e085170a2c1bd4c0d86520dec45f836a97330a449e64b91a63a050c01a4a79828600624dac39701d11f2e1578f728e1f1c3c5fc8b9d0f9623161608a328f9730547bf87c70f0a1ef486c87c10e1e23145fc89b514661f2c7008f4f172a1fecaa5861517323ff4970843d2bfa197c98e8ef08f971f2c7a58572936b28cc3e38785136a08dcb6b8a790f8e1e143df87730ec22e4448291cb172926d64da8c0d14f1331e2678e60981b26d48e5866512fa2e448b08b9494f32e447488b8e8f4b0e0c3e1470f8e1e29f460a88c51efe1f1438787a51f0229ea3d2cbf9182a1e940b28a778c2a1d523d2cbf9182a23147bf870f14f21f1434d87bf0f16186c9a292170c811c3e60a8f7f0f7a23143328bf9181a1c3c3d28a7719ee15f419186530996588253bc66514ee33c42bd8b0e962f33dc2be8b0fa4a62c5a3d2c70f0f4a14444db81470a051e963878bf9182a1e9453b85f31972564c11b8147097e51a42b290bf29d62c3a65cc5f306de303e2a1906a961f12bc65d47a58e1e2fe460a8c0d0bd62c3c15f87a5016e564ca0294db07620eb41d381fd2e0249fa3d2cb0f097e1e92587d4c10ea91e967bf87a5046e051c9e481fb040207640588c0f0ea91e961b790652eb612bc65c470f982a3dfc3df88c517f21c3c665852719961e7c3c588d70f4a5d0c05b843d161e33c453b8cf727be4be413095e8961f54eca8782610bca33da387cc151efe1f143df878b118a2fe43878b0f14ee3e04b9a4b0f8a4e2c3cae08cc68e1f2fe460a88c51efe1efc3e2869b181a1e2c3878a7719ca08dc6648cef1d2e4d3458a81331e7933265879549199133be3c588d729725524af84ce58be6314e2a2836f20d529de94c8a768e1f1e2c3328cf5061e314ca608cef0c7e12942688ce52b821c3a67ac6650c8237f430d84a519c9314e15f8fa3280a0984a9d8c5299cb1344629ccc71d2232e2606cc11181a1d525cbcf030fe129de15f8165284e314a462cc1517f23dfc6058ce90f7a436453b8b97118a2ebc67348c5918a0afca13975b19ca333e0b28c538c5a18bc781968101d130565fc8ced182a3dfc3df878b1f0633d43b9866b15023e146678c5317421c549ef813319f6140432f84df1d62338a7c2cf8319ea314c5d0871521ca4e2c9ef81330af20f5c67d930f198218bc3b54f838af6537c58d4eb182ca0afc992862d0c5e4a6c0e7843d0aa6336a607c6151d65303630a861b0c3230340b28c0e98a7099c58d4c4f816e07f25fccc5b14b62de45fc8c5518ba313c2888c530a05313e8fa87c70f0a313c629c1331d621c52627c5750ae6089c9a6816897f3316c5bc8c55189e31645fc8c5d0ce20c8c8fa8a5b0f7e1ef47c18c532dbe1e7c7568c4d016e5d0ca06843d18ae18645f74f838ee6133c32987e50b3e0f5c2d68eab18993e0630c878e9d5704cc7554f7f8cfe47d43358c149ed718b431780e89ec713549604f5d85be442c90f477b8f121decb584f5b861e3e8a74fc4a52e713a762e485bf23a13a660ea8f0a88d73a7c74e846b08d23a6274ed04908de3a7274fce9f20b611b48254bd597aa07fa7a9c5430a053d3e22993d69c93392426847079d4a00e407687069e9714745c94f45857a1842677cdf32b2a33ba7a0c21b2cdd3cfe01c88ca9e7b0c8c38b401980323cfa79dc01923c901fe00c807e9e7300647b54f3780323d8a461c019118539be00c8e6e8fdb00643f64f2b803246a2734c0191cd138fe00c8e3e9bdb00646f6475f80321d7a1adc01906b53c9e00c9422800b00640024f25803246c206ec01901b9019e00c80669e430064ab64e238032388a78fc0191f953c5600c931a9e270064b814f0f803256823f8c0190fe13c2e00c973e9e130064a624f078032))) (q (ReplayFast.packedGroup 6 0x3ad65118a1d1d22286a600c617088212bc4004bff88823ad25fdcc0117f646a45ff53a1918e4ad25f3cbe71781390e2f48e42a35b46b463c4eb5a80e3ad4b55539fa7c25764b55539d960e2c1458191a915f14e6e266851327d9256629a8958a72b56ec6af5391895e387a9c3c5350a3a268a33bc677185e19cc61e46778cea19dc6c55259903649629c1cd910a2635b24c1c5350a3a260a59ac5350a3a25aa1cdc39b167e144c59a53278a26345221cc4330872124499341e781ca079a9bfca39219628ea9bdcc3713f605846c0531f8a66150c96f5303ae2a3402961d43308fd41f600f80b88f334c0c3cc503ba58634ea804d31f00693ed699281f50bc93d9ea8580530bc901c6acf805300e202e423c80d52ae5395e7da90091cae3d9c81d94b120f94996932837aa63f3cdc98f42cf8bae0b3c01a427b9c5202642eb827b00694dde13f91652acd16f62bd85bca6e7128c3f05079896641e25f7c63f094a2fba8f2d1e508f1474e2a590cb099e350a638c52718e11b5e4428e1884bb474c12e96150dae4db607182cb2e5d276e4e88e9113b542f6a8290bc9c8b164430690e90bbd37be5048a0d0c3228423d3ce450f4e37ba9b0c0b117a94d7e21784808c0b16643025295ad9e4a529acc59121ae4e4c30852fba5f614029a0d5a308fd18162eb8605013238a299ec1dd09ca116c2b1532fa67a168a843d0872a7a5502949c65f25254c9e08684c4a5bb165c167c2cf25b5424606980d50c71181631885d70c0a036496e4cc5998a14c499750879ae654ac6b7440f858a4b6a007c00f264e42442079086a64f105420590a2a63f116c1e443f5877e0fd43f0531baa020b72984c3c907ea0fdc3f05303a6064c246af45e1a1d2178298bc6111f7a182a984c3d107aa34a2981c3d307aa342a936c4b324d94bee32d965f1d954bd62e4860ca5df3bfcb218034a5d720cc83852e9ac6a552c2938d62a5cf149c6b952e58a4e3422971c0e50fc10b26164800a8c27126430952df8aca41a27cecf9d07654b762cb8e29221a18e296dc4510c214b5e0fb847e9b7b185c6de52c5add2157a961c3d71ae14b061d881fca2b338dc7c781871e91112622483c8a12f175c00548bb8136025423588ba9d8f17cc7634ed588a24a3a700ce010bad3b1e2a2916b20d5394617e94349c8b3b540c681871d8d37966f1829f1bc9106e84b841b08321054728441b9c8a106c84850bb941228348ac8a10a12f425c85d84171ca949b667e84af197d1e9eba88dfe84e341ec13887a6a4cb22fc1b04e6ba2124e5c9904e4b918e1d5c06f4e3b9c96385a299c5331c7526de73592648a6726dc29950479fe6062c7994fe5a08e49b27e2d06520a211bc7524e4b9fda10447f8400b80161832721d1090b8e4c821f1ce4307c6392a087c10f2e513ef618382c89c531834307809b0bad38467d98e55030e3d92247c48f1c5238441518fc4891f3f942478fbca57f41047a3833f1fe94aee06980e304794a8616992faa53f124c8ef5291878644343a5505ba8124f7a735d4c3252138c68328e37082e414234bce6b0d2e523c71845338a66146c4f35011a0ce416c2fc9010a53b12fc143529b9c6e41942089058a52f186430b8d8ca52719741e4526da4da4132948d53f19fd49fe2f59072a4f312ac69d51a58c2e469234bd47f0d2d475607391d4a4ef026c23d526d9c66103482a5265aa4233ea92fc5270a62332a92ec14b103540c6b939030a4b33814b9397132b3e015400c94f324ab02e406a810708ca11e25f7c79f2d0a2fba928c3291dfe3bda926d36b1e4e388a17dc5d31d360becbbb5249a5f25ac41dc848d2881491e0ed8034a48b22ac23c5233a4663812757c5390b5e196c27f47e59d5e1f92921ce05247753cc919c26b0031462e258918a9d573aac8a3522da85e385a913d5a72e85464e2be919327bd487e2c186212501485e01c8f7485634c145f792f905e60ac2681c51d1a0548460a3971123ae1fb28f5d72729e63d2a8f3c61927e547964558434a3c30ce49ef51d7865e0aec8e9c37f2e5e1b5a8e7c4df2dc252228e4c1330a05256628e8958a38301cc71951bd9cee0774b4b51bb81125114a0f96aca37317b483551b19c0a16bc8d7c14b02863c52724ce490ba546b664d8ead18d146ae259827ea353185c2e651a7881a38da8cccbbd23a5464e130908e918305ec9ae887911813e4678c8e55031a3eca41dc617107609fa13ec0ed04f9077e01481de9bcf4fc46f34e918a4e3a42791c6691e453e2628e8f88922b19b448a475b81ea1d6a4ecc59513b107ae10d81ea9cef00c473b435786ae3e423afc4f90ebd461e2a391ae85ff188417f518585da46e28c1c20d244d09f6022827c84eb0cc413a470583221c12890d71f1d05445e07b91168497064412547f3acce1fca3f5c2a30fd5149689085249e43599c79047f1acce1fc2847ce9b211e5d0a8bbd05120b2102483251218a625b5a867c5270a3a2a4a855d0992156103472c4f9f9f2e117c07281571f3d42f676985e0a15b47d47c087c4a15302cc02c40258fc6009253cca790069429e7659604a143451c2ba92612719427e1608b82a1272aec56090898c323c3279ac59307ee139479a4f9981a23e6283fc939260a249283ac48108f202d4057844b1e063c82836c43d264530ae334866b185536f630c8dbca097) (q (ReplayFast.packedGroup 6 0x26548d24a25944a06b451882e305ba16bc32d86552eee034c3628e04932b0fbc19495cd261a265260cd591144a14e48964bcfa69e57349e08c18944b433cac883ef1bba06b412c86830f8a1a6c7e78a25061e0eb45e791a586524d3c9e09264944b377429f8a249f9f2b2c5678ac320a62a2a512c6830f7e1e7c0d68fcf05c60b7496a82af2782123c5148a272ce228927e7c6830f7e1e7c0d6825914624d3c15785af0af2290c52096711ee62b226eed59107de09640d68ddd061e3f3c6a0867d0f8a1a6c5348bcf94d644543208bcf2c7d439e30d8ace9bbb09641b681ad076608ec8738a311f4a54146ee50e784b23f3e1b6934f278237727cfc5af0b1e5bda769c38f14613abe1b68147046e57d47ff81cc9aab14742988cda9aa300740a58bd49a37048c9124c2186520e3c9a7913524c93066aae8360912316bc2d8889100d5301e0f781fa9803541476985e697fb0d1c2f34bfb9f3e206a4a4c32b12910d661ac92ca964717c42d84ac59a8219f44c8c7c50d360b044c88fd495070e3cb7b4995917e0dac32a85ae93270884a44428f851e002a412c23110490bfe33c8329071e5734a7086610b92156c305425984b20bfc50a899485ff0bfc4c98bfd05fe06b44c98c030d061f1434d949b17f5264e17f81ad04b2264c5418ac5180e40ac1f7956318412b1617f81ad04b2264c54186830f7a1f1c86c8785158a58d4a738c1e958b539c60c4a83984a310460d8c492c8230ca4cac1ad05fe0964484c2c116d10bfe17f81ad12122c1c335867f0f8a1a6c56283ef2739242612c8a83142a265412c82ff150606b4335867f0f7a43642d7959107de19742c7858d2e22242418782e305ba02c41578f0907063004591922316b930068a88b60921319fc3e2869b0c8a242460096870c2e2d72600c4af1649265617f81ad132a2ccc5af8b65164e59045a34995932a2a0a562cb0516162be48f38af6950709640d682c105fe2b624c8d00f170e46a45bd42ff84b20bfc0d68991142a0b045419653270d2a0e28e85311725264612c81ad05fe264450ad3d52361265e78a85ae932319ac33e87c50d360b047ea8b8716f659945c64753896657ea2ffd4251ed6481a17fc5ff0a4e06b44cb899105fe17fc3a983ef2e6a53acaeb47538cd619fc3e2869b0f7e1e7c84389090c7e0c3c9d582dd273e0abc68290e71aa10bfe0d689970bfe19ac972925f07de149c6b58d551aca110414082ff25cd17fe4c885af0b1215e450a866b0cfa1f143ca87bf0f3e06b43a985ff210e0abcae289088ea719ac33e87bf064616bc2bc87b70b12265c0d68a15099e1d4c68e939f1a3528be3e3878529cd28560d689970cd619f43df83230b5e15e42c487b70cd619f43e28795145e133c6b98a151a1128be6d98dab243e369250ac66b0cfa1f143ca8d6b243e57ec6b283ef2c65265e4c8899584b24f540d68e77132616bc2c78f1501625cc24c8c1ad132a265c5be85271321265e0d68fd493232e1c335867d16f626443e2499584b206b4160499383ba21b42d74991971a1a6cb324959a702599212cc25914aa19ac12c81ad159628a433f87c50f2a526c12ecac5243e2b4a12cc25d04b2292c12e81ad14a6292450a8527095e1a0c51794cf0f8a0c3c34d945504fe0fbc528425d8cd6097412c81ad0cfe1f143ca8a1d152e2a0c51b93a507de256212ec66b0cfe1f1434d8795035a097450d8a8b2d562a241f78a712a9a1864548425d835a09724acc4af28b10976335867f0f8a1a6ca4d825d1586149c25794d1159d09768d285cc84b356441f781ad04b2144499889590a6a09742d7865b0af216342c79403132626544cc89911802265a12ec2592b221444998853512a606b42d78eaf0cba16342c7825d108e1fb24accfcf2b2209641f781ad28c216bc32d858d0b1e500c4ac54619482290c9cf900e9f9f0964ac88535142616bc32d858d0b1e500c4a84259ab220fbc0d685af0b62196c32e86550d3a09647e7830f0d061f1434d946128de29542ea8a50a8df310488a8c18a8c31a0c3de90d90f8a1a6c3df879f28c251bc5358ac513122b4aa37d39f222a2a22a30ca8b222a2b2a12cd591035a0fbca30946f061e0962a01c9c12806230a12cc6830f8a1a6c5148a270c8a175412c546f85ba0abc5148a2724462892a30ca2f2b220fbc2d7865b0caa1a742d88a131f9e0c3c335867d0f8a1a6ca3048c38a72230aa30ca430c8a12bc51a4fcfa8c2123c7e784ff036a0dbaa30c53908620dbc70754599bfa0c3ca2ac2e305ba50bc463949d1c29512ea258a329f3f0e847cf544b8a6e254aa20c4a3264148162558a8ca1034814840543d88a61fa43f0943b892e11e2a18c5c70ad24c82a12c0ab01623dac13d4d63a6361b1406982d08bff421c2ff8c231ac64a045985423a73e2dda986d3c126195076b2b839f06f114ae2959200a8130344b4450018cd24002a03cef509012ee62938bb8900f1724403425f84be1982a01c0992635097e12f8ecaa7db039422f53e793e611044e75315a62a50ec30753d7966a25dc28f8b3ea7a734a46d084411b814f3e22680e8a78b2d1c97f8b3c8ef71dec9ef53bf9c3e28e29decc7d0a2632229ddc6f92cf14ede57d8b011d222be2794c5351e514eb6a738b7aa75712bc68353a995f6398c57c53a5943a2a54b558a4aa74731ac64e8e9118f5) (ReplayFast.packedGroup 6 0x19944eb8b952756243a56fd1f50f8e1e143df87730ec21e2c332823715be2c94133925327be16942d6857f0b02341c46d88d907b604cc277813728d21a4c58f86e321412b7e8fa87c50d361efc33287e515be2fe62be966526712b7e8fa87bf0fca1f1c3c28d6b1a8e539a4eace9923ea1ef486c825917f23ad44ea91f50f8e1e143e2869b0f7e1d847568adf2cca2754b2085751eb6367a56fcdbf13f25b3456f8f5b844e46f25fcc2591d3247d43de90d917f23ad669396351a492fe60bf82591d3247d43e2869b17f23ab66ae96651ab52fe68fa87c70f0a1f1434d8bf92cca47d43e387850cca2494491852729461d542ba912b0dae0be4104918a97f32fe46df4e999f461794a96809501622b8478192210cba175c0ec9324909f47d43df8267109e267a731cb2504ce4f7c2d689cb0272341a5dbd1f50f7e19943f293a92a6e31e258fcd1d2a922c7a56fcd9d10ae356a0e2d1f50f8e1e140e28a6b14ba2a1ea7389c18a3a29820e2d1f50f7e1e2c02c89c1038a3ab450d8bb9150e2a2caa48b24950f47d43e2869b1eb647d43df878b2a922b7c4ae4a1b857e542c7b3801d0042206c757865d2b5e4c920e2c9c123ea1f1434d805904b2288c5438abd176e07124e0d1f50f8a1a6c3df878b00b2398c4e08a1b151a099caa4953b1d31270602c8e6323ea1efc75687c50d361e2c4e08bb91d6a3d6eb328a269d6b47d43e387850f7e1e2caa494e70a3a2a924e0c25927ee542c7b3802110363abc32d85791382456c3874eaf82ba488422e4eada3ea1f1434d87bf0f16096475a826727be54ec2d28ead07ae2a3474cca8b1d322a22756ca9715322a5474cc2bf0429398e8fa87c50d3609645438abd038a3d6c88a4bf98a4e539a5facb25178b099c9ef8c68964b2c9ca758b2497731994514953715952ede7d182bf27ee542c2f2836f003e01348fb82150bda5cca3f2c78b0fc92ea628e853513c52e8e710856c972b34d47488d6a8a4725742918aa495cb17b421b4ae1857e3a341be974b093a3a6256ec6152e9528e625295fa818b18640624987a5c225fe04e843d26012596b328c9a838b2af4b328aba80b301640e28b8d2b9a291c0e7943f2baa2f6a424c3d72c6e3ab202cc849038a25fc51c805916f65734a1f81cf15b9016651c91f50f8e1e1402c8fc315b6261c4b28aeb15bf14d45894059947247d43e387850f7e1e2c332826724a616b42d285790c9a04cc1e9881b0a02140c32f851115be261c02c93ad17110166280865727c6206c8fa87c50dfa1efc3b98751071e4d3cae681d5058230340e782c704ee4f0400c82a900da016404e80a51ed6182c21e855126022f5a56fcb9316f21db45ca4a399472284a56ecba725fe2e9251cc26723ea1efc51885ad065204cc51c881b0eda28ea4c3c5391d5d25fe0e291f50f7e212412c8fcf15be47d43df87730f16199413392530b4a19344bf83d716f60ca4a1f9553174d25fe5be95cd287e073c2a68bb69093071412c8a3d17065734a1f81cf17a24bfc5e3430b8c364fca0e2c1c515de2b745708aeb0a3a2c4a0e2c259109225fc0e2826716ee2ecc335867f0f7e1f1c2d6878517ea04cc281851129cd071612c884912fe47d43df8665038a099c2d6925316f604cc326881b0a022e9c32f8bd2838b0964424897f23ea1efc3de87690ea219944c38a3116d20714929897b16fe193489d41c5828e57d411b809d1ffe07ec9ae81c50a720c2c5fc498784b221244bf91f50f8e1e144c38ae506de2e8c2b282671fa12e8e26f8f9903ba4b12572c1472bea08dc7ff81fb26ba07147e185390e1d261e4c3851d1471261e8fa87c70f0a539c521497f97c62ea48fa87c70f0a2e0c4bf89870a6a46ba4bfca3d028e08dc5e3946903f62f145e8484d966e3a44595484984b2212457791f515ca2b7c3df484984b221245f18bb31d222f0a424c259177209647e791f50f7e1f1c3c286651092089c11b8841109a2e8c4bf8267109f04e42d6484d9cc65b345df48499f9e47d43df87c70f0a1dcc3b08665109a398c425884904ce494c2938b7b0b5a15fc2c08133027604dca348017174e1b94850484da3ea1ef486c87bf0ee61e2c3328b6d109e2134133925316fa16b42d2864d0afe1604099804928d22edc8a8854d070e59227e7d1f50f7e1e2c7e74bb9a3ea1f1c3c28bb9175246bea738bde95bf1e2c56e8adf0fcb0f5c3f251a587ae16927e7cffb294216925f5cbe304ce54ec5f54fc38a62584a769c29b2e6535a66b482670a4e2b7a6b4c5a5268a35a48fa87bf0b5a13bc5dd4d63ab6650ca45dc69711753506058970e90d718544354c1980a6358a581c7531a692b16998881b142b1fb42a149958f9a0d9212cd59107de265412c8a15035a2654160959104b2594c9c38995035a2b12512c4df10364b3496248918cb646bc280425991220e9c0d68c1904b222441c78a2491232c0c12c83ad11212c0e4ca8c1905ba21a417180b11f8606b49e082af1da649ac6a0853f060619f42478b029f870aecb7d8f089f3f1d545c64ed39da60e9c12c8ed3071e30640d68a2496071efc582879f160659c45834ed384b20db44ca8891100930664ca81ad058231c45624995932a0e9c60c4ddd8cb63f0a60cc259132a0e3c0d68ed3144b3e7c16e4995983256441f78259132a224460c83ad132b56441f78259144a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136426b805a804b47d43de90d90cca1e0c43e8a530646208440f881d1cfe1f1c3c287c50d361e543278a970a4e397c1ed83cf144e210c92987171586160409b8f350d2641d425286450c7e00942bb4e7f9cfe3ab6a758a429cff1e0c5204701a3ea1efc3c593df0afa1f1434d879f17121864b4395491ee60994380863e9a8f02d4a0647839cfe351c32791f50f7a43643df87730cca1e0c3fd86150d120e0cba58a6b0c36299c2c8886b09aa29823c1d1f50f7a436440b8ab314c63ab432e859126161e0c5574ead857e2f145fa930f1de2185405a95c32c793a763908a989cff351c52191f50f7a43643fd861b1cfe164451f4e7fa3ea1ef486c87fb0c2a1efc3b9860b087a4dfa435c7fb10d6152a6a3d1f50f8e1e143de90d90c9e351c4978a6b15222a242c8954b2396149c54a492f88a60574746865b125d351e32791f50f7e1e2c2ce8a890af23fec2d14bf5857e4c2c91093651e052a4622984df2626220410e8ec8951329dc3f4464f8b3a193a543c2bf0f49292687287450cd640aa51ac5350aed14ae1ea852a8f874d147f387888c9f193c00b82612a762a2451a87c314ba059430a875515211f0e524866b002e0984872857d1515193e3278a590cd619fc3e38785155614745fa464f8cca005c130864f23ea43943df864d0afa1e2c389877314a61694ac087e502662a5c40d8ab1154a387c234854a8c9f005c130866523ea43943df87c50f7a15e4326864f0f161c4c34d90d90b4a0f5c19d81330f86206c8fa87bf0ee61f1c3c28d47150e0574987843d0c2a152cb128a9e950f2a1c5354e63887a152a3e1c579146e297c15f930f0f86185454c83830c820de4187825119e9390619783669bdb00847574c1998325cc227ac3d709e9351e9df84af148534962c88e229087186c4214d178a8e15a25fcd4e71a492fd6a738ad286cf16641b341e1803a07824eac2a313a92f9601394d6929316544a4440f8b2e103a5e2c59725b52d0627084fa964b197c7c94b0b8cf23a723afc1430ebd2c0e8128cc2953b4f8c78340a9819a02a20aac05302a9286e233918683c3035c0f04813a7e2204a497ce7f125d27661058f5693ab121c8ed498781ce48a24bfc66f28d5259606a8f2a83d739040f5484d812e37b2347c2050d1d1ece10894888f270a6c2f6879322ce3a0a3c9c5ed1da51cbea9d8be4838b3c0c02cc1e306f9005e12c801700b20714397884d0c962cac69c82670f66345a325c64b16ca37dc28e8b408c97099c4b2857d27be1d1487287930a22192c38c91c9067525966eb84af1c3e364a426cca11a56371c42689ff0a6a37da426c147046e4534a348d85039e408a397c059002e1cbc42688d784ce235c6868d390a4e438a46bc267109e15f46a68744909f3a446b7472f802e09646958d610a4e1a0c3e387850a1f539c6e341c580b2005c51682591582099c56787b31555016600b80590a1e3a646378017038a01642878e990dae32cc58584af04ce1c54099872f061e533c28885028e5f4f5416e82e3057a02c400c46d798de3a4463f450f802e29bc00b81c500b2286c5488e911539071600b805904b2328412c8e991581005e12c91f50f7e1e2c0e2850f002e1b5c3978bf5107b47d43e2869b0f7e2edc2579665160a099c2d681330a061444afd472fa3ea1efc3c58b07107a2edc5e246d7993a31948fa87c50d36259200bc50f038a47d43e2869b0f7e1d4402c80170dae20f442793d515f2099ca9d85ad0e5e319a427d3d5222a1734187861505c6481c04e80b126023b2c21e860b0a02050c2eb483d98d647d43e387850f7a1da43df86651f862c1c62c826724a616b432681330a06594c28889ad290e321a397c133042a206c28082bd09c64d84765401780b2143c0e291f50f8e1e143e2869b0f7e1dcc3b0866504b21b5c3978c5f0a4e235c1e783db276e4e8c446888b1112099c929884f2a7616b42c0823718ce04cc09b8215002e0af437290a118c60804117942503b607ea397c25923ea1f1434d87bf0ea219943f28c7b276e173488a92530c2a0c3c2bc82e312fe182a36bc0590a1e096463291f50f8a1a6c3df8751193a173488a86150c360c3c64c898705c5143e0e291f50f7e1e2c332805904b23a644ea84eb0a1e1b5c1ec8b2504ce494c9ef85a50b5a15fc2c089cb11b62364024813517522c0c89943d9a3ea1f1434d87bf0f3e1e2c332872f0afa57e49ef9253079a03141ec8975107a0cd429a87b7167a1364895846905611cbe8fa87c70f0a1cbc5d494e68e5f47d43df866516be099c92985ad0c9a04cc280881b0cbe2f4c6d546d78a1e47d43df87730f1608dc0a3914d2bea4f24a3481cf01621b5c58f959d0a991b5e8fa87c50d361efc3cf86650dae15f4afc9253018a4f1236bc14723ea1f1c3c287c50d361b5c7e185cd0c2a594c00c85f30e1e27644db46d79b1e4bfc6d5450fa3ea1ef486c8bf91d6a47d43e387850f8a1a6c397966523ea1f1c3c287bd0ed21c6c3328925124627ec29a94a30eaa3f0c36b857522560be43f1822b1dce1b0c3a1872707120cf41918d8126f644ec1a2850f09ae1cea397cdbf0e5e27e25fcd1f50f8e1e143df8773046e051ca348755247e18645cacd251afe275e28e94e693ab01640e28e9923ea1efc3c589d515be398c487d1f50f8a1a6c3df86650fca2fe48fa87bf0fca) (q (ReplayFast.packedGroup 6 0x4d341ec817f0ad617cc73384070aee380c36bce330f763a822bbc3ad280a174c15e92ec8ad705fc2b5906b1f1e410c75281b704123dd401c8e368ad705fc0da81b91f6641ec75c8e550412485a1ecd34d016e07f4090971702a65c04458836f1d8e3a6ca96974309a200dc46382b91e4a080c1ec842b23323e2a1eccf8f22b23dd4752439d8c320e72182c3051faa00941608b8706960f642b587bf23ea47622b5c02505821e2c9ef82670a4b149c57d43d98afa1a0c3a2839d0c32576a1cec7bf0f8a1a6c5f74367a7be1cba182c025069616741828367046e4fac1b983a910790dce11b836f047208c40b1856b09b217b48374367860a1674137834b004a0d9c2c8883d07460e0c1c8879329462bba1b3d65f004a0d2c1828163073a0dcc1b3852507b2136406980ad280d0f6661f93891ad10dce1c981d507b25a942b296b886cf00941a5839d028a0c140b1859d04de15ac2bb84d9015a44f41008e1d0bfe1854410830f0dae0ecc1c181eb06e6436c5e28aef006a099c1b387571fa51b5e18781b9036a045425e85f3218917fe7fe85ff0c1915de1a58025060a0e740a286d7103a00941a58305073a05142bb86d781a602b4848800b1c3a3ff42ffc2c7006915de2ce85ed004a0d2c1ce83050f4a185443b85772cb643c22bbc59d04de15dc70a81c11fb6401c14f90388aef1d54577439d860a0d2c012859d06de3b1c1ec839d0bda1364056913d1ce208040ec815289b33dac3d243d9a3220e4c1d9439d82c615ac83743058e2e211c1a58025060a16642c88577187e19fc3df8145059e04fc0fd81db18e213620a2c1452d750c16423834b004a31c41ce83d90dae475418285fe8c973aa4247c6151f3d0f6632583d9108e0d2c2ce826f004a0e7422987e9019e435c30a862d118e1b5c18f8f6b0bfe0874117875515de0ecc5b5926f091d1b5e056940c8c9730fc33f87bf0f1635a41a5943d07390f66423834b004a0dbc36b864b0766033c8c88ec307b120f62cc85970cba0de4002860908fd20be22991389043009434187bf0f8a1d843b9869b0c822efc4828bd6903b1e947b5881d07663c0ca3e943a903b43c406e94cc8f4b183430587dd279d15ae2b591e328e5058e22987e91f8e40d40b14717804a08dc1138f2929191b5e1a58577060a192c22980cf23d215822ffc4530fd217fc7b587e08aef164461f867f0f7e00941a585770cb6114c440957903b60f6405985d68c973ca41cec0250d060e743df45ff88a6075c2b045779e5213661ce802488fb1fd430893170c160b0c24b8f6b0c710f6610081fd024250348b1439d8ec21dcc5c0890516f90c16111830507390d2e00b826107b214441a5847d1e9a439223ec6470cfe1efc8e485ac86970f64012857708fa0d2c17a8adf11ae2caa23ec01704c2009426c857d08fa2edc56f890e8aef005c13083d90b3a1e0c1e780250aee0d2c17a82370e2a04cca348eaf0af2164461f90e48aef005c13083d90b3a0f3c01284d90af2191c33f87bf0f8a1ef42d687e50d3643640998303046e15dc2e686150c1a0b5c10044d9aa1229221ecc59d002e1e0ca6c8261079e009434187bf0f164f7c2d681330e8a16942bc84d91036140432f85ff07b234e458f8c690eda344a1ecc0250b3a0f4c38796530c960f6441e8caa8bff3abc5ea82d70c22183424e96f289b3005c130859d079e1a0c3df87450c9a191c2bc953b0b5a04cc3c593df0f7a43643b9878329b2009426c87170bfe11f456f91ac8bff08dc2ff94691d5d17fe36b886b0bfd1e0e01995308bff4f1c11b8c6318ce08bc10094a90bfd1c5e00b82610d061efc3c593df0f7a43643b0859d079e009442487450af228bc2bb8d6a89b3005c13086830f7e16b43c593df0f7a43642ce83cf004a0dbc76384070e2e1d142d2857f0b021e0c26c89ca8f07012409a813911a6234489944d993b6267c15f87a509b11c5e00b82610d061efc3c593df0f8e1e143de90d90f8a1a6c3b0859d079e21243a285790e2e243c427457791de15da38bd3eb0aee5b342e682270c2a5c5c16b860c8aef31ec6b99221057e15dc327d4271e05148e1c18522869714d41a544d9a3ea1ef486c84d90c9e15dc683464fa3ea1efc3b0864f1396215c68e44d983ba06c48f684d906fa122432f87dd06b623ea327d1f50f7e3a6415f8e8d04c20df421e85ad03ba559409c89c48aef409cba54197832e3c22291d25d1d1513660ee84d882eb5c040ba833106f513661bd83312d2d135e21584fa88fb213c69c43cf84de005a1a2c51d1861078629c8f3d2ec5065e16387f0832b16444978d4708a63bfc86b92e1019e0af401a81e11ed63bd423e405b87ee4a4a012c02500b619ac52c405b804a016c2be859d28da439202dc025159e016c3278025032a20bc52c8ad30cd619fc3e2869b032e0c3c1d38add0c81065e15f8bc524063e8c05a82611de243942bc8bf4832b0094537405b948e009601291f51cfe1f147c08783177100963c191f50f8e1e143de87690f7e1dcc3b0859d14a6207440f8323159629a48fe870f004a2ac402d8a97154a1db4b39865f2ec6257202dc6650a4e133c9c6910f257a42849008653023604ec1dc86e30b021a4a012c78314a647f4191881f23ea1f1c36e87bd0ed21c6c33280252ea62a94291881b12ba058409981952276065c1a287150456) (ReplayFast.packedGroup 6 0x3b862b2883320191126b8d803504d616c2208c26b2b210f8e1f18411082e42121fdc3fb08913b7e32d95191d953b76a17847a9db7453c8a34ed3a6b622ac20083c10ab93b164558ec508f13b2609095cc9d8f0b045234eb58cfa1f1434d93769d53162c0054e8b89be3a2a72fc44f1cbd3a2eb0096169cff162c3f446bf8d7e16a2737c573266e552a733c24d062939962c890e925e9397e27296e51c3b5c1c2ae4e01a38e47926f9d3b92295378e09080349ad34384b8e4d51871e2f3e5e7867919dd340e2998fda921b1344ba184a5121931c63cf870c84af095c4004ae984ce2ba2618c26715d52fbeb78916d276a0d945f5c0e302ed2ee69a084be8c2716447b580e90c26179a4eacedb1bc63b7476f89d51db11f0e31087c326aa1dea5dbd3452eb21e2258fc3a12e252b860f982de8f67150c29990c486930d243d94adf8aca12fc47785330a8642e256ec4572d4d294e45f92c4949302cca0649db86ce11441e449958cb6197c8e84993917e264c43e49839036052c0a185d7201114b6296947a92bb1144ba144fd968213f40a58502921f08dc0a24799897e14ec3cc490d887a579a482d10908fd0f5e69f83d71ae91e663cc8cc3211a23be936927919f9235e1cc81de91a74c0c6e948d1aeaa3f5a43ec4df258921de41986312191213e8f7845308f92126194838f269e573416081d503b25b8c9e086790b222652423c5271a051d1626f8745103656dc73a87ec90870ca4926483b9ed61832033ce290c22127403346478c8e4cea417d42f249620860868480903b0aecaba413f827e2a72409c0b11aa11ea695088048f2718645f7474589be3bfc73a87ed0a011cd65e2845105ae11fa397c38f29c11c4627d91370a051c0676597628bc31ea42e945d5ac32065c26cc45108f1123e0ec837e88fb4dcc30543f588a200d21cec0ed0d710dce417865b02c506fe0df81b926990d2e71b90811d490d16a328812860b12f48af42fb8bce10942ef42e783b204fc0fd425b889a50ea0a9d59b22c501a6012825b047208c4113834b02a601a41a287c70f0a1efc3cf95932e861344b93843d09223c947859405055e0ae497c8ba90ae9096e0128153069601a49a6814302660d0c9e483450f7e5d0c12d8451006a0af41738e9a84b71344ba18491269a04cc05b81fd2792096c0ea8f0b0ba60b9e13085ac84b713449a697432b5218d427c9593016e07f4b808143279258842038e03083e096c33d82e7075a50142e9824f21790b9e7c78e3722b23d2475282071e7d096e17d910b1cde0ccca194069804a096c0a9834b0b3a01a416083a92cce0b9c32d8597263a065a173c3a92cce0dca034c8470696009412d82390462054c2ce82e70a02206c32d84e317aa02cc00c839d08fa11e422680e9058638a4034826f28ad0b9e423834b004a096c11c823102a6050c0a581f7060a0b3c23f84811e4a2e3416182e6873b2e1c3808b8c85cf29dc714425b804a0d2c0a9834327920b9c12d82c1107a065c2708451261258821b3c3f707e90d0e0a596ba84b700941a5825b2d76054c18283450f7a43643df877325f6140440d859909962e344358b8084b70d2c18292dd02a600949e4814b028600d412d89430bae051c43c82e70686195c26f8565171a0d9c11281f509025f1453b8ea9084239121b3d3c92e3a07f489e8ee108fa53321a1c34b060a4b740a980252792052c0a1803504b6250c2eb814710f20b9cb1084fb152215945c68343044a07d4240842b083e29dc2f0860c8687458c77a94cd1dc1096e1a5830525ba054c01293c90296050c01a81470b3a096c26f84f90aca4e1c2f690c484b719ec12d848f1c510c161a28b87171a0d2c1ce8b8885cf054c01293c906960e0c18282e706ce0b0454883930b22136489e81eb0c1a185486d8b7719e20c8caf2834286cf0e0ca518b8c85cf054c01293c9069619ec17382c107220d9cb5d81fb23d2076484b43678286052c2eb800b058e0dc4189cecb1cc90b9e33d83050706054c01293c90b3a475417383a324ea2e1418991e9121a07ec27c91b919e2239c66443138c1a196c32e931d1f923992173c34b07060c145c2815309d6119c2ce8df31e9a260c33e87bf0f160d9c3de90d9170e2e24173933317d50c160a9802527920d2c0a396532bea05140fd8f41015a0c4c18282c103b2380426c4313804a0d2c0a9814703f647a40a29653060a0b040ec83911c02002a182c02502a6051c0fd8f4106090b9e025857b187e1f1434d8795170e2e2430b85d5244620ec13f85bb05ce03fc3ac83130e221cd2182d71d0a01054e012834b02a608dc182859d0e5e0d143df83b10b3a174c13094d90f064de48b7932d0e890d168fa86830cfe19ac1a247458f164f7c2d6952f18f11cbe11b93eb04620dbc763871706363c2c77a844d2d5d1c5e05b94050572501a36bcef509a10f663c18e6e82a700941a58305016e07f40a991e92a9d054e012834b060a02dc0fe80970b3a054c0ea81dd07b215ac36b83b3061e0c6ca0387168ad72b8490143d9816e4d341ec856b0aef562cacf4153804a0d2c18280b7269a07f4090859d0aee054c638856a8e2f497caeb96872e691b5e38b934c8ad705fc9a680b70ad617cc73384071c061b5c38bc3ad280a174c12792ec82a75c5c0a9801f2e6115de012834b060a167463883d9816e))) (q (ReplayFast.packedGroup 6 0x4fdc052858b069a195c1e1943f109e02fc00b826d00ae0144b00835308fa15721a9d5cd03c650fc9a782c506525c441c79481205e1164074835324ca05fc11d83b30226418c751904f256e38d21a9c38f06da0eb41d78353060614fc72b8f570e490f0e052858b0b5e15449a782c700f202942c5834d0aca195c1948ee727ee0e3c906826d00ae0f0c744847f255a12045e794810be210ac1b683031e2e3d5c8634551a69e0b1c03c80a9014a162c1948ee727ee573400b92f1078607a481192e287870e3c19482ff075e08dc932434d86523b9c14fc38f16221cba052c0a900f24fdc1c785ed04de005c0528fd306da1e2432b8655109e15947ee40a581524fdc137801700f24d3c16383291dce0b14b8895cd071e02941b0836b1c5a0db41d683af0caa213c2b2829f003a04842f68019069a14fc862429f9ff617b414f931d01660d3429f88b104e10a7e01a85ff1f261362052c0a927ee09bc00b8079269e0b1c19497112b9a0e3c093829f0cae19541a9884f117e2f3c052890f07e90a7eae68219024e01e49a782c706523b9cb2340a9a69e0b1c19480791dce4fdc1c780a9021e2c4432a83ad075e2914a1f8565053e16bc17fd01704d90a7e2f6826f1efa402c7ee829f15d9043e1c7832924c902a69a782c506525c449fb838f06da3a9c05280a9100a0ecc5e7823b08b203a2054d5cd06525c441c7836d27ee4d3c16280a5205e01e445582c71dce01ac79783611d4e3b0c18f810f2cb65f4c08980a90402068434b9069086a2c0a054d3f7148902961c7934f058e0ca403c8ee706da01ac79793f708fa1f842ae965b100a2f3a03cd34f058a0ca4b8893f72b9a0e3c33c8591015201e41b685170e5e33bc1b281d9100a08dc761831f2cb65f4c08986612bea080427481a124120f141e1847f035a10d400b879880f34fdc33c8591014a0bfc054934f058e0ca4b8895cd071e0cf4330812f0aa209bc00b92e10aca303445f828b0b920eb41d7880703d20344101847f238e58a43d38fdd1ed23c7481e8e59023201e2403d2e1025e07540378f6b006a3b2c056958b0401154633c838f26424ab42e48c0c814b02a417f85910cf24d3c16383292e224fdcae6838f25c2198405286c90aa207d423f87a52e2e06b454347a582963b2a2a8c12f0cf255740f4815106d646cc8b984f908fe201c56f40a5a7ee2914ae683290b2219e4330812f05fe4b84054934f058e5c440ea8f6b0472080493580ad014a041c01a8ecb078614fc21a8ade85ff10f405485910cf257340e7832927ee198426582ff148a1e943df87730aa228ea3d2d1f519e21a0a17fd5cd0652164433c8661025e4d3c1639711286600d401b902f058a4fdc17f80e1015207543d28f2509d221240a587cd075e080480b8fff002e3d4c20383511f5a393c48d8f5e950f21041a18be117822ec4ab78bd8868758745f042ff8152164433c83292e2257341c780d101aa1984a19902f2de643540cb8e7104720d0c8b58545202e527486240a98b2219e419495cd2ba22fd41c7836d06521644b88934f058e2e74ae681e3287e4b449fb92e105fe3dac956823b04de0ecc06e80a9150d2fd633c95cd173a0ca4a1f92d10b223e1c9fb81510a7e0c0cba68f16973b19e419485910cc12a1e00b8a4494fb088c77648c999fe33f45438c5914fa2e746048cbd19fa47d43df871317ea316453e8cf7058209a41358c111192337a608d1f50f7e1e7c3b984412946152c2a783830c9a073cb60837c9193098462c8a7d1192077479b943f11f644e42448c110936560478181331f560df2604ccfd17ea098462c8a7d0cca30241608be5016e332c92f95871f52133c099932d19bd302662c8a7d173b009c5ce4bf599fa47d43de90d90b5e16242c589b70ff52e4e0d6962a962f185486d4a87950e1c3a587c58b2a320afc76a8ef117e92a1e58b8ce919fe2e74332867f0f7a43645878c59150e5d3a58bccff0cca2c5c6744b1186da1e223e1c261002d1d7666b8cdb0eba33448128cd90be253ac9568cd48f130ca49868c0c8ebb31448128cdb19a615ec5c98cd51622099c2d187890eba487c60483290f852e4e66c806927ee2e4a812d0250c2a33643aa8cdaa0570ea47845025a04a2e4c0b28c50a04b335c8128cd4a04f18643389348a04b336c30c875519b1408e8b492f12c1a1172802c26b04d200d21c0cef107013f9e9938d0a9faf061c9b848b1840207f409088b090874a8c421469f8d3e0f627e7c2c105993f2673485009c1b5a8c91a47eba18e42cc80290a5206e394c24685b90fd506260c4818b1c193afe37c949e9c131474ad24dfba64a19740ae473584d21cd43f692428b4315f486f87750f0e16824c3d28f130e4e4a3c7c1cf277517be30b878e8a27162c9fa87e104b64c82266c513099a17ba6f8c7190f9219fa6f0c7bf1bbf1ef43b990d910d50c562e39396851f4f041478314831f37ec75f8ddf1c12063c6f84ddf9d7e377c6f04fc789c64a427cfd36d03d258527ccc14b21513e4e24b86389f0310c427d49958cae26527b3c6310aca4baa7adc4f908691b0625186c09eaf0e344b1861b2e45238e9e988e28387070c2d44ddd8caa37727a0c2bb12913cfe31680de9e7b17a445583672fd64c82795d47514193ca644885a89e0f06b4b984ee7a7825bac1bc43e387c6589a0e1d2a90385) (q (ReplayFast.packedGroup 6 0x3fb47f780a107761abc39584451fee17d49ff8fcf02a617ca0c0c0a303063fc20a7c0a31fe205fc472806d1ef2053c0d78ee2829f05fc099806d1ef23fcc0c28f3321f604a445f81fe8253028c7f8806d1ef205fc09481f71dc6060423380b308ee3fbc7f583b9029e385ca229105080e108c7f98fed0916092439687390a3e0faa0a7c06d1ef204a40fb8ee302fe053a0c0c0a31fe212fc0518ff100da3de409481f71dc6060470b8191062b3fcc0c1c42b1fed06060518ff102fe51140afc42f1fed04a60368f7902fe261411e806d02523de2051c06d1ef226140bf80a3047a04a610b8ff48147028c0368f7902fe07dc77181291c2e053e0c181911e663fcc1098ff52f8604ac5298564825346840514117884a3fda051c0a31fd501960798064814705fc4c280a3080e105c0448e168147028c03683b11ef1028e0c08e171d1e028c39881811c2e3a3c08b80a388de1acc05141179fc6385c02e846f008a02340368f790e7a1a9c7608c091c1e0a940948ee300ae045c0a78fed033601747999047084a057c8c283151ff1057e0af875c829f3b8c0368f7902fe0edc24383ed0eb23b441ef867309d615ec0a7819b267607c479987971eda082c8c285bc822f3b8c02e8031022e047c0908f33208e3db410591851ff22eb47f683b7090e0fb476883df0ce6129c99785bc825301b47bc819103063fcc79987d31fda10940948111006204ac2e084008fa70edc1ef859d29b204420c0ce8f1fee05fc4c28089086210a47f98f7b1fd901b60bf898500da385c3e98f330302487477146b988de1ae23e9c06d1c2e05fc4c292af24263fd2036c22700da1f4c7fa412982520442465c03f11951b2636485470ab24dd47f74c598ae23fca628c3a91fd130f62b88ff0986f15c47bc47d39ef21f4c70b4c09acc63b025fac4691fd52fa67b694511e652f962038bcf862a3fda5ced02f1ed92d6e0d088f08fa705fc3e9818d20423b8a4c2cf951fe9020e041898484af15f405b8481094a095a5a9c3af03f52d362298986968702dca064ae19e6e5b4401a499783b6139c440495d86e60b020f5c0b105c5072e1c690612e46488c8fc4153816e25745a18ae1132e09ac134974309a212440e58237047208c478580e9280a0adc0a981ff03d600c41e294471c0655620f5c0b712ba2d0c4cb826b04d25d0c2688491039608c47859405047203a415b815303fe00d48b781252589054e0a99551248d072e4cb8ae109a25d0c248826904d62d0c4ae80b7269a313c0908e73200a55440e59379288e2f94701979922c5072e05b899716864d346278121200a5544135826912ba2b84ba18e7309a246dc24885a703d64fd47018305169a3c2c10c83ad03952d3662794051c7e201433d866106ee56ca0f5d59302fe5d0c1df8c4f1ce64d3409084d1092217c42d98b4d280a038426397c5205e03acab481eb10860ecc0be88c7037e330c72b90a51ca6462484a4b4d863a131a4cbcb4312ba174c8d883b1269a313c0908b4d121e265a5a6d34d189e02dc2bb94f303ba3c1a570cb4315c216c25a1c09b2e852b86b86844915c24d340908c4e95c32b841d8940495c308c4b86844904d65c6c4ae8ae101ce5d0c2328f3703b64b12570d02b2ad52576570934d189e04840d6950d12ba4012570c3b1047208c4a0282b92e863c942684adf854637a2563d7051f492606157906c92670aec16382c0867f0cfc563484da6160afcba58e8d178a0df424e90f110990f6615f974b1d1a127484890f11f490cfe1ec8ca717d20cfc15b831b06fa2b846e783d917d20cfc18d8ca7056e5014698837d03ba369caba8dd321de0b746e69017004e09ca19fc3d91b9e329c5f48a870c6224cc06880e503aa08c46278d31098a12bc5f48ca707b207541be82bf1302433461e8833200641dc19f8f6104424302499c3d9194e2fa44998dcd150f4c2c15f865d001524ce4998dd307b2373c65394191b4e47b40ee865f258924ce1ec8dcf194e2fa44c08c3d087a3a340d88dcd1b4e110469896af094a374c41ac67126a10f666e78ca717d2260461e838307220e4c6e9867107b236ec5438dcd106a4ccc3ea87d90d362b1c56f82af2a3a24ccaa68cf2926710f44998b110b9a34c256fcca717d21dcc4c08c3d0ce224cca1380e92a9a33cc56f864d169a2d0c32f837f039e07742a68da6969b10f424d941929de369a5a1cca717d224cc89c8da721de2d0a56fc79f130230f41918be912661edc2fe84cb087a2b7c5a1cd3116233bd4b574a87857e3aa21eccca71ba60e441c18be9130230f4499859d150e0afc005865b0cba19541bf81cf158e3a640ee81d907b2369c28096cb1acd2a1e6e78dd3130230f433883831b9a4ccc3ea878b150d2b7e21e8ca708822b1c89c8da6950f55245ad4981994e373c6c58dd300f23734ae681cf21121f545638773287e452c6d348518a3e37ca3c0cb390f0214745a94781967221443c087c1295a2d4a428cb51167219bca738b53164221448448f0d2a962d3c30a8b4d25c210f42298e09168521465a98b390fae1f043d8484fa5323daa33ac6750cda312a424d2191e19201e2ac88508e5f5b1c0504725803e26022a8c091254d0f0e6238069186d0d4e2a38564869b01e416040078a8a001a054cd311a76552c69f40a5847203a203cc0a9269e0b1c19480791dce) (ReplayFast.packedGroup 6 0x82c106824b1e663fa470b835d24b506160118ee31fe600547b6811b00da49cc365818483e717d47b68023130a07ec1ad82b91fc24a94628415f9fe6008c77181f302be13bc7f541f380463b8c0248fea82bf008c77180151eda01b40f98f7902be1b8c3658feb00463b8c00a8f6d02363fcc036927282bf26141ad815f0a8e008c77180151eda046c0e9820d07223fa20afc49b002a3db40768e8f1fe6008c771806d130a3fac02484ef03e63de41ad821702be441c88c835f08c200c47f68ff108ce092439687370e721ab428c93711e66385c0d1817683e7046c713926082bf17d40118ee31fe63fac2778049002a3db408d806d05ca0b147f0813d0d8e1bfc15940b9803a0cc499280b8802b057c7f88ff301da3a3c7fa849b0ab23fac20a80231dc613bc024821d130a026c074806d04ca3ccc08c92730d8e1b3c37f87390e6e14647f685692efe119c1ee801504f207cc88e42798bea0b9416282b51fc109960768e8f1fe6057c7f88ff504f207ce0f98c3682bf03b474789851fea11dc2ac821d100e0d7c01880210b2e458c05e91e3261d03b67fa8b9d01da3de40c286cb04f903b60af8ff51c2e3fcc5ce80ed004603ec771415f82be004c9348ff482bf057c00941b3898603ce2108ff680273fc40118ee300da26147f592b71c2e004c20a8ff31fee4b2419c8fba80273fc47f592870d5e1cac03692b71c2e11bc0118ee3008202740d08ff3002613ac27680f304ca3fb421391090a7a11ec0de8a7103f206cc7fa4265a50e1acc398873d0d5e11bc0468063076e3b4431983df0d1a19cc1328325230103ce0118ee30232046c5f44013a50e1acc36580f300821ae4009813c83434a1c35986cb01e613bc93980130d710196243846f081201920b5c467087a11dc0d08feb1d1e1acc36a816b06023db20b5c0231dc61444252806d02361a3caf3816b1e6606ac47243019fea08742ac96be84fb008c771811b00da3fcc9398fea8343008c771846708ee4a34747418580463b8c3719260820701b418080c31fc503ee3828fea818703ec11640a3884e06f40444081893e467a02fd11908f100f601f92ce804701b44c28103080e017c7f580230146119c23b8e8f008a053c70b8635084602047f98fed1e66141401e80a10d661b540b58b9d1fe900f6081805f00da101c01e80a308ce008c23b8e8f1fd601140a78e1708463fb431a8ff3130a02047998505018603bca278f790e7e07c48888184829f23fc07692b28147017c1f58022807b008c02f8985007a11dc362403d80be040c0a7810300be008c24884071d1e01b44c284c508ce4f2a011c05f02060c547fb8985007a020470b8feb1fde0ee402f8103080e01b42108fed0916008c74788ff08da1a8c3958ff5088612541108df880473fbc081805f08423fb42458feb130a00f40408e17007e01740498407012a008c0fb81f51ef23db407a92cf040a1a8c7fa8747092a088417280e88047014c011921b007b3fbc7f5805f0206101c03689851e663fdc2158421085e3fcc7f68e170a0a00fc0d080a3077a3a3c39f87430d8a4444356846702d64b3c8bf8f6d1ef2151c108803c83433fac01f8103080e01b413e8e8f03ee07d47bc8f6d0ade4b3a02fcfeb1fea0c9c7bc81af130a040c0d083271ef2066c79982171fe201b470b84350b7a4dc424f823d0d461b4439586c91eda465419e805e864f3fc462c81a1820606841f641b3893e40bc10e97af1fdd06863ac81a11e6606cc7bc8ff1036e385c7fa848701fa01b44c28feb007e4dc41db92d90d461a9435386d1256e3a3c1938f6d03ea40bc23c86c4864f1d6c2838509040e017407e808f023a477434883270b0e1edc918871d1bea0d023acc0230a7d16f603681f7256e3a3a0c8c1b72e79040e08180230a75040e0118cc31fe5008e011818080bf53fc94a402380be3fc427589851fd6064429c810308ce008c90e8e168047008c036803f26e21a9434a875907db045c7f641918322119c1f6419180be3fc47f5802309d601b42de81b7032116f602f8ff11fd6008c275806d130a5cf40c8ce17007e4dc435286950eb20f747f683b922123fba011c9850812105c7f680231c2d040e7f5805f1fe213ac03683ed080e045c7f683b7020616f470b803f03224dc22dec539130a4872081cfeb0a72101c4c2846f1d1e040c02986c51ef207d47b685bd231e385a2dec20500da232a1f6cfeb00be3fc4275806d130a0fb47f680232212385c7f78417007e125e9b88469077206421f6cfeb00be3fc4275898508120edc2a18147034206cc0db86c51e663de470b8e8f007e3f5c2378191a8ee1a9202fc18100be13e409481912625017e02f83eb930a124426243b59fea125426241919cc25c1a0c2c16b1ed9028e9fe88fe80bf119c05181810366017c7bc40a388ce028c7bc805f03034cc4094414f82be385a094c5651fe9017e27589850c6a385c7f580f50252053c02f9400829f03d4094803f00da01dc35286950eb20f747f683b5250904a601f806d080e107c03b8fed0d4a1a543ac40a38146060c99890ff1fe9028eaac849125ae444a036c06d1ef2053c70b80a31fe6411c0c8819b1dc5028e0518ff1030601b47bc898502fe028c7f881292f8a08f2094c0a31fe204a4747814f1c2e00e407689850302131c25f80e70906124c248849708ce)))) (q (q (ReplayFast.packedGroup 6 0x540068423092600247bc898524fa49ec23f400d80123de400682131fea02047f680131fe600340048f79002243ec70b84131fea01347f54013802200247bc800d042626140d3823c802300247bc800d042608dc0bd88bf132a4b14094400d9fda00247bc8f33002200342828ff3037a49ac0048f791d1e03b4009400d9fda00547f783bb09163ccc00680c307e601dc3698749088a17d402385b30c61011e7f680151fde0eec2458f33001a030c1f980770da61d2422285830bea3bcc36c8727077a101c00880231dc604640318093130a3fe49ff86230b6e185c310924b1f76011c348823f048a031c7b6820b0a921edc38e80f507062a0c1a08c4881eb0e2c7f440c780c600547f7809300463b8c08c83bb008e1a4411f848b0e9211142fa80c71fd2083c1c540c786ea5bda03bcf3300463b8c0048f7900da01da061c0231dc600247bc806d0e7e444403bd38518a100f60c18ff48023385c00680091ef23fd4008840724d238ea008c0091ef2085c0118ee3007600547f78fed0776122c03680111fe203e403b86a30d5a1ce4395872912063bcc222803d09710206b838ff0809b00247bc8217002a3fbc245806d26e203e435186ad25b21cac3948ee526ea21cc01ec6170a8e478c7fc401180123de410b9706801b2614233800d076a3fc2006c01517ea3fba004cfeb1fea020400a8fef0012122c7f6848d1ff22f947f980231dc6003470b803b259e1aa437786a50d2a031c241898509de0ee41ee846d087e3a3c2da80951eda087408180e8801b00547f7800909163fb42428ff1091a3fe42118bce80133fac0088ff901023fcc004840708162f3c7f6400980223fe40068fe9041202047f98ff5002a3fbc04980231dc626140048e17007603d401e82f11e76087407d8f6c801300447fc800d1fd23fd44c2804d0012030c1788f3b029e5ff47fb400981023fcc00a8fef00463b8c004815f1fe23fac27784690279057e0318fed1fe6008c7718423250a3faca2184ef1179030e0068fe9041200547f780930e8e1ba4104806d045900460088fea807b01748cd92ce802300347f482f9041202047f980151fde024c0118ee300da13bc01e8e17002200240318fed02be3a3c061813d08d23fc42818423117904f600a8fef0772008c771804900da0f7439986cd0279057e2368e24802300547f7809301023fcc0068fe904120be401e8e1700463b8c00880c31d1e03bc23693ef0d79030e203942e802300547f7809301023fcc0068fe904120be401e8e170022013607e80ef1fe23a3ca5b8ff6802300547f7809304120be401e8e170772008c77184ef009201b48e286bd25e61b2c39891cd0dd20f74233846d1d1e013406192731fc600449d392411fc100f602e841901ea466c01e400d81023fcc7fa8227002a3fbc0118ee3130a088c0a784951dda3f847f5804909de0ee40068e17039a017420c80f5007a1a8c35286a70e561a541ee846d1d1e02549be8ff90aa21f3c10282070a8e3db479981ef024e0e64958400d80463b8c0408ff31fd613bc7fa80151fde01b44c2800d1ff2440c9be8e8f012e11b4712811b1ed900360118ee31fd601247fa8223130a053c24a8eed1fc2089c00a8fef05e600347678097012a3db40fc8e8f0fbe11b4782400d802a3fbc7f085f91fd626147f18ff7085e46dc7dd93630e121d3400684670981053e0408c3d1fe502067fa8081029e057c0d9801302d638ea0d9cff5029e060e4c290f482d750bc747415f9fea053c0af80ef01ea48b4747415f802a3fbc0408fed09160eec0a78feb02be1bac35280231dc6012403680771c2e08b4102820717d1057e3a480151fde26140888ff1092a13042338353088504463a48110829f060c7f580151fde01b47f88ff70862385c9b886a30e5604461a993748103045c24f83fd0782008c280853a802b00540408e8f00265f540408e8f02223de40118ee300263fac024801500da0fac233816b1c2e50040a740819fea057c7f681111ef200540118ee32212020420384271eda385c1a985b481030874040415f82223de40af84771fe203f40118ee300c6121c0f98f6d011e08140d980cb0dca49820d9c1b31fea074c04d898505ca03a41118fe905f20bc41758ff91fc6181c16a907d059507ce8178ff483a7126c7fa415f82be385c96a81b39fea0444011902f03f5057e1f58ff11fd63fd40888f7900463b8c03693710d461b7c81792611ed904467fa849b29fd03b60de88e48183049c08840159fea008c77180151eda046c0768e8f1fe6030423b8ff11fd6057c70b80f90495057e06080ed1d1e3fac23b8ff108ce3fcc0118ee302be3fb4124872d0e7214642b88f3324ce3de20afc0c101da3a3c0af80b700463b8c7f98feb09de11dc7f884150a0629cc0c2c4291fed057e01185031fd63b8c7f984ef02be2df2060c49b00463b8c00a8f6d023603b47478ff300da26147f58185017a3ffc0108e1724e61c1422e86c70182151c944418580463b8c7f58049093600547b6811b011e03b47478ff300da26140c28021009a015422e94dd1c2e3eec2a385f500ba10642da8f7906b60b9415c8fe104860ad438186a70d264dc41db8ff103663fb20c2cfeb0aaa126c0118ee3002a3db408d80ed1d1e3fcc0368985017649cc36386df030a3de40f984611cee21b42a381d30182) (q (ReplayFast.packedGroup 6 0x38221fdc59307f510be2708adc885301e4610442780f253da211c595173108b6333822c88435c9c9214419ae4e3e8220acc3f0ced104eb299620800718b4001421fa95e087a1f9d727280d0d9e2cb836687db164430243a580f20e92032c04500c90fae1b6906a87bb009c1de43d995ee2c6c58c83dd077a0f6458691f50f8a1a6c56d8a19004e2c54b3288c887bb2c641ec801704c201a458d866515ee439403c857d16290f6658c8adb07b20ef458d806923ea1efc3c5879f14322bdc8c9807916290f6656d815314310ef66758ced0cca23241de8c0b0cfe1ef486c963519ce01e462a43bd867a1c3c67543bb909a0f621ccc3992e9d0ee63b0877301e90ed622991551d3e5aba1c8c0172c0209ca1c5c0e708b90d7e968957a82d705ac0d6435d8b16033c906940c86832d64008922a864f5c342244325a88a20840444315846e35a40fd43018c3658f2179d3310ac90b9630c88488597099c5a442b393fa099c4bb40cb8a2214e40658a0d05ca273c16582b329ce26bc3be90d913ce0bcc50489e700f23c8c50885650a461a22179d4e70efa43648448a1085cb0acc065853905ca27f4178c15313190b9629c82b30196279c28882f105ca27ca178c257141215f45088def0cde505c21e974313190b2e29c80cb0566279c28889af29ca27cc172853901960acc4d794e513e60b2c50489e70a223cacaf39677087a073c6fd898c85970acc29c80cb13ce14442fa82cb087a4c4c4f9823f05cb24344c642cb819614e42fa89e7142237bc33795f7282e0cfc2be93f513f90ace065853912c1032e29c80cb12be0acc29c80cb05ca2664194851113ca19a416589fb0cfa0bc427c81a513e21db450742f18ffe22442d7881b0a025c4c4f884e302224bfc802878e85cb14e4065851113ca19a416589fb0cfa1efc38987ff0646257c44885af04c20cec4c5813324750b2e288853901962794334867d0f7e1e7c3b9878b0566101c275806900f24d3cae68a07055e073ca0d93df2296012c1309249056b119c00b42b38a7226b4065c511019614e415a8a05284227a415982cb145e2742165ca91022227d215ac2b304f2032c29c89ff04aa26c2159c5390a220acc4f182b513c24fd44ef90e304ce25aa15ac5390566278c28894210c2e559c3e2843d0d3609fc2e684a508f2270a159c5390196144433482b305960ad450585390a2219f43e2869b0c7e129417889d10a72144417242f192f60b044a942e589a23ad44ad42b58a72032c15982b4859719a433e87c50d36173415aca0b0c2e2812159c5110cd219f43df80cb0a724fd450589ff0f165aca065c5390a221994159867d0f7a436406582b505964224aa593f514010b2e29c85111386278c9fa8eb513c10ad606585110cca19f43de90d9056614e495685e9056a162cb12954b0c2a27243f4811113d90ad629c956313c1032e2888539056a032c034952913c601e44d140cb856a1444332867d0f7a436429c90890596032c40d813312e61c52065ca91019601a2165c5110cca19f43de90d92c4a187c30a954b21120ad43df8773056614e42b282e500d20cf413289ef059627b2172d6250c3e2714132833d00d10b2ea1c85910a7214447fe80690cf20bec1488f83059610acb0c8481016a254a165c67920de17741a383e10cc2132ca5d42b58a22199433e87bd21b21efc3b982b30a72271c4ef96252112552c30a89f913ee4b84548843d13d50ace2888b128197032c28886830f7a436429c82b51386274484482b313950ad606585111bed032e28886830f8e1e1429c89e5139a1ff43fc8a0f10e2589417c88852bf615d425887e301961bbc8bd42b380f214e44d685110a7237dc4cf42a1938e539c4fd427d89be157c40d96012b2d09e62f492ac84cb147470f914b09aa12a425b89d92001095ea0684df103603ec440425580f201a2125c8c722e20b72124c1e5239d0916015801b2d69090e32b865f09c62fba11fd3e7141108f68798286845b19b43398d988447036406d863a841f45a490594d2841b45a422e420b8542159a104d5ed102a1dba102d5db17c507e6781837883e70d0c7e941ef85c60b7405a82bb0069074e740837e839b0adc36b41b38c32095a0c2c8792d1614020c1cf6b02c9060660f84af189105ee2d49727112105ae2c5815d04d209aca88845b0069057e15b839106f9053eae6934f071e07940f182b7029e397c790414f804202d4a8c8449280e16242f8413d82a62572095c4cf1bc104a626f899715124c742eb4117a4aa567a088c6691c3e459470441038c324d5a07dc053024207d40a640f98502002207ac4cf1d5503ce39d85b90fee1d02076ca550c362942008c01116b1031e05882de8187394c84a840d2149028e1d98f9d03360952040d03f270501de71c82a3203d01b67178e38809b5c0447a968b0abd011e4788177025613fa01ec8a50f6100eead7912280475c4440540158cce19d2009c6670cfe264451840118c3618645ab400da13a3af423690b680133fac0118ee300263fcc277806d0012385c00a8fef001a004401d8407092e03cc7f840138022045c0064011802200f47f84011802a3fbc7f580091c2e01b49b886a502223fd2004c00d030a008c7718feb002a3fbc0088ff108d200247f984ef082a004c76e8cb680270604004c00d00123de44c280a28023) (ReplayFast.packedGroup 6 0x4f403d87bf011e1d44049808d060e054c33b80272602236a183c08b10120c1c40f88090c2a1f1434d808b161e4fd431f8811095a203a183c631029f0afc58784b8827b053c03d87bf011e04f20a7c07b0f7e023c3e287950af2162c2c4887b0fce185c9408838827b1efc3a88093011a4c0409e81530cee4c3c46d413d903e45e4404408f8c7601a43cf875101260234048932312524c044708153105901ee3df807b0f3e0244049932310c901ee42e863b00d221542c585af0f7e1dcc047809300f6153c429407b8f7e1d4403d9307109501ee2c58e7f019e0c1c9c9813d00f504a63df879f029e4c143b986730cea04a403c943f120104a63df814f0f3e4c1431d87730ea2022c0478093011a229c34688b9112e154c980889d0252222a346c7730ea2023c049808d11264bdc44e93011686222a33ac7bf029e1e7c982880900f2207a339c63b10ba0954422414f8f7e19d433987bf0cea1a3403c885d00f21dcc3a8808b011e024c04693010a9e236c0a789108d1b21143a888090cef054c983888a8ce71dcc31d808b011e024c04892230ce61f9c45c886506524d3c1c782bb26d23b7c47b92f7105a514c48e4675914201e449089290ce718ec04980912a0e47d230bc61b0c2e250210bc1fd2912085c43e4667a442193e15f864e8c77253431d8917011e024c2a788b30ef21f6c3bb879b0122241c4a28b712a964c8c30a88610fce059449e463b9166199c49e8827129a0b04a1f887f0ce225140ee894d011e024c04680910c3218eca8e88df070602dc0d8837d01c23a12333c827011622cc99e81dd10c20afc74c932511d20154778463b81260234048892b2601165632d84e309be13842ca8eaf102600d231ac479090202cc1fa463380364372315c3951369188e04c809b01b2036cb4146218b2a09ca302cf0b0b6d17e67e18d2a8bbb044c5dc44c181ce50d426045cf874e0b722decf5d05b916de90782e28b2b00cc2cc85948b6b02642844595857a14222b7c0351de2465a01dc03b006915a60348a64882f426485f84171cb1159e1d682e28ab30a5c38f4555abfe09ca2a8c7832e610fd604d83f48a13183487b8610831338440c485088417082c0364549903a0b0229ec051086914b65b98f231b3100ee128824f0075148e281804f0e211466781837a835f49ac0d791b32e3a07f2284cdff03263cb227ac3d10a590ffe1ff864d09e9141e1c186b089db49ac92b82e2898b1e045aa44b788be23e21cdc4d5096d028e0518d4d014647d43de90d90736216466193f525d235221cdc0a3207e15f46a6866524a60e6a051c51d0145045e5a0925902924cc408b40a381461314298875d09da594c55293f52ca629345518a1f273e2a9a27fd44309fe197c2719711200a3e7c592824f2e5d13b6298875d014601a426285111afe30ac33f87bf178e51343b99149028e274c11b9593099635dc0fd96451a1d0c5629883bc81471314288836d014613b44e08315229113b69a7838f09da0b04afa82d5100913b6475836d1aa1028e262836d028e27049a7838f0146109c1578a410cf2403c9118fd481471314276801706da4d3c19482d3014513b626281470a222d048f584ed06524cc490844ed94d629a453290ad0a3a2aaa262cba9199253ac67842a58c56379415282a31db1130606d8f270d8103ce17b80f28973162c3068ea921222b1a25bc51f28c5074e0ee81d28963173ca6a4391a4b244b402b871084cb032c7874247935a26c44d784b70972130430a861b135216442628679048e268413289a50fd23e1c1958390848f12e44d689b10982186c4d485910c2a12dc4d384b10f7e1dcc3b089a3135e091c4cf87e925c2269421e92bc84cb26bc25889b1098a0cf44d684c10c3e1efc3b98265134513164d784b700d2269a260c9af136258944d144b989621ef486c89ad136226bcb1a89aa896f12dc25887bd21b226b44d893f52a9626a225bc485135e268c4d684b31c3d12c64d891f5135d125e0658542890b26f424289bb092e0ef412a899c892f267424289bb12fa009c4aa4485937a12141de89bf0afa54241338448890b26f44be895502a626cc4df91f512b22322241c4531d2e47ba22ec139143911264b38951088a25bc4bb80692b9a50fc0e7896d25fe25aa222d3d712f225dc13a875307b24fd4ab1897084eb28a407ac0f516ca11145b18b5104ea04cc8fa87bf0f8616b2222caeb16ca2c1c13a8133004e2d7c2228af308920984ac087190f9247d45b1444981ea09645b14445960e03d4593943f168e30445b140f5960e2d8c5b28449166647fc8ab87bf0ec21dcc07a844488932d8c13a814712ea14d4222834d14721342222c069088a2d4213ac48316c62cf4242844914522c1c41f845d0f6201a400b87c716a21e14b898aeb0aea40141138274890b11245838483164e121459e881b0a022d1c32d84e11d5e2d7c9f487750f821ec45b1448d85764d3a242cb07069a28a2241cb63160e28a42418b4702222cf2241d32d12b9117628e8b3c88932d8c5998a2923fe112457986830f7e1d843b98b0701eb50fcae6834d00f22d1c0e78b5f01ea59ec593444996c62ccc335975f16c60cf40348b5116ca2d8c5998a2908922c9c5838aeb28d2009c5a3964116bd1126514844582a62baa0b5d50d02d507e6b8881f881071d5c041443f8cd2))) (q (ReplayFast.packedGroup 6 0x99c9ef8c8300f2361a104c2090711129e807828116d1127e2c186a0892b4f6c562448b89c2498a0d0c1a1050d109e2ef972d0f990d6633c80792b9a0e3c9a7943f226a0d62205c4870b1219e419486610816109c951834f869e3b7a213c4870cf203aa205c679090e030c075c40b084d030e33c85892a32121c9518329069e3ce424593f5018603aa1a7c2691e81030e29d815306520f7c1a780c315562a4caa98a9e818715940a98d1b018641a478b836d12c5030e2b286690652198426583df0f7a1da486c850d29761a240ac83e107060dac2d7800101850d3e3ae8a810eda29d2075c6790b12121c19492a32a32122c33084cb27ea16742d9825904d23ce424a920d01d614ec25f875d0aca425485c8eb7069e52ea075c6790b12546424392a3065209641348f3927ea198407595cd0c5204bc94884978a764a7224ad34f090d122e0518079090f4fd424396df27ea122c24a848707be1f1c0a98b7916fa2dfc28a8b8c892b121c9fa83df0f8e12546268c5f18c21454637449587be1efc24393f50ec237dc63d8c87224e2322245c48727ea0f7c3e38a5f14b6298428a8a6e890f121c518848b07be1efc3b9950d2e4e226445493f927d22232245c5890b5e09a413083df0f7e1c4c24a4487a7ea121c0a985890b5e09a41ef87bf0e2609843e2869b0916125676f85890cf211cc330448b910e223412288af095a0c3c3224487890a4fd42c485af0cf24d64884864a890b0f7c3de90d916fe2e1c5c49089171911ce32f832127f61402205c32906da01e41c7840a88db18a42d744439d8e2e32205d35318190fa619492a31e4200cc79c43df8d0647d46a6867f23ea19a434183df19e2594c55543dfa3ea355434142098e4e0822184cc7f0a5e091a03dc07b22650bf603d84a6856b01ec8c6427780f639e2131c07b0d21082603d86c283a301ec34941bda0a2469c82c41a183721a5a0b3cedf09f5046e95a833e82330c2417e83b282170a0410441099a7e345499a8d0a81df114428940a182723ea2043cdb517b602846d1808719c64fd46d48d7b0f621f1434d80ef1a46325c55b80271b6646a46d740a187d201a405087bf1e2219fa050c78b27be36bc03c8c96810f021c5a58db50d061efc3c580a11b46099c9ef8c9704aa36ba050cdb5014219ac3908db281df054c55b40a1814236a461a8db5010e325c03c934f1b5e0abc8e18db281d70db403c934f071e1ea46a840a1986a02845a589f500e619e46da80870d061f1437e80eb04c20aa464b8277071e3032075c4072b21028661a86791b6a0db40508259156e054c2138c9681430db464b807919de4d3c1c787a8811309645c990310b5d021e6da85211af5019681c82a3200d018e1df83c70bcd00de044810d021241940508e1b011204247c7810b203a043483280eb285e3a9482c8063090e03bc043803720a23f148bb8065090a0f64188896881df02240869065021202867c780a10ae241aa050c08902123e3c0d58f49040e11ca044d06f010a0084044928b20b102269258089010a013c05090511fa6046483280ef20d606f4b5d816681df102c1ec82670b620ef2050c0850042068405083fd20b10286042804f1dfa414401b801d0036007c044942f1d4a0edc1318f8f01de02847b8821d03d223b42a3905f091611b43978442814301eca178ea50112021400f801b20a2013c77e811920ca098c7c780ef076e492c7e9803702fe046c15a906b0356059c7a4846703a2028419e86af23064ebc821936f00110ad6277840b1c4a0ad453f4263837a41ac7a58e0a8343127c24a905920ca046603d9051076e018c042804f1dfa492c7e98037011205fca178ea508de4a1c20486b307b20684398906b07be06ac7a4826302321a4a239c17f285e06dc752938f1ee90e5e21a85f0860f16bc2f642f1a2d24bc425b40f9985e03e459f42b398e6353c1338d5700d201e46a9857d2a123562155cad1159a186456a425b81c60e5c9da8360847f08fc12d84972661096e12d8a090556273c50689f321de2842155c961055627f412d8a0d142228240d9898c85570bc44b0423f92c22634155843d2e860aac21e825b1e5608fc12381dd206a53c40af97092f7614fc18190ba85572834155898d12c2096c50482af08920c1c4fe815305650c1e97c89312a910ace12d8a09055e273c159825b1bdd0ace300957d0b990aae15582b3060e2632155c98d05560c1e4b0825b1412054c123934f13360c1c1878a0d1e5628446f786710c8650641c18ccd13e50c1e9a7899b02a6273c12d82df013a28443388a0d1bde4c049a4874e8557096c50489fd1bde416a12dc24712c2096c4fe80271319096e5088a0d100626344b0824702d70afc74c942704c204f45db833e827b0afc6674129877213443bf93188127032c2814091a5763b5a047c6270ea90176030805d055501be947806f24150236226825b0c15022e0b586f680f718ec03d867f0c76199433588830c7619a403d86830c76225c03c80a280f71efc3cf807b011618ec492907f04aa22b2045c8ad0f7e1e7c3a8885f01260234048882302a6009c46e893908e6180c255858311924fd43f3407b82521efc03d808f0c7601a43de90d90ea2022c049808d027a21d449089290cd6228415f8819060e0e0c2b580b726022352183c6872a2a185495a87e6827b) (q (ReplayFast.packedGroup 6 0x10e0218ae301ba03d4043802500ba2d1412a8afe8087037407a8069010e1994012807b02d205ac021805d1922099c38a934f271604cc15b83d30ed6347202ec3df0f7e1e2c9ef81b30f85010e06e80f50b3a17cc0b58169010e19940128255008609849c583d318c6134491397c509dd010e12a83df0f8a1a6c37e8665002e174c23380b7061e0eb41d88ea5285619046fe805d1fa6010c101861f289101ee06e80f500f605ae5b780dd01ea09545c0407b82d6227c0b580dd01ea0f7c3df878b0b3a021c332802504ce1c54aa494df271619342c0857f1922226c03d82b30fca5624631407b809204cc20396530a02091c2ca846700f505ae06e80f500d20f7c3e387850f7e1e7c043802500f24a8c9a7838f2b9a0abc15b81d50e1a1b5c00b8d1d05a620144ee94e681eb05ac2ee80dd0d4e06b407a9169010e19945c08bd70cfe1f1434d86a12c764bf2350c0252a1a12942578ba72c32457c348c6a10d211a9e2ee80f501ba021c0b491fd17ad1a968b4838b8b1614249c9838b130d05ae2ee816b01eb037404386a501ea00940a986a729d63472353c0dd010e1a9407a84af014657ea352c0f501ba00940a98087004e47d43e287c70d361e1463185cd0c361a9464740f5804a03d40138c9281eb0374043802501ea36ac64991f50f7e1e7c3e287950f7a436435486a71b491aa690f901518651a9e01280dd02a6021c8fa87c70f0a347c352d3f51f8605a22eecbd1191a037404386651b3e19fc3e2869b0bba00946ce96652bc63464351c4a509a1177606e80871216009415f9427027a366c2ee8f7f06011a568fa90270f791776019801f01ba021c0128255032e366c1c188e71b3d0b2e2938a2e82d700941608b8081bb17746d082cb010e037469085dd1b4232540b58dad1b6212bc41b416b810e00945ec85dd1b4224640b58db08bbb2f640128c95004e36c46d6808701ba348425795e30f5643648448d78841f162c947850908ae008410781ac81bb36c406e8da1004a054c5ec40dd81ba1a5464a802517b202dc26885dd2405037634a8c950d46009448c8bd9016e134490180dd03aa4b02351c025192a1a54350830512322f64781974a8d4312eca664695992a009404386811b591a4e11895768d233c0c0cb411b8c2a186c08d468f849e4bc47cf4689a09e38d4206905687cf4fd40b44025956a1a24527881714c628ec3358025155a2acc3478ab122f2053c5878615150a19fc9fa87c507ce05a2347cab329d6021a346d3f52a9a05a2344ca6300f22ac455a868d0d12021a346caad04aa021c55886650afa494c510468987be1ef486c87bf0f3e0ca44c4840b155d1a1e2cc802f058e0cbc23a80cf2b5d1a060d982c08cef1284941407b827204d403d467590b24e52339ccb519621864656464ba1ce2b2a294c5290251190e05b95508c770e0c0e796ca87bb04cc3b543d99c263ddc0c38f30877b12fc833414f8c46009c0a7424b8c46053a0b4c3bd0c761d7412583dd0cca0f6428e962510e244ac30a8383094a5d2c2688168877b092c1ee86650c760f645bc8255077a5434464864322561f4425284af070617545c74643849614743ae43dd8c760f641258c5d04aa0f745d0463b9502092c1ec8a3314b609541de860394ee45e21ecc60307b229ec125860307b2296c31d8069269e0abc1ef87bf0f3e1c344644603849618ec1ef87bf0f1633ec30193de87b318ec12586430afa199492983d88c87092c31d806907be315ca1f832919ba1db43ae463b84960ef431d864314f6054c67d88c9197647d425787c70f0a588c2b946438c96190c540464b8496190c32587af0f820f7a325c24b0c760ef44648153198212bc31f89b70146102c7a6912a8c87092ca7588c88c7723145bc45718c3215c2313c1471539185e2f8817a8ae31e843eb8bdc849729fc4648c5b0ae20ef4680861719f20b040d98c5b0c2e0b0467c85711a02232465f90ef19c2092ca7287988c2f15c468083bd18b62324466816b173d15c662d857119f2009c5cf457198b617d416081530c2e15c462d85f50582232412594ef29e22604680461798b623243cd87d90ae250fc6098baf1a0115c665f88c919c243bc68045578c9e1644910424b8eba092c197865d0cb2197c46688c914fe077489c8b0302be12241ad8c4f0df623bc2b88d0105ca33e2125ce2114fe077499292c518b6340467c88c90c321d7433786850faa1e7c3eb84cb04960cfc2c196712d220abc9a78c128497340467c88c90c321d7433786850fb21a6c32f865b0cae185c3608641061e092c1bd85570ac9092e1c7824a8c2f197c5d1460384ce0f62300c58b0bbf17c42d44475865e11d22b8d33d1de23ce2297c5730a5e4af22a9c0b717a9022e587808a8a5f12a483c452197160b045224513908e3f9a286c3290bb230320f9c26f03e513be11c913d015a50a2178c037253500f68678a5d14be298452d83d10079079e26f916925e20bc40f391ce89733c0c59644b7a8e2403a253c4a70011088ea86822287130cfc1c48d7d097212dc61684151be22f2447e8aa32362098413495811dbe581a25bc3891afa12dc19f44b9867e351429383891afa2f2425b84150d021f1c551878502a63444a738d88896f2f241ef87c515461a6c0a98d11190601e46c48d872cca36321c4c33f00d20f7c3df878b1676) (ReplayFast.packedGroup 6 0x12f4792884f061a0d8c0d541b780ea59440a081490a7213ec32d965f0cae197c189824f1c52093425d84bd2556071a0aac0752ca2050429c84fb0cb6597c0a486570cbe0c4c0aa82c3057a3a9c77a41558626097c4a4828e80eb14e4b2881492ca606dc0aa95a900e9055629c9653036e13ec32f865b0cae59440a4975303d205541488e0d00e905565a081410fda055493b41e9836e14e45a097532ca63804acf41b783d206dcba9836d1ecd07a629c8b412ea6567c05797271e96594427d865f2ca6196c32b82911c1a233c23c84bb038f0db43158f9c836f14e4b938f4b16825d4cb2884fb0cbe4844b2981170cb6195c05181b70522383423c84a51c3e29820dbd6510a7206ac0da91b883572d042f69236833b197c7438ef682d7107c922410d91e21c8c0bb40ff890211fc21695a88037006c066918e81a7081c06990fd01a61a0c3e38785040e000400490f3000e05a42b9810d0356067483590191f16413477c82e901fe1024a1785f120aa3a842e3846f24724a3418b86b6821b01bc34187c70f0a1efc3898207000e098401c810d038e04cc042958102d5034e0868169040e41ac7f28e332732124c003817f253e12fc263846701a6041ca1b8ea12dda42020b5cc2516da292ca738153182d0436037853a800f01bc0b58c53021a081c037800702d20dbc0b586290a8a4e647f2929f09625bb2086c20700de0dbc0b586290a8a38ca003c169000e14dc224400780de081c130803902d2043413a8007036e47f45e141bbab022db2003c15306de11140a8845d000d06de0db86650cd62dda0dbc0a123fa263a086c27504c21a0c3df8713021a06dc332844901422c720dbcc1f1a1a560c4e8410d84c21a0c3df87130f8a1a6c3b08751036e11140868af52b062cda086d3f30c2a19948f3830b021a2bec8bc8b30836f47f40db410d895a0f4444a9127021a111c20e41b78d061efc3b08bc309ea263a0a3c6192a9904361e8969881eb04e4042c3cb1f5101be10381470c5201bc103814721e6014401c826d10d201447658167036e1402037c207028e01440378039005600bc019824f04a209a4a17808501a6034406a810d01ea06ec240845f1f2a4c4a0ddc1e9267e0e0451840f5840e093c01c858f0066051c06f80f5105e142207ac147040e0144042810d01aa50bc0b482510066137c1fe81bb02d60bc40e080f483774f442f841a1849e14220a3c1bb0342051c1b7806f02d212fca2582a08377051c1b781a100de081c01c8169082209a425f81bb0be21a5c10d825d0cbe140212ec5cb1f8e170210dc2690c66446c76f85c0837712fc10d90648343051c03780390342150c1c841a1a55a17c49568e430375051e03782070072051cb9384190b4e068439a825d0be2392c1f1841b0a06140428886570d76291a20dd7270e6a1a1c3ce43e3840e01bc01c97270e6a28c20d0c14700de00e40d08117a3d6045a0d0c039028e01bc92c81a107c6105e48284932cb10f8e01c814700de49640d097c52e0e06e4122c68902d106860b484792212068210dc169096648120a3c039040e09840a3858d1e9a19fc3df8713043616a42f8858d0b5213840168033097e05a4280816703721a5c23985c08437051c8b48206828f12fc01c821b00de081c0b48417028e09a412283e307fa036c92143e38aca0f8a122c1410fda443412283fd2da622ea20bc16909be4cc440d8495221606e4128867b0d2e17047184147807212fc0a38168843701bc103803902d209acb0084bf028f15945238147255a09741f1414781461d4c521406f840e00e4037821b0b16105c0a397131036142490695f4882f01bc01c821b097e05a49568f5306de507c12e869685671654b10421b80de05a405184bf043646ec1b782a18a8654d210dc039043608dc0a393c9248509c606a84df08be01ea10dcfd502d201bc484866b0cfe1f1434d82c108862dec8f38b8680df00e40bd8153040e05a410d861706ba01bc4178e4304e20dbcafa856509860f8a138c039040e086cb938891011a05ec0a9816900de390c34b8fe5098e1fd406986270a8509767218e6a843700e40b48153088647f47ea4207ab2200e2101c27504ba29520dfc79f088628c45208989201d06ee0b4836f0a863f920d9c76d004906a61c188e6833f455c868404180d22a8201cc069062a00e40b48bdf0ea62f8a01cc03900d22b040b480390a6201a43a98abc807301a40b480390a62434c3df8041016e06a4afa82371ac2313c1dc802503ba3282020c16921a61f1c3c285f8807305a40348039002e01041b789b90c52455c3e38785098a150c8e082a0808300e40208169028e57d440d8565285e12fc2f98416808300e40b484bf0be6010429d841a807305a405b81a902fe08dc9a68531040617cc01c83ad074606fc0cf9405118e09c201cce371d4a3e3c01c87e31ee906a603489b91971010602081c103650106101816b02fe50bc2f98037035206ec0204203836a06ce2f9803682d714c40b440f586de06a40da81bb02fe010678c8fb31eca3ae402082071ee9037622c94408107020c9d0408782de086c2af407b9d2e157202ec69702d1010e1c18b16804b010c07a80dd004a095464940258086037407a83df0f7e1e2c012801704c24f7c6d5402580ba010c06e80f507be1efc3cf878b004a464c6d5405d97ae))))) (q (q (q (ReplayFast.packedGroup 6 0x5565c595fb1719043600d80750856032c4728993021a05540eb970702d5055626f821708ee158a086c4df1036043402f958f1d9228c2086c01b085601d4472805f008e09bc00f8f9902aa095c518832908524d3ca0e91350219055602f804704de006c03a88e51f3210ac13785651ff63f72086d1211425011e00d807b008e580402a904b08561b8203dd12d085616c2023c01b097a01d48c7807b09765c9c31593f500be101c13692f122d2482c1268faf080a10ac1d684fb26621c447168565117e011c10980e303fa3aa431b8477021a08fc41987eb1cb6064c7dc410d8aca028c3f5407ba7ea006c03a821f085613ec121912c80bf5c9c086807b09f6017c05b84fd0b6e0eb46b492c080bf043403d93310aca140c02f80750a461c443dc805305c60eb41d8824720d238d40c98f8c821b5c9c00d84bb097a01d419480792b9a235c9a782b705763bd425c81d5163e3d3c824407b8196006c03a88e500be01ec0868149816e5c9c25d881b0c86497410b814303ae181401a410d816e159440985e1075a0ec496088bf02b501ee00d842b019601d4472805f021a055439284f9029212ec548807b0fea5cc20a4c0750036017c47280cb085604342758467080e00942b2818708fe0b8c21e83ad02923a8c71a904f09b60e720c3c15500ea1c9400d88e5019610acb9380b52092047c0b5d06f1cb23da41d781871f6d055600d8511083e10acb9384bb094a206c28080250aca132c32d84e32922052421e847f016a412421187e110ed04363dc881b0aca41bc72c8f1d075e06347db405f80365c9c25e84bb094a53cc0a98edf09f61444215832711ae5244536401b80ea006c2689727090249ac05a805f23ca05ac28880cb086e2c7c0ce85ed29e6108482480fb023e573408681550b5e19542ac41558bda108405a8479087a1344129894b0cc605548988a6d14ce06dcafb864b1c3106de5678eb515a505560128a6d02230444530410d884249ac6ee85af04b60da443e856502b5017e02f802527ea006c24080af016a11e421e972709a201d458f819d021a11346928399099605262a587750f820f7c536410d8e2249ac88c8465086e039c072849d021a055407d95cd02910556280960f0031052627c872505a205241d68cf48293574c2e18e2280bf19e49fa801b090202bc05a972708f21344898881b09be5b9422592511cea00d408f88d729b218ac1b2836b075a541416e401b80364f6c40d84df00be3cd473a8149172228c20a4c32906b1017e02f801b2262137c40d93db00ea0524b7d848108f216bc07d844b11225d148b9856c8293006c2f6807500e23e1421b407189be22ac758931280bf006cb00881b26621444898807504de09b49fa872505822e2c2218e190d322e1a027c3ad06c9006e02f804f0036052403a815527ea120423c846501ce03940868071276a06dc2808995074638b20dbc4652cb610f4012833d23463b841ef87bf0ee6432c1c48fd52ac6110a038d7270b5e3814448807082ab017c027814908f2026c88c8465086e039c2f6826f074a28c41668f99129229e202fc4b52e2612048d184e10042013c00d814908f244641e384370bda19e4031829300be0d1c330405f8cf201d48ba894b07660c1418f405b804200c4016805b2499013e03a8f848037052400d85010cae197cb5184788037013c0a480750c624fd433c85bf0b8e0e94875826f1292017c5a08435003646fa02fc0750292013c31893f50b8e16fc24080cb234649ac04a86310c2a009407d95cd21d609bc4a4972d26ce0434b14875f087a017c1ef87bf0f7a1dcc86c90cb0ff6322a02fc56504de0d0c1ec404f829201d40aa805f009e4d9c8c7405f8292017c21b415580ea1404b8986570cb6197cb51847b24d610dcbf583f90bb637ac2138e2c829301d4b93848108f249ac228819d029201e40aa85010cae196c30681b71c0e10dc13788ab0bb6097c0598a30836f05240aa85010cb6183427185030a2201d4240926b012601e4b93847908a2067421281c70b6609e47328b0b04de1594a2b83ad074618d47168177042606dc7fd8e13031a27520e3c1550292140432d860d00ea11e422684e30cb60c1c1218e67074638b45f5863882ab01d4240926b029211e40aa80df256a142c572415580ea1204935972708f211440298155086a144430a8079171638645c641b79eee52341a141558cee22ac21d84f91a4905260a485010cae140c23c86090c0e01d4240926b00f2483487485af05f605ac572414988f21824b93848108a201d49358053029213ec692816b086e483418341498902468c02984792e4e10f403a926b099613e476591e5049e09e417980250a961dd43e083df068605064688fd880eb14e4b299651028213ec0a486570cb6197c03a965f0626055416382bd1461055603a8155090259440a48539168213ec0a096531c5206dc8e38f5b0cee10ea0dbc0752ca205040a4815508f21134240853909f6196cb2f86570cbe0c4cb2980af036e47940da88b70c560d920dbc0af0cb6597c41d829102e50556b2881410a7213ec32d80752cbe052432b865f0626594c25e81552c5211dc7a24155aca2050429c84fb0cb601d4b2f81490cae197c1898155049a05ccb28814102aa14e45a084fb0cb601d4b2f81b7200a052432b865f0626093c714824d08fe) (q (ReplayFast.packedGroup 6 0x249c05b86931b8a021c30c941902d22dc421e81cf02be2c4207fcd8300f230e419180f3004a0afc6e4866f01fe1854307843d261e15e47b140ff89aa3c345b887d5039e1dcc7318dfa81e72afc5f080ff193e02dc0ee8f1f189e03cc11b89fc81ff043411b8c9f03ba453433a80fe821b043411f411183ba23ec89c80fd02be12241ad91bc821b360c28f80ff193d040ea34802481ff371469484af1b92249c07e8dc105ca360a07ec1dd057e0df4a1389651e0503ce49380f301f302dc012869303ba057c2448c4f01d20ea422581b081e7357c2948abe8167077435a837c812313ac04880b2818b4fa401240b3816637246c28d2b014619a49a540b38126238c26f81a5157d024e30c9625014643b4687409180fe02446b086191ac21d546af4091803605a495195cd039e0244012943f2662150c1b687451b7a18c493f40918122372497f8d84812312cc0438d830146040a043c51b09660b9203fc07f010e371405183df0f8e1e146c0866912460cf46e388712c4a4cac89582f90c4a03f43f18208810f01fc04383291ae20f7c06187bf0f7a3594b3f8d72810f4a8c03d8087012257342f8970d200a04847034091803601ec043934f071e573415781cf01225d4c0494091804a024469d8833258d0246012832907be1efc3de87c10ee643646cb80912bda11046974093a87e4112048c0252bfa365a043d2a300f6123476f96fb269e0e3c9e080870b5e230c32a8c0c810f01ec591407f9b1e37541ef8329071e2b2c6eb9453036501ee9518329069e4da203ac0b70d2607341bc404780ea011c6e4407582a62b52023c0470266563456a40479aea011c3c8876726863662023d5c70bea011a033c2ed05ee0a9a02fc287086a05a2026c63d2a8901063cf878b0afa0314a0d403f94de57b4533402b8272297a00dc041004a013400d811100360134536401b8036594c0c280410056140c049803f02f60dbc21885651df5014e9ee854c807f0104026802b0a02138c00d8bd5016e01ea015c03f00821594029802b0036594c0c2804d27ea22442d784150cf60c141b7824d24ae094433084f923ca1294841805f067e4b7c7a390570a0a03e202fc67f0f8e1e141238bbd146900fe020856500a6006cb29818506de3d1c827803302960104203830500ea463c71a803f12363e340fb82312b3e250c1f940538082014cb9384fd090210ac370814b028611fc1fa8035009a006c2a8807a80a702dc026814b0286025401a826509fa0b3c3d2801b0666010402980671122164c1d1805f1ecd014e05b804d012a006c0298661112201ee02f8b8a80a707dc0fa80ad012a006cb2981850082159433d822507ee0fec07480410036594c0c2836f0766014c08c8c1480cf052c04a804d028602dc16787a500360ccc026801b0cc219ec9fa807a80a71594218815a809b01040268053060a5c9c28097130cb6138c03f801900ce02dc34882c080cf5c9c100959f032e0b1c033407f8a02197cb8983052c3202ccb5d84bb2b3e07fc03f82c503f1014e02697270082050c0a5805309fa1e9401a8087016e0b0422884d90bae40ca043c04d2e4e010402984fd0296050c240847f08560fd437082c1010e1a4c36b40878fba09cc74d405382960c14b93803300a61a44acf4053816e07d423a82c0809b006c0268041010e08fc58f81850aca0dbc7a3906f012210ac218848102b63bec02980fb07523bba048c23f0aca148c96f818b1c69021eb9380412ca207848eb8a4480eb006c2f6906f06de14e4b2881b50355013600d8f4d00d25c9c020802500ea028c33e87bf0ee6021c026965103c2475c51e40878082021c29c8116810f4964b938565003606141c88725163e032cacf805301f63bc4777961507460ea4057918f02b501d600d80692e4e010434381e100ea4fd40d6824b255a09b482580550856120203acf4d004a216c0cf87bf0ee6013642d912b094a11e421e90cb15410106026809100822912023d3df1bb10106548804727ea4cc40488511003601a434187bd21b201048498abc809b02440238f3515224cc440d975327b6006c02690750e4a12f425d841f085601d478181df1eaa07bc170831b1e1605b40f1961a809b006c048804727ea15a4ba99331012203cc00d8a9109be206c7cb844b01fe021c02680cb0db65cb41d691b3055620c207fc15710f903ce1a48a24812302440a484d08123257402393f51522006c03dc52100bf01a45c1404795224cc4023842b0902206cba980fb2912011c00d975310364cc4065842b086211e42258053089e109402684df06de19ec318856d02de53fc34e883101c63bbc1d99777232239b474d8a67001218c41058340808f137c40d9753008e49ac03a84371156017a03ac4df10365d4c23b805f81f6158a023d3310196006cba9804d27b60dbc023848100f605ec07f827d01224562023d3310196006cba9836f009a206c20390511e92137c33d80710c62166c34e905920e61fbc34f8009076e0e247e9824102c203ca00dc05f003612f42528075008e043427d8503266205ac1a681af04de15940c3823f0686384c7ec818b03263cc40cd8f76830f091c70f85352bf6322a0b5d629148a0f7c3df8773004a13ec26581558a9610f423f410d80be006c25d84a50a22107c215810d0aca05541948079074a4d3c3769135096d) (ReplayFast.packedGroup 6 0x297412a8a8a8087206c01240419f92198201bc069006e0f7c3df87610f1601041ff833923490106015801700560f7c3df878b006e01043b9826127be31a4ae681cf271a0094a1f8a8a808300dc015825507be1efc3c58e9118d631bc01d82610b4a0f6c2d1857f0b02193433288890ec2167417a84f30142297409b824704c60db411b86f3202e019c9278008807700ac00b4037806e00ac6848c5f1a1a558c682866507be1f040b083290ae2341cba7804302c900de1ef87bf0f3e00dc01d8255008235ac2be943f004a57749ec4041806e00ec020943f0049010601d825506520f7c3df879f0ee61e2c022804111e635bc2be941b08824f6402583cd055e0ac41bf84dd2c8901061ef87c50d361efc02095bc808b00ec12a832907be1efc3c593df0b4635bc3268bd280770f7c3e2869b18f605842e6911505da0c3c30a84af00761f1c3c287bf0ea21e2c4478c7f0cca3f0cb328c7925c210f4980847101e20274022809f079a0b8c8da86b304c2537c37a85ad0b02019c0e88403026a1eea01dcc7718f6558c63f403794be00ac1ef87bf0f16005c13093df04aa2a5a015c03b02d600dc04a816900d205842ce95cd269e14c415b80af005602dc0d0876a815f14ec2f983ea807705840b5809500d205fc0b583df0f7e058401d85d3280a098415b83dd0b5900ee0b0816b00d24a8c01b83df0f7e02bc13085ad02665c4c40d85012b3e138c05a803a815f05840b5806906524a8c04a859d05c60b7405a80af05763b2c00c84fb032228540b483a126d606e476285eb037905fe0bf82d5269d05fe23f8e95090105ae01b816b190a0f7c3df879f0afa05843c593df04c2423c530816b87be1efc3cf878b02c205fc0b5857d27be09848478a6e82d700dc1ef87bf03160f7c3df8761012a05a4a92816b006e04cc0c2417f87be1efc3b0809502d254940b580370f1605fc09991e1030b206c63c417f87be1efc01b87c50d361e7c3c581610b5a061c8c9879314d505ae1ef87bf02d604cc2d6826715fa05fc0b5813307be1efc2be85ad004a1ef433484d5030905fe1ef87bf02d604cc2d68267006e2c120b5c17f04ce05ac01b8501160a15f41338afd09960f7c3de8669030b0cd4329417f82c20f7c3df803702d605fc3c581aa82ff02dc0bf97132b3d05fe05b81330b5a0984b9880332b3d05ae1ef87bf0ec202540b480250a5600dc3cf878b02c231e48c98a5e806f09542ce8161006e0f7c3df826102fe53642d681330aa605aa0bfc185281a02d4139416b80d200dc13080950b3a17cc0b483df0f7e5cec1ea85ad0266297c28185650a860db48374019ae4e006201bc161012a05a403483df0f8a1a6c2ce85f302d6174c1d680370a62303a0b5c0950b3a17cc0b0806907be1f1434d816b006e150c29983ad20d500de187816908ce05fc1b68fd3006e099c1a5827505aa19145e28215094a4c54178416b812a16742f981610c4601a417182dd015e50bc15c82bd02d605fc1b6882b1fa6407471b80e9222e000c1748297001105ae0b080b5012a150c388802a812b064c0c6806902c205ac04a80b5033a09540d28453030a3cdc77f856323de3494969847d06da37720d2c1a5033b05840b580b5031a01a41b6816103260f7c3df878b033a06bcaa494df2b8229a42bc8ac3071e354433c83e8835f064c1ef87bf0f1605842ce8a2727be42b4a36416b83260634034816106da06bc3118255034a351c928818525de06540b58f370391069612a81a4835f05842ce93e5033a12040c6806906da05840c983df0f8a1a6c3df878b094a12f425d86450c560c3c72382e305be03a413082b703574f7c53441a5804a006c0c983df0f7e1e2c50b8a6f14be537c2bc812a833b064c1ef87bf0f1609d413393df1595064e0c681612b1a05841ef87bf0f8a1a6c09985ad04c2099c7248274831b006c03483df0f7e05840c680b703260ca40ce81330b5a09847da85d303420ec462741a183ba15da0cec01b27d602dc9a681ff0762066e0ea81cd2809064e0b0801b031a0f7c3df93eb016e1e7c3c582472326064c2d6813302724d340ff8c7904220ec438b419387be1efc3cf8161031a006c3c581930cca464c12393eb04c2099c74d818715f645840128a490c860af44cb803483270f7c3df8161031a091c00d93eb0f3e1d843c58c7f061204e48a39193004a32bc524864308a60614570418d803600ae0b0818d071a258c85691f904aa00aa0c6c3df0f7e16b4133818d143a01a41ef87bf0b5a099c3e387850f3e1d840b084f7221e149c2cf80252396064c53490ad14d5064e9a78a270f9609d20c6c3df0f7e517c2d6402b8056091a0c5c5ad030f099c5824185857a1aaa0bdc527077105ae32a943c819f033c435802482c30f7c3df878b02c205ac9ef94eb2bb505ae034816b17e201e45c6416b82d605b652082c1170d05ae0b083df0f7e1e2c0b585a30af216741e787c50d3605b401287e91d3e44c20b6c3df0f7e1e2c0b585a30c9a15e46ef416b95d201a42ce80791f61019e1ef87bf0f164d143e2869b0dfa0cf4144828d0622019c320416180d20f7c3df878b18624f7c5f68079171105262ae80248233522401241178036412c78780330b320682086c3d102d103fe6238c4321de3072079cdd92d7a3642043cc9f17c203cc07f8dc11b0600944718abf1b92))) (q (ReplayFast.packedGroup 6 0x1efc3b982c1287e57340a980c3004a073c09a802f86520f7c3de90d90f8a1a6c3df879f0eda0e2480a8d8f20a6344a014c0a300d201340148185030e0122014c031003a00a401794651cee2b8424d81530ada46444124049809a0f7c3e387850f8a1a6c3df876100d200940c280c502a605840b5910f240201240b78176818b00941ef87c70f0a1efc3b9806916fa4bc46638258809b0f7c3e2869b0f2a1efc3b08069002205ec0128185030e05fc0628b7d009a110c900804902df0f7c3df87612402133c3e387850f7a43643b9802b02c2152cafd84692c6a14ba062c02507be1f1c3c287c50d361efc3b0815304b205840b5910f0266062c0c6830f104a458c0b780c52d9a089cb4b418d87be1f1434d91150c82031430d8c66831709ac11b93c71e2a301c0e1418780d20b04194934f091a0e3c773810f02a620141698258830b01a49fa817f01860b020bfc169004a0f7c3df876100d205843a98c7f088622540a98c6e82c332cc0b08c7a82f701a4205943f090a50fc1ef87bd21b2054c0bd8cab196657b4652417ba87e0f7c3e3878502de05dea7380c482df1d5430d8619194505ae63d8c7f210e18fca7593aa809b1d845be84f30c9a19242218fd5201e0c0430d863f009a3ea20b0c52707be1ef486c87bf0ee61d8419e914729461fec5da938c826b452ca598d9281e322541f340c587be1efc3cf8d391a7a34ccb3895dd18dd030e03d80c28183006c0374013802602be0348095803601bc26f84fb0816150c2f884188127006c03794f308163b4c24a844f0915004e0348259002609a4b0093db09be47d43de90d90f7e1e7c049975327ea490c27d8071012a39dc448875f200a10f422a80af01820e24651908919490306a7a954b195502ce33d8d62815f50fc47d836f29fe05bc05983b2812b4f6c8248bfb07420922049c06904b2004c13493db00de102c2f8970d1589024626f962080270244034825922d2473c0eb809d1cee580426f84130a0205dc0f882472c42024c138918f012a17a4009900e812b01a421b915900e2121c1b74093ab7e3872048c06904b25804048806f1f4e079a048c06904b2580426f975315ae1402034c09100d200ac560409180d202440158aba812301a48fa87bd21b21fec30c802b157901a6015809123ea1efc3de8773012601a404a95cd287e073c01280af1c564e3430c807e815f00ac97f8d7e812b00ac64d809123ea1ef486c802b193a422464040938056427c0158039012247d43e387850f7e024c6df8095004a02bc6ad801b172902be015852702f62fe204ac02b0126024464d8dbf29460e0c04f95631b6d024e015809123ea1ef486c87c50f2a004404a802501260f0c90f8c9d1b72027c1c1915c813f07740af91ed036215241be865f0cb21974070829511f61b0403194ff189e5372049d1f50f8a1a6caf186a3012502560158039012247d43de90d90f7e1feca518619070632742a4809f002e349c04a82732c82197c98e8d5c813f00ac0bd801b1ab902460158dc3018202bc0128091007230ec9f087bf0ee6027c0bd801b1ac1027e015809f1a55024601580251b8e370c1ef87bf0ee63284ae68091039e3584b3d817b1a5503060158be2815f00ac057943f194102be015803918762f8c9f080af016e006c6b08e5d1b0902be0158dc718764f843e387851a5612bc0518572813f03146c240938056024a04ac7c100561db4afe8d0f088235fa044c53f00bd01a6015909e808b011400b403781124f6c8d8401180222bbc04a8069006e009c0088a2c812b00445b0809f012a01bc1ef87c50d3601a401b807b02d209d400891ab16b9027e01b82750022027c2938a2d0d06054c5178b2a812b004404a8b60813f004459b4095806e09d400893f50036028c34187c50d360254257827f16b902565958011806e025433280690c061d5413a80110e420f9a04ac03700d2025450982c104ea4ab42f4956315cd02760ee803a812b05a4298875304e900de0158b55013a455c3e38785005600dc04a8b20813b00ac28e8b38806f00ac04e8b5522ae1efc3e387730f0a09d404f80250ea6331c01b409f8056288c5aa827500d20dcca1f8b4f0d2a2bc204ec02b0a62149c01bc03702d101a60158b01142e01a404f85250139027e034809f2ca62cd404e409f80d205a4298809d87be1f1c3c2809515f102669fa9620812b539c13a406982a62b62025c3070b55011600d959080771be4938403780362cba015c3df005600ec01b804b09be0094270865b099605840228eaf1bc229ba022c3df0f7e1e2c015803b002e09849ef80370096137c012865f099629a45e98ace80770114130803a808b0254022806907be00dc02581610056019c3df878b27be4d3c6559391190902560b08037009601a401d809909c6137c270824f05ae00d43d281ff17aa405c281837501820ebc18c406789be138432d85b50b29012e0158037002e0f7c3df82610a0204cc2d64045806e00ac2ce8095009600dc26f80250cbe02540338161008a0f7c3df878b0056167400b826104e64f7c4098d130eda34e204ac06700d20f7c3df878b0056005c130824f27be4d3c634406782c20114034803700560954311859500ce39d400b82612a76319a033c037008a058401586230b2a1674025c555002d01161ef87bf0f1600ac00b826127be) (q (ReplayFast.packedGroup 6 0x8c009808f04d609a49fa806f000e009c0a98237097e00a4906802f01ca3efc1a2942a805f004c011808f27ea01bc0a984bf00520ae49068007005e008c0a980132862023c9fa806f097e00a49068007046e05a40378531092e034c0da8200805f09ac134950d0b2204fc72190088053037ca1385c70051008e009808f27ea05a429886830f7e1dcc003802306ba0094017890f241609b406f928f04a210f49e884cb0a9500be0098591011e4fd40b4806f00460d7401285310d06004c523866502563a72014d24b0a76017a011c013011e45a497893f500de001c041950d0b22008c01480df251e3cfc31785c70b8a00bc01f8a31006e3c0c02c8612807f05a417f910b0ab6125ca1781fc806f4a3c25f81692a1a02fc5188f590cbe39f434b83ad022900be119823b0c2500a6009808f241601449fa8e4302d201bc24b40238026023c9fa806f02d245a42c894310a12482c0288496802701a4009840b0045004e1ef87bf0f3e00a4034803f006e00bc02280130092024c07b8071091632a4657968d1965012601480450026110a022c02500d200a401f803707be1efc01787c70f0a1ef486c877300921be40258269014601142648f8909aa10fc11383e100a610f49e48f0f11221d7a025c4430ff61a640b64049804a0f7c3df802f0ee6073c8a58045990e322ca758c84805f01a4014803f004613ac01582c1287e01fc0a98025005e028c1ef87c70f0a05da01fc023005201a401f8049269e57340f2804527b658041278035209217c4b864049807e0f7c3e2869b005201a40258093009229ba025c029007e01a402580af04b1012e0148069012a079a01fc03f14de00fc01183df0f8e1e1401484eb00d200ac9a78d5100960db403f80a3008a48340bb8b1f2b3d00fe01f8a310097008c0348329269e57341c78d5126a655741b586550d1e16ba01fc02307be1ef486c802909d600ac01f807f2ac658d4561403f807e29a2011c02900d20044037801b04b20984025804d0cf60f7c3df87c50e261a6c011806b00260184024406b959e2b240618ad280c300941ef87bd0ed21efc38980a300de006c12c82610eaa03b4ac0813309fe032c5e58aa5252e2a9a011c473004653cc4488edf0cc10136034802900de006c12c804b29aa004402682c12ca60dbc253404b80d200a49fa806e805301a4014804b00c201ac05091f50f8a1a6c062806900964fd407840f79cee590c80240f180d200a40258061014247d43e3806b011e09840b480f102a62a6428a8aa681e3001c0b491f50f7a43643df87130cca59f46358c1b1a122a341919581046e04cca348111004a1edcab285f70ff50286047826101ee32cc89f92e715a635cc33f815301423ea43df8d3d141e04cc3b0823728d203c401240f7a7ea05a4aeb84b32252434a062c6190d19023e1f7820680d7028c622867f0f8e1e140358a691956054c047406b988a19fc3df876127ea05a4103826100d63ea409987211596054c08892151a6901ae0b48d6b23fa35ba030c16d088647d43e2869b00c205a40a38fd480c301a49fa804b809601ac5c2806b00c2012c034815314cd01ae030804b005201a4008806b02a629ac0618a6880d70f7c3e2879500d62e1a030c04b00520184008406b971a487c5b4406187be1f1c3c287c50d3605ac293806b018a0182035c06b180503163e2869b018a28bc634406b87be1f1c3c287c50d361e54030806b1956023ea738c6880d7031490f8cb280c33294a738c6680970184034806b02a6096413083df0f7e012c04785270109023e014804b00d201841ef806b02a6096413080110206043c3de871b0f8a1bf43df8c3f02660cdc09d813702221edc2c28587026a310449b8dd70502451404782a705520e1c1c280f7056904d6014804b00d201841ef806b02a6096413080110206043c61f83370f7e04cc08887b7026e04ec2bc83df0f7e1d84034852709e216a42f88407145e236417e410f9b960b2c696410387be1efc61f810f0a4e03d47d48133066e04442698d2f1ba2280cb2082370205044626584cf004a590ca3482370221043e1ef87bd21b21f1434d80c52c6a149c1ef87c70f0a539c69940c5a9d64e7c0c0827e80d70f7c3de90d90f8a1e54014801100d6080c06196351591030ea75939f14b101ae1ef87bd21b22b2c561954b159d018601480110582403c5208a4329d6508a026c4431d5a2902025c04b058228da025c3df0f8a1a6c3ca802900d20044843804d0096054c03085cd1ad643e46b240619a0a43e4683404b802200a4026908707be1f143ca804a809b30a461194eb1849012e54b90f9152900a6034801100560cf41ef87bf0f8a1ef43e3869b21b21b74014804d06524d3c1c782af081618c49e0806b009605440e590871e023ba403081bf00fe255c320863f0a6a0a8c25482770331012e026934f055e0ca4b88802900d200449e0806b02a2072c08780c3002e012c32a858d0a8216c42f883ad03de0a948e3935e81870abc0e583df0f7e0984051808480d74d3c9e0838f00d200441b6806b06c2028c02592a10766069c87d96ec809b00a4537802914d653ac534404994ba29acb328a68805301a4014836d014601240268b7d0186110c19c886f16fd030e1ef87bf01ea091a026c04902a60964130824708160f7c3df87c50d3603d40b5404987be) (ReplayFast.packedGroup 6 0x322a00bc0110046002c0a9800507be00a42938017145e31ba014c0051966005e1ef87bf00160044002802302a609641308527010a04cc07a824704d2004c2c5951902560094117834501ba15b2008c011000a00ac64e40118006001401580112ac63262008c005005d002e002802b1706004c00883df0f7e1dcc0d68005169a00944c3843d257a0044002800b01822df2008c003002606b40058005002245a433d8e8b0715004600b800307be1f1434d8bbf178600445dd4017800a2e241ef87c70f0a005c5d991d929cd005e00183df0f8a1a6c00882cb17550046002861b0b9a2dea005c00500562e0c00880050046000c009950d0b1606b41478987002e2d3422692f100524de45ea80ad241a18ac00580e322c62d4cb7140299d4e08d4074862b2e0a201200bc005002606b435280050026000c0d68987002e22ac22c80230022482c06f8ea921220c3487888051f9614fc92b805e802f000c00981ad0b160a3c0028023003e007402b80550592038cb828201072a20141d796e28023001401180030026004401080170b1616bc92e8007071500460088017805600145c14011800a004c2c585af2416037c30a80112c4a2e32008c3df0026162c0028003000e1f1434d8c870b9a2e92002c013005200140d68023004e54342c58017004a00442888117007203bc04683051e06065c48788408073005c01280110a22004c0148005035a008c013858b0006083c162916924164ab4028870b26421f847c984a1072d005e0098005035a008c013809c8023000c0118013000a009ca8683df0f7e1d8402291470a8e1c4c00b8029035a09842c58e67002200e401d81bb0182045cb298f29041e3cf433d842b08620dbc1bb86611eb6002456f8eea808b04cc02282270046004c002802700060d3461f91f0808b008c0098005004e543401481ad0b1645a402282012d760234182920d172d01160118547002600140d68027041e0b1c17f4017802600140d68023004e54348c8965b0b165c1407481131cda120404e8003041a1f82002c029000600e402285ed0092012c9e1965b21e209bc01180130022005c720801b1ffa0eb41d383b1000a5ccc0cb81451161012e0018023007201242f680450052004c008826f079e188c7418e1506de0e8c1d7807d05ce065c2ea883d0bfe103c7c94049918e0a6414d9574808b004c15f8023000600442f6862301fa0f7c3e286fd1d320114a0280c70c41011613082bf0bea0c3c18d82d9054e0ab4543839f0e0e404a01cc079002500a6009802900f200e2014c0030c02004a011c0290026008c001824b14d629bc1ef87bd21b2000caa58a668053008c0158003002629941dd8ac1157206a455e40239486291c0019563147d001e00d85de8007000c0118028800700ac003800300462e0a001c003002616440b180448007001c01580030072006c00980230b22009433a819f17c6378409584d51a850116011802b000e28f2011c0070056000c01c80132532008c0b282bf0c2a011400d93650cea04f470c8ac0808b004c01181650c5e000c00b94e3000e004401bd2990b221e0c75780fd057e0594910803f240633d496a805504a21fc401b83a30b8a5b2201fc31d038a3c2a011c00700563274003802b0026000c01c8023003619d40cf87c50d361efc3b9803f004a474c21e92e10c2a1d54650403fa5320ed40ca40238056001c0018c2b0cfe1f1c3c28c9d005631944eb8c808007008c194800700562e0c009803f00061644011865f0cf2001c02285f3009213ec24185650a8641bc1a381b92e2658e2024c169005633140248abd0ea62b02024c5f306560124487827309a2477c2e940498022150c192906b1caa0d1c1d68064808b1644b2f83290cbe0f7c3df87730036276c6928d47004a00ac8e9843d2e86299201fc023065a0ca432f83df0cf2001c01580170d3e14046328c9d059631d2011c00700460f3c003802b00460f7c3de90d90026164401f87e90c2a1fec5f1403f807e006c00980230b2219e433084cb07be1efc3b980251d26152c2a6843d039e573498b403f8026000c2c88679000e00ac0b4874b062a00fc7c385f30aca4314855906f0382150a01fc53b000e004c2c88003004600ac18a826f0cf21d2c33084cb07be1ef486c87bf0ee617cc03c8e4508463f6c7de80cf040900f6330922102ba5bcc01bc15d057e3d62017c02b1941008e0098023000e0f7c2c886790cc2132c017802b10b200fc273803d0ab600ac99287c70f0a1ef486c8575044e00dc3fd8615240e09ec37d8a64807b1f1c3c287bd21b200ac01e403f8f8e1e143de90d90f7e1dcc01580250a9610f401ed2e10c2a1fec01bc50f1a5500be2c886790cc200ac7c384e100ce3abc532402380264a642c886790cc2132c1ef87bf0ee6001c001802309c6006c7c3874b004a00bc18980b502a900be2f984228047164433c866109960f7c3e387850f7e1dcc0158859004602dc961940d004a440402940238056164433c866109960f7c011892f14c9008e01287bd21b21efc3b9802b004500a600383ce804721ac5604007881652bc9fa81690a62004ca868023000e00a45878a6b0ea629ba014c0070026008c9fa81690a621a0c3e387850052171c8bc962d14d500a69fa808f000e008c25f816900de004c29d8497047a50bc901803c800f)))) (q (q (ReplayFast.packedGroup 6 0x6bc0f295cb00c6126c0e0865f035606a41bd90050ade0e9c0f5406383ca06bc0af84892b9603a428c8f030d2619741be82d70b5d009e1a98027002e054c0498095013203b49fa84bf01ee079c22090b1038e071408580e700660a5403141e781ee079a085c49d038d03b604980950132054c013813501e218c405f965306de41c204cd34f00f64f0414f40958126009c0a986570cb21954b888095026a03c4318867b067a4d3cae6848d2782075427d9233017e16a42d7843103e22d6c950900c812b195c04c40938126009c0a980950caa4fd42d780f1026a005c33d80ed269e57341c792a1039e201424f813b018201f426680ae812b195400b80f70b5217c433c81f303ce043404a4093a9e6054c08584bf012604d401381e9269e57341c7832903b2526c13592a12522201429d91bb00bd07a60a9810b012604d401380f7097e005c0f380950882043484581e92052071a085c181012716cc049934f2b9a15049e081d52c8d02fe25f80f70b6617c48614093804e005c0a98093007602fc085807c8127080c03f809317fe01aa101c4412bed07de257807e83e707cc051807d0a260b9405741f381da1104b4e874f0ee2152a04ac069003e20d404a41e98882286c84581c7093a018a0f3c0a3017e20d403e41e5835e070c00580250136196c1e281e2838706bc0e141e3a00a16ba0b0c161002d0786051861900f9077e133808683bb00140e041db839621220ebc4910bc5074e26785a082d310340b4407380e605a20e8c4b302d107361f281688397146c0b441c98a8e13a20e3c54708c107162a38462804b157c01241c38ac200920e0c563004906fe2258024837b114c01241bb88b200920dcc1e3004906de22d8024836b115401241b3889e00920d8c1e5004906be0ee80248357139401241a989ce00920d3c66f1ec5066e04b819a834b4a642ab419faa1a1cd20cec58b1e79022ea86808a83074a640c141998b2e10ba0cac7890515064e2cb89da8323599c2b5418daa1a2c3a0c5c4af0b9a44bc32387ac830f147c42441858a8613f20c0d3f5026905fe09a8507077500fe15f8fa324423a6401f8ded263505ee7b99355266505de051807d1e1a4224054861502ca005a0b7c5eb215d05b697081348247526c2c49727200a048c210400f8866003c0b440b9850200a200cc687013602d401a8019024202e20b5c331091d058e001877a82c315f415793d882b3076c0124091802e05a41e9828301220092001c00328b503fe00180fe810f000c04340478006011a08dc0030235055600186728297000c5f34147800607ca0a2c0030a4104260018108827f000c155413b800608fa09bc0030a5904d6001833e8257000c1a140a9800602a208bc00311a5045600183d68227000c5c5411180062912087c00314d9040e00193bc81fb000c98140f7800623ba07ac003207503ce001906081e3000c41940ef80060d42076c0030ec5038e001882881bb000c4a340d38006253a067c0031a9503160018d948187000c64440c18006342a05fc003183902c60018bb0815f000c68a40a3800634ea050c0031455027e0018a8e813b000c56840958006309a049c00316cd023e0018bc0810b000c5f9408380062fda040c00310c501fe0018dda80fb000c69f4071800632d2037c0031b3101ae0018c4a80d3000c6ba4065800631b2030c003196101660018c0480ab000c63e4053800622d2026c00316e9012e0018c468093000c584404580062b5201dc003165100e60018bcc805f000c576402b80062aa2014c00314ad008e0018a9a803f000c6b84017800632b40018017004a008c0148d37003e05a425596751ada12fc6c885650a3642e4b3b91fb0a85007e00180291a6e005c012802b003e08fc6ea84af0736364200fc003004608dc0148d37002e05b4012893f05ce007c01781cf007235b4afa80b1214d00e60018dd5095e13ac9c687730efe02042b9402f8006008c0148d371baa12bc11b8017004a07ec8a681331ada020476d401f8006005c012816d004624fc00f80330a9215bc1c181cf01e500a6001816d004624fc05b8693005e00a411f8237189e066c18d86d6805f000c0118dd502da054c043801700560cf40b494111ada564c1b7931e8057000c621802b047e57340e78003002e00946ea8dd912763644079885116e208ac114861d0c3e0822015c0032b9a073c1c7934f0652005c0128dd906da36447b3866f0cf233bc1b2880502b23b0cb1795f5010100a60018017004a05b400d8d6d0a522b3200bc003159a000c00b816d127e0774a1f8c43005200ac05886f1262235040a5823f1ada45046c8402b8006005c0b6893f0056074c89c82bb1e6d00ae001816d002e07740af8de709123754a1f8dd9127e126c1ad8f03189e34dc2578f51013e0cfa014c1dd0912057c37c91231bce3cdc89c849b06b63c0c0fe82d706f9008e0018acc802f000c65640138006310c62386191895004600188ef0779002ea328024800b137c01240038046004c008950d0016054c00185950052199412c826904c2162ca8c867f0f7e1c4c3b980051e523c3c280842502661d7c4c1833b087a584401240058026002c01180112a1a054c15940038052000c1ef87c50d36005c0028023001600440a98c5f18ee414c63d4029800a32cc008800b0046054c0028c6f2722) (q (ReplayFast.packedGroup 6 0x12741be862300fe02040dc8083016a0fd2041c0bb0042178a040c2bf06f20cc4ba58e8d093a0df40c1891321e206f47d2407f857e0de4198837d1d1a0344053891300eb06dc778401988a20062037c7ad0f561e7c86c817a80db08444894069824207b49f68156809b044c025c00b022100f60db8f8280635374012401f893a178a005c03d094a004c041800b0062023c1608079009a020407785d50c76007a01ec013001600c4047801f039e4e343b9877f029615ca019cb9b1cde060408640318016004c04280310036007c0e881cf006500c600980ef058201e400f81cf006204ecb2980338072072cb3b4031809a58c401c402f8c2a186c21e816c801706bc005401f80260b04005801f01aa00bc0fd86fb281e00c41bd83a300260b0402583530066050c173853f060641a2019c5d7011900c632e808c805f004c025802f01ca5734160803d08ea0ea411b83b1075e0dec0ba865d0c1618b4251829d1e8e406c8208f6f257e047417586e6805f035400982c1089a115c2488499281e0ea411b837b032e197c378931d0111007eae68013058200f4005804b008e07f40fd86fb026600bc21e87f50066034405681011bf2178c01883bf00be144400f837b074605f48a9815b0276032404740639062002403685b928ce3d0a00fc01300960b0401e804703fa1bec01787f50066040400580ad0bc60efc02f851101a237e4082843d03f604ccae6806307460e0c1ab915302b604ec064810900d2007c06784af12fd018e0fe87f5077e017cae6902d076500ce23a80bd0a320cc431a402f80160d4c00982c1007a5a0c025804703f61bec0fe84750016018c0838105020201bc1d180750cb61e9409287e10c1607241e0805f0a7600cc21b8ebf0b92383c017407580260b0401e968306e21bec0fd8475009601d408f82e702b604ea03ac0350bae1f8430585d1079101be009804b058200f402381fd03f61bec031847506f6065c32e833100de5a5c787854306ce1d7a037c37b03fa04141d9865d00260b04083847516d60bfc2d7812b0281018e009804b058202f428c865f1de2064ca93404b8c460b02005c00b0136033406b80d901b63c4c0e1400b80260b0401e800b0376070c0e084a3233900f63ee837f06fa1974a49400b80260b0401e8475008e1bec7848ef1006a0dfc0058f9514f9011e11880a4807b06ac0db81c0806749c40d64015815e01f40f08b70802700540d78013016e4b0443480f88027009c043803d002e15f400a81af008e57345b9804b070600cc0e084cb0cbe219c1bf82af2a360c8c009403380960e0c00a81af02be1224ae6803d002e011c21e809b2b6a555c8be8f03026a06d424d80330016195c32d856f28ba179a025c03d002e00540d780472cce0dec32f81c1006610f4afb8134807b00540d782bf1bf60df404d81bb0c9d005600a803d002e01d40378015008e018cae6804a80c7028c2208027010e15f403186510642152c1bd877907061f6c8a8407580de005406e809280df005403780b7258221a4049406f808e00540378017004e021c2be90ef015e43bc26a866f02ee1f543cf87b72bc23dca037c015007b0afc992862306fa19743334015804e021c02381cf007a005400b857d00de02dc03a82bb2aea0e9c2db4075804e021c02381cf007a005400b857d00de025c03f86810096007c338832300e901fe00d9593030901d62679143271901be00b80ff0646018c877861916e202ba031c0a30882069c0624015807a011c0ea81cf057e018c746974b087a18542a787790fb61a1400a8135284e060a031c099007a011c1c181d9012e009c0438e99034a199c13081351cf6196c1f6880d0faa57fc07a973a807b009c043803d00c61ddc3cd934f00f20582035d0ef002d018e01e81cf00c601e400b403d839e025c01e806b015e05dc8f9914a80d7006c9a795931266061201ec329039e025c0238027010e00f404c8017071e01d40358681003d01aea818128807b0ca4060938d0eee1de43cd87db015219e403580170b2200f2035c0a303c21c349aa868a80c711042a7404780d601fc023807d00c6034c0138087091204f400b806f006600149cd80688067057c244813d2b9a070401295b52aae537424d80330b2657cc5d1406b80fe011c03e8027010e024400b857d08825734035832300de04dc7b1409180fe018c15f81a506f901fe0238063004e07540d7807f057e16440c192210c2202ac2f187830bc901fe0d781cf008e01f40138087002e01fc04a806f2ca6024204ac07d00d204540e9407f888207dc09d806f0a3e54ca023c0d3016e026403f80f90126073c04a8201008e006cac981d100de14ccb3b4047802e02dc02381a0812b034c04982390762066c9134093816e1a4c0af848909a23bd45dc4063804e024c0d7806300fa02dc04c8c4f03fe03c4318823707520ec404a837b2a46174a031c093035e04d4013808708ce01fc0fb80c7002e03c40318285087a077408a40938126005c063c027010e026403e813501a601fc0fb80c70f5a1e2c9a282611d31031e15f816b0c7e445430a830f018e3aca04cc2bf016e50141d38190812704d401380870bea024c03e807f01e218c42f78765012a01a402388570275025609a801b1d8a03f40b74093804e1104031c5f5010e04d42bd807f03ee03c44004027804e) (ReplayFast.packedGroup 6 0x4d4078802b0086009c9ea800323623062013c029001a007c009800509f614e4021801b01e2005ca79826b004e00c404b8de2804f04d42c180130052003400f801b09160e8421e80270bfa1e7c3d6804f00e25994032402b802e004c1a990c1001e122c21e95f703ee01f2007c353002e071485a804f088200940324001802604d42d892ad086e003c31880011f2a51c200fc1350be21afc01584bf01ee428c08b81cd018a186c05f8631029e030a006c013005200cc00d8135001a007c30a80f10b1606b406f819d2642399c8b492f12416093ca1680510086178c0eb80e70a7a0b240658539001601e4889836f02f2018a00fc029006e18c40d69091003e09b4905922f04a212740fc8112803f004c019801b005218c40d691690b1650b4021801f0096261a01bc029006e05140d6920d01bd00de0068029006e06b40a24039800a052201bc0330052169c0a291690026006c06f9321241650b4021835303ae430484d8ebb08de0132006c03300524ab431880f1006e16c48b4909d0026006c01c845f216e01340068469126a430a026c013003602c201cc0130036039c06a80e5001e24d4792800d0161003e21b800f0a72495a01bc013255a03c4318909d026a005c2c1801b045a0f84ada85bb216e1e543ec85b122d2101424990c308d201f4aa580a2806700a42f885b10be200a48b48401005604d42f884bf01ee428c0e680388057004c20c8543265100a60268029010201c2014c135009a00ac0278029000e028404381df01723e6a015c00b009e00a609a8087122a0122011c0050055005630a861b02d9004e009810f00aa001c009804f0046038c0148025008a01a4050803702fe063413592ad013e00542f484af2a0600ca01bc06900aa013c0128013008a0afc08d8007005219c401180a102fe05942c8862f02ba538c21e80372ae206f2034c055009e00940098045057e046c7d185e5061e01fc1c187a280ab0444009c06d026601a4009804f00e2015408180c3027204ec11b934d00ca015ca738e6f0efe04d43b091252b7204349fa808680db013c034801300aa040c06193430ec21dfc2b984a509a2015a034c00b0225015e2578064809f0184005809c807f0d4c852402b80d200c200ecce5008100562c5808b00ea0572004d10908f2105c25f400780f2001c00a802b0016001c33c92a3000600741c783292b9a00244898219009d0076ae6800b2546000c0048913043201b400a80070cf200fc0a8813b05c649ac29f818e8013002c03c8015000e19e49518003007e0544ae6838f06520074093812f06d60d9445185d9001100fe1c795cd0652015a00ac0070cf20e3cae6800b25460ca400a8003007e015e1b6851706ca05c4489403f802a001c33c838f2b9a0a2c01f80fb0acd00fe03c838f000e19e41458c0d2b9a22fc00580152546000c194803f07e2244c28688a3003a002602b835305c604ec935800880af04ec1d5911f0f4d00fe45f800b01a20874b9683ad027613b4004401580f2001c03d800b269e0aecae692a104e61554028805707e24b44b968219105604ec004c13f05dd001e003836d071e4d3c03c80f10c62002cae692a3278205cc1b0800902e2244c00192a10766068c03b80a0800f001c010801d071e4d3c03c80f10016005c15792a3032a19540f18163010d001e1c7934f00f203c4318800b002e0abcae681cf00de001c01f819506a61954963801500360c1c3d9400780f203c4318800b000e00fe0798151007d001e9a7806f071e01e4078801705760abcae681cf032a09cc32a92c7000e0052037d34f00f203c4318800b0576573495181b1006a0534b89814d01e600fe181853f1e3500ae9a782bb0026573433c802b01e6054401f82730b120d7c181853f1e2d00fe9a7826100260abc1358087007e005a015c679269e4a84130801305760abc1c795cd0652005c415836d06ca05c4489802b04d600fc043402b8fe606ac4214025802e004c0718045027e01bc015934f055e3c3401287d518e2021a037c013027e011400b8029010a00ac78687d50f161e7c04180870e1a0224877806f013e006c01140898026038c001826127bd020e78687d70f1a0284b55818080df506426785fb0f6a2eba012d34f055e57340e7832916e23c3400181b10faa40143cf81ab26d659c409a4003804a0e4c0dc837d057e005c07282af01a2146432e865f0026070421e85af010e15f497c87a10f0e000c2d1403f827e1dea012c02506360adc16e4025802601bc32c865d0106022401f8329125a197ca1a808d0122009404780e88123197432c865f1e163944046808f810e0524bdd86c1011d023604395572b6a179c047403180620702041c06f0cba020c78592210121020e010806f0cbe004c046802501d202ec0da808305b5009616e865f06ee3e540124091804201bc194892d0662196432f80131e1606d404381492f761304047c0f10bda000c7ef408d80de197c04481b3038205241bb82dd1d9a11e2044c3310cbe3bc40f780b51e160b840df808386ee0702037c013013a02040418017002618640378089010e186405080032a921dec3c382af0ae24d3c338802881130fbc042c02b03a2076a037c0170c3204d42c1866d00de190418782dd055e5054b384083857e173c98540818026011203fc2bf06f20cbc198974b1d1a))) (q (ReplayFast.packedGroup 5 0x502426b85010072046404d849102ae4b3427d93b11cd20ecc20f804106aa4f32007c011001200040098353001e12fca04801d0a72019402980230b2200a43058f6b020e593a014c4bf1a2e075c21c84e109ad008e00b844120ba12440e3401d8012008a008c01d0021008e032813b00c201c40358061018601c428f95e7005e212200ec009001a021c009801d00ca008c2658027021e019c0774027802e15f40aa96a080470034004801d00ca07dc07b8087000219e40098023002e014c2be8441004e00a4020810e8053004c1908ce5034e2982013c67900b6164c1fb936b02162ff2011c0011cea003400480f70cf2004c2c892990cc20d1c08784fb19ca0eb42aa82fb00b603bc07082dc803b002407b80010cf2004c0028053003a16443308023004b33940874023836e016a00ec009001a004c0298001000a39d41d680f70cf200542c983f7180216f408940158086001433c801d004500461b68009001a00440068015003f077c02440158026003400280011cea0024043806100a6019403888370316005c0878591002a4c7401e40118276021c032804903be018406180712826135428f818b002e00bc48f400d80024fd40069590801f0d4c831400d801200049fa80f7097e1624006846d24960db47ca9062801b002400093f501ee12fc2c485a9001a0db409d85430a6639340398048801b03dc25f800100ba442472185c7002e004480881e1241a11aa004c0010cf2004c00d800d0b12526c004882f001e0db402e801f024653cc0cf84e107f630049b284c6803f003c1b680130036017475397070489003e009801b0a8614cc27d805f000a5f14b83803f212a05a4729400d8026006c2f9800d025609bc0a3836d0a86340a006c013003617cc006813b064a150c299906b075e3e440c490210f6500360099593021d000e012804e8003004c014800d003e53cc0018001001e54349568edf09ad003e0018001001a004c014801f00363f2c7c993b301e2009c00795bf0071009e001800100520034009801f0036122cb7d8491038e009a001c029001a007c001970d084a00aa001c00d002600a400f800301e218c4455801b001e4ae401c402ba9e6004c016816680070674956400180520034009801f29e6006c09a8001044618c476f814f09f61444027807100ae39ba000c029001a004c001950d24860034014801f0006000400680130052007c2c5930f264200ac1a981ad01be0b4c90694f32a1a3b7ca8c8e67281604d47c08701021e050c80281990166011c19e81fd117e4034038861b00c100ae00981ad2a1a010c0db90050286043a001c029001a007c00994f30036) (q (ReplayFast.packedGroup 4 0x1c00280030026006c027810f2ca6030c02c8057073604ea002c0030226004c005801b0006001400696050276002402780c300e2055402b81868013004c0008009036e06ec001800b0036001400696050276014c00388c1263a013c061807100ae147c42486150236481c15c8035008e04b40ac814302610036001810e8017004c00280032c42043a004c00500723efc74b40038002004c005804b0012000c00d8591057e48840ae9365003253b2004c04b0016001c09b80010006059430a804f008a4d1c04f40038006012a003c0010cf2002400380ea8013004c004800d010e004400784cb000a0d4c03280270026043c033826f02563f42007c009001e00440068001002639d400a83530aaa01947e881df003900560008009001e03dc0068013002e026cbb1801f0232008c01081b500290086ada8013000239d42aa867908be53e40108593129607d40898c0105c1008e04d80010cf2004c2c881b7004a198200fc09b0026002400880010cf23e5471e849b06b618ac074822106ca007c0db8024803f04ec009863729f246cc0aa8830802f000473a8009001e00440068679002600e471e8e971f7e128c00b97770aaa3f040ef803b003b12bc13a400f802600040048011001e00740028e75001a155400f8fcc803b001433c84bf2766) (ReplayFast.packedGroup 0 0x380050006000403080c300e207440e581db2bce185491e8154800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40860 : (runProg 6 (evenMask 217) (s40860,get4 s40860 0) p40860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h47 h48 h52 h64 h84 h90 h96 h98 h107 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s40860 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4042 u124 124),(R Z7624 u47 47),(R u1 Z4 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z4894,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1815 u107 107),(R Z5427 u29 29),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6783 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4366 u127 127),(R Z7798 u98 98),(R Z188 u84 84)⟩,⟨Z926,(R (R Z5001 u14 14) u127 127),Z926,Z926⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z5553 u29 29) u107 107),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6916,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4607 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R (R Z5109 u29 29) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R Z5707 u124 124) u127 127),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3519,Z7144,Z3519,Z3519⟩⟩,⟨⟨Z547,(R Z4774 u22 22),Z547,Z547⟩,⟨(R Z1499 u125 125),(R (R Z5227 u22 22) u29 29),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2516 57),(R (R Z5804 u107 107) u120 120),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3760,Z7435,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4108 u14 14),Z7698,(R u65 Z23 65)⟩,⟨(R u71 Z749 71),(R (R Z4913 u14 14) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1850,Z5468,Z1850,Z1850⟩,⟨Z2836,(R Z6816 u52 52),Z2836,Z2836⟩⟩,⟨⟨(R Z269 u14 14),(R Z4399 u29 29),(R Z7824 u47 47),(R Z269 u14 14)⟩,⟨Z973,(R (R Z5023 u14 14) u107 107),Z973,Z973⟩,⟨(R u71 Z2022 71),(R (R Z5576 u29 29) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3341,(R Z6997 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),Z4679,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R Z5142 u84 84),Z1235,Z1235⟩,⟨Z2250,(R Z5730 u124 124),Z2250,Z2250⟩,⟨Z3579,Z7191,Z3579,Z3579⟩⟩,⟨⟨Z576,(R Z4816 u29 29),Z576,Z576⟩,⟨(R u96 Z1638 96),(R (R Z5257 u22 22) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5826 u124 124),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3805,(R Z7467 u98 98),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4182 u84 84) u124 124),(R (R Z7738 u28 28) u47 47),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),(R (R Z4933 u14 14) u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5503 u120 120),Z1879,Z1879⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6859 u98 98),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4482,(R Z7847 u47 47),(R u7 Z304 7)⟩,⟨Z1060,(R (R Z5046 u14 14) u127 127),Z1060,Z1060⟩,⟨(R Z2078 u112 112),(R Z5662 u127 127),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3386,(R Z7043 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z470,(R Z4719 u127 127),Z470,Z470⟩,⟨(R Z1363 u28 28),(R (R (R Z5164 u84 84) u107 107) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z5753 u107 107),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3649,Z7247,Z3649,Z3649⟩⟩,⟨⟨Z592,Z4849,Z592,Z592⟩,⟨(R u65 Z1700 65),(R (R Z5275 u22 22) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,(R Z5858 u124 124),Z2642,Z2642⟩,⟨Z3860,(R Z7502 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4247 u22 22) u124 124),(R Z7759 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,(R (R (R Z4970 u14 14) u29 29) u107 107),Z864,Z864⟩,⟨Z1921,(R (R Z5533 u29 29) u107 107),Z1921,Z1921⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6886,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4551 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5064 u22 22) u84 84) u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z5685 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,Z7096,Z3443,Z3443⟩⟩,⟨⟨Z503,(R (R Z4749 u14 14) u124 124),Z503,Z503⟩,⟨Z1388,(R (R Z5189 u84 84) u127 127),Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5778 u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3708,Z7286,Z3708,Z3708⟩⟩,⟨⟨Z638,(R Z4871 u107 107),Z638,Z638⟩,⟨Z1765,(R (R Z5301 u22 22) u124 124),Z1765,Z1765⟩,⟨Z2662,Z6733,Z2662,Z2662⟩,⟨(R Z3903 u84 84),(R Z7568 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4067 u14 14) u29 29),Z7629,(R u1 Z9 1)⟩,⟨(R u7 Z713 7),(R Z4899 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,(R Z5445 u107 107),Z1819,Z1819⟩,⟨Z2764,Z6789,Z2764,Z2764⟩⟩,⟨⟨(R Z192 u84 84),(R Z4377 u29 29),(R Z7802 u98 98),(R Z192 u84 84)⟩,⟨Z941,(R Z5007 u14 14),Z941,Z941⟩,⟨(R u7 Z1987 7),(R (R (R Z5557 u29 29) u107 107) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6939,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4618 u107 107) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5113 u29 29) u84 84) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2209,(R Z5714 u120 120),Z2209,Z2209⟩,⟨Z3525,(R Z7151 u98 98),Z3525,Z3525⟩⟩,⟨⟨Z553,(R Z4780 u22 22),Z553,Z553⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R (R Z5232 u22 22) u29 29) u120 120),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u121 Z2535 121),(R (R Z5808 u107 107) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3775,(R Z7446 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4116 u14 14) u124 124),(R Z7707 u98 98),(R u65 Z28 65)⟩,⟨(R u48 Z765 48),(R (R (R Z4918 u14 14) u84 84) u120 120),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1854,(R Z5472 u127 127),Z1854,Z1854⟩,⟨Z2848,Z6835,Z2848,Z2848⟩⟩,⟨⟨Z286,(R Z4408 u29 29),Z7829,Z286⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5027 u14 14) u107 107) u124 124),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u48 Z2038 48),(R (R Z5580 u29 29) u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3355,(R Z7015 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R Z4691 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R Z5146 u84 84) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2255 48),(R Z5741 u124 124),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3613,Z7198,Z3613,Z3613⟩⟩,⟨⟨Z580,(R Z4821 u29 29),Z580,Z580⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5262 u22 22),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z5831 u127 127),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3824,Z7473,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4209 u22 22),(R (R Z7742 u28 28) u98 98),(R u1 Z44 1)⟩,⟨(R u1 Z825 1),(R Z4955 u14 14),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1898,(R (R Z5507 u120 120) u127 127),Z1898,Z1898⟩,⟨(R u57 Z2940 57),Z6865,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4504 u120 120),(R (R Z7852 u47 47) u52 52),(R u7 Z316 7)⟩,⟨Z1070,(R (R Z5050 u14 14) u127 127),Z1070,Z1070⟩,⟨(R (R Z2082 u112 112) u120 120),Z5668,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3413,(R Z7072 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z481,(R (R Z4726 u120 120) u127 127),Z481,Z481⟩,⟨Z1370,(R (R Z5170 u84 84) u124 124),Z1370,Z1370⟩,⟨Z2313,(R (R Z5758 u107 107) u120 120),Z2313,Z2313⟩,⟨Z3663,(R (R Z7255 u28 28) u52 52),Z3663,Z3663⟩⟩,⟨⟨Z596,Z4854,Z596,Z596⟩,⟨(R Z1706 u98 98),(R (R Z5280 u22 22) u107 107),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2646,(R (R Z5862 u124 124) u127 127),Z2646,Z2646⟩,⟨Z3864,(R Z7524 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4316 u29 29),(R (R Z7763 u28 28) u47 47),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,(R (R Z4975 u14 14) u29 29),Z897,Z897⟩,⟨Z1925,(R Z5538 u29 29),Z1925,Z1925⟩,⟨(R u57 Z3021 57),Z6890,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4570,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R (R Z5069 u22 22) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u107 107),(R Z5695 u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3469,Z7106,Z3469,Z3469⟩⟩,⟨⟨Z514,(R Z4756 u84 84),Z514,Z514⟩,⟨Z1392,(R (R Z5208 u22 22) u29 29),Z1392,Z1392⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z5782 u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3716,(R (R Z7290 u47 47) u52 52),Z3716,Z3716⟩⟩,⟨⟨Z647,(R (R Z4875 u107 107) u127 127),Z647,Z647⟩,⟨Z1782,(R (R Z5305 u22 22) u124 124),Z1782,Z1782⟩,⟨Z2695,(R Z6738 u28 28),Z2695,Z2695⟩,⟨(R Z3963 u120 120),(R Z7588 u28 28),(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4079 u14 14),(R Z7647 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z733 71),(R (R Z4903 u124 124) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,(R Z5451 u120 120),Z1825,Z1825⟩,⟨(R (R Z2770 u118 118) u125 125),Z6802,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4382 u29 29),(R (R Z7810 u52 52) u98 98),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R (R Z5011 u14 14) u127 127),Z958,Z958⟩,⟨(R u71 Z2007 71),(R Z5562 u29 29),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,Z6983,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z369 71),Z4635,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1189,(R (R Z5129 u84 84) u107 107),Z1189,Z1189⟩,⟨Z2242,(R Z5720 u107 107),Z2242,Z2242⟩,⟨Z3550,Z7158,Z3550,Z3550⟩⟩,⟨⟨Z561,Z4802,Z561,Z561⟩,⟨(R u96 Z1581 96),(R Z5248 u22 22),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2544 121),(R (R Z5812 u107 107) u124 124),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3782,(R Z7452 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4131 u84 84),Z7714,(R u65 Z32 65)⟩,⟨(R u96 Z787 96),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1864,(R (R Z5480 u107 107) u127 127),Z1864,Z1864⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6843 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4414 u29 29) u124 124),(R Z7834 u47 47),Z290⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5032 u14 14),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u48 Z2045 48),(R (R (R Z5584 u29 29) u120 120) u124 124),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3373,Z7027,Z3373,Z3373⟩⟩,⟨⟨Z436,(R Z4703 u124 124),Z436,Z436⟩,⟨(R u121 Z1280 121),(R Z5153 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2259 48),(R Z5745 u124 124),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3635,(R Z7212 u47 47),Z3635,Z3635⟩⟩,⟨⟨Z584,(R (R Z4825 u29 29) u127 127),Z584,Z584⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5266 u22 22) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R Z5835 u120 120) u124 124),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3829,(R Z7483 u47 47),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4218 u22 22) u107 107),(R (R (R Z7746 u28 28) u52 52) u98 98),(R u65 Z64 65)⟩,⟨(R u65 Z845 65),(R Z4961 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,(R (R Z5523 u29 29) u107 107),Z1903,Z1903⟩,⟨(R u57 Z2947 57),(R Z6876 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4513,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1075,(R (R (R Z5054 u14 14) u120 120) u124 124),Z1075,Z1075⟩,⟨(R u57 Z2091 57),(R Z5674 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3422,Z7078,Z3422,Z3422⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4733 u14 14) u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1376,(R (R Z5180 u84 84) u120 120),Z1376,Z1376⟩,⟨(R (R Z2320 u46 46) u61 61),Z5763,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3672,(R Z7267 u98 98),Z3672,Z3672⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4858 u127 127),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1723,(R Z5286 u22 22),Z1723,Z1723⟩,⟨Z2651,(R (R Z5867 u120 120) u127 127),Z2651,Z2651⟩,⟨Z3880,(R (R Z7528 u28 28) u47 47),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z158,Z4338,(R (R Z7767 u28 28) u47 47),Z158⟩,⟨(R Z913 u84 84),(R Z4991 u14 14),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5542 u29 29) u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3031 57),Z6894,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4582 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5096 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5699 u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3498,Z7121,Z3498,Z3498⟩⟩,⟨⟨Z522,(R Z4763 u84 84),Z522,Z522⟩,⟨Z1484,(R Z5218 u22 22),Z1484,Z1484⟩,⟨(R u48 Z2472 48),(R (R Z5786 u120 120) u124 124),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3733,(R (R Z7360 u28 28) u52 52),Z3733,Z3733⟩⟩,⟨⟨Z679,(R Z4880 u120 120),Z679,Z679⟩,⟨Z1790,(R (R Z5309 u22 22) u127 127),Z1790,Z1790⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z6749,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,⟨Z4010,(R Z7592 u28 28),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4099 u14 14),(R Z7693 u28 28),(R u65 Z19 65)⟩,⟨(R u71 Z742 71),(R (R Z4909 u14 14) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,Z5460,Z1833,Z1833⟩,⟨Z2827,(R Z6810 u98 98),Z2827,Z2827⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4388 u29 29) u107 107),(R (R (R Z7815 u47 47) u52 52) u98 98),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5018 u14 14) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5572 u29 29),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3328,(R (R Z6993 u28 28) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z389 1),(R Z4644 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u32 32),(R (R Z5136 u84 84) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2246,Z5726,Z2246,Z2246⟩,⟨Z3570,(R Z7168 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R Z572 u28 28),(R Z4810 u120 120),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1590,(R Z5253 u22 22),Z1590,Z1590⟩,⟨(R u121 Z2551 121),(R (R (R Z5816 u107 107) u124 124) u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3787,(R Z7461 u98 98),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4175 u84 84),(R Z7728 u52 52),(R u1 Z36 1)⟩,⟨(R u96 Z798 96),(R (R (R Z4928 u14 14) u22 22) u107 107),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1868 u98 98),(R Z5497 u124 124),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6847 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z294,(R (R Z4419 u29 29) u127 127),(R Z7843 u47 47),Z294⟩,⟨Z1053,(R Z5042 u14 14),Z1053,Z1053⟩,⟨Z2053,Z5658,Z2053,Z2053⟩,⟨Z3380,(R Z7032 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u26 Z456 26),(R Z4711 u120 120),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5159 u84 84) u107 107),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2283,(R Z5749 u127 127),Z2283,Z2283⟩,⟨Z3642,Z7241,Z3642,Z3642⟩⟩,⟨⟨Z588,Z4843,Z588,Z588⟩,⟨(R u1 Z1666 1),(R Z5271 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z5854 u120 120),Z2632,Z2632⟩,⟨Z3837,(R Z7487 u47 47),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4237 u22 22),(R (R Z7752 u28 28) u52 52),(R Z87 u98 98)⟩,⟨(R u65 Z853 65),(R (R Z4965 u14 14) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1911,(R (R Z5529 u29 29) u120 120),Z1911,Z1911⟩,⟨(R u121 Z2957 121),(R (R Z6881 u47 47) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4537,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R (R (R Z5059 u22 22) u29 29) u84 84),Z1114,Z1114⟩,⟨(R u57 Z2099 57),(R (R Z5678 u107 107) u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3428,Z7082,Z3428,Z3428⟩⟩,⟨⟨Z493,(R (R Z4742 u14 14) u107 107),Z493,Z493⟩,⟨Z1381,(R (R Z5184 u84 84) u120 120),Z1381,Z1381⟩,⟨Z2336,(R Z5767 u127 127),Z2336,Z2336⟩,⟨Z3690,(R Z7275 u47 47),Z3690,Z3690⟩⟩,⟨⟨Z631,(R Z4866 u124 124),Z631,Z631⟩,⟨Z1731,(R (R Z5290 u22 22) u124 124),Z1731,Z1731⟩,⟨Z2657,(R (R Z5871 u124 124) u127 127),Z2657,Z2657⟩,⟨Z3884,(R Z7561 u47 47),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z164,Z4354,(R Z7791 u47 47),Z164⟩,⟨Z919,(R Z4997 u14 14),Z919,Z919⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z5547 u29 29),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z3059 121),(R Z6898 u47 47),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4602 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R (R Z5104 u29 29) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,(R Z5703 u124 124),Z2166,Z2166⟩,⟨Z3505,(R Z7133 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4767 u84 84) u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5223 u22 22) u29 29),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2507,(R (R Z5794 u107 107) u124 124),Z2507,Z2507⟩,⟨Z3739,(R Z7413 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z699 u94 94),Z4890,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1797,(R Z5419 u29 29),Z1797,Z1797⟩,⟨Z2735,Z6759,Z2735,Z2735⟩,⟨(R Z4037 u120 120),(R Z7596 u28 28),(R Z4037 u120 120),(R Z4037 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4044 u124 124),Z7626,(R u1 Z5 1)⟩,⟨Z705,(R Z4895 u120 120),Z705,Z705⟩,⟨(R Z1816 u107 107),(R (R Z5428 u29 29) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6785 u98 98),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z189,(R Z4367 u127 127),(R Z7799 u98 98),Z189⟩,⟨Z935,(R Z5002 u14 14),Z935,Z935⟩,⟨Z1977,(R (R Z5554 u29 29) u107 107),Z1977,Z1977⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6920,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4610 u107 107) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5110 u29 29) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z5708 u107 107),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3521,(R Z7145 u98 98),Z3521,Z3521⟩⟩,⟨⟨Z548,(R (R Z4775 u22 22) u107 107),Z548,Z548⟩,⟨Z1553,(R (R Z5229 u22 22) u29 29),Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R (R Z5805 u107 107) u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3761,(R Z7436 u98 98),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4111 u14 14) u120 120),Z7700,(R u65 Z25 65)⟩,⟨(R u71 Z751 71),(R (R Z4915 u14 14) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1851,Z5469,Z1851,Z1851⟩,⟨Z2838,(R Z6829 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R Z270 u22 22),(R Z4402 u29 29),(R Z7825 u52 52),(R Z270 u22 22)⟩,⟨Z976,(R (R Z5024 u14 14) u107 107),Z976,Z976⟩,⟨(R u71 Z2023 71),(R Z5577 u29 29),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3351,(R (R Z6998 u28 28) u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),(R Z4681 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5143 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2252,(R Z5731 u127 127),Z2252,Z2252⟩,⟨Z3606,(R Z7192 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z577,(R (R Z4817 u29 29) u107 107),Z577,Z577⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5258 u22 22),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5827 u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3806,Z7468,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4186 u84 84) u127 127),(R (R Z7739 u28 28) u52 52),(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4934 u14 14) u22 22) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5504 u124 124),Z1893,Z1893⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z6860 u47 47) u98 98),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4490,(R Z7848 u52 52),(R u7 Z306 7)⟩,⟨Z1062,(R Z5047 u14 14),Z1062,Z1062⟩,⟨(R Z2079 u120 120),(R Z5663 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3388,Z7049,Z3388,Z3388⟩⟩,⟨⟨Z473,(R (R Z4722 u120 120) u124 124),Z473,Z473⟩,⟨(R Z1364 u28 28),(R Z5166 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z5755 u107 107),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3651,(R Z7250 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z593,(R Z4850 u107 107),Z593,Z593⟩,⟨(R u65 Z1701 65),(R (R Z5276 u22 22) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,(R Z5859 u127 127),Z2643,Z2643⟩,⟨Z3861,(R Z7512 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4248 u22 22) u124 124),(R (R Z7760 u28 28) u47 47),(R u7 (R u1 Z101 1) 7)⟩,⟨Z868,(R (R Z4971 u14 14) u29 29),Z868,Z868⟩,⟨Z1922,(R Z5534 u29 29),Z1922,Z1922⟩,⟨Z3018,Z6887,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),(R Z4554 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5065 u22 22) u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z5686 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3445,(R Z7097 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z506,(R (R Z4750 u14 14) u127 127),Z506,Z506⟩,⟨Z1389,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1389,Z1389⟩,⟨(R (R Z2346 u110 110) u125 125),Z5779,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3710,(R Z7287 u47 47),Z3710,Z3710⟩⟩,⟨⟨Z641,(R Z4872 u107 107),Z641,Z641⟩,⟨Z1770,(R (R Z5302 u22 22) u127 127),Z1770,Z1770⟩,⟨Z2663,Z6734,Z2663,Z2663⟩,⟨Z3931,(R Z7578 u28 28),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4068 u14 14) u29 29),(R (R Z7630 u47 47) u52 52),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),(R Z4900 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,Z5448,Z1820,Z1820⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6790 u47 47),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z194,(R Z4379 u29 29),(R Z7803 u98 98),Z194⟩,⟨Z942,(R Z5008 u14 14),Z942,Z942⟩,⟨(R u7 Z1990 7),(R (R (R Z5558 u29 29) u107 107) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6943 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4628,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5114 u29 29) u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2210 u47 47),(R Z5715 u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3545,Z7153,Z3545,Z3545⟩⟩,⟨⟨Z555,(R (R Z4781 u22 22) u120 120),Z555,Z555⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R (R Z5233 u22 22) u29 29) u124 124),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u121 Z2538 121),(R (R Z5809 u107 107) u124 124),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3776,(R Z7449 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4118 u14 14) u127 127),(R Z7708 u98 98),(R u65 Z29 65)⟩,⟨(R u48 Z776 48),(R (R (R Z4919 u14 14) u84 84) u124 124),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1861,(R Z5475 u107 107),Z1861,Z1861⟩,⟨Z2850,(R Z6837 u52 52),Z2850,Z2850⟩⟩,⟨⟨Z287,(R (R Z4410 u29 29) u120 120),(R (R Z7830 u47 47) u52 52),Z287⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5028 u14 14) u107 107) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u48 Z2041 48),(R (R Z5581 u29 29) u120 120),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3357,Z7017,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),Z4695,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R Z5147 u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R Z5742 u127 127),Z2256,Z2256⟩,⟨Z3620,(R Z7199 u47 47),Z3620,Z3620⟩⟩,⟨⟨Z581,(R Z4822 u29 29),Z581,Z581⟩,⟨(R u96 Z1649 96),(R Z5263 u22 22),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5832 u120 120),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3826,Z7479,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4211 u22 22),(R (R Z7743 u28 28) u98 98),(R u1 Z45 1)⟩,⟨(R u1 Z827 1),(R Z4956 u14 14),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1899,(R (R Z5508 u124 124) u127 127),Z1899,Z1899⟩,⟨(R u57 Z2941 57),(R Z6866 u47 47),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4506 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1072,(R (R Z5051 u14 14) u120 120),Z1072,Z1072⟩,⟨Z2083,(R Z5669 u120 120),Z2083,Z2083⟩,⟨Z3415,(R Z7074 u98 98),Z3415,Z3415⟩⟩,⟨⟨Z484,(R (R Z4730 u124 124) u127 127),Z484,Z484⟩,⟨Z1372,(R (R Z5171 u84 84) u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z5759 u107 107) u124 124),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3665,(R Z7256 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z597,Z4855,Z597,Z597⟩,⟨Z1714,(R (R Z5281 u22 22) u107 107),Z1714,Z1714⟩,⟨Z2647,(R Z5863 u120 120),Z2647,Z2647⟩,⟨Z3866,(R Z7525 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4322,(R (R Z7764 u28 28) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,(R (R (R Z4976 u14 14) u29 29) u120 120),Z909,Z909⟩,⟨Z1928,(R (R Z5539 u29 29) u120 120),Z1928,Z1928⟩,⟨(R u57 Z3022 57),(R Z6891 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,Z4571,Z334,Z334⟩,⟨(R u7 Z1137 7),(R (R (R Z5070 u22 22) u84 84) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z5696 u124 124),Z2136,Z2136⟩,⟨Z3470,(R Z7118 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z515,(R (R Z4759 u84 84) u107 107),Z515,Z515⟩,⟨Z1393,(R Z5211 u22 22),Z1393,Z1393⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z5783 u120 120),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3718,(R Z7291 u47 47),Z3718,Z3718⟩⟩,⟨⟨Z649,Z4877,Z649,Z649⟩,⟨Z1787,(R (R Z5306 u22 22) u127 127),Z1787,Z1787⟩,⟨(R (R Z2713 u120 120) u124 124),Z6743,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨(R Z3967 u124 124),(R (R Z7589 u28 28) u98 98),(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4082 u14 14),(R (R Z7650 u28 28) u52 52),(R u1 Z16 1)⟩,⟨(R u71 Z736 71),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1827,(R Z5452 u124 124),Z1827,Z1827⟩,⟨(R Z2771 u125 125),(R Z6803 u47 47),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4383 u29 29),(R Z7811 u98 98),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,(R (R Z5012 u14 14) u107 107),Z961,Z961⟩,⟨(R u71 Z2010 71),(R (R Z5563 u29 29) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3321,(R Z6984 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z370 71),(R Z4638 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5132 u84 84),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u48 Z2243 48),(R Z5721 u107 107),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3564,Z7163,Z3564,Z3564⟩⟩,⟨⟨Z564,Z4805,Z564,Z564⟩,⟨(R u96 Z1582 96),(R (R Z5249 u22 22) u107 107),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2547 121),(R (R Z5813 u107 107) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R Z7453 u98 98),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4142 u84 84),(R Z7715 u47 47),(R u65 Z33 65)⟩,⟨(R u96 Z790 96),(R (R Z4925 u14 14) u22 22),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1865 u98 98),(R Z5485 u120 120),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6844 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z291,(R (R Z4415 u29 29) u124 124),(R Z7837 u47 47),Z291⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z5033 u14 14) u120 120),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u48 Z2047 48),(R (R (R Z5585 u29 29) u120 120) u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3375,(R Z7028 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z440,(R Z4704 u124 124),Z440,Z440⟩,⟨(R Z1282 u90 90),(R (R Z5154 u84 84) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2260 48),(R Z5746 u127 127),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3637,(R Z7217 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z585,Z4838,Z585,Z585⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5267 u22 22) u127 127),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2613,(R (R Z5836 u120 120) u127 127),Z2613,Z2613⟩,⟨Z3830,(R Z7484 u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4223 u22 22),(R Z7749 u28 28),(R u65 Z66 65)⟩,⟨(R u65 Z847 65),(R Z4962 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,(R Z5524 u29 29),Z1905,Z1905⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6878 u47 47),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4515,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R (R (R Z5055 u14 14) u120 120) u127 127),Z1103,Z1103⟩,⟨(R u57 Z2093 57),(R Z5675 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3424,(R Z7079 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4734 u14 14) u22 22),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1377,(R (R Z5181 u84 84) u124 124),Z1377,Z1377⟩,⟨(R (R Z2321 u47 47) u61 61),Z5764,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3674,(R Z7271 u98 98),Z3674,Z3674⟩⟩,⟨⟨(R Z625 u29 29),(R Z4859 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1724,(R Z5287 u22 22),Z1724,Z1724⟩,⟨Z2652,(R (R Z5868 u124 124) u127 127),Z2652,Z2652⟩,⟨Z3881,(R (R Z7529 u28 28) u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z161,Z4346,(R (R Z7768 u28 28) u52 52),Z161⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4992 u14 14),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5543 u29 29),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),Z6895,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4585 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R Z5099 u84 84) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5700 u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3500,Z7124,Z3500,Z3500⟩⟩,⟨⟨Z525,(R Z4764 u84 84),Z525,Z525⟩,⟨Z1485,(R (R Z5219 u22 22) u120 120),Z1485,Z1485⟩,⟨(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R Z5787 u120 120) u127 127),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64)⟩,⟨Z3735,(R Z7392 u47 47),Z3735,Z3735⟩⟩,⟨⟨Z680,(R Z4881 u124 124),Z680,Z680⟩,⟨Z1791,(R (R (R Z5310 u22 22) u120 120) u124 124),Z1791,Z1791⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z6751,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,⟨(R Z4014 u107 107),(R Z7593 u28 28),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4103 u14 14),(R (R Z7694 u28 28) u47 47),(R u65 Z20 65)⟩,⟨(R u71 Z745 71),(R (R Z4910 u14 14) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,(R Z5461 u120 120),Z1836,Z1836⟩,⟨Z2830,Z6813,Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4389 u29 29),(R (R Z7816 u47 47) u98 98),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5019 u14 14) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5573 u29 29),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3335,(R Z6994 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R Z4646 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1210 96),(R (R Z5137 u84 84) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u48 Z2247 48),Z5727,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3572,Z7169,Z3572,Z3572⟩⟩,⟨⟨Z573,(R Z4811 u124 124),Z573,Z573⟩,⟨Z1591,(R Z5254 u22 22),Z1591,Z1591⟩,⟨Z2556,Z5823,Z2556,Z2556⟩,⟨Z3789,(R Z7463 u98 98),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4176 u84 84),Z7729,(R u1 Z37 1)⟩,⟨(R u96 Z801 96),(R (R Z4929 u14 14) u22 22),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R Z1870 u98 98),(R Z5498 u127 127),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2877 u127 127),Z6851,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z295,Z4472,(R Z7844 u52 52),Z295⟩,⟨Z1054,(R Z5043 u14 14),Z1054,Z1054⟩,⟨Z2057,Z5659,Z2057,Z2057⟩,⟨Z3382,(R Z7035 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u26 Z460 26),(R Z4713 u124 124),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5160 u84 84) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R Z5750 u120 120) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3644,Z7243,Z3644,Z3644⟩⟩,⟨⟨Z589,Z4845,Z589,Z589⟩,⟨(R u1 Z1672 1),(R Z5272 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),(R Z5855 u124 124),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3854,(R Z7491 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,(R Z4238 u22 22),(R Z7754 u28 28),Z88⟩,⟨(R u65 Z854 65),(R (R Z4967 u14 14) u29 29),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,(R (R Z5530 u29 29) u124 124),Z1914,Z1914⟩,⟨(R u121 Z2961 121),(R Z6882 u47 47),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4539,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),(R (R Z5061 u22 22) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2100 57),(R (R Z5679 u107 107) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3430,Z7084,Z3430,Z3430⟩⟩,⟨⟨Z497,(R Z4746 u14 14),Z497,Z497⟩,⟨Z1384,(R (R Z5185 u84 84) u124 124),Z1384,Z1384⟩,⟨Z2339,Z5775,Z2339,Z2339⟩,⟨Z3691,Z7277,Z3691,Z3691⟩⟩,⟨⟨Z632,(R Z4867 u127 127),Z632,Z632⟩,⟨Z1732,(R (R Z5291 u22 22) u127 127),Z1732,Z1732⟩,⟨Z2658,(R (R (R Z5872 u120 120) u124 124) u127 127),Z2658,Z2658⟩,⟨Z3885,(R Z7562 u52 52),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z166,Z4355,(R Z7792 u52 52),Z166⟩,⟨Z921,(R Z4998 u14 14),Z921,Z921⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z5548 u29 29) u120 120),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z6899 u52 52),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4603 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R (R Z5105 u29 29) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z5704 u127 127),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3506,(R (R Z7134 u28 28) u47 47),Z3506,Z3506⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4770 u22 22) u29 29),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5224 u22 22) u29 29),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R (R Z5795 u107 107) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,Z7416,Z3756,Z3756⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4891 u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1803,(R Z5420 u29 29),Z1803,Z1803⟩,⟨Z2738,Z6760,Z2738,Z2738⟩,⟨(R Z4038 u120 120),(R Z7607 u98 98),(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4046 u127 127),(R Z7627 u47 47),(R u1 Z6 1)⟩,⟨(R u7 Z707 7),(R Z4897 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1817 u107 107),(R (R Z5429 u29 29) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2758,Z6786,Z2758,Z2758⟩⟩,⟨⟨(R Z190 u84 84),(R Z4374 u29 29),(R (R Z7800 u47 47) u98 98),(R Z190 u84 84)⟩,⟨Z938,(R Z5004 u14 14),Z938,Z938⟩,⟨(R u7 Z1981 7),(R (R Z5555 u29 29) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6931,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4614 u107 107) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R (R Z5111 u29 29) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,Z5712,Z2198,Z2198⟩,⟨Z3522,(R Z7147 u98 98),Z3522,Z3522⟩⟩,⟨⟨Z550,(R Z4776 u22 22),Z550,Z550⟩,⟨Z1571,(R (R Z5230 u22 22) u29 29),Z1571,Z1571⟩,⟨(R u57 Z2521 57),(R (R Z5806 u107 107) u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3762,Z7437,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4114 u14 14) u124 124),Z7701,(R u65 Z26 65)⟩,⟨Z754,(R (R Z4916 u14 14) u84 84),Z754,Z754⟩,⟨Z1852,(R Z5470 u120 120),Z1852,Z1852⟩,⟨Z2839,(R Z6831 u98 98),Z2839,Z2839⟩⟩,⟨⟨Z284,(R Z4403 u29 29),(R Z7827 u47 47),Z284⟩,⟨Z982,(R (R Z5025 u14 14) u107 107),Z982,Z982⟩,⟨Z2030,(R (R Z5578 u29 29) u120 120),Z2030,Z2030⟩,⟨Z3352,(R (R Z6999 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R Z4683 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5144 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u48 Z2253 48),Z5739,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3610,(R Z7194 u98 98),Z3610,Z3610⟩⟩,⟨⟨Z578,(R Z4818 u29 29),Z578,Z578⟩,⟨(R u96 Z1640 96),(R (R Z5259 u22 22) u107 107),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5829 u120 120),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3821,Z7469,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4199 u22 22) u29 29),(R Z7740 u28 28),(R u1 Z42 1)⟩,⟨(R u1 Z819 1),(R (R (R Z4935 u14 14) u22 22) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1894,(R Z5505 u127 127),Z1894,Z1894⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6861 u52 52) u98 98),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4492,(R (R Z7849 u47 47) u52 52),(R u7 Z314 7)⟩,⟨Z1064,(R (R Z5048 u14 14) u120 120),Z1064,Z1064⟩,⟨(R (R Z2080 u112 112) u120 120),Z5666,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3390,(R Z7050 u47 47),Z3390,Z3390⟩⟩,⟨⟨Z477,(R (R Z4723 u120 120) u124 124),Z477,Z477⟩,⟨(R Z1365 u28 28),(R Z5168 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5756 u107 107),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3658,(R Z7253 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z594,Z4851,Z594,Z594⟩,⟨(R u65 Z1703 65),(R (R Z5277 u22 22) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,(R (R Z5860 u120 120) u124 124),Z2644,Z2644⟩,⟨Z3862,Z7518,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4251 u22 22) u127 127),(R (R Z7761 u28 28) u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u26 Z873 26),(R (R Z4973 u14 14) u29 29),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1923,(R Z5536 u29 29),Z1923,Z1923⟩,⟨(R u57 Z3019 57),Z6888,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4558,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R (R Z5067 u22 22) u84 84),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z5693,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,Z7103,Z3446,Z3446⟩⟩,⟨⟨Z509,(R (R Z4751 u22 22) u84 84),Z509,Z509⟩,⟨Z1390,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1390,Z1390⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z5780 u120 120),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3712,(R Z7288 u52 52),Z3712,Z3712⟩⟩,⟨⟨Z644,(R (R Z4873 u107 107) u120 120),Z644,Z644⟩,⟨Z1773,(R Z5303 u22 22),Z1773,Z1773⟩,⟨Z2664,Z6735,Z2664,Z2664⟩,⟨(R Z3939 u107 107),Z7584,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4074 u14 14),(R Z7631 u47 47),(R u1 Z13 1)⟩,⟨(R u7 Z719 7),(R (R Z4901 u120 120) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,Z5449,Z1822,Z1822⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6791 u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4380 u29 29),(R Z7808 u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R (R Z5009 u14 14) u120 120),Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z5560 u29 29),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,Z6945,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z367 71),Z4630,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R Z5127 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2212 u47 47),(R Z5716 u127 127),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3546,(R Z7155 u47 47),Z3546,Z3546⟩⟩,⟨⟨Z557,(R (R Z4782 u22 22) u124 124),Z557,Z557⟩,⟨(R Z1578 u32 32),(R (R (R Z5234 u22 22) u29 29) u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2541 121),(R (R Z5810 u107 107) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3778,(R (R Z7450 u28 28) u47 47),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4119 u14 14) u127 127),(R (R Z7709 u47 47) u98 98),(R u65 Z30 65)⟩,⟨(R (R Z779 u14 14) u32 32),(R (R (R Z4920 u14 14) u84 84) u127 127),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1862,(R Z5476 u107 107),Z1862,Z1862⟩,⟨Z2863,(R (R Z6840 u28 28) u98 98),Z2863,Z2863⟩⟩,⟨⟨Z288,(R (R Z4411 u29 29) u120 120),(R Z7831 u47 47),Z288⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5030 u14 14),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2042,(R (R Z5582 u29 29) u124 124),Z2042,Z2042⟩,⟨Z3359,Z7018,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z430 65),(R Z4699 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z5148 u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2257,Z5743,Z2257,Z2257⟩,⟨Z3632,(R Z7200 u52 52),Z3632,Z3632⟩⟩,⟨⟨Z582,(R (R Z4823 u29 29) u120 120),Z582,Z582⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5264 u22 22),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z5833 u124 124),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3827,(R Z7480 u47 47),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4213 u22 22),(R (R Z7744 u28 28) u98 98),(R u65 Z62 65)⟩,⟨(R u65 Z840 65),(R (R Z4957 u14 14) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1900,(R Z5521 u29 29),Z1900,Z1900⟩,⟨(R u57 Z2945 57),Z6874,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4508 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1073,(R (R Z5052 u14 14) u124 124),Z1073,Z1073⟩,⟨(R u57 Z2086 57),(R Z5670 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3417,Z7075,Z3417,Z3417⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4731 u124 124) u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1373,(R Z5178 u84 84),Z1373,Z1373⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z5760 u107 107) u127 127),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3670,(R Z7262 u47 47),Z3670,Z3670⟩⟩,⟨⟨Z598,(R Z4856 u120 120),Z598,Z598⟩,⟨Z1718,(R (R (R Z5283 u22 22) u107 107) u124 124),Z1718,Z1718⟩,⟨Z2648,(R Z5864 u124 124),Z2648,Z2648⟩,⟨Z3868,(R Z7526 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z141,Z4330,(R Z7765 u28 28),Z141⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4977 u14 14) u29 29) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5540 u29 29) u124 124),Z1931,Z1931⟩,⟨(R u57 Z3029 57),Z6892,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4578 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5071 u22 22) u84 84) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,(R Z5697 u127 127),Z2145,Z2145⟩,⟨Z3471,Z7119,Z3471,Z3471⟩⟩,⟨⟨Z518,(R Z4760 u84 84),Z518,Z518⟩,⟨(R u96 Z1426 96),(R Z5212 u22 22),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z5784 u124 124),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3719,(R Z7322 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z650,Z4878,Z650,Z650⟩,⟨Z1788,(R (R Z5307 u22 22) u120 120),Z1788,Z1788⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6744,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,⟨(R Z3978 u84 84),(R Z7590 u28 28),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4086 u14 14) u107 107),Z7672,(R u1 Z17 1)⟩,⟨(R u71 Z739 71),(R (R Z4906 u14 14) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1829,(R Z5453 u127 127),Z1829,Z1829⟩,⟨Z2825,(R Z6804 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4386 u29 29) u107 107),(R (R Z7812 u47 47) u98 98),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),(R Z5016 u14 14),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z5564 u29 29) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3323,Z6985,Z3323,Z3323⟩⟩,⟨⟨Z386,(R Z4642 u124 124),Z386,Z386⟩,⟨(R Z1205 u22 22),(R Z5134 u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2244,(R (R Z5723 u107 107) u124 124),Z2244,Z2244⟩,⟨Z3568,Z7166,Z3568,Z3568⟩⟩,⟨⟨(R Z569 u28 28),Z4808,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u96 Z1584 96),(R Z5250 u22 22),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2548 121),(R (R (R Z5814 u107 107) u120 120) u124 124),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,Z7454,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4143 u84 84),Z7717,(R u65 Z34 65)⟩,⟨Z795,(R (R Z4926 u14 14) u22 22),Z795,Z795⟩,⟨(R Z1866 u98 98),(R Z5487 u127 127),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2874 u120 120),(R (R Z6845 u28 28) u47 47),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z292,(R (R Z4416 u29 29) u124 124),(R Z7841 u47 47),Z292⟩,⟨(R Z1049 u29 29),(R (R Z5034 u14 14) u124 124),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u48 Z2048 48),(R (R (R Z5586 u29 29) u124 124) u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3376,Z7030,Z3376,Z3376⟩⟩,⟨⟨(R u26 Z443 26),(R Z4707 u127 127),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5155 u84 84) u124 124),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u48 Z2261 48),(R Z5747 u120 120),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3639,(R Z7224 u47 47),Z3639,Z3639⟩⟩,⟨⟨Z586,Z4839,Z586,Z586⟩,⟨Z1659,(R (R Z5268 u22 22) u107 107),Z1659,Z1659⟩,⟨Z2625,(R (R Z5837 u124 124) u127 127),Z2625,Z2625⟩,⟨Z3833,Z7485,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4231 u22 22),(R Z7750 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),(R (R Z4963 u14 14) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1908,(R Z5526 u29 29),Z1908,Z1908⟩,⟨(R u121 Z2955 121),(R Z6879 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4531,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R (R (R Z5056 u14 14) u124 124) u127 127),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z5676 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,(R Z7080 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R Z491 u90 90),(R Z4739 u14 14),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1378,(R (R Z5182 u84 84) u127 127),Z1378,Z1378⟩,⟨Z2332,(R Z5765 u120 120),Z2332,Z2332⟩,⟨Z3675,Z7273,Z3675,Z3675⟩⟩,⟨⟨Z628,Z4862,Z628,Z628⟩,⟨Z1726,(R Z5288 u22 22),Z1726,Z1726⟩,⟨Z2655,(R (R Z5869 u120 120) u124 124),Z2655,Z2655⟩,⟨Z3882,(R Z7530 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z162,Z4347,Z7778,Z162⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4994 u14 14),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5545 u29 29),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z6896,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4586 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R Z5101 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5701 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3501,(R (R Z7129 u28 28) u98 98),Z3501,Z3501⟩⟩,⟨⟨Z540,(R (R Z4765 u84 84) u120 120),Z540,Z540⟩,⟨Z1487,(R (R Z5220 u22 22) u124 124),Z1487,Z1487⟩,⟨(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R (R Z5788 u124 124) u127 127),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64)⟩,⟨Z3737,Z7404,Z3737,Z3737⟩⟩,⟨⟨Z683,(R Z4882 u127 127),Z683,Z683⟩,⟨Z1792,(R (R (R Z5311 u22 22) u120 120) u127 127),Z1792,Z1792⟩,⟨Z2719,(R Z6754 u28 28),Z2719,Z2719⟩,⟨Z4018,(R (R Z7594 u28 28) u47 47),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4105 u14 14),(R (R Z7695 u28 28) u52 52),(R u65 Z21 65)⟩,⟨(R u71 Z746 71),(R (R Z4911 u14 14) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1839 u52 52),(R Z5462 u124 124),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2833,Z6814,Z2833,Z2833⟩⟩,⟨⟨Z247,(R Z4391 u29 29),(R (R Z7817 u52 52) u98 98),Z247⟩,⟨Z969,(R (R Z5020 u14 14) u127 127),Z969,Z969⟩,⟨(R u71 Z2019 71),(R (R Z5574 u29 29) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3337,(R Z6995 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),(R Z4647 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1222 96),(R Z5138 u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u48 Z2248 48),Z5728,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3574,(R (R Z7170 u47 47) u52 52),Z3574,Z3574⟩⟩,⟨⟨Z574,(R Z4814 u29 29),Z574,Z574⟩,⟨(R Z1605 u127 127),(R (R Z5255 u22 22) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2560,Z5824,Z2560,Z2560⟩,⟨Z3801,(R Z7464 u98 98),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4177 u84 84) u120 120),(R (R Z7730 u47 47) u52 52),(R u1 Z38 1)⟩,⟨(R Z806 u112 112),(R (R Z4931 u14 14) u22 22),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1871,(R Z5501 u124 124),Z1871,Z1871⟩,⟨Z2888,(R Z6856 u98 98),Z2888,Z2888⟩⟩,⟨⟨Z296,Z4473,Z7845,Z296⟩,⟨Z1056,(R (R Z5044 u14 14) u120 120),Z1056,Z1056⟩,⟨Z2069,(R Z5660 u120 120),Z2069,Z2069⟩,⟨Z3384,(R Z7036 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z462 u14 14),(R Z4715 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1341,(R (R (R Z5162 u84 84) u107 107) u120 120),Z1341,Z1341⟩,⟨(R (R Z2290 u107 107) u112 112),(R (R Z5751 u120 120) u127 127),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3645,Z7244,Z3645,Z3645⟩⟩,⟨⟨Z590,(R Z4847 u124 124),Z590,Z590⟩,⟨(R u1 Z1675 1),(R Z5273 u22 22),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2635 u52 52),(R Z5856 u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3858,Z7497,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4239 u22 22),(R (R Z7756 u28 28) u47 47),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z4968 u14 14) u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R (R Z5531 u29 29) u127 127),Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z6884,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4543 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5062 u22 22) u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2102 57),Z5683,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3437,Z7088,Z3437,Z3437⟩⟩,⟨⟨Z499,(R Z4747 u14 14),Z499,Z499⟩,⟨Z1386,(R (R Z5186 u84 84) u127 127),Z1386,Z1386⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5776 u120 120),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3696,Z7282,Z3696,Z3696⟩⟩,⟨⟨Z635,(R Z4868 u107 107),Z635,Z635⟩,⟨Z1734,(R Z5299 u22 22),Z1734,Z1734⟩,⟨Z2660,Z6713,Z2660,Z2660⟩,⟨Z3895,(R (R Z7564 u47 47) u52 52),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z182,(R Z4362 u124 124),Z7793,Z182⟩,⟨Z922,(R (R Z4999 u14 14) u120 120),Z922,Z922⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5549 u29 29) u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6900,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4604 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5106 u29 29) u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5705 u120 120) u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3512,(R (R Z7135 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨(R Z545 u107 107),(R Z4772 u22 22),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5225 u22 22) u29 29),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z5802 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3758,(R Z7420 u47 47),Z3758,Z3758⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4892 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1813 u107 107),(R Z5421 u29 29),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6761 u47 47),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4039 u120 120),Z7613,(R Z4039 u120 120),(R Z4039 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4062 u14 14),(R Z7628 u52 52),(R u1 Z7 1)⟩,⟨(R u7 Z710 7),(R Z4898 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,Z5444,Z1818,Z1818⟩,⟨Z2761,Z6788,Z2761,Z2761⟩⟩,⟨⟨(R Z191 u84 84),(R Z4376 u29 29),(R (R Z7801 u52 52) u98 98),(R Z191 u84 84)⟩,⟨Z940,(R Z5006 u14 14),Z940,Z940⟩,⟨(R u7 Z1984 7),(R (R (R Z5556 u29 29) u107 107) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6935,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4615 u107 107) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5112 u29 29) u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,Z5713,Z2204,Z2204⟩,⟨Z3524,(R Z7148 u98 98),Z3524,Z3524⟩⟩,⟨⟨Z551,(R Z4778 u22 22),Z551,Z551⟩,⟨Z1572,(R (R Z5231 u22 22) u29 29),Z1572,Z1572⟩,⟨(R u57 Z2522 57),(R Z5807 u107 107),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3763,Z7440,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4115 u14 14) u124 124),(R Z7702 u47 47),(R u65 Z27 65)⟩,⟨Z758,(R (R Z4917 u14 14) u84 84),Z758,Z758⟩,⟨Z1853,(R Z5471 u124 124),Z1853,Z1853⟩,⟨Z2842,Z6834,Z2842,Z2842⟩⟩,⟨⟨Z285,(R Z4407 u29 29),(R Z7828 u52 52),Z285⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5026 u14 14) u107 107) u120 120),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u48 Z2035 48),(R (R Z5579 u29 29) u124 124),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3353,(R Z7012 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R Z4688 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R (R Z5145 u84 84) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u48 Z2254 48),(R Z5740 u120 120),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3611,Z7195,Z3611,Z3611⟩⟩,⟨⟨Z579,(R Z4820 u29 29),Z579,Z579⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5260 u22 22),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2590,(R Z5830 u124 124),Z2590,Z2590⟩,⟨Z3823,(R Z7471 u47 47),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4200 u22 22) u29 29),(R (R Z7741 u28 28) u98 98),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4936 u14 14) u22 22) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R (R Z5506 u120 120) u124 124),Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z6864,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4494,(R Z7850 u47 47),(R u7 Z315 7)⟩,⟨Z1067,(R (R Z5049 u14 14) u124 124),Z1067,Z1067⟩,⟨(R (R Z2081 u112 112) u120 120),Z5667,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3412,(R Z7051 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z479,(R (R Z4724 u120 120) u124 124),Z479,Z479⟩,⟨Z1369,(R (R Z5169 u84 84) u120 120),Z1369,Z1369⟩,⟨Z2295,(R Z5757 u107 107),Z2295,Z2295⟩,⟨Z3661,(R (R Z7254 u28 28) u47 47),Z3661,Z3661⟩⟩,⟨⟨Z595,Z4853,Z595,Z595⟩,⟨(R u65 Z1704 65),(R (R Z5279 u22 22) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,(R (R Z5861 u120 120) u127 127),Z2645,Z2645⟩,⟨Z3863,(R Z7520 u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4314 u29 29),(R Z7762 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u26 Z879 26),(R (R Z4974 u14 14) u29 29),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1924,(R Z5537 u29 29),Z1924,Z1924⟩,⟨(R u57 Z3020 57),Z6889,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4566,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R (R Z5068 u22 22) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z5694,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3447,(R Z7104 u47 47),Z3447,Z3447⟩⟩,⟨⟨Z512,(R (R Z4754 u29 29) u84 84),Z512,Z512⟩,⟨Z1391,(R (R (R Z5192 u84 84) u124 124) u127 127),Z1391,Z1391⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z5781 u124 124),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3713,Z7289,Z3713,Z3713⟩⟩,⟨⟨Z646,(R (R Z4874 u107 107) u124 124),Z646,Z646⟩,⟨Z1779,(R (R Z5304 u22 22) u120 120),Z1779,Z1779⟩,⟨Z2665,Z6737,Z2665,Z2665⟩,⟨Z3955,(R Z7586 u52 52),Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4075 u14 14),Z7636,(R u1 Z14 1)⟩,⟨(R u7 Z722 7),(R (R Z4902 u120 120) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1823,Z5450,Z1823,Z1823⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6796 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4381 u29 29),(R (R Z7809 u47 47) u98 98),(R u7 (R u1 Z205 1) 7)⟩,⟨Z954,(R (R Z5010 u14 14) u124 124),Z954,Z954⟩,⟨(R u7 Z1996 7),(R Z5561 u29 29),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,(R Z6961 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z368 71),Z4631,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R Z5128 u84 84),Z1182,Z1182⟩,⟨(R Z2214 u47 47),(R Z5719 u107 107),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3547,Z7157,Z3547,Z3547⟩⟩,⟨⟨Z559,(R (R Z4783 u22 22) u127 127),Z559,Z559⟩,⟨(R u96 Z1580 96),(R Z5247 u22 22),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2542 121),(R (R Z5811 u107 107) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3780,(R (R Z7451 u28 28) u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4120 u14 14) u127 127),Z7713,(R u65 Z31 65)⟩,⟨Z785,(R (R Z4922 u14 14) u22 22),Z785,Z785⟩,⟨Z1863,(R (R Z5479 u107 107) u124 124),Z1863,Z1863⟩,⟨Z2864,(R Z6841 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z289,(R (R Z4412 u29 29) u120 120),(R Z7832 u52 52),Z289⟩,⟨Z1023,(R Z5031 u14 14),Z1023,Z1023⟩,⟨(R u48 Z2044 48),(R (R Z5583 u29 29) u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3372,Z7021,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R Z4702 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5151 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,(R Z5744 u120 120),Z2258,Z2258⟩,⟨Z3633,(R Z7205 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z583,(R (R Z4824 u29 29) u124 124),Z583,Z583⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5265 u22 22) u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z5834 u127 127),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3828,Z7482,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4215 u22 22),(R (R (R Z7745 u28 28) u47 47) u98 98),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),(R Z4958 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,(R Z5522 u29 29),Z1902,Z1902⟩,⟨(R u57 Z2946 57),(R Z6875 u47 47),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4510 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1074,(R (R Z5053 u14 14) u127 127),Z1074,Z1074⟩,⟨(R u57 Z2089 57),(R Z5671 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3420,Z7077,Z3420,Z3420⟩⟩,⟨⟨Z488,(R (R Z4732 u124 124) u127 127),Z488,Z488⟩,⟨Z1375,(R Z5179 u84 84),Z1375,Z1375⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z5762,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3671,Z7264,Z3671,Z3671⟩⟩,⟨⟨Z599,(R Z4857 u124 124),Z599,Z599⟩,⟨Z1720,(R (R (R Z5284 u22 22) u107 107) u127 127),Z1720,Z1720⟩,⟨Z2649,(R (R Z5866 u120 120) u124 124),Z2649,Z2649⟩,⟨Z3875,(R Z7527 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z155,(R Z4334 u107 107),(R (R (R Z7766 u28 28) u47 47) u52 52),Z155⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4978 u14 14) u29 29) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,(R (R Z5541 u29 29) u127 127),Z1937,Z1937⟩,⟨(R u57 Z3030 57),(R Z6893 u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4580 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5072 u22 22) u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z5698,Z2151,Z2151⟩,⟨Z3472,(R Z7120 u98 98),Z3472,Z3472⟩⟩,⟨⟨Z519,(R Z4762 u84 84),Z519,Z519⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z5214 u22 22),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5785 u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3722,(R (R Z7359 u28 28) u47 47),Z3722,Z3722⟩⟩,⟨⟨Z651,Z4879,Z651,Z651⟩,⟨Z1789,(R (R Z5308 u22 22) u124 124),Z1789,Z1789⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6746 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R Z3994 u29 29),(R Z7591 u28 28),(R Z3994 u29 29),(R Z3994 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4092 u14 14),(R Z7686 u47 47),(R u1 Z18 1)⟩,⟨(R u71 Z740 71),(R (R (R Z4907 u14 14) u29 29) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1831,Z5454,Z1831,Z1831⟩,⟨Z2826,(R Z6808 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4387 u29 29) u107 107),(R (R Z7813 u52 52) u98 98),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),(R Z5017 u14 14),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),(R (R Z5565 u29 29) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3326,Z6988,Z3326,Z3326⟩⟩,⟨⟨Z387,(R Z4643 u124 124),Z387,Z387⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5135 u84 84) u120 120),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2245,(R (R Z5724 u107 107) u127 127),Z2245,Z2245⟩,⟨Z3569,(R Z7167 u47 47),Z3569,Z3569⟩⟩,⟨⟨(R Z570 u28 28),Z4809,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u96 Z1585 96),(R Z5252 u22 22),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2550 121),(R (R (R Z5815 u107 107) u120 120) u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3786,Z7456,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z35,(R Z4150 u84 84),(R Z7727 u47 47),Z35⟩,⟨(R u96 Z796 96),(R (R Z4927 u14 14) u22 22),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R Z1867 u98 98),(R Z5496 u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z6846 u28 28) u52 52),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z293,(R (R Z4418 u29 29) u127 127),(R Z7842 u52 52),Z293⟩,⟨Z1051,(R (R Z5035 u14 14) u127 127),Z1051,Z1051⟩,⟨(R u48 Z2050 48),Z5653,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3378,(R Z7031 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u26 Z450 26),(R Z4709 u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R Z5156 u84 84) u127 127),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2262,(R Z5748 u124 124),Z2262,Z2262⟩,⟨Z3641,Z7239,Z3641,Z3641⟩⟩,⟨⟨Z587,(R Z4840 u107 107),Z587,Z587⟩,⟨(R u1 Z1663 1),(R Z5269 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2630,Z5853,Z2630,Z2630⟩,⟨Z3835,(R (R Z7486 u47 47) u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4235 u22 22),(R (R Z7751 u28 28) u47 47),(R u65 Z69 65)⟩,⟨(R u65 Z851 65),(R (R Z4964 u14 14) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1909,(R Z5528 u29 29),Z1909,Z1909⟩,⟨(R u121 Z2956 121),Z6880,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4535,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R (R Z5058 u22 22) u84 84),Z1108,Z1108⟩,⟨(R u57 Z2097 57),(R (R Z5677 u107 107) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3427,Z7081,Z3427,Z3427⟩⟩,⟨⟨(R Z492 u90 90),(R Z4741 u14 14),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1379,(R Z5183 u84 84),Z1379,Z1379⟩,⟨Z2334,(R Z5766 u124 124),Z2334,Z2334⟩,⟨Z3689,Z7274,Z3689,Z3689⟩⟩,⟨⟨Z629,Z4864,Z629,Z629⟩,⟨Z1729,(R (R Z5289 u22 22) u120 120),Z1729,Z1729⟩,⟨Z2656,(R (R Z5870 u120 120) u127 127),Z2656,Z2656⟩,⟨Z3883,(R Z7558 u47 47),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z163,Z4350,Z7790,Z163⟩,⟨Z917,(R Z4996 u14 14),Z917,Z917⟩,⟨Z1954,(R Z5546 u29 29),Z1954,Z1954⟩,⟨(R u57 Z3034 57),Z6897,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4587 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R (R Z5103 u29 29) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5702 u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3503,(R Z7132 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4766 u84 84) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1490,(R (R Z5221 u22 22) u127 127),Z1490,Z1490⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z5790 u107 107),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3738,(R Z7408 u47 47),Z3738,Z3738⟩⟩,⟨⟨Z689,Z4889,Z689,Z689⟩,⟨Z1794,(R (R (R Z5312 u22 22) u124 124) u127 127),Z1794,Z1794⟩,⟨Z2731,(R Z6756 u98 98),Z2731,Z2731⟩,⟨Z4030,(R (R Z7595 u28 28) u52 52),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u14 14),(R Z7696 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1849,(R Z5463 u127 127),Z1849,Z1849⟩,⟨Z2834,(R Z6815 u47 47),Z2834,Z2834⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4392 u29 29),Z7823,(R (R Z268 u14 14) u22 22)⟩,⟨Z971,(R (R Z5021 u14 14) u107 107),Z971,Z971⟩,⟨(R u71 Z2021 71),(R (R Z5575 u29 29) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3339,(R Z6996 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z415 65),Z4675,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5140 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u48 Z2249 48),(R Z5729 u120 120),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3575,(R Z7171 u47 47),Z3575,Z3575⟩⟩,⟨⟨Z575,(R Z4815 u29 29),Z575,Z575⟩,⟨(R u96 Z1637 96),(R (R Z5256 u22 22) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2570,(R Z5825 u120 120),Z2570,Z2570⟩,⟨Z3803,(R (R Z7465 u47 47) u98 98),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4180 u84 84) u120 120),(R Z7731 u47 47),(R u1 Z39 1)⟩,⟨Z811,(R (R Z4932 u14 14) u22 22),Z811,Z811⟩,⟨Z1873,(R Z5502 u127 127),Z1873,Z1873⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6858 u98 98),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z298,(R Z4478 u107 107),(R (R Z7846 u47 47) u52 52),Z298⟩,⟨Z1058,(R (R Z5045 u14 14) u124 124),Z1058,Z1058⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5661 u124 124),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3385,Z7038,Z3385,Z3385⟩⟩,⟨⟨Z467,(R Z4716 u124 124),Z467,Z467⟩,⟨Z1358,(R (R (R Z5163 u84 84) u107 107) u124 124),Z1358,Z1358⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R Z5752 u124 124) u127 127),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3647,(R Z7245 u47 47),Z3647,Z3647⟩⟩,⟨⟨Z591,(R Z4848 u127 127),Z591,Z591⟩,⟨(R u65 Z1698 65),(R (R Z5274 u22 22) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2640,(R Z5857 u120 120),Z2640,Z2640⟩,⟨Z3859,(R Z7499 u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4243 u22 22) u120 120),(R (R Z7757 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,(R (R Z4969 u14 14) u29 29),Z859,Z859⟩,⟨Z1920,(R Z5532 u29 29),Z1920,Z1920⟩,⟨(R u121 Z2963 121),Z6885,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4547 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5063 u22 22) u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),(R Z5684 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3441,Z7090,Z3441,Z3441⟩⟩,⟨⟨Z500,(R (R Z4748 u14 14) u120 120),Z500,Z500⟩,⟨Z1387,(R (R Z5187 u84 84) u120 120),Z1387,Z1387⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5777 u124 124),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3707,(R Z7284 u47 47),Z3707,Z3707⟩⟩,⟨⟨Z637,(R Z4870 u107 107),Z637,Z637⟩,⟨Z1735,(R (R Z5300 u22 22) u120 120),Z1735,Z1735⟩,⟨Z2661,Z6731,Z2661,Z2661⟩,⟨(R Z3898 u14 14),(R Z7566 u52 52),(R Z3898 u14 14),(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨Z185,(R Z4363 u124 124),(R Z7795 u47 47),Z185⟩,⟨Z924,(R (R Z5000 u14 14) u124 124),Z924,Z924⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R Z5550 u29 29) u127 127),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6902,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4606 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R (R Z5107 u29 29) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R Z5706 u120 120) u127 127),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3517,Z7141,Z3517,Z3517⟩⟩,⟨⟨Z546,(R Z4773 u22 22),Z546,Z546⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5226 u22 22) u29 29) u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2515 57),(R Z5803 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3759,Z7427,Z3759,Z3759⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4893 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1814,(R Z5426 u29 29),Z1814,Z1814⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6762 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4040 u120 120),(R Z7615 u47 47),(R Z4040 u120 120),(R Z4040 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40860 ok40860)
