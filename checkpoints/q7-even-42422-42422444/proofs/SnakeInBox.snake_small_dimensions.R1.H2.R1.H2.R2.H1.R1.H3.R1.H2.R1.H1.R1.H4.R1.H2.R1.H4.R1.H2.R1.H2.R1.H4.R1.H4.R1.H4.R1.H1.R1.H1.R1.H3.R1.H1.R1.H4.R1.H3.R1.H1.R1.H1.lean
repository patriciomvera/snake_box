import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s29655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 125354526933016) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027619828400288) (lf 136355548954736) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15772475619) (lf 936823495189987336) (lf 15772475619) (lf 15772475619))) (node (node (lf 1138699) (lf 1026906483658555403) (lf 1138699) (lf 1138699)) (node (lf 11879637129) (lf 7822338316140471222316) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852101) (lf 134703730999316) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177933) (lf 104465953177620) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715085) (lf 918844284206678088) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 15704965174) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 134701583630378) (lf 7449731143) (lf 7449731143)) (node (lf 3080313) (lf 828759099197227040) (lf 3080313) (lf 3080313))) (node (node (lf 120407194837147) (lf 15436144742) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 9150611991234194735176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967005383) (lf 6051207670890045292552) (lf 14967005383) (lf 14967005383)) (node (lf 3211559) (lf 1071961177267748926) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 8265006124671490523280) (lf 9150395794262824747036) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 46734412161093) (lf 1103466580228128776) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 828750301761896460) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112709673787525) (lf 128654403534855) (lf 112709673787525) (lf 112709673787525)) (node (lf 10994466657705893576714) (lf 131952938975276) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 1103475377529241626) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796814) (lf 828750302432985110) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14161240211) (lf 128656551796812) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 15705260218) (lf 12953460911) (lf 12953460911)) (node (lf 62127843434569) (lf 16443179096) (lf 62127843434569) (lf 62127843434569)) (node (lf 1157561459784024256) (lf 882806693040783396) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 18143888187405) (lf 8855139800492854706200) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 9150593979034708475980) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 693629115311538184) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309873) (lf 7305793463174249873470) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 100064618266635) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275589) (lf 8412670146501176623132) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571875973) (lf 9395404812) (lf 125907571875973) (lf 125907571875973)) (node (lf 16711999689) (lf 1071957875780075532) (lf 16711999689) (lf 16711999689))) (node (node (lf 253963) (lf 1026919677798285323) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 7822338320538517733428) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058123378647646346) (lf 1103489671583268896) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 141303419363505) (lf 101165136805910) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10256632915856606773254) (lf 14227767303) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170915) (lf 981901279884902464) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579145) (lf 1103512763743715396) (lf 132505178579145) (lf 132505178579145)) (node (lf 3178765) (lf 7674728331454972461094) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 8855247886883911794712) (lf 6375612447) (lf 6375612447)) (node (lf 1432179319744348190) (lf 1053967671358160980) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 192420910841886) (lf 7674593206973476683784) (lf 192420910841886) (lf 192420910841886)) (node (lf 3195205) (lf 999913472794493008) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 1026904286984699928) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 136349911810076) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736546106405347334) (lf 111060070252556) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130307900334283) (lf 882790193923571732) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1433759) (lf 116560715481099) (lf 1433759) (lf 1433759)) (node (lf 1062944631225090188) (lf 125356405981236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 1103496268921569316) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 7305658335394219212826) (lf 1859795) (lf 1859795))) (node (node (lf 48929945329673) (lf 128657893621771) (lf 48929945329673) (lf 48929945329673)) (node (lf 134152768102564) (lf 8265060189303468556360) (lf 134152768102564) (lf 134152768102564)) (node (lf 14295916691) (lf 5903588682303826657288) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 891813893100847152) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 9150485864056349065240) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 1917146) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457250336) (lf 101164197281800) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178833)))) (node (node (node (node (lf 548869) (lf 3424613) (lf 548869) (lf 548869)) (node (lf 106113677893777) (lf 7084324429206577840156) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 16442900502) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 765688905285664780) (lf 15772442787) (lf 15772442787))) (node (node (lf 614411) (lf 10470088732) (lf 614411) (lf 614411)) (node (lf 12416589989) (lf 8412670155297269645356) (lf 12416589989) (lf 12416589989)) (node (lf 12101460473106039095364) (lf 134705073340436) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906480301) (lf 114361557975060) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 1026930675263766600) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 954873084648259656) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 1103492971191943216) (lf 14966989007) (lf 14966989007)) (node (lf 17249018041) (lf 936849888300892192) (lf 17249018041) (lf 17249018041))) (node (node (lf 120407194820755) (lf 1916939) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639157) (lf 131954818023496) (lf 12416639157) (lf 12416639157)) (node (lf 135254830104774) (lf 7305586267904576503816) (lf 135254830104774) (lf 135254830104774)) (node (lf 3326247) (lf 107764488273988) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 12483526684) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 1103475376321282056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911075) (lf 828755799320117260) (lf 16040911075) (lf 16040911075))) (node (node (lf 95118293049477) (lf 1116987274916986924) (lf 95118293049477) (lf 95118293049477)) (node (lf 102815948431523) (lf 954865387664212020) (lf 102815948431523) (lf 102815948431523)) (node (lf 113813212455107) (lf 1103489671180615706) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317645164718) (lf 828753600967917590) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46731190542357) (lf 119860995612756) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 15033909344) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395921) (lf 134706147819630) (lf 53331750395921) (lf 53331750395921)) (node (lf 3293443) (lf 1071957877390688292) (lf 3293443) (lf 3293443))) (node (node (lf 1279038238836817932) (lf 7084324427007554584600) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276715) (lf 15705145420) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792317210304249880) (lf 828750301493461000) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3506485) (lf 936853182003937342) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9463472261) (lf 702645106632753163) (lf 9463472261) (lf 9463472261)) (node (lf 12148056227) (lf 116558702215196) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182341) (lf 1103469879031496716) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175112393) (lf 7674737324360576057356) (lf 16175112393) (lf 16175112393))) (node (node (lf 81605370723245044590002182) (lf 1116991672963498036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 8412670159695316156468) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921869) (lf 1103496268653133856) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952529) (lf 7453376400973216923670) (lf 17248952529) (lf 17248952529))) (node (node (lf 12282175639) (lf 125358956118027) (lf 12282175639) (lf 12282175639)) (node (lf 12282388627) (lf 9150539929242110165056) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579089) (lf 13288276038) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162383) (lf 891803991590617126) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 954865385785163800) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372719) (lf 126458065109076) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321423) (lf 7674611221371986198536) (lf 15101321423) (lf 15101321423)) (lf 3260743))) (node (node (node (lf 1122313) (lf 10201653272) (lf 1122313) (lf 1122313)) (node (lf 30239724199971) (lf 98967589650476) (lf 30239724199971) (lf 30239724199971)) (node (lf 15503794375) (lf 1103503963892465676) (lf 15503794375) (lf 15503794375)) (node (lf 131407411765419) (lf 891800691847462932) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 15704997899) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 12483739702) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027697804) (lf 1103478676869480486) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2040053) (lf 828759098794573850) (lf 2040053) (lf 2040053))) (node (node (lf 101715094462601) (lf 15033491552) (lf 101715094462601) (lf 101715094462601)) (node (lf 170428463505430) (lf 8412670170690432434248) (lf 170428463505430) (lf 170428463505430)) (node (lf 14698569923) (lf 7453115184498247565320) (lf 14698569923) (lf 14698569923)) (node (lf 3391773) (lf 7305766433879904206896) (lf 3391773) (lf 3391773))) (node (node (lf 53328528777241) (lf 112160387203096) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744825) (lf 9150612004428334268512) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025113761) (lf 8191210127429340741640) (lf 123710025113761) (lf 123710025113761)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3457383) (lf 548883) (lf 548883)) (node (lf 123705863905425) (lf 1053936881274028060) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235326147) (lf 2007224) (lf 15235326147) (lf 15235326147)) (node (lf 23891583012) (lf 828744804203675660) (lf 23891583012) (lf 23891583012))) (node (node (lf 1663115) (lf 102266124468235) (lf 1663115) (lf 1663115)) (node (lf 1515685) (lf 1008926174841929772) (lf 1515685) (lf 1515685)) (node (lf 110514274869385) (lf 134702523662358) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143398363182) (lf 107758045659156) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14027202705) (lf 13422878792) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 119860459159628) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714443) (lf 134702926594110) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 882793493800976416) (lf 2007277) (lf 2007277))) (node (node (lf 8043492070650799079562) (lf 16644104312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416639129) (lf 1053958874728136780) (lf 12416639129) (lf 12416639129)) (node (lf 135254830006422) (lf 5903651732698609958920) (lf 135254830006422) (lf 135254830006422)) (node (lf 3391789) (lf 1071965575314260038) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 105563585773596) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 1103489669972656136) (lf 117111747289283) (lf 117111747289283)) (node (lf 15503777959) (lf 828759097855049740) (lf 15503777959) (lf 15503777959))) (node (node (lf 6346382602072256233604) (lf 900818890580885556) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167055019) (lf 7822284277342989189172) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 1103496268250480666) (lf 129206375243971) (lf 129206375243971)) (node (lf 202317723713616) (lf 828759098526138390) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 83417800140907063963435012) (lf 1026937272333533268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833297) (lf 1917114) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901283135817486237712) (lf 1103496270666399806) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3482023) (lf 936838888352776228) (lf 3482023) (lf 3482023))) (node (node (lf 10738704538) (lf 1053936881005592600) (lf 10738704538) (lf 10738704538)) (node (lf 104466155454634) (lf 128657491918932) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245066907) (lf 7674566185375712411656) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309887) (lf 936856480538820676) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 810731505138958360) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 1053965468576776220) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670170696942895236) (lf 1103478675124649996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876169) (lf 909804096448970764) (lf 1876169) (lf 1876169))) (node (node (lf 1433745) (lf 900819990092513334) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 116560312827956) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104460) (lf 1103473179177041956) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9445818464107209818288) (lf 936831191771381782) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 18143619768341) (lf 1785863) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 8412724209487914467392) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 1103512764146368586) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293455) (lf 891813892698193962) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 8412580072309605793816) (lf 10805829783) (lf 10805829783)) (node (lf 7084410014100092207262) (lf 136353669906516) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1008928926708908190) (lf 7305703361494888349704) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162443))) (node (node (node (lf 9740205143286557491204) (lf 102265050595339) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745419427) (lf 7822284272944942678060) (lf 11745419427) (lf 11745419427)) (node (lf 8486430125394151096454) (lf 10737680404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458493610) (lf 747687700647411732) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435957261) (lf 1523847) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 8265096208204882935862) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 1103489671985922086) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 936849887898239002) (lf 16712130791) (lf 16712130791))) (node (node (lf 101165338640520) (lf 128658162409572) (lf 101165338640520) (lf 101165338640520)) (node (lf 105015642841239) (lf 116561655005256) (lf 105015642841239) (lf 105015642841239)) (node (lf 186922882998340) (lf 693629111150739464) (lf 186922882998340) (lf 186922882998340)) (node (lf 3522845) (lf 7674737344151785357360) (lf 3522845) (lf 3522845))) (node (node (lf 87046200935750735069642768) (lf 8855392002071987912728) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288670369) (lf 15705309280) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709957996704) (lf 882780299661443080) (lf 123709957996704) (lf 123709957996704)) (lf 3178841)))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 1138821) (lf 1138821)) (node (lf 8264866511433774596240) (lf 7822230220953321111580) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14161633475) (lf 2007128) (lf 14161633475) (lf 14161633475)) (node (lf 15369789637) (lf 7231817308207136849932) (lf 15369789637) (lf 15369789637))) (node (node (lf 81000833945388945089052676) (lf 954857684640038923) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515657) (lf 9150593961442522431532) (lf 1515657) (lf 1515657)) (node (lf 14027399365) (lf 134700241453078) (lf 14027399365) (lf 14027399365)) (node (lf 132507192090831) (lf 114355115524116) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812111379) (lf 119860458258443) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 1008922877246570580) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8781650092566125297862) (lf 134703731900490) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17249018049) (lf 7305676355290286866468) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 7822122132363240767512) (lf 1286173) (lf 1286173)) (node (lf 106115288703129) (lf 128657491853388) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287332377) (lf 7010456377123196321800) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178801) (lf 114361558040656) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 109961632350236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 1103496267042521096) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023753) (lf 891813890684928012) (lf 15504023753) (lf 15504023753))) (node (node (lf 7527046286980775231620) (lf 954862082686615563) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913991695816810634) (lf 7822320306140008218676) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 1103473178908606496) (lf 129207314768067) (lf 129207314768067)) (node (lf 17248952559) (lf 882806692101259286) (lf 17248952559) (lf 17248952559))) (node (node (lf 84022336846697872777953286) (lf 128657088667732) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607889) (lf 1053952276852965440) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595533) (lf 114362363281476) (lf 132505178595533) (lf 132505178595533)) (node (lf 3227913) (lf 936849888703545382) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 7822230218754297856024) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1053965472334872660) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 738665111585325064) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440961) (lf 909835982286176326) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73735) (lf 954846692946640920) (lf 73735) (lf 73735)) (node (lf 12148056197) (lf 9150611967044938924060) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 1103489670241091596) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040009) (lf 101165136265236) (lf 2040009) (lf 2040009))) (node (node (lf 1695883) (lf 12214255623) (lf 1695883) (lf 1695883)) (node (lf 130304007577741) (lf 1053965470187388980) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 1103489671851704356) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 7231844337501482516506) (lf 2007219) (lf 2007219))) (node (node (lf 48930482233367) (lf 1026943869403299936) (lf 48930482233367) (lf 48930482233367)) (node (lf 169328347742228) (lf 15705047104) (lf 169328347742228) (lf 169328347742228)) (node (lf 8855446076609772716176) (lf 1103512764549021776) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3211543) (lf 7453376411968333201450) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 8265042148516679974936) (lf 12819095707) (lf 12819095707)) (node (lf 864796144030826654) (lf 15302606948) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332689952801) (lf 882806691161735176) (lf 53332689952801) (lf 53332689952801)) (lf 3391821))) (node (node (node (lf 10268844169) (lf 954848888546885643) (lf 10268844169) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 7822320301741961707564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1507348) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726117) (lf 91265370996756) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288604689) (lf 128655745875979) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 14631223350) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 134701315194918) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 7453376403172240179226) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404098780955983101962) (lf 15301640199) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135801968320663) (lf 8412724213885960978504) (lf 135801968320663) (lf 135801968320663)) (node (lf 134154714497220) (lf 101164196724744) (lf 134154714497220) (lf 134154714497220)) (node (lf 3277089) (lf 882809992917844030) (lf 3277089) (lf 3277089))) (node (node (lf 106113677910173) (lf 8412724187497681911832) (lf 106113677910173) (lf 106113677910173)) (node (lf 869299194036617376) (lf 131956697071716) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504023779) (lf 891787498916200456) (lf 15504023779) (lf 15504023779)) (lf 3277151))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 88521223381137) (lf 15704719384) (lf 88521223381137) (lf 88521223381137)) (node (lf 1597507) (lf 16442785800) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 999873890375893000) (lf 15504007363) (lf 15504007363))) (node (node (lf 106507) (lf 128653329661963) (lf 106507) (lf 106507)) (node (lf 1450151) (lf 112161729380396) (lf 1450151) (lf 1450151)) (node (lf 44535120437257) (lf 134704133701652) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177901) (lf 107764488110100) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 954873081225707592) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 131953610063926) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 134702523875376) (lf 7449862223) (lf 7449862223)) (node (lf 25233924184) (lf 882806692772347936) (lf 25233924184) (lf 25233924184))) (node (node (lf 102814874558611) (lf 131957099724811) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651826838) (lf 125357748158536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967005335) (lf 6124994647185017716744) (lf 14967005335) (lf 14967005335)) (node (lf 3227943) (lf 891820490707484740) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 98966515908636) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 1103469878763061256) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 7231844329804901122060) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 128654403534859) (lf 95118293082253) (lf 95118293082253)) (node (lf 1342097980609806346) (lf 136350985551916) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12175202411205714526218) (lf 93468823470106) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1080995317913796782) (lf 720658409657204758) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 945853788618670227) (lf 1117004866834595916) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16174686383) (lf 131956026589296) (lf 16174686383) (lf 16174686383)) (node (lf 53331750395977) (lf 1507416) (lf 53331750395977) (lf 53331750395977)) (node (lf 3187075) (lf 891813892295540772) (lf 3187075) (lf 3187075))) (node (node (lf 10477894764999764770828) (lf 9150287705672744402968) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 136902151184537) (lf 123158993305676) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332287234073) (lf 8191047997842755108872) (lf 53332287234073) (lf 53332287234073)) (node (lf 3391797) (lf 7453376422963449479230) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 123154362793995) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 1053958871506911260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377247941) (lf 1103464381473275916) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040039) (lf 7305793435686459179020) (lf 2040039) (lf 2040039))) (node (node (lf 385035) (lf 1080962875676033076) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 112162266251316) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 1103490771094913056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507191877809) (lf 1071957876451164182) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615582834835) (lf 14228185172) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 8265096213702441074752) (lf 12148170899) (lf 12148170899)) (node (lf 114912724066449) (lf 1103492972668338246) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195149) (lf 882796792335859750) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 9150395792063801491480) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405495) (lf 8855464092651374805076) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321435) (lf 747672310840082440) (lf 15101321435) (lf 15101321435)) (node (lf 3162439) (lf 1071971067906162768) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 1035911486239457304) (lf 1237127) (lf 1237127)) (node (lf 125905692565637) (lf 7084360466799689891884) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 1103496267310956556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307900137643) (lf 891797393312530452) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695903) (lf 14631256075) (lf 1695903) (lf 1695903)) (node (lf 1062946280693858444) (lf 15704948788) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323533) (lf 114360215797796) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 828755800259641370) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233353) (lf 1117015860944044039) (lf 48930482233353) (lf 48930482233353)) (node (lf 1499191) (lf 9150503904843137646664) (lf 1499191) (lf 1499191)) (node (lf 1794259) (lf 6272523563778688778248) (lf 1794259) (lf 1794259)) (node (lf 3162395) (lf 909828291610361904) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 109961363914776) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 16107913328) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738332016672) (lf 1071957875511640072) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211601)))) (node (node (node (node (lf 155659) (lf 3457381) (lf 155659) (lf 155659)) (node (lf 123705863938193) (lf 7822194192156302082076) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 16442933274) (lf 13356277955) (lf 13356277955)) (node (lf 8634112179769926238370) (lf 101164465160204) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155211) (lf 10469212171) (lf 1155211) (lf 1155211)) (node (lf 11879620745) (lf 1053958872580653100) (lf 11879620745) (lf 11879620745)) (node (lf 12101460473106039078920) (lf 14898937876) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8855504637150434525356) (lf 12348751892) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026940553) (lf 128656283328584) (lf 14026940553) (lf 14026940553)) (node (lf 35737416622125) (lf 128656283746376) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730831) (lf 1103496269726875696) (lf 16040730831) (lf 16040730831)) (node (lf 1153058410315284664) (lf 101165807894560) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120409073901723) (lf 1117024658043895920) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526455) (lf 136352864600136) (lf 12953526455) (lf 12953526455)) (node (lf 122059885166742) (lf 7674521149379438624776) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162411) (lf 999906881764573252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 981890282352541724) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342723) (lf 1103478674856214536) (lf 112713432342723) (lf 112713432342723)) (node (lf 16577847527) (lf 7231889365801174908940) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093893) (lf 11543830572) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204227498147) (lf 119859251150900) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410416455883) (lf 1103490770692259866) (lf 120410416455883) (lf 120410416455883)) (node (lf 1076488969238724782) (lf 7305658333195195957270) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801155093) (lf 119860995194891) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 128658162794596) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 1103489673596534846) (lf 62128917192777) (lf 62128917192777)) (node (lf 3318163) (lf 7305766427282834440228) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305586188) (lf 7379472332187444281368) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911276699) (lf 9150666036628746534988) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900403601361141784) (lf 7010483398720960593928) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3522869) (lf 7674737355146901635140) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 702645114081869848) (lf 11074084997) (lf 11074084997)) (node (lf 15369281699) (lf 128657491460124) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172896167502018) (lf 90169349013516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1974501) (lf 891789697939456012) (lf 1974501) (lf 1974501))) (node (node (lf 1187979) (lf 12080701492) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458380) (lf 1053958873117524020) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 42336231399437) (lf 134700912541728) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952497) (lf 7674737329858134196246) (lf 17248952497) (lf 17248952497))) (node (node (lf 12282159251) (lf 15705260043) (lf 12282159251) (lf 12282159251)) (node (lf 12550824099) (lf 116561118134336) (lf 12550824099) (lf 12550824099)) (node (lf 123709085524113) (lf 1103512763877933126) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211535) (lf 936839987864404006) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 128655343943704) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372703) (lf 15705210964) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321375) (lf 8191120055436793167880) (lf 15101321375) (lf 15101321375)) (lf 3293511))) (node (node (node (lf 9739988966106397196292) (lf 774704900767711243) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 119859251085356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893165251) (lf 1103512759985618956) (lf 13893165251) (lf 13893165251)) (node (lf 129207851638955) (lf 936836688792256532) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1140957193) (lf 131953878499339) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 7822320307239519846454) (lf 4228259887) (lf 4228259887)) (node (lf 1062962225558880396) (lf 134702523793446) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007269) (lf 7305703371390492999706) (lf 2007269) (lf 2007269))) (node (node (lf 828750302635278472) (lf 15033171979) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015777091735) (lf 1053958874459701320) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569875) (lf 7674476113383164837896) (lf 14698569875) (lf 14698569875)) (node (lf 3440925) (lf 7305793455477668479024) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293661) (lf 8265096191712208519192) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 125359358771296) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490593) (lf 7305793433487435923464) (lf 141302345490593) (lf 141302345490593)) (lf 3473749)))) (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (node (lf 123708011454617) (lf 9150359765465805717532) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624729795) (lf 16443277380) (lf 13624729795) (lf 13624729795)) (node (lf 195719848296484) (lf 7305586270103599759372) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1155085) (lf 900814492534374444) (lf 1155085) (lf 1155085)) (node (lf 1351817) (lf 128657491591212) (lf 1351817) (lf 1351817)) (node (lf 14027399367) (lf 1103489670912180246) (lf 14027399367) (lf 14027399367)) (node (lf 1648379043718479918) (lf 936857579513495572) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674638256168252833928) (lf 13422911560) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695672337) (lf 128656552181836) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966972615) (lf 134703329247300) (lf 14966972615) (lf 14966972615)) (node (lf 17181868268) (lf 8191237162221244547104) (lf 17181868268) (lf 17181868268))) (node (node (lf 8043618172539944263818) (lf 16643981323) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622839) (lf 8855392030659290234956) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568218308758) (lf 6051225685288554807304) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3440941) (lf 936859785516154954) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 7822320292945868685340) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 1103490769484300296) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 7305703363693911605260) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7526974222789667537028) (lf 900818886352863243) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167022243) (lf 8265006135112823734324) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314784459) (lf 1103503964831989786) (lf 129207314784459) (lf 129207314784459)) (node (lf 202317723713584) (lf 7305703369191469744150) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 83418980732527781374738436) (lf 1026937269984591883) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 16107651184) (lf 12953460881) (lf 12953460881)) (node (lf 101553901350691461298454544) (lf 1103490773510832196) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3514795) (lf 7305703377987562766374) (lf 3514795) (lf 3514795))) (node (node (lf 87971467575436) (lf 9150359763266782461976) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155454618) (lf 1080983771564343380) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245001371) (lf 720650713075810312) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326271) (lf 8191291225207982391364) (lf 3326271) (lf 3326271)))) (node (node (node (lf 13221798021) (lf 819738704125280280) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 123155772080156) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 134702523580428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081609) (lf 720658405899026452) (lf 16712081609) (lf 16712081609))) (node (node (lf 1695889) (lf 1008906381149601846) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 1008926175378800692) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495237412451287052) (lf 1103478676735262756) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023669) (lf 999881586957287446) (lf 2023669) (lf 2023669))) (node (node (lf 13745439023113) (lf 1785991) (lf 13745439023113) (lf 13745439023113)) (node (lf 20669964324) (lf 1053965470992695360) (lf 20669964324) (lf 20669964324)) (node (lf 8855378520966094717072) (lf 134704133767248) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3195157) (lf 909828291207708714) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 105563317338136) (lf 12819112095) (lf 12819112095)) (node (lf 864796144299327662) (lf 128657894621280) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1843297) (lf 7674638242969750470664) (lf 1843297) (lf 1843297)) (lf 3195211))) (node (node (node (lf 9740205143287027277830) (lf 900805696441352220) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282290339) (lf 8265006130714777223212) (lf 12282290339) (lf 12282290339)) (node (lf 1646665) (lf 134701180551188) (lf 1646665) (lf 1646665)) (node (lf 1062978719843958954) (lf 792723697592205332) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 2214731785) (lf 1523723) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 8412670160794827784246) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 1103490771497566246) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 101165405241370) (lf 2040055) (lf 2040055))) (node (node (lf 828750302635278472) (lf 1080989262411497483) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 100617327796375) (lf 128657491820616) (lf 100617327796375) (lf 100617327796375)) (node (lf 186922882998292) (lf 720650709317615624) (lf 186922882998292) (lf 186922882998292)) (node (lf 3178785) (lf 891809489148756016) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919820312) (lf 9150539907251877609496) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 141300197695665) (lf 9150666047623862812768) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668512) (lf 8781532959386884407304) (lf 140752589668512) (lf 140752589668512)) (lf 3211609)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773784) (lf 8412526031313100505116) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15235375299) (lf 1103458883646619656) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 7305604284502109274124) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000834017446539126980612) (lf 119858310512651) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 123156845821996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490495625) (lf 1103469879971020826) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090799) (lf 999913472794427412) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812127763) (lf 1026932874287022156) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 128657089052756) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 13557497930) (lf 1712209) (lf 1712209)) (node (lf 17248952545) (lf 7453250307880231714852) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888236565) (lf 8264843990133075312664) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622745) (lf 1080983771027472460) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865737) (lf 7231817306008113594376) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211569) (lf 1071971072872398928) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 1053954473460334620) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 134699301928968) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 909828289194442764) (lf 1892581) (lf 1892581))) (node (node (lf 139275) (lf 954862086377865268) (lf 139275) (lf 139275)) (node (lf 8633913990596238000266) (lf 8265042163909842763828) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 96767761055776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194321) (lf 891813891356016662) (lf 16175194321) (lf 16175194321))) (node (node (lf 10256524826167014998022) (lf 1080980467862077524) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8855301943827497320592) (lf 109964048269376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709085573321) (lf 134703328460868) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260681) (lf 101166210547750) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 8264952076524132401176) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 8855446078252865290324) (lf 35738356211759) (lf 35738356211759)) (node (lf 122060489179290) (lf 828753600028393480) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522881) (lf 936857580050448454) (lf 3522881) (lf 3522881)))) (node (node (node (lf 188423) (lf 954846689523597323) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 125354795368476) (lf 15369412773) (lf 15369412773)) (node (lf 12027628456416746422278) (lf 107761535320076) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1117024664420122824) (lf 891795194289242132) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1302663) (lf 109963646132296) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 8855446060660679245876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 1103490771363348516) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 7305631313796454940698) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346057) (lf 1026943867054456843) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098979476296319140) (lf 136352327729216) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1745107) (lf 134705073340504) (lf 1745107) (lf 1745107)) (node (lf 3227927) (lf 7674737340853250474026) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 8412616101106624823320) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 15436824678) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332287299617) (lf 891813890416492552) (lf 53332287299617) (lf 53332287299617)) (lf 3457357))) (node (node (node (lf 13490069641) (lf 954848892238331932) (lf 13490069641) (lf 13490069641)) (node (lf 11879637157) (lf 8265042159511796252716) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852103) (lf 134702925594644) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726093) (lf 101166478606356) (lf 15906726093) (lf 15906726093))) (node (node (lf 5436088337) (lf 1116998269764829248) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 8412724203990356328502) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 134702523826218) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 7674737332057157451802) (lf 2023607) (lf 2023607))) (node (node (lf 1270030489893355530) (lf 15301927012) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 7010591510958326464662) (lf 1053965471529566280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16376307922) (lf 891787497707831304) (lf 16376307922) (lf 16376307922)) (node (lf 3195173) (lf 891817192172601406) (lf 3195173) (lf 3195173))) (node (node (lf 123705863954589) (lf 8855446045267516456984) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119024) (lf 136354743648356) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772459235) (lf 8191246156226359771144) (lf 15772459235) (lf 15772459235)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 136349643374616) (lf 106113677893785) (lf 106113677893785)) (node (lf 4765294659) (lf 16442818572) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 1071931485487562760) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 1080949679992307723) (lf 221195) (lf 221195)) (node (lf 1515687) (lf 981901278542725164) (lf 1515687) (lf 1515687)) (node (lf 48933166948361) (lf 13959299092) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 108863999754260) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940557) (lf 119860190306376) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 128655746875456) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 1103489672657010736) (lf 14027448523) (lf 14027448523)) (node (lf 25233924184) (lf 891813892027105312) (lf 25233924184) (lf 25233924184))) (node (node (lf 120407060603027) (lf 136355146457208) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 15705112648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716423) (lf 828744803935240200) (lf 16577716423) (lf 16577716423)) (node (lf 3260711) (lf 909834889216999492) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 8412535038512355262492) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 1103472077786349576) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 7305631306099873546252) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 1080958476085461003) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082665643) (lf 8412535051706494795828) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486229663507824650) (lf 1103478676064174106) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 8855513644349823500462) (lf 7305649325995941199894) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801122323) (lf 1117004867103031372) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607919) (lf 1786042) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418185) (lf 134705074077790) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195139) (lf 936849888569327652) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635348) (lf 85772107743256) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16711622809) (lf 125358016593996) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769369) (lf 6051252706886319079432) (lf 66526963769369) (lf 66526963769369)) (node (lf 3424565) (lf 7674737351848366751806) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 15704580107) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 8855392004271011168284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 1103466580496564236) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892553) (lf 7453367388276404027404) (lf 1892553) (lf 1892553))) (node (node (lf 647199) (lf 1080962874132037643) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 981901279079596084) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 108862389141536) (lf 1679437) (lf 1679437)) (node (lf 16175177937) (lf 7305793441184017317910) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268893331) (lf 14227767307) (lf 10268893331) (lf 10268893331)) (node (lf 12550856883) (lf 8412670166292385923136) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353741) (lf 1103496271203270726) (lf 132506252353741) (lf 132506252353741)) (node (lf 3244301) (lf 7453376409769309945894) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 98966247473176) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405487) (lf 9150611997831264501844) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195727) (lf 8191102041038283653128) (lf 123710025195727) (lf 123710025195727)) (lf 3211591))) (node (node (node (lf 1368199) (lf 1080947482513244184) (lf 1368199) (lf 1368199)) (node (lf 125906229436549) (lf 7822230229749414133804) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512067) (lf 114358605185036) (lf 13490512067) (lf 13490512067)) (node (lf 131407411962059) (lf 101165807435796) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695919) (lf 125356808921188) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 131953475846196) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 134701180977188) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 7453250302382673575962) (lf 1728691) (lf 1728691))) (node (node (lf 88520954929289) (lf 1117015861950873696) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638307581975) (lf 112163608428616) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728707) (lf 828739306377019400) (lf 1728707) (lf 1728707)) (node (lf 3195163) (lf 936849889374634032) (lf 3195163) (lf 3195163))) (node (node (lf 35736342749213) (lf 8265060162915189489688) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926222913568) (lf 16644784248) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401054597152) (lf 7674701293364533772296) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244369)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 123708011454621) (lf 8264916049926136627228) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 16442982432) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 891789696731086860) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 10470121500) (lf 1269899) (lf 1269899)) (node (lf 1450149) (lf 9150539918246993887276) (lf 1450149) (lf 1450149)) (node (lf 114912455614661) (lf 134706147213332) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 130854232637460) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 1080973870792310856) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446959) (lf 13423296584) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893198023) (lf 134701986283568) (lf 13893198023) (lf 13893198023)) (node (lf 2105589) (lf 1071957877122252832) (lf 2105589) (lf 2105589))) (node (node (lf 120409073868947) (lf 16107233392) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288719513) (lf 981901280690208844) (lf 106115288719513) (lf 106115288719513)) (node (lf 135254830104726) (lf 675614716802023432) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195179) (lf 936857586492899398) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 8412580074508629049372) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853827) (lf 134702523547656) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911047) (lf 7453250294686092181516) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 11543085067) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167038635) (lf 1008908583192756276) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 1103492969715548186) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974385) (lf 747680007421476886) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 1008922873824018516) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 15302344804) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 1103490773108179006) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326211) (lf 7674737337554715590692) (lf 3326211) (lf 3326211))) (node (node (lf 88521223397517) (lf 7822194189957278826520) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 131955086458956) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987383320) (lf 7231844327605877866504) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3359031) (lf 891820484265033796) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 774702707851493400) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499043) (lf 14631010332) (lf 99517413499043) (lf 99517413499043)) (node (lf 7822338331541218279556) (lf 1103473177566429196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711983305) (lf 8191246158425383026700) (lf 16711983305) (lf 16711983305))) (node (node (lf 1187975) (lf 12080021515) (lf 1187975) (lf 1187975)) (node (lf 1351104630041640972) (lf 8855392017465150701620) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388872717) (lf 1103503965234642976) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174948529) (lf 891795195497594902) (lf 16174948529) (lf 16174948529))) (node (node (lf 6715326495144419672198) (lf 131956025982987) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824083) (lf 128657491755072) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353681) (lf 1103496271471706186) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244303) (lf 828759099868315690) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 12483493912) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309487) (lf 9150666041026793046100) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070927) (lf 828759097586614280) (lf 14967070927) (lf 14967070927)) (lf 3342663))) (node (node (node (lf 79791760533807327459983364) (lf 810733703893778460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 128655344107564) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503777987) (lf 134700240912404) (lf 15503777987) (lf 15503777987)) (node (lf 1071986469458690250) (lf 87966836064276) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214731789) (lf 136351925231736) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 8855337975369133785142) (lf 7449485359) (lf 7449485359)) (node (lf 1062963875027648652) (lf 12349390886) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007253) (lf 891813891624452122) (lf 2007253) (lf 2007253))) (node (node (lf 87971199107208) (lf 15033524320) (lf 87971199107208) (lf 87971199107208)) (node (lf 135802505339063) (lf 8855392028460266979400) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 630578720528236552) (lf 1744981) (lf 1744981)) (node (lf 3473693) (lf 7674728336952530599984) (lf 3473693) (lf 3473693))) (node (node (lf 53330676293657) (lf 8412670144302153367576) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744817) (lf 126458870415456) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345375905) (lf 7453367386077380771848) (lf 141302345375905) (lf 141302345375905)) (lf 3490133)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 94568469331996) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161600707) (lf 16443293766) (lf 14161600707) (lf 14161600707)) (node (lf 195719848296484) (lf 675616915825278988) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 42334217805837) (lf 918828887084204043) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515697) (lf 14631141420) (lf 1515697) (lf 1515697)) (node (lf 114912455614601) (lf 1103490770423824406) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503521126143398363182) (lf 108857557303316) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1204243) (lf 954875280248963148) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 13691732044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 13154844740) (lf 16040714439) (lf 16040714439)) (node (lf 17249018097) (lf 936836689329520672) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043618171440365453450) (lf 16644137080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136901614297241) (lf 9150539935839179931724) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287332425) (lf 6125012661583527231496) (lf 53332287332425) (lf 53332287332425)) (node (lf 3506477) (lf 111063023157322) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 8265042150715703230492) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 108860778528776) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 855785093665898508) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 918833285130780683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 8412580087702768582708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416439491) (lf 1103512760925143066) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317723467824) (lf 792716003695263766) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 83418980840614172431630340) (lf 128657088634964) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16174817457) (lf 16644522104) (lf 16174817457) (lf 16174817457)) (node (lf 114912858317001) (lf 1103492972534120516) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178761) (lf 855785095410728998) (lf 3178761) (lf 3178761))) (node (node (lf 10537353356) (lf 94568200896536) (lf 10537353356) (lf 10537353356)) (node (lf 104466155389082) (lf 14631469140) (lf 104466155389082) (lf 104466155389082)) (node (lf 120410684874907) (lf 6125057697579801018376) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 999906875724726340) (lf 3350935) (lf 3350935)))) (node (node (node (lf 882795696314450053) (lf 900803497418096664) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11611185285) (lf 1053967667600064540) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167501956) (lf 12349177868) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040049) (lf 738672804676943892) (lf 2040049) (lf 2040049))) (node (node (lf 1302667) (lf 1035927978913873974) (lf 1302667) (lf 1302667)) (node (lf 130303739125901) (lf 1080983769416859700) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495239061920055308) (lf 134702523777060) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007267) (lf 1071939182068957206) (lf 2007267) (lf 2007267))) (node (node (lf 48929945346069) (lf 1785867) (lf 48929945346069) (lf 48929945346069)) (node (lf 20669964308) (lf 123158187999296) (lf 20669964308) (lf 20669964308)) (node (lf 8855446076609906966672) (lf 13959364688) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3227925) (lf 936849888971980842) (lf 3227925) (lf 3227925))) (node (node (lf 14966595743) (lf 7527172385566955733016) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299327646) (lf 15034171488) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332690018385) (lf 792708307113869320) (lf 53332690018385) (lf 53332690018385)) (lf 3244363))) (node (node (node (lf 10268778629) (lf 918820090991050763) (lf 10268778629) (lf 10268778629)) (node (lf 12282355879) (lf 1053947877464211500) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 134701314785300) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071985919098699946) (lf 891802890870751252) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473609) (lf 1523851) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 8855392018564662329398) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 1103492970520854566) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 1071957876719599642) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165808427144) (lf 1117018060974129252) (lf 101165808427144) (lf 101165808427144)) (node (lf 105015642742935) (lf 1080983770759037000) (lf 105015642742935) (lf 105015642742935)) (node (lf 186922681532436) (lf 738665108095533064) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211553) (lf 936845485422542896) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972785569808) (lf 116558433779736) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197695649) (lf 136354475212896) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564843680) (lf 7453376393276635529224) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227993)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 1053941279320604700) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8338874188302428700867) (lf 9126969352) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676933) (lf 7453178237092054122508) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017453136196747268) (lf 1008900880973791243) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 125355869110316) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 1103472078994309146) (lf 14027399305) (lf 14027399305)) (node (lf 131407411994831) (lf 122052099637268) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10403111059) (lf 1026932871938015243) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 14228602964) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412365) (lf 134704134553680) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248952513) (lf 8191120070829955956772) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143888236557) (lf 8412417942723020161048) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 14631403596) (lf 16711622837) (lf 16711622837)) (node (lf 48933972287513) (lf 7305604282303086018568) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244337) (lf 122058139484248) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275619) (lf 112160655638556) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377215173) (lf 1103512759717183496) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712081639) (lf 936849886958714892) (lf 16712081639) (lf 16712081639))) (node (node (lf 253969) (lf 119858847449099) (lf 253969) (lf 253969)) (node (lf 8633913991695749628042) (lf 9150485879449511854132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 134702523744288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194289) (lf 909828289865531414) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256632912558071889926) (lf 1080980466318344203) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282405043) (lf 1053954475876253760) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353743) (lf 13154058308) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293449) (lf 7305766428382346068006) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 8412526029114077249560) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 9150593983432754987092) (lf 35738356211743) (lf 35738356211743)) (node (lf 120410617757850) (lf 7231871349203642138632) (lf 120410617757850) (lf 120410617757850)) (node (lf 3547567) (lf 999907975236354118) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 954846693215076376) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 15704752156) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 1103490769752735756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407546245347) (lf 82469277843476) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1433735) (lf 112162668904459) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907620) (lf 9150593965840568942644) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871693) (lf 1103492970386636836) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023635) (lf 6272631660065350516762) (lf 2023635) (lf 2023635))) (node (node (lf 18143619751945) (lf 1035951068658057312) (lf 18143619751945) (lf 18143619751945)) (node (lf 134152768102578) (lf 7822338331533634011208) (lf 134152768102578) (lf 134152768102578)) (node (lf 14698586323) (lf 630578715964833800) (lf 14698586323) (lf 14698586323)) (node (lf 3277079) (lf 891806190613872682) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 1053952274168610840) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 131957100593264) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 909828288926007304) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490125))) (node (node (node (lf 13490135177) (lf 119857236639755) (lf 13490135177) (lf 13490135177)) (node (lf 11208532105) (lf 9150485875051465343020) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 134703328296980) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726061) (lf 101166881308692) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436219409) (lf 12886007872) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 123157516910646) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 12349423658) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 891797394520850458) (lf 2039929) (lf 2039929))) (node (node (lf 1270031589404983306) (lf 15301640203) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9076653869361651925158) (lf 9150593976835685220424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134154714497220) (lf 74772696432648) (lf 134154714497220) (lf 134154714497220)) (node (lf 3227941) (lf 936853188446388286) (lf 3227941) (lf 3227941))) (node (node (lf 106113677910169) (lf 9150593950447406153752) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231119008) (lf 16108044400) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15369789635) (lf 909801897425715208) (lf 15369789635) (lf 15369789635)) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (node (lf 123705863938201) (lf 6641602571436743295004) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033730115) (lf 2007060) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 8781650052977196253192) (lf 15772442819) (lf 15772442819))) (node (node (lf 352267) (lf 1116978478555529244) (lf 352267) (lf 352267)) (node (lf 1368201) (lf 8265096202707324796972) (lf 1368201) (lf 1368201)) (node (lf 48933703852041) (lf 720916) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 111063023042580) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715081) (lf 119860189790219) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 12886425664) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 1103490772168654896) (lf 14027448519) (lf 14027448519)) (node (lf 17249018103) (lf 909828290536620064) (lf 17249018103) (lf 17249018103))) (node (node (lf 120409073885339) (lf 1917063) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288719541) (lf 9150666034429723279432) (lf 106115288719541) (lf 106115288719541)) (node (lf 14966907031) (lf 7231799291609604079624) (lf 14966907031) (lf 14966907031)) (node (lf 3309863) (lf 936856486981271620) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 128655343976476) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 1103473177297993736) (lf 55531042086981) (lf 55531042086981)) (node (lf 196819964190790) (lf 7305658327697637818380) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 112711552868493) (lf 1116987274648551468) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361732267) (lf 918836590645182516) (lf 129204361732267) (lf 129204361732267)) (node (lf 1486230763019452426) (lf 134702523695130) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1080995317913600174) (lf 738672808166719510) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 29139004497941) (lf 13690830859) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460909) (lf 128657894359136) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192781) (lf 14899675230) (lf 62128917192781) (lf 62128917192781)) (node (lf 3252619) (lf 101166076330020) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305635340) (lf 6641602569237720039448) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9150449853405433594008) (lf 126457528238156) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 66526426767385) (lf 6125039683181291503624) (lf 66526426767385) (lf 66526426767385)) (node (lf 3473717) (lf 891817185730150462) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630683653) (lf 702645113813434392) (lf 4630683653) (lf 4630683653)) (node (lf 11611185315) (lf 9150539909450900865052) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311429) (lf 84671790792716) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712081637) (lf 7453376395475658784780) (lf 16712081637) (lf 16712081637))) (node (node (lf 647215) (lf 1116991672695062580) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 8265096207105371308084) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 1103492970118201376) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057660081) (lf 882787996242837526) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671562903) (lf 123159932829707) (lf 10671562903) (lf 10671562903)) (node (lf 12282388643) (lf 1053958873922830400) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556881) (lf 134703462678598) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293453) (lf 7674737338654227218470) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 8855256894083166552088) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405471) (lf 125358553464916) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195679) (lf 7231889363602151653384) (lf 123710025195679) (lf 123710025195679)) (lf 3227975))) (node (node (node (lf 1630343) (lf 1116976279532273688) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 8264952087519248678956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181639) (lf 134699570364428) (lf 13893181639) (lf 13893181639)) (node (lf 131407411962027) (lf 882793492458504212) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7600842271574581133446) (lf 125356808634379) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 136351522422836) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027697860) (lf 1103512761596231716) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1108019663920054450) (lf 7674611231267590848538) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 101715631349911) (lf 1117015860944044043) (lf 101715631349911) (lf 101715631349911)) (node (lf 1396149973036613654) (lf 8265096218100487585864) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1728659) (lf 7231754255613330292744) (lf 1728659) (lf 1728659)) (node (lf 3244315) (lf 101166881636400) (lf 3244315) (lf 3244315))) (node (node (lf 35736342732825) (lf 8855355973274968883224) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691389089) (lf 1053967672163467360) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490641) (lf 855758701897170952) (lf 141302345490641) (lf 141302345490641)) (lf 3342673)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 106113677861009) (lf 8412490002516081475612) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161584323) (lf 16443015204) (lf 14161584323) (lf 14161584323)) (node (lf 23891583044) (lf 909804095509004300) (lf 23891583044) (lf 23891583044))) (node (node (lf 1400971) (lf 810742494416699403) (lf 1400971) (lf 1400971)) (node (lf 12416491657) (lf 116559775957036) (lf 12416491657) (lf 12416491657)) (node (lf 13490512069) (lf 1103472078725873686) (lf 13490512069) (lf 13490512069)) (node (lf 62129856897071) (lf 891820483057057812) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14027071633) (lf 1117002667811340360) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605713) (lf 954875283671515212) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972619) (lf 1103512762401538096) (lf 14966972619) (lf 14966972619)) (node (lf 2105581) (lf 7674728328156437577760) (lf 2105581) (lf 2105581))) (node (node (lf 6862900449933387776138) (lf 16107044875) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136902151184567) (lf 8486457149184428113996) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254024700054) (lf 8191029983444245594120) (lf 135254024700054) (lf 135254024700054)) (node (lf 3244331) (lf 108863999901766) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 1053947876390469660) (lf 11476983971) (lf 11476983971)) (node (lf 125907571876035) (lf 1103486371437723656) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911015) (lf 765688908372852748) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 102266661404683) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082649251) (lf 12483723316) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 111061009776666) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856716849) (lf 828755799991205910) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801122309) (lf 1008922871206674443) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607917) (lf 131957100331120) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553310987325458780586000) (lf 1103492972131467326) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3449251) (lf 891802892078989348) (lf 3449251) (lf 3449251))) (node (node (lf 87971467575436) (lf 8264916047727113371672) (lf 87971467575436) (lf 87971467575436)) (node (lf 102816351084699) (lf 136353133035596) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 7305631303900850290696) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162431) (lf 8191246189211708604484) (lf 3162431) (lf 3162431)))) (node (node (node (lf 11074117765) (lf 810731504870522904) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 8412724189696705167388) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 93467883945996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040037) (lf 7674755338759085572108) (lf 2040037) (lf 2040037))) (node (node (lf 1302673) (lf 12080734260) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 9150539922645040398388) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920104516) (lf 1103512761327796256) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 141303419117745) (lf 8191246163922941165590) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1253401) (lf 136354072682616) (lf 1253401) (lf 1253401)) (node (lf 6863008549520194945170) (lf 14631305280) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8855446076609906966728) (lf 1103503968053215306) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3260687) (lf 7305703380186586021930) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 7822284261949826400280) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309471) (lf 131955623329876) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070879) (lf 7231916385199915925512) (lf 14967070879) (lf 14967070879)) (lf 3457353))) (node (node (node (lf 9740205138888510980100) (lf 810733704162213916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 12483657772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503843527) (lf 134700912082964) (lf 15503843527) (lf 15503843527)) (node (lf 1071986469458690218) (lf 999887084514967572) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288473613) (lf 1523719) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 112162400469046) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 1103486373450989606) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 909828290133966874) (lf 2007221) (lf 2007221))) (node (node (lf 101165808427158) (lf 128658162089995) (lf 101165808427158) (lf 101165808427158)) (node (lf 105015642841255) (lf 9150539933640156676168) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972254741) (lf 675614712372822024) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490077) (lf 882802289893998640) (lf 3490077) (lf 3490077))) (node (node (lf 87045020344130017658339344) (lf 1053958871238475800) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197744801) (lf 1117021365481701472) (lf 141300197744801) (lf 141300197744801)) (node (lf 140752589668560) (lf 7674728314962298044424) (lf 140752589668560) (lf 140752589668560)) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 7084274890716363292816) (lf 837768497206820892) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15235342531) (lf 16443375696) (lf 15235342531) (lf 15235342531)) (node (lf 195719848296484) (lf 828747003226963980) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 80999653353768227677749252) (lf 954857688062918700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450121) (lf 1053965469650518060) (lf 1450121) (lf 1450121)) (node (lf 13490512009) (lf 1103496267982045206) (lf 13490512009) (lf 13490512009)) (node (lf 132507192090855) (lf 999907975236206612) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1543675923) (lf 954875276826345483) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 119860996030548) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040845519) (lf 134703463465030) (lf 16040845519) (lf 16040845519)) (node (lf 17249018081) (lf 7305658340891777351716) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618172539877081226) (lf 6346382606463792283672) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 116561923440716) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769429) (lf 828747002958528520) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522861) (lf 1071967774337515594) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 9150485866255372320796) (lf 15235113123) (lf 15235113123)) (node (lf 117111747322053) (lf 1103492968507588616) (lf 117111747322053) (lf 117111747322053)) (node (lf 16711999717) (lf 882806691430170636) (lf 16711999717) (lf 16711999717))) (node (node (lf 7527046286980976582794) (lf 954862086109429812) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633859947400709554314) (lf 105565196386356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 1103472079396962336) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107185) (lf 855785094336987158) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 128657088217099) (lf 1237015) (lf 1237015)) (node (lf 16174686353) (lf 7822320312737077985344) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573325) (lf 1103496271069052996) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211529) (lf 891813892429758502) (lf 3211529) (lf 3211529))) (node (node (lf 10738704524) (lf 7379508360984463310872) (lf 10738704524) (lf 10738704524)) (node (lf 102816283967642) (lf 8412724220483030745172) (lf 102816283967642) (lf 102816283967642)) (node (lf 122060489244874) (lf 7010501413119470108680) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408193) (lf 1071964470836396100) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 918817895927611416) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 8855464061865049227292) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 1103486371706159116) (lf 1630279) (lf 1630279)) (node (lf 1974473) (lf 747680004065902612) (lf 1974473) (lf 1974473))) (node (node (lf 1433739) (lf 1080963975187660854) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 14631206964) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 12349374500) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 828750302701420570) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768329) (lf 1785995) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347742228) (lf 125357211287616) (lf 169328347742228) (lf 169328347742228)) (node (lf 8855446076609906933904) (lf 1103503968455868496) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3162391) (lf 1071957877793341482) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 7822320290746845429784) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299262110) (lf 128658163056740) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018337) (lf 855785093397463048) (lf 53332690018337) (lf 53332690018337)) (lf 3342667))) (node (node (node (lf 13490004101) (lf 954848891969896476) (lf 13490004101) (lf 13490004101)) (node (lf 15503646887) (lf 105564659515436) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964805) (lf 134701985955860) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177963) (lf 90165859352596) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957257) (lf 954868683179196480) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 116560447045686) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 1103496269055787046) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 7305793443383040573466) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 1117018061242564708) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 14631370824) (lf 135802505322647) (lf 135802505322647)) (node (lf 1531272257522401300) (lf 747672307484491784) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244321) (lf 999895880608448560) (lf 3244321) (lf 3244321))) (node (node (lf 88521357631641) (lf 14630977560) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197630113) (lf 15705342052) (lf 141300197630113) (lf 141300197630113)) (node (lf 140752589553824) (lf 7674737322161552801800) (lf 140752589553824) (lf 140752589553824)) (lf 3277145)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 8855247889082935050268) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1613893) (lf 1103464381204840456) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7674539165976971395084) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743109) (lf 1026915279751708683) (lf 95117487743109) (lf 95117487743109)) (node (lf 10994466657705893576714) (lf 15704883244) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 936859236700815496) (lf 1103473178505953306) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411994799) (lf 7305604289999667413014) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013756563) (lf 128656551280651) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 123159933567072) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412361) (lf 13960151120) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248821441) (lf 7305703376888051138596) (lf 17248821441) (lf 17248821441))) (node (node (lf 15944730714125) (lf 1053928084912439320) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 1053965471798001740) (lf 12953526425) (lf 12953526425)) (node (lf 66526426865689) (lf 7674539163777948139528) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260721) (lf 130854232637528) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630585349) (lf 83571943604235) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 8265096193911231774748) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 134699569807372) (lf 117111478853765) (lf 117111478853765)) (node (lf 1974503) (lf 101164465717260) (lf 1974503) (lf 1974503))) (node (node (lf 647185) (lf 1026919680147488820) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 12349341728) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 141303419363537) (lf 936849887629803542) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10256632915856673923078) (lf 1117009264881107028) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12550840499) (lf 112163071557696) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556937) (lf 1103503967650562116) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326217) (lf 7305793449980110340134) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 1053941279052169240) (lf 4228128799) (lf 4228128799)) (node (lf 1432179870104141854) (lf 123159530176596) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1826911) (lf 7305658325498614562824) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 8781587038866296668234) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 1008889888475185176) (lf 581639) (lf 581639)) (node (lf 99517413499013) (lf 131951865233436) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 1103492968776024076) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407546245291) (lf 101165404733460) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695879) (lf 116560715898964) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907596) (lf 123157382692916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 111061680865316) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023603) (lf 7305649328194964455450) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233365) (lf 128657893941344) (lf 48930482233365) (lf 48930482233365)) (node (lf 134152566751396) (lf 981896882375196744) (lf 134152566751396) (lf 134152566751396)) (node (lf 14295916739) (lf 5682227753418909384712) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 882806693846089776) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 8855337958876459368472) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 136355147104376) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315872) (lf 936849886690279432) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539277))) (node (node (node (lf 7379382255801213173892) (lf 1026906486007955484) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368229) (lf 109962706092076) (lf 1368229) (lf 1368229)) (node (lf 48933166964745) (lf 134703462531092) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177957) (lf 96762929217556) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940489) (lf 12885426187) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 125356540198966) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 111062083518506) (lf 6375989319) (lf 6375989319)) (node (lf 25233924184) (lf 828753601639006240) (lf 25233924184) (lf 25233924184))) (node (node (lf 102815008792731) (lf 15301959780) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925142) (lf 123158724870216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16376307908) (lf 5903633718300100444168) (lf 16376307908) (lf 16376307908)) (node (lf 3162407) (lf 104465953390654) (lf 3162407) (lf 3162407))) (node (node (lf 123705863954585) (lf 123155503644696) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231053472) (lf 16644915320) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15369789603) (lf 8191264170624869285896) (lf 15369789603) (lf 15369789603)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p29655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x407a24ac10b09293fde0878ff68977024425d40b9811602e205ac08b01690d7e377835e897b024425e44c18122130213cc06504f10af604782bc856b023c15a42b7811e0ada15cc08f05713f6e0478fda8577023c15d457b8dda15ea238c06708e10536031814c80ff018403f40b3811602ca058c08b016102de04580b68c431bac310457f8dda15fa2bec6ed0af90d76377835c86c31bbc1b0435b8dde0d6a385c6e90e153f2e0468fca832302340c8418f811a063a0cac08d0329400e37790029f8b01947e250e3860e4232870c6850e25437e0b181f0a133426403550dd8c0e00d286dc4e10aa541de07a9076a1b3138c7f550d78d120b723c5c2eb01f20f7c18a42a38f160a8a86ac71f1fa12b2e0e2907f159607ba83fc1c500ba0d9483f50d38ba243462b185bca19f19f416f47b18ff61ec282fc1c920bd1f5e3da87d6a19b1d043b1c8370ec51e1e04180ef058e010c04b4729802a1ca43c350cb822e054409c50c98062114a863c08d03b642fa862c1d101cd430e0a1812288d311a42c7474fa10209b602e826c81931d3c06450c18a0e039a85fc111217b142407350bb8642039a85cc32301cd42de3578530a16b1f0c39a4825904a1ef43dd83e4894f1024253505385de414a3e2c7c50fa720e43e950b3811e0bdc07344bf812212fa858c33101cd42be0868218898702442614727838a021439350ad86ca417a393c11b06ca1c9a855c03901351e3e39c878e8fc31f84298474981921d2441b873500dd42a602c81570275429e3a480c8a14b0cd41ff5055a0aa09b23a3c7470f0d428602c90a0a1471ce43ce407380b201ca850c03d00d5427e0ab80f305d2417a83ec3df0631417e02c907d0ff61e1c135800f000e417a83ec0590e7a1d7c83e4767a0e21d9a84ec22905bd1f363da87cc8e971d2c064509b943a0f9284cd08903dd425e02c80eb012e01b484ac7390e8941fe08d8138853f021c14f4acba0e21dda3a3c7fb0e8d0b5e045810305ae41fa521c2130bed287641687b8937f267c4df8acb025228724cfc99f024e04ac521499f93de04b44cf47298ff61ca2399c7330fd9402e2ac85de905b20bc41647518ea203223f4c83b0fd11e2e3c5900b0629424e10683fea12307641ed47538ea620e439b508f87b6074c200508d8a16039a3bfc0ff0efd422e41b878a8f07209c3c150898eee1ce64138738a0ef0174844472780b61c9a820c0e307b51d6e1a9874da0821c02393c0c90e9a1c9c3ad81408f1b1e3483b8316a11300ec035474390721d0a827d04f062d41fe02780b08543021c02e822720fe0a843c088390f19421e1068400a0db03bc16383168eff022c02480b08e5701240da47238efe1e1c391872b0e6a1f2c83650858e9a0322836d06d00dd1f1e41387c6a10717442c450818f0e1fec3e5507f844e09b283ec06b000a04e283dc097062a41e63a1907790721e6a83ac09120e71414073506fa0de0322838c8270eb541be3a7900502711e8639587a0a0db002422e4757906e1d5a835c05b007a03cc0ab906980d64136064904d0e69417682e877ea0cf20dc3bf476590721d923e1c8370f8541961f583d68ee71dcc0f8506381f207bc064904d0ee5064e0468192a0c303243a687270eb604ea3aec75d102a1e1282fc13900d61d5c82ec8370e69416e41c87529ffb02447fe50598e561e1a82bc0fb03dd41563c380c90e561d420cbc08d032d414e113826a832f04740cb5051862a413e0648799209b20dc3a4481f81a20f6a398c731103d403e12d900e87ab02340cb43d387aa03841e945798b4214ac80c44378dda10dc2bc4233846208cc37347338e6620ca825c07902e541260f485dea08f05241c05045814a13b2821c41f09d9410641587a390761e8a81ec6ef20791cbe416872f0f720f8281fc30907c140f619e835ca06b08b401a483d8dd240d23d6c83d0f5940ee0f583e2a073080c0d850378dda40d62ad857a8f4b1e941f1872f0f7140ce37483a10e1540c62a486d0a05f08342fb502d87660ed41a582b6a0571dac814c82f0f490c9619c832501cd409e01780310c15409611b8301056d408e10480a50365408636a8712a03f0bfc15a501d85fa0ada80dc67b0966139a80cc6ff0bba1566416882f0ffd153e2a780d30ab1405e00d8031089940561158229076d404e1d983b7011e08a417f82b69fdb104c7f650118122143420984c2a01f1bbc1cb835aa01b0c5c3bf900b906e1e62804c0cf01a617423d7c8370f5d401e03386f708e1401640a875ca0070cfc1ad500183aa17427ffc0d901be00d2116c22b045a1b9a2c5c6f70b16019c28684709ffb143c2614ffb8a2e039a7fcc6db0dc21632110c0cd01b6087210dc221019e086a7fbc5e91feb14242ab4ff381c208727f8c52f0f8620dc3f04fef85f61aa27f6c0910a1a12ea2c8c5910dba162a7f5c5ed0e253fa62f387129fcf1c7c3894fe3812210347f1448d8a0e019c246840b08e1125628384949fcb07542f485090ba13f8e26b85050975125624a85569fc3099412880349fbf16943814fdd8dae1c4a7edc22f05693f663808fd78c223f5641588079076201a7e9c6d71fa31a243894fcf8dca1b741c8827707013f3609081b08a7714ec2a580e69f9704840c84fc98abe158401a4fc786221ad27e2c22f05fa09e2164c31105912e86292852b1741) (ReplayFast.packedGroup 6 0xeb40c7521d821a486e0ea80e6a4333e242418f98a42f3a242418e82859f0bdc167921584520ad24f7c5a713dd484e30b8fd59faa1c02904c063241148460299106a41f47ec073808d076d246e9078901084a246a907c42708422422906c6b324171cc441847d782a6058475a40158fae0052904c0670b21481e279847d22921182902c03909920262901c1d323e948060e1811b02f147fe8728744a3fb425404b50f7808e43da8fdc08f05fe039a8fcc67b0cdd47de07a806a8ea712142b7875300d947d617c83d88ea71d4c099506180b6418214fc227053d47ce0298034a3e3180c37c86e6a3df034c06886a6a3db0cb434480a705bd47ae83c8316a3d31abc18c51cf8a1a473a8f3c1d9075a0bfc1e851e5875a407a8bfd17f0bb90b6616c810301691ee681487b8a3c70f0c1a283b0a3c302bc0db51dda3ba10028efc5171fdd473610991cca3bb42fc2fb51db900e18428ecc25306b5475e38c8712886f157421b51d585fe0f628e9c6770e2547460828554a39f104c23851cd8bee17cc20090bf07f9472e38a871288ab1bcc385444b8896007c22a51c9820a02d28e3c05109b6103422651c58f560d4a8e1c6e30c4147062ae857aa37f12cc88251bd867e0eda8ddc8070c1d46e621384d2a36f15742be51b58106021c16551b384c20d7a8d8c33f06bd46be1cc8360a35b02bc8d5c187036946a60a491a78df6164a8d2c6fb06fd468e21e857ea343096c1b0519f8e361c4a8cec07d02e9466e2218620a3331bec0a4837ea32f0ab41db51958bf619b28c9c20d07f9464625985b6a31f107c2be518d8df605242c6518b830e16e28c4c5590e05461e3f688330e05461638e83350801460e4158702a1c31bac87051818e3a1c4a8bfc7fd0fd215ca8bec1ed0bc945ee20f860ea2f317fc2fe8034a2ef165c2b8841f036e13b40f1851b0bc945d60c391738ac616e2858c31f216145c6381916f943a0f8a8b6c20b03f6039a165c311059545ae09681a8a2d31f7c3cb82cca2cf0ee41f151658daa19ba8b1c2ad0cdd458615683b0a2bf0224041915d8a4e13428adc085010645660f581a6a2af20b4381509185fe0eb484841a3810a022404181a309a21db63ed876ca2ab022427e8802a2a7022c08080e6a2a3408c073808b0365453e02880b2a29b12fc261840d09d9446e087911aa29711748a4d0b500dd42f60ea810f2179451e0d08096a28b1804336514388f211fc7b75141809202ca89fc5cd227b158c2db513b83ae04740c751398d1213aa89bc5b11f9544d608f833f031d42661ef81bf213144ce0e48365027144162b185c30b6d0b9e33c91048583063c0c981210b6d0896160822505cd44c60e9821ea1bb182486e512f8c161b9a20ac417082a1b9a83fc36520fe1d74135505386ca045c829875d027144b614a8e3aa2570fdc38951298a0e11c2893c223214241741355125867a0d6a891c06303ba039a890c06d212a026288fc1df0299431633d86728d9f018c86246c78d9e1b1c389511d81d600e4035511b8bd2087288cc3d707b2445e1a283b6a22b1a0c1705113878e039a85fc2f903c242fa7fdc1e11ff5444635486a7221f1804339510d8ab610da885c69901cd438e0ee806321c544260f880990e861dd2883d09708a10dde28b90f486e30ddc1b886e69ff70c1c7fd51058bf619ca3aac7550e89440e33b8672a203121c2ed8073211342240f850ff8c361b9a87ec4cd01310e0e3648382a1f7141c2a8438382020e0a364c6c90d8a1c4a87cc3e90e251dce40187728fc3200c3f050f78ade04ca87ac3070d511e3e3c7829ea1e71ce403750f18a2a43be2058470a10303d42439080a1db19f416e478d8386046c09d42e785ce1e3414f50eb8816123c22850e98cf61c4a873c1c30275439639c806aa1b3041427080b4a197102c22850ab80d642a639a8757102d429e838813a8547021c16082250545427e0878218a12f104420786e6a1031abc27b8530a0fb0c1c1ec507b81de010c1638838a0d7043c2a843838aae43642a9437b86f61b7c1c15055a102117241dc76502f1050608d814085470b9c1514839810641ea41bc05d20a91c8e02f8722905f06f4835458b8b161632413c2eb20f9129e04484a68e4f0bc439348218106425a40cc1bd2195205e0de90a8902b06f484f4813810642aa150c2ef054101be02c806e80d70164035407180b201c2036c05900d909ae02e826a8137020c04d409d810602720bcc08502f105f6042817c88bf017c22f445d80be117204bc083012d116e02f845a88c7017c231446180be1182137c05d04dd050602d81408277016c09d413d80b604f209fc05b027d04e602d81388947022425144a58112129204cc0830131204629384ce82f702140bd4809905e20223ecc83b0fb11e4641d87908ed320ec3b447f5904e1fd23bec8270ef91d564138754900720dc85347d1906e204a3dec8370fa11eee3de87ba8f571ef43d547978f7a1e5a3b8c7bd0ee1200640188008fdb200c3f647dd90061f723b7c8030edd202e41088108fb720843ed47cf90421f3a3fdc82110151ed63da88188fcf1ed43f347f98ff6205a3fbc8150ff11f0640a87f68ef320543bc472590721c923bdc8390f811cb641c877a802b1cb400a47258e4a005284cc0f300b24262829c05d20a540960479024a03b023c80e501f811e)) (q (ReplayFast.packedGroup 6 0x3340338fbb1a8e4a8a6ffc6f7255d37a68c0821e9b97009c00b86ed0dd6114463e4dc5807241a23fcc4791f0d089e0338061044e1fe46ed84871f1d1d560d087549b47368c76d819f1c49368e0d0819b1c35363e325844e8ff31fe43e28487044e019c0318d8f02a63b326c7c2270f8a121c0338e94986b055c72e48d5a5061c123fcc7c50906121c11385230a5a11cc0338027002e1fe461a88d508a23eb261ac0df00c601847de816d2382400246ac8d50906121c0338fac91ab121c306861f00ce01940318061002e3b347a48e9502da3cbc01d81170446428439a87370eae1d0c396813b226609140e18fa7057e3bf41f388370442392c0cc80988ff3120c24382270a3e14b4956806710ce1c144158833100e20042ef860f10c21fe47d64817896619b23fcc06300ce3b340de80651e920094306861f1e5e00f485082230e6a1cdc3ab872d102e04fc122800b02360d9415f882f1dfa3e9c17791e51eb91f16033822700c230d2137c689015e13b2113c52b131a14b4291851f08f611f4965871d0d7214ac387822704de1f1403280611b851f162b180610f8a16cc70284a71bf91f1606e80db00ce018c0308e070b26189437d86f707b237a446a4727a0161c12253c409244a1f14251426f8a5614b428f847b08fa4b2c387871d0d72089c8b980db01ba019403180611b1a370c6c18da10df61c9c1ec8de6844f037c06d806500c6018402b85d11b8a363c70382f30c4a089c6d1808503861fe2113c0df01b6174403080651b8a381c312806700c6089c6f4826f0b261bec37b88d484df019c03280630dba1b843728635070a2352113c02301b60f5403080651b8a381c31280df01ba019c0318027075a0f646e583630df6089c13785930f021b84253866f098637fa965d2cb00c211d423e847b1be14b3e20484a2a59b009c00b92cca597009c00b847325964b363258450a59711cc9628d5ea593229c463823f12e935c64158d618f460d4a60ec0611839357e37687129abb357c6b98d5d033a35c26afcd5f1ac2067c6c84d5f8342066c6af52c7847e185a962c027002e1a0430e844e8eab02643aa8132a5874af46ed48d791ae234a8a5c013000e452a960c77b0e6d4afe24181531d714a9e0318061254d235e29588d6a57b11f42418f82a577009c00b861d08a14ae63438712a56f04ac2bb4fbd80ce0184701847d1f794ad642f852b10c94ab60338063255a1642959c6f3255d4ac6033806500c211ec2438dbea55747143084fc380ce018470286251bf1395e06d806700c63b447dd83650c4a3ea483e8fc29b07037c06d806700c64aac2e84d7780ca018c0308d771b06058472b4d7780ca01840ad81551aed4abe03380630ab6163a956c0df01b6019c03185d10de64aae2b1858ea55337840ac8d84a54f3a849538d7900c601840a88d84a54f018c75080611b513a86750815702ba3962750ce6502a63a82929c0df019a494a952c0cd01be4a8e36485569bd3018c0308d8f06ca37a243bc187036121b64368876a387470c1ad52558c9e114287ec0df019a4952253c7d3094d1c8e391826ca19b0d141d9417981e2071c0cf90fd219a05e2950c40508ee116a94fc22321e70bcc136452f8a5e43cc3f2529d809203fc03f529b803e009c016803325333f242be52978a2a11c294ac6010ce94a4e26d9291881a12ea0bcc119033e05e22d8c5b107a94a3e0e682f5078105060e18140a51b0f9c1d84837820206b405846918aca106c373426f85de09ba189c4ab227d0a860448227106e09b4150878906261ed4348517183da45c2945c5ef241214ea944c2150a8e17d2332c5110cca106c25e5287a2da17d250dca1b250e26740958a40a50f049c09689ec943726f450d812915914a160318061042605b243bc84710b204b4427486da50a21b40958876a50b04a409388b6a50746ec41552818ab649fe37d86e6a4fb157c227527b8dea0e4c38552798ac616dc8e78592a4ef108c3075275a4ea1fec30852758f4e0d5a939c1d323f549c621291baa4df12cc275526d8bf60a9c337526b8df61622934c70f095a13a2933c34306bd499634480af05bd498e21784410069432600d90c8a4c3014405c510f8122023c887525f847618428e2d1c5101d49763d18356a4b7022c047868704c20b8292cc25306c1495e048808d0b75495635d8556a4a71b142ab5251847e0d5a927c2130801493629f85f6a48b024404782e7011600b400c867b2489492e213860e9cbf19cc33a86770d51382e7328e5f033a382a924c59f248f04ac45d485d8d022172922c4eb09d214fc228523d825a22ee1aa87ab106a1c0a43dc08b011e0cbc91e486f824e0d52428c08b011a2142234c6f708d11fe634a87f90ea12176048808b0a8a13a2428c20d0365212e425886f10a204b442e486f8252049c45d484b909621bc095887a8fdf0d543d587eea487022c04681b2a48315742de46298c521b9a91fc3a508a948f634182dea4771bbc3895239a30e15ca91bc55709d148d6048808d21a148ce045808d040e06ca7ebcfd70dfd48c637987190e1548be7458ef3033e38fa916c051016948ae3869229846a08dc37352278dce08dc1db522589fa10243128462a44745cc2615221811213ec4014fb58ade131c5c64f138446090a788cf110baa176c7894f119f6a1764788521f83b2) (ReplayFast.packedGroup 6 0xc441f2429f853e1d562f4920889c7084c106839710d90a7e03392cb10fd089e1138487090a3eaa113cfad09063eea0f2c1e500ce33120f2c1c300ce018c27181e5053e089c0de8ecb090e3b32113c1c312b20574033806500c6089c7a38ecb1ee2045c4214227838625640ae80f30076089c84442ef8ada04ca14fc1e5038603cc4ac803b00ce018c14f8227052a1d5475d42278ba6089a14fc4e30386256403180671d96045c0ae80f3007642aa0f2c4e3038625640ae80f3019a019c0328063002e06640d0819b03ca3d1c7658e491df606f405882bf053e0b5c1688f2d1eb6428411182ef0f1d0a7e011806300ce3b2c0328f471ee2367483b90ad0e6a3e94845921f053e3d6a0f2c959034206640e1815d01e6019c066806500c6015c00b8483192a205475d8eab1c263b1405980b109b60afc14a8ec91d66367404484f120ee1cd439e88030f42079418a48158046066406d89590386120c64a818f0342019c0668065002e205479b8e271e7e02cc058829509b613947998f45011213c46c48929075a3c5c79e82eb105d362614a829105b920564ac81170332070c2418c950342057403388151c720a547198843a15241da40ac4e30386256440a8295219920566df8d9d019a005c05980b10d12036c0118191037a120c0ae80f300ce136c2d992b11ed63ebc38988150bb213d485683631b123e8496c88429b7f367406d8023037a063c243815d01e6019c6df8d8909e23ee26dfc08701123d641d690ad1f453676033802305d20bc41778f69243e3d3a6c4c1bd02ba03cc01d805720d132560cd819902ba03cc03380cd00ca018c02b80171b463b847768e9f1dee02cc0de84db1df20a5404484f11dd641dc174904c8eab06f497544e38eaa06f4031806703823b3c64a81c312b2057403084731b3a3fa46c4816d09c606dc4234d9d80c6019c64a887f88e64a923aac1c312b20574079803b08e6037c0668d9d0aa2155c2628dbf1ba21b24239806700c61bac7488c951a6631740db811703421d54212887e9ba3037c06684730aae15440ae806700c6015c26c86c9192a350c04486cd0d76341c6a584fd25ad36fe06f80cd08e6155c033806519e61b226cec1c312b20574079803b1b3a43943bb4d9d8ba6070c4ac815d01e607c46c4c06712b2070c6c481a108e636744c58e43090a392a6cec06718ba3a5a6c4c19b0332036c0668023002e02cc27084d91b1244140c84d8980ce3bdc2428efc8387019c03089591bb6070c6fc42278bb2089a110c1a1044124a6066801705a602c2110c0ed0131070e030806708e624a42b685950ade37ac0e1822100c2019c0318d8902aa036c011816d25e6217c6ce85910b860642110d2bb00c2019c619871307ea08846d7c5eb2411070e23989290ada019c030856f1bd64aec2cd859500c636240aa8117038606dc030806718661c4c96d806700c237ec2f58837a55a25920e1c473004e005c226806500ce01846df80631b12471c27080af1bea37dc04484f1052a374417480fd20c206f40e18daf106e3672494d2f1206e24a2979c06100ce018c6c481551b5e05b40cd8846a5e3019c03191c10b22170c956892d925a168449f52ef8082067c0994179808e05e2884c1a122113cbe370857c89c71c3c06f80cd09c63cbc2a9491588e62452976c6bb0d514bae0ab9089a11201aa974c2c701354b9e1f98712a5cb088c13552e38db6164a251c7d309454b8637292df8dbe164a96ec47f08ee3762399c7330ae125664ac92db8b7e482296cc0dd01b61c7c1ec52d781ea0ba440190610e6a001403550cd80ce4334969d2d308fe4b5623e8f98a5a73e3c968c4871f194b2e6a384851a654ac66a284831a6547fe4c587129d273a4469d461da58a187474992ba9b1f363c2a9498b81be033426f92c50aa524ee47b859b0c9e262a47bc8f7062224ea4c5c98b062223ea8e4c0f500ce019478b8e27007a0b1c8ff88129eef11f423f8f770bce3b6c7cc4f779f3a0a547bb4f158e3e037406d80630bd6179c78a8ed1102a0d8c1b283d91f51436e1b183d8a19b019c0308ddb1bc211ec6ef50018e5a1e6a7a4c0cd08e6037c2a98027002e363a797c01723923a7634187129d2f3fa4904474d8e9a0d52749cdff2566196a748c027002e1bb437584509d1f061c86649159236245421189309cb71bac3894e07a11242826e5c7a306a935ee03380651e924ac47a34c1d9e5e121c7964959983a019c0308d7b12b23a4c2438e9492b301840338c1d1af63a5c23989591d2a1214747806100ce35ec0318e5b1d2a056c2f4816d1cd231fc0138017206e170c2268e9d09c2398c0d790011c1925667038c1d0a3611cc06f80cd255a25942ab864b12b2372c2cd90371259372e95689650dfe20c43e78489083e10942bf892c983b307423c84731d22436c6e592a4a1b711fc23e8e989d2311cc60e847908fe11f47484e9d81be036c0668023032206dc36490da9d233a7481b8e991b96179c74892bb0e2540060ce88469c0f01842e98e07200235f2912c8310dfd40062e992ad01be036c03380630b42165449f85911f7b47042e84fb78dc21b6c2c74fa78dda4a92712c6ed0d91381e1138e0708fe40647124f5d8fa61e0276dc2951ee9397613683631cad389695689909c373ec487e8fb69c0f4ab470385a11321381e113847301be))) (q (q (ReplayFast.packedGroup 6 0x45c07a907705d21cd43ab9067052244cc7988fa9224e088c1f38e5c8707026c23e847f1e2a3dda0f8c95900ae054c031806103e205b443441f18eaa02fe96d809b017e20dc02b847f12b2054c23e8117038601940318061255a219c0b681e30bc620143dd81f11e960e7c47d82951eea41dc39a875722660f8a0f8c47308fe11e474992a4817f037c0668473017e155c356895900ae054c04d847d08f211fc03286cd03e2450c7a18e1b20ee0ba428086250e6a1f4434a41f188e6037c06680bf0aae40dc96640bf92b2015c0a9809b08fa11e423f81c308e6019c0318fb10b2216fc0f89019017e217a0f8c06300ce164406f80db1f7902fe0328f4b004e005c228839f072218ec4698e5712b9015e02b81cb0136015c23b847b00c202fc6f7847303e20e0c0138017206e49521c1c06700c616442e1894e83e3015c2cd9037128502fe4ac8057013602fc3aa81cba06e4ab449685950b36259205fc15508ee045c239806700c601840b6859103e2179c1c18dad037a04ec3ac876120e21d0c3e68777017e072a1c1ce9123fd07c642f92ad0b42219a0e5c47708e6037c06e806500c215fc6de88590b36219c0e588630c4a4bb46f941cb81be033403086230c7a118c2a98009081213141108ded09b2359a05fc06300ce164423b847301b601840138017017e11644318dff0dee21642c785950b3607c44338199033618dc89b84511b35015e4ac8117013611cc0318061070a015c6d9816d037a072c279845909f23804431813b1bfa37fc3ac884310b21d0c6f88421008e215c11084d91ad9072e1c2806112b2018c02b816d107e36cc0e181bd00ca01846e18117052a375417480f920c1015e239806101360e0c70084751be2187406d806112b2070c08b838501360e0c70084f31032379c27180dd21b6070c04d838300c238044ac8117070a13cc271881501b6033410e86dd043e1f5c02b906f03961f141c888d28faf01940308dc305d21f5a40ac0611029206603080db019a138c10e86dd00ca370c02b82f106ca0724837881581fa1f5e14a8dd48dbb020c0428d6d035a3682271c06500c2370c02b83f107ce37546f382e901fa0d940e4906f107e0e34420438380c230ec23980df019a1d542ab83830e3a1b721c1c47301be03344ac83850eaa1544262855700ca01846e181170386036c10e8199070635b402084e30eb21d7c3a19059013203bc6ea86c31c0a3f0c144929f1b71138e03080651b86037406d9133027a436c6f3438380c230ec2398382870b018461d81c30136256423980db019a053c0a88db3070a37c423a8e0109c61d5410f44e387ea1b742bf84e28dbb494c389438580c225640a88db3029e30ec0328dc3038611cc06d80cd0fae380440a821f07ea0f9c6f383650e2611cc032806325764b142bd88d70dba1b941c2481588e601844ac81511b66187630e8061187636bc38947d780c230ec3aa898b01be036c06687d68387256403081c3102a054c0aa8de0902b026c03180611b0a11fc76047d79bd2155a0e1c1c321990bbe3fd9224838701840e1809b05de4b746f042ef80c2070c616847301be03349518f49098a256403081c308e630b414f8d650082018c6c281170eaa36a40de8221214e1d1214fc98b01be03342708551233e154a0e1c1c301e603d4075809b08fa11e4239829f1eca3d7c71888151e010a7e0e180eb013611e423f847301be033486686cd0aa638fc2708f888387256401d81c300d5089e27c92ce8387070c86641e587de1c4a0e1c1c303ca11cc7488473044d079639a87570e6e256401d809b08fe11cc032806300c2015c0b5883f053e3c2c7608f3b108620640de81171f2a13e420481e4853f256403187350eae026c23e8f091d7e06f4134c1170275079639282691005070e04d847908fe3e2204dc1c300ce026c68b81e508e64b4c113c7552549026e0f281c312b211cc06f80cd00ce018c0138017052a089c14f87d71ee6121c7b88d8f00ce205471980eb0076131404d873700d5026e075806700c63acc0328f330076008c3a1809901360a440cc819f1e3e3bac1628d9d1e9e449c90f83651ed10a7e23982271d2207944ac81c30076019c013801701ea20bc0a98117053e20546bd82e920ee1cd439b873d20ce416c39687a105223074111826d0c460bbc272887f08a21834122871307ea192c49d8d4890ff0bbc06d80cd002e15b42218133033202c415f8315062e0f743568217074a196a177c0cd004e005c059844d03320bba421c027002e135c7f191c108990a7e417815301ea00ec2398067108635ec83b87350e6e1d5c3a1872d0522307414f8e49090e392a14fc223004e005c14f82c7098a0914306844e9087037c0668027002e363c26b84c502a603d4748803b00d61cd439b87570e860a448e482e9053e210c3648ff6853f019c01280990136067c97482bf05860a7c76f91e51e31210e03380571c9a391c0e59220905f03d401d806708e6018c766848702c23b2c03587370e7a1d0c3d088151c2620bc262809b058e0a44752482f80c6019c0328eab05d2037c0668027002e154c22786ad0c3e0c5c1638ea4902b3a441c1c0df07051df6163822305d241ec40a83dd0e8a1df43c18f1304d60d441b183a6902b0b1c04b429f80ce018c7528f2b022e44ca113c1e50386019c14f82268f1f) (ReplayFast.packedGroup 6 0x62c0734c8b991635ec58d4d8f8da236261808cae998b33142ea85db1999361e17f921f03b2008c0734d7b8122063415489350069322e5718c8b031a2cc2645cd65031e073c513812d191632142ec8c709acb0244152818b130e039a6adc06300ce164a6a4c3010d4d33fe1ff83fb039e0e7c10c4c99993217542ed8f110ade39ba64ccc991f66175c7874cdf80ba03f40e6836509ea41ba665c6f30e41331666585d91ab532be31f86aa994716542cb8abc993315bc74d85d71cd514be07b852e992b16948b84c6181ee440241cc0ef10710e160768384989f03f48f44c4781e6437a60ec0f7240d262e0e4905292cb0bc483f4841821a21022f1c67d0bc5257608c92ee8087010c97449598dda4a024a3c2070be524ee0209146904f03e4413482180722082350c1db0d4107c60ed81f084430104110492f8cfa49b2494c1e120f923ee0ea911a914b0e5c8d0481381d6204a44ec33f076121e633c91948b63076c2d8485f8e2e11521d1c3a324611f7e0ed91368ee3199c81244d385fa3f6a0d3c77110f202d20d1c0890106069c63081a709a619dc0d1867912e6233442f8089010e19f4452823f11d6131404287df1dca3c6c02780b9030e25323efc1a709a619dc0d1867912e62334044867d114a08fc47582b309a2337a0d3c4d30106021c3318c4f09a6198c33b81a30cf225cc46680870cfa229411f88eb010a069c4a685b31dba4054268c04f04cd069e044808310be021c45282cd0f2a1f74268851b11d61dbc26287df113a069c424894c834f02140418087110a02e40d3804f0bb23c7247cc63f0cae11c243cc01d003e0adc07284bc8e471894391485b830e16ea424c187101316e437283b68fbf1c3c2f7477181a2034c15b80330979134e0d188cd10be0224041808713061dc433f896f047e0b343ca87dd09a6252c20f8427236e24da3cbc5170602039a3c9d02b06a91dc64c186831145068e0d189888edb149c2ee41a3919a217c0448083010e19f433c81a3113625243ef823f084e0b343cb84d2834723340d1876d0cfa1e4c42f84c50e1e022404180870b661dc467f8c61109202dc494810102060eb41ff47df8cf219f4041808711362524495823f22d220223cbc7970fbd212638788cd10be068c3c9867901060224269915f113a134428d8809148619f426285f7042a02dc47d8a1b084e21e4093885a90130224041885f09a6107c2bf479390be1e4c4c4867d0cf20224041876d03b644dc47c84d3083e25f4213857d12891e4e3c9867d010a020c043894b11d2061c65182d5188d1e4e4c488ff0f2646d433c876d1136061c42447938cf21e4c404876d0ee2226c4a4823f0c211dc60c388f28edb02140448087195e198c65141a3919a068c3b6877110be1c3c04480831252457c268893b113924a63ef8797125d1db642f870f0112020c494876d09a224ee28d85ee8edb1db433c867d11f124a63b686790cfa217c44e915f11f31f7c3cb89288edb217c44188f9127622748af876d22b524ee42f870f010a022404185ef0be6146c0f184d10eda069a3b8d17512a9068e466885f034622748af87df0f2e1dc2497c92f0cfa23a2497c8e90cf221223b8c771131219e4494c083010e22b4496897c9093020c04388e7125a22423b8c67d1311068e466885f0e1e021404480830bde17cc28d81e3021e0804106821309a21f7c3b881a3125221240d388829093217c262867d016e2122496c23f059921260428089010615ec2bf91c11f963f8c70e41a3898a23342b681a30cfa02dc47d812b025a212247dc0890106021c70486631c1d068e441899f0345227e47d889f0cf2228a494c85f0e1e02140448083010e24dc33e8679113224cc11f82cd0f2a1dbc3ee84d10a3617d40f1820d034e21e247dc6870cfa25ba44ec85f0112020c04389610cfa19e444e895b047e0b343ca87dd09a6107c213892f0afa15744a348d7905a1c02469c20d0be921fe0c387c490c70a94073485f90be19e4342891e90bf217c48e867b12dd217e431885f0cfa1a2448f4863810e020c11f82cd0f2640a41a9485f912a19ec4514843868a0df2420c3f1043920fe35a920b0e0920de82e806a905f057401d90989033101422f4815820a02da402c511060219a43524723a2961c8a3f1c5170ebb07842e846cd80721b322d8c1210b6104fe3ae813e8faf088c178826a8fa303fc8a047c58aba16e2302c60500691d862cb8fd68eb31c743684747876e0f6a399c62d252d1b76117901c8d9b03ac8fe806a8d4704842da83d48d43143c2d985d08d2b19ec30384b10cd918f638d8e9c8c6f00ec8fb43798122018c1bc837304661b9c20d80348c3b1a8407286a28bc70ab416e41cb80a202c20e1c04d093601fa05fd2830e01026e31290f280af037c066806500c611cc4ac809b0386015c0e5847f007611e423e8ead1d8e3b4405f82951c2a3ad407585e30aa243f42628ed50c4a0a4475392e90e8e4a7a2f1c06300ae026c0e5847f08e611f476884791d8e262c64c92db1fd23b4a0e5c06300c211cc6c6847b08ee362c6c3898b039648240318061183e3fa2271c1ad0165128e399870288b31fa42b84385808244221c1c4a30fc50a7e397870483e316cc0c840bf9d220a7a02bc0bf0136015c23e847f03e201947a5895903864b6c7e083830bee3b6c0328f4b02a6)) (q (ReplayFast.packedGroup 6 0x8fc0968bff06b204b46ad84250ca62e12665ce6b0dfa06646654f0f8dba3c3a789c3350eb13c462a285f49e1f0e2c4214f0183c60f9277dc5450bdd0cde19b90b89df308fc9554615a38a185277bc2130be53bb611f83529dd72dec91c4ee5884e356c1ac4ee199162a6a76fcc8b17d53b767ee85b8947728ec5e54edb95c604b45fb8ba9084e356c9288a9e9dab14440734ed3868a0f0c1d94ecd8df2210a51dc65517fe3b343259175147632bc52a4ecd9d9a3b3e32a8bfe9d9b192c7668c5722e616d42c486d30e261c6c5cf8caf17cd3b366458ae29d97013c0594ec986560b72763c59724713b1628285ee9d6b1fb42bb460b8836182a04ec64b01393ace11d83529d5b141428886d098a315ac0c685b8813b2f2c04e8c5114ba2fdc04e8ae31752366e2138d9a9bf7141425e4d9b825a35ee1aa8d5b9bf61ea2657c427017d315e209850d097931460c385b9101215ac20c82a9097a3ffc05481b493a3095c16e495f881a2742422c345079e0ec20d2c3b103b2064204ec09d1012062c0d285b5108a018c03380dd12be0ec48d383d892bf202403380630b6a4b7a422c091013a12ac404818b031a12bc85882dd05be02b41238034834b12ac8c0832f0db20b7c1d884d9078a32bc2ec409d908a356c04e88e9013a06944a5895f22e506960d28845929602720d2d173075a12ac04e80830122366c26c81a50e26315c75688451af6043c0888c4918a20f7c47f4ead875a12ac04888451af6043c08883fe834b06948b94d9ba2e6063425584af055202740488845006a35ec05684ed00a60b8c0868d9b034a1c4a6cdc0831b362582755c5050aad3a9e0f581e713f12de6261850509d9242e4858a2c93b7276c5bc85a713f1276e2d085a513b53a9607183d89d3f11142be4e9d87160dea74dc52b0bc93a5e02b8910921f015c4874e93805e0f52748c43904dd38e671c87009c87009c7214e6f8dd21c5c3894e6b8a8a1c6c2f74e658612397684d86fe9caf0cac1714e4d883e146c1374e4983ee039a721c0df098538e641588330fd220048bb4e338dee18d22bac5751c4f1fb44064b7b8b2e166c5bd4e1b8dc21b6c2c44e1586fe384e0eb8e0f823a0642698cd310e05382608785569c0b08ec6b8cd710e0937fe41587009bfb04b40f581aa9bf71fb42ba4c43864e310a6face8d0d5e3a226f9d2171af137b6096812b1349027604e8be09bd3159c37347b986aa1ee41f24de787ca287650e87009ba348646f0483985d620e26dfc6e9239536e629c85110eb1027604e8d5b815e06d48ba84ab095e06140c080af1ab636e41714d5b8122356a6dccdaf065242ca4e5c12b139536be01280dd0579356e1148d5a9b5b0cb41714d5b84aa356a6c7c6e923ad361e070821e813b02748b94d65864e0b8a6adc2bd01ba00d2698ca1d207533fe02984ec99bf10ec2764ccb97fe2fc452e8c8b8b2e48f2636c4471703098c310409d813a2cc44afc2a9031a12ac2578091130e35ec01a8547014e36b2365c1cf01cd17661978758813b322c04e8b27095612bc04886cb12be0aa40c685d9006a294622384ec8d9712ac048895f1af62b645dc8a5117ce04b493a823b1b39027664586cb0139274612b86208d970694598464180ae22c22ecc2a9031a35ec01a811104c60b8a0d2c2a9031a069425584af012219043658557019a17623f7c5950b2e2e02365c1a50956150c6b246418b6a12ac25780910a8215246bd80630b1517666d78034834b06943f78091095619046c384ed0b6a12bc2ec89d118da332c365861f05c531b63868c6d19be44ac6214cdf864e0fe2636c70d25ce310e12b82e293a31c3491582bd01ba0bdc01a82e3023e43fa485c1e913a117663f78451227617620d2c2a9031a13b42578091034a10e4223890b006921ce02b88729217015c48541a589da12ac2578091034a0aa40c684ed095e024421d92090069289e02b8902834b114400b80531b3a35ea097c1eb034902766ad8b1b1ab619043f7809d095612bc0978a27187f1b4c3894a278c82155c89d85b511f2164a097c091095619046c3913b0b6a12bc61f8115025e31b45718a270df62c1462183a7191301f40b64c6da2761632326c22f05fa0af2097c64d0fde0244379812e988704b40f58e64825f1ba40974c3f8c820c9c67f47ef803a006c15e80e1031d190606880cf057a00bc0c7409d991613b46ad84ab095e027421c913b0c82401c2c846418dd644ec3204745825a1fbc2bb46418b6a024491482bd01ba00d408f86e70bf249e204ec4ab191613b46ad84af098a02722ecc48f0b2104be91482bd01ba00d408f86e70c82182a08ac1cf04390276048871315c62c6c6c3913b057e045417b82bd004a08bc07381cf1b361764020812b025a049404e874520e2331463641159b0e1144239913b057e0b8c6c782291a920af406e80e105ca0bf401a8115187e04bc095812d188602743a2907118da331410e8219073e0fea636ccf71a6244cc64b4c4398ae318c6348c511886337c6264c3f9912320c63d8c3f191a31dc63684f501e20734357805b0fc1356e64585b5095612bc048818d05521c4c6ad8d7b006a36b46d7c11104aa0b8a6d6c4ed00a6367619482e28bb3322464185d918dd366e6318c690bb231226adc6d31ab5322e25584af0122136405680a71916257c5938d7b854a) (ReplayFast.packedGroup 6 0x148c5d6524181a6038c10f4e4984063922404c1d307ad1af62fd867d0ce6144412b82dd0d7a202291bc0a303653dae2b585b892bf166c568480985ba18ec7f746398bf619f4156866f0c72257c0c38809076a0c1c0f0911892bf3dac4af4b5f8a563f045af4f6b8cfa0ab4057825705c118e62fd867d055a19bc3398091246e257c375922b055a17ec33e86730cde144491380af24ca3dac1708fef0c72187c2ab84eca46f489c375818710120ed48c08ffb06ee18e474b495f855a17ec33e86730cde14444af84baa2270f14889522b8cfa3f9a913c0a3065a0b7a912c9f70b3a2dda910c3a110bd487e103853f0be127be4dc85a7157126ae4f7859b0b3e26aa4f7ca790b4e26b24eec9ef0b36167c4ee49ef93de2daa88fc58f223e162290cc3a71a45482e1779276a40f015c44951ff830e16f28fec0d1019e0f628fbc273070147a6263852ea3af14f42a6920ea297107c05f502381ba3e865f08bef8b8645d256cc27f07011b762a3853701cd037606e8bf722961b7419f902315b23e845f750238dba1b942bd902323ae47962cb8bcaa3af408c8eb8f17153d475e36e833f15c5402e0f1900a8c0b1bdc37386038c06181236ec6dd17e147560c383b2a39710c42be518f87160d6638e83588dbb40dc36e50a98492096401a46dd97c2463c85486dca31f2f84811818720262f2c2cb91c9153e463c78b8ae2a393061c1d9908b061d408e8a58bfe8dbb061c1db90131ee61b740c383b7046e00cc1d983c722ea158c2e685bd20c2408c25e51c5873e46128dac46f0c69428637d90a0a32b1a04276518f8712400a3a0c7bd0e8145de21180be96c3109c2128b60a2e302ac0db516982560d528a5d14b17c1459e2128b96a2b31a046df514b830e452c8ba85630b9a16f425e801f16e5452e0c386e90de648d42b185bd255a12bc8a591472099452e9138f72a28f02ac0da481ba3b6206a412c8250d69450e0c39240a28316342c785130ba144de29284cea24f168c5b7511b821e087c0718554a2131594232841ca203159437350ff80a206d2187c3b723aa0eca185c3110d650326187830b0191037632780dca1cb1c3c20050198a4e406206ec0dd17fd21fe28784bc81bb03740c3887f22ea16fc5f88bcb0b2e06c40f18726a183146c2df85dca1430e4482340dd8ca20372808c38d2331390e1cf8174994707b41f240dd81ba2f7a5b9c1b1036a040405a48438786210a4fec01d0066113206ec0dd13fa2f4c2cb91830fd215c45cc842116e52ec6219862093fb21fc5d845ffa1ca2782254c5970b36167c4ec40dd8ca227f486090230dd61a148c090b9095245d42b183130b9e16f42ab84af14a203741e28e9701cd12a64fe90c121c22de4254843301ba0fbc0d844a98d0a1bac8c090b916f2408c2ff86211c86404c148828d0dca1b7c82684a9205a0fe407080e521421744808858889530f141e380e70952328a528c685015629425bcc685003e02ac2238b78a1fb165c2cd8b7ea1e7128c5da50e58b3216745be50df977e16845b850db977e16944fa50c1830e2f82651cca309d6107405290c09947411427384a901cd17fe37185ff1ee503761d983b500420d2c06e4abb95762af456e8595159d2aee55d8ca30b422ae255dcabb0b362b1a4fed0e10c961c824f0c9fd13c216544f950cd8a1212ac27350b98116024406580d9246d42b602b8854804302340109088a15741341d85061804a08e415780e681bb037483050a9811a00ac7b950a7821e411282fcec11e7637847b38e8b1efe0bc41b2815301ea417a721c0cd1c85428627584e7035a155c072902c9c87037c721855709cd426e2ff824b0c4142662d08abea07340e491681b481bb037415b508b83a606c2844c3b3076a023c826507f811a023c1da50778196035410f9242a0c3413401a81831ee5414e069922ca09b0d2c1a68034a07f023404581b4a05717fc11c50258a563f1a80ec1b1036a040410f4b7996f213aa803c4eb020a155a7edc31107c13f0e1d887710dcd21fe5f0855d10fe061c2de850f0afa110c20684bc9f83149c2918b7490871bec42147a58f4a0d4a787c3c323c61bec7874fbd825a0d523dcc12d03d60c443dc4fb9a47a29727d9c09518953ebe11d875a9f4b08fc909409d813a2f827d1c1eb0bbd3e8651d8a96813b470404e4f77815611142764f73876e0ecc17f82b69ee31bb47b5c6812301379e0f58de69ed31b8c1d84f5b812a45627acc6f70dcd3d3e8c7860e9e930d141e683b09e8f1574029857c9ccb399436845d98d061762397c3090e5e1c027a2c3d907613c061848f009e7f10642c44f3d825615ca79bc595084a15c2796c5051e593cce02984509e63109c8dd4ecd84ee3b32796c545097d027604e8be09db704a44e2409d979602748ba8a5d0d0219fc3418eda9d6b3ad44064f2b8dea0e3c1be4e6b83c6459a51dc23f1fb1194e11f92748c8f0ee481f409d813a2f2a1acc33507f5027604e8a3b06b2194c3238a5c8ca712ac0c388490b721b8437290130766188417f84db056e06cc329802524e5191e51d8e6b0c8d3c7e1a28eeb8df20e02323ceeb06b2191c5ff4eeb95c604b41ac86491dd53c762b1926a9e3716d43734f1981c2085a1acc35922ea297278bc23f1ae13c560c38edc9997195c55f4653814a06d21acca3b013a2b8c6658bf7153e)))) (q (q (q (ReplayFast.packedGroup 6 0x36c283dc2eb20f50096019802b004a0074855538f8ab603fe37d81490b1d012602480fe9e37156c8c64ed79e360eda0f8c67d055a0ed41d886e3023e07c433948c9a71e232476b53958a8a139a9c9c69722894e46047830126514e3e0d08ed68e4714043914ed986020af2731c5ef021e17ca711ce23193606846224e23833e066c6244e199c32067c0cd8e229c3338640d08ed89c1b398c706416982d21c7c9c6c2970801398e734819d1cc54e2e280840508ee40d276bce210336385a25fc5c3097d23260cf8ed69153207435a483b92ee22a411f88c88eeb20ec3ba5389a4520ad29c3c1d9075a0b029c2c50f25214e0e914901e89bf1c4c26f86c70222154a9c0c7770fea16a29bfc7c10b514df620484f908b94dee06780e30aa54de638f85f6a6ef076c0c75375844609b29b9c67d1cdd4dc608381d1043d4dbe38b85f6a03b40740e881b0a6db041c10f4b55a6da2d544e981e914614db69b68a5303ce27fa9b6c1ed03d626929b5c50309ee177299dc67926754da694e829aa6cf1a0c16e5365873e0d629b1c4b30b793b162e28ec50b6d4d862dc85bd0a1e10348899088a6bf05240b9535d840a4712298c4f10a6121fe029826688371b842dc85bd083621fa9adc6e50dbe16329acd359135e165c4d64a99951a2a642cc89b2a6b316942cf8a86a6af19ec6c74ead9d5a1a64336535583fa4d4e1e583f8a6a30c9c2f1534f897216da9a6c5670b1d4d2e1c6820507f10e1e1c3903ca24b0e1c8925349865e4d1e38e83fea3a3014c5844fbf89b2474227dc4fb09ea140c7df4b4596a2402c5a2502d87661b641da808f0e2619ec344902ca68b42f42838588a6870ac415280dca0e7073c046810f20e54d060e7818ea16f03f485b506583a641923a4c0590e914cfe27f92a085fb023c17e80e6a24313e4204845a857312142659120846f0ae415a82370cd9311e2eb81c1188d4cf608e81f0897b141426c88150166007c02785e309791d4e01d87529a93101423b856f085119a63348d48a67717ec33753399e760d947bf533781ea01ba99ac6010fad156624f851b0e0215642f05333830e250e37283b2800b1bcc002413b80c601840b64005800a40dc4a1400582764b6c0024fa383c605b2002c00511fa1bec00289690e0620cc40086df1f46037c06d806700c62224478859123921742998c501044640d2997c66909794cb605f8860a4df107c28d849e800b04ec0028e9701be036c90485d1236e107c21e8e8b817e25ea002c005119506f60f1900a800b25a409d81bd241216fc1ee806300c249bc997817310b24cb42cb80571d163784760812d00094cbe1cf8868a4df48242df806300c2078c996926f02e14cb68058858a4df078c2df900b073e2162805c5970e4d06f64b4813b241216fc03180610b4a1c0c80587b282771bcc4c8406d873e05ca002c0f3037a07bc3bb873920e201b4002813a8aef04b42bb51cd8dc61b6c1c051638fae0ab47b447d78cfa458a394c2230e521f5a627c2ed189d44e6057913891a71c7c4694c6d8d1231b28cdc6852335010e0778042928f19ec937493b8e2e251a076c0ed12750e5637a8717072a1c2a3bec0eb0ef941be02d906ea0ab1c7c8e64e0781e6381a81ac62520aa026a46bc483007e01b2025c04b20690cb68cf80dc863b0cb418e80e6903b235c40e532b86860d72994c10f211945be8b78700a64f049c45d521d85f64872992c21507fd4c8e03e8b7b829205c25b5cb7b16d616845dc53219d1637840a98ec09b5b028c6d641af80a206ba98fc0e101c61a9a98ec08b012213aa98dc08d012216f298cc14b0b1e4bb42c653178dca4692967d127259d4c5605284e88043023404780d501ae44640104123a09a00d40c18567024503fe07f80b4a30b08348c25313a27e039a988c27304714c3e1c8926ca61b08340db530b8cfe396a984c1e107ad4c1e2db85bd227e076c07353059ae22b5a958c4492561361e0688d86a607073c1ea5301a46a4ba401a52ff806a060c8444123828a048a880c6fb22014bf617082e3063e0af297dc1d3061d4aa62e191729d433a849548da8a53710d494d4de98dee37a297cc08d011e0eda749ce9305692c260488b08a5ef07841d952f5a24e49fa7b5c1851ed549fe2b1927ea5e7434c2dd42f785ee0bec3374ea385ee0ad2736cf271c7e0b1c7b34db3867e0d726c6c1d7023a053261ac1d907a92c2620680348f6b165c58447b39b1a39b461a8d7c8d271a4c3da87b29b1b36cc6c6815d1d4536ce0a881531b654bc620c84ba8d7b17ec35e4d839b064822977c1ad02e94bb62898470a5d315ac0c292e925d721fc2de52e98b6e16e425e81851ffd4b760c085b8a5b3148c26a52d7a58a0d7237cc6f9224e1b9a969c40b25892c262d08b08a59f1bec6f452cd8ce61a6c15a52cb94f6165c53c52c586820d0c01a52b1886a4a92893c347224d436602890d894fb29f454c859515191aae06880d30d551af635e866ea24f0d2401a49d7a24e275c2d28b66a24f167c2cb89d885430bcc15049e1829a16422ffc5ff13c2449c5de52ad830a16f2952d26706be0d0401a4943928626442cb8968a5471bec2b383490dcd49567e4857aa1fb495486fd0fd21bd4a0637d9046a4eb02bc274526d82920dea92acb8b17a216545fa5253840e17c2928cf7f1ece0f7c7854bad9712) (ReplayFast.packedGroup 6 0x15bc099813518b2312424c81bb18c2318a09ac6cd047e0a4460741338dd61ba49cf8a5881db326c6228291052a03b464e82c71949004601d80710e6e416c09981191815000603e8473028e053c36986d705724e8429e81350b1e059c0008d17185a00ec03887350e6e1f0c82d91211a320044629895d194e0a8c99e40118a1e04047df8317093d000609a853d00fa4e8415c84730dae15bc008800100060024003803b008201146198c311836309424c810104fe0a3461c821d184e30ac27981ad02f60ba481a80fd08b630842de8c3d0f8e1f8c84281c5185d004636b86d3026a163c0b3807d002230b20bdc50f09b60da2008c56f026a14f415c807d08e6051c0a780710e6a1cdc3e187430022127c699810f0a1223ec2aa91210332131469a8fbf18b203ac04c401180fa0ae409a814f08e601c439a86d70da6163c0b3853d27424c8c36a87110932004407280d309de17342878517043a0f643368199001a06b40cb80dd057e2084629400d8f8605ec890845b1a9a35446978cad001a03dc17a81c50e9105ee02c8d451a86352c6968cab01ee0bd40e29154802304d436b86d30b1e059c68b807d057204d40a7847300e21cd43e184990c8a1cdc3a187630dae1b4c2c78167264614f49d086eb0dda1c4418b80d101d2040408682030a9a17a422984c509d24cf40088c631962067c04c401189e6116c0088c0b180a067c0bd45e9a242100c206845b09e635322a6c01d00a609e414d43178e6a1f0c2399121043a0c5c68c83698dd61bb4206929108a616cc87f431788e6090c26d82a38d4206d2121c7c32242346209ac1350ade14ca09ec48f186104d6151803b0546051c0f18473029e1bac37686ef00e21cdc39d905b0e5a1f042d58701105620d440387bb027a2b345588135159218443c7800f048504f603e853d0b0e05c49918473029e0a8c038873b0f8216ac15c8701106a1eec41487ad10561e8c39b905b0e6a1d5c0f1854d0b7e4e846048117027a0c5c0e48268862f078c37586ed0e220da408b8133033240ec10e884106a62d14080823b047e0b8c53842a380fa14f42c381712646051c0f18473029e307c249828505220a5408b8c39184e309461580fd062e40143e0913321ce16ac6178c2122de479c1518c28862f03f411182e90dd61bb437787850f3e09ac1b28c2f125230f43578bc3159a08fc18b454d8dd21bac3768af1177a2edc5a185a922de02fc3f887c1077a011c3ab873b04d201c460f453d80fa11cc0a786d30dae16242c681670a7a30b46928493007601c468e873b0baa4dfa29ec56f097d14ce2478c12897f123c6894323821a0b8a15cc473029e174c15c85e9064612fc2d487f10fea1f043ab87e50e7601f424f8473029e4c8c2c38171052a14cc6498c97183e03dc46b453384d2072405e80c500e630e46178c2b0a6624a43578c3c897f0c8c2b78c128647123c15c81ff040e1b4c36c86d72646170c2c78e13061e2c9215cc70d0bde1b4c36b84930b11051e7e182b90cae051a15cc2132389051e7e1854d029e1bac369870d0dda1b5c9ce8147215e14f451b80e7064612fc2c685f31df616240a2816702ca081c225818f255223e47f6801f0166314c6538d191a2630b46818041033e03d415c4a378e1a07fc2e585f28a7b1c342e4853d0bdd12fe7e185c3028e2c921ebc6e90dda1bbc573812d17a10f4637486ed0dde2dbc55e812d146d051e9ce83d11f86153436c870d0e224be41d983b1028e172c2e485c301ce42cc18082b10da23cb42f493bb2769051e36c92f90da61c3437786d70b1a17cc2f78147028a081c9a28191056202742db43d19f8615341e88391276e1b4c36c86d7273a463482385c90606483c1eb43d19f864edc1e8939d097d0f4636c80d725f20f429dbc70d03fe07842f944bf9f8615343868711097e4edc7fd93bd0da20a5414b8170a77b17a49da53b7897e1b4c36b858c897f3f0c38684bf0be6081c9db44bf9f8615347fd84bf2777161c9dd44bf9ff61b5438687110a1e448c8fd83230cde1b442a284bea7773f0c2a6814f0dda4eec9dc8b710ade34d46998d1322420a6414a87cd1862341439f8636a7771bac38686ed0e22112c2a284e90bee1b440288207065602c29dcd3b91a66344c23f829918614ee623b84851a2e0a6461953b78daa1b4c36c870d0e221bbc36b83d307b20c3c1d68323060e19bc36885e90b1a02748828e128fdf1b54388866d0dda33545b587eea76b05b414c816ea68b4ec49ce86d30dae4d14073454d8a9a3f0e32b93b48a9b1c342a68fc28fdf1bbc37486ed15761bac53e823f178a1fbc5f44b7b87222dea9dac6e90dda43f29d9c6eb0dda432a852c70d21494ec636986d703aa07442c6528b8b924a2a9d7d39d0e1a17cc2fb85cb0a75291e37486ed0dde2b3c4f98127148d4eb6523812b14414eae37686ef207e212a9d4c5970b3e27ea9d3c2051c854e963378b30a6470e4499153a38b0e17ca9d0c6d30dae051c2c681d502d94e7e37586ed1482165c52750af8db242ba9cec6d30dae018c033858ea73713a422950afa5f223d27e1c2110bed1f7e0e790ae86b30e5c1ac4617875e1f7c7e144c3883216bc26142ef85de185a9ccc23b1fb14b3e2418f6ea43b4b3c01a4a678a2e4872531ca63140e07ac53353978966216a97bc1db25ed36c607a80f901fa)) (q (ReplayFast.packedGroup 6 0x1bac37486ed1a26196c22586230336345c23f8c1d00e2347439a84d70485066e31193b30c5a18c402880531a5233ac6298cd5253e03ac41b413d82ea078c0208147000200440a786eb0dd21bb4377856f090a2dbc55c8b3716d201c45bd87350cb62bac7ec87c320ce188c8b7823d10320eec68b826d0c6233aa020c001027a01046168c310ade30940a386eb0dd2196c3118011029e1bb43888285052a309c615805d05d2088c13687810f0a1e243a187c10f9a066c18b848118720f6460d82e3058e010c2118a8887b3141c38681050aae154c26c8c370112101c3928117183e059c9d143178dd61ba432d862d187a30ac37687110dde2db45b78ab916d216a4357846f1476174c61c82a394f2155c2a780a705c5066e6188c3327722062020c13d184a051c00086eb0dd2196c31186ed089613146168285052a309c61582e9044609b43c087890e861f340218c1b00a201048758c32827b0a4461640418dd61bb4020847708f630c461c813389c2112a020c6eb0dda206422f8c3108061142008c6eb0dd21bb401b80070076010402380451862306c612865b089643ac8e3827f051a188c2708c33186e309c6158c3909f20ba423d874f08c1000603e800102ea0a44008803b008a3092008c07d029e051c000816d02ea42bc008828505220a54099819b054604f424f86eb0dda014423981c508a604c418b85db1a8a30e42f48369a16a01c218bc07d029e051c000816d02ea42bc008828505220a54099819b054604f424f86eb0dda014423981c508a6100c374870d0bee1bbc18b8bbd12ce258c2d68add17d21fcc0928725047a4aaa18bc6eb057302fc5f5413d891e161c09e8cc119b234fc09a81c11c0d0a8e374870d0bee05b485780630dd61bb438886ef083e15bc24f8587026a28fc5de8bb7158e4e842338a3b150e2c6416e80a310c504d666281351991066e239810509261264151804703350a8e6188cc119e2341469980f305d21c8c4178d4121c634aa0cdcc150ade0414202819b098a136421483d90f7e01c43e19121186d066e0cd80711846309c6128c2b04464e2c07c8c3d21c6142c6178555037e0f7c2e9938103dd066e39a873b0f861f0495085a909de174c2aa413380fa00040ba8011052a0a441428645072205b42398147029e04cc15184990336330c6608c230ade011c03887350e761f0c3e0933f0b5215642d5419b820a0664857806308e61b5436c86d703360ae4262853509b2107418b81d7227604748308035006e0f640388c31186e30cc1b491210f861efa1ecc7350e6e1f0c3bd83691a66448469a43698ade352421484071a850c5e6548c211956011c6a492c100e10ae608290af0e22205405982bf05ba00dc18b8ca9193e327411182b900e2308215cc7350e7a1f0c3d082b9224232b4402938b19690c5e082806303ae44ec70784bd054a4c4a151c14700fa00040ba8391002219141488295026606641428473029e1bac3768711093e0144098819b038a453c930845301a2034c15f82dd08060a8c01d80710e6a1cf43e187a10bd20ae66838cab0f16479c69642a3984e309461993310d5230f20e2c131098a136c0cf8c2b187230dc6198db10bb613cc7f89120833f00ec03887350f86067c8908d450bb613c4297419f9a8635342ed84f30a5d04c602886eb0dda330c611803b00e21cd43e191210bd204c46634133833205b4857806308e61c4424784930b0e067c26284e70a1a4e840e2813305460b740538863227507166668cc1184633240238cc503890a8e0cd8135184232c4659803b038b13d4297419f83321b5c0cf85b71c2607140cd8135184232b46588cb3195200ec27a91e8838b1b5c2db86ed1982331c7da8cc8833f066436b8c571fda16e489d85e3181a04ce374870d0bee1bac37686ef026604d45638bbd176e28ec54341358bae176c6ab41338e1a17dc0cc86ef0ade04b464c8d0514c62b6c1888ab28263136c22940ed89c2453a008c14f08e601f4000817501da00ec038873b0f821cdc3a187350f8600440db816d215e018c36b828505220a540988e2303ae44ec08e8e0f0b6e16fc2c38133026a06840bdccc32242331a099c4730daa1b6437686d7083e15bc02a841d0b5616a401a855904720acc0f58b4682631c44171803b08e61bac37686ef026215bc2d58a19148228ec5054131826604d40758130826b11cc62c8c5f091e448462e413181321e1c098413388e6337466c9121091e04ca098c4731a0a342424c848f224213246a240ed836e1bac37486ed0e22308c60d8291052a068461282e318560b1c5078a13141615bc05f401180fa00040ba816d08e6053c01d80710e6e1d0c008819f1c4603b40988291052a161c099cc5d19b61e1c6834131807611cc038873720b6046409890f70e761de40db870d0be605ec099848f026a31720cfc1b7215e018c36986d703ae4cf489d811d0b12119c23286d50db2123c1428291052a0154249811320c200d20bdcd3f188e3302008c4a1000206dc03e816d0da61b5c22b8011267a1622008c14f08e600ec038873720b61d0c00081b700fa05d40a386eb0e1a388c07681190262004487b85f70a3605ec07586cd0132133c3ee880d10464b1c52b8fc7145905ee24c8c5880230004711814f08e600ec038873720b601f40ba874301da046409881b70022) (ReplayFast.packedGroup 6 0x163a020d0a3063100360c38ed2800304c400680010ade010409580c70b361b4c36b85890a66278a098c00d000215bc020812b018e165c4ff85c313ed031e3748a04808f136408285050aa5010637486ef15ce1bbc375859f008226f2006c6ed0dde2b4400086ed13ea1ba402385d30dda00349ce800127561b4c38686d702aa057c0b085a30b4a2dbc0638c91197a30b424b849b050e01ec14993711a2e16246898ceb19aa0fec20293311ff634a2063c2991805003602385d3001a000437586e90dda1c4418480c70262057c2d28bc5179a3be454c832716920f9441287b70a36149c4038b950c1e02bc82141318002011c06386eb0dd21bb44f689f313e20c2451d8701135a20c441a83270e621eec4e786b50bb60f92063c6eb0dd21bb419580c713da27cc51d89ac818f1ba437685a30b4a195c5b740478dda4e745df80010dda011c4fa86e90dda2f4437685a716e1011e00093ab001a1bac37486ed178e011c5e88fd9147608ec0638a8e808f4ebc9d8820b008d031e376871106360b741538bca818b08342f94011855a478a006c0010dde1bb43758a1b0dd200342b78011018a04b405f89a2818b00442b786ed0dde1bac0208a1a808f1c3494580e680831bbc37480bf1385004637486ef0b3e04ac0948a20801b004400686ef0dda2b42008c6ed1491003660880010dde1bb43758a1b148e049c1488295147626b44cf85e313910006000839f002201f49d3817102ea083c02090af001a031438687110c8a0a0c13f8fc507f60b741819123008e09e2062d0af001a00041cf801100fa05c4386837501330a0c1fd400d802200041cf807d274e05d410986ef001a0c8414d823b013203142cb8a53025a2b7a062c6e907ae298204cc6e90dda2f447ec86eb0dda2f1a006c01100020e7c03e939d02ea05c40e88041041e1b4c36b80e7001a143c2c4400d80020e7c008807d001a1c341fd8175041e4e740b881d101ce44fc008807d008200041cf8175041e4e7436a86d30e221b5c2c48ffb0cda2f82006c001073e004403e8175041e4e9c020832707d64d140b88175273a0744073804708e6053c24f800d087610ac0a28ffe801b4e740e880e709de1bac36986ed0dae43242c48a670b9a143c0c88c2d007601c40068734808f1bac36986ed0e221b5c00e8033016216249a2850f2736127a020c011092600041cf807d02e211cc0a784bf185a34742b7804700e21cec3e085a90baa161c692401180020e7c0a386eb0daa1c3437487110022019c020807900ea4ecc04c84950cb618b4149829708de10041fd81fd040a47ec16e866f0efe13b462b87ee8133084c0b4816e80830e7c9d3817102ea0744109820f0b0e051485786e900ce1bac36a870d0e22196c318862d0c4611bc236855701ce0c841fd91fb222619bc0c792231a4a33ac6948d0319f6329c68c84fb038e0a82008c001073e051c37586d30dd21b5c68b865b0c4601040088175185a307468e8ff70b1101061cf870d271a1b4c36b81650b1d00060008299182100060a78041028e0004008813d0132031c09980710e761f0439a90670f861bac37486ed0dde196c1428291052a188c06281310ade2dbc55c8b690b52174c51d8a790f6a178c5b541318c4634cc6788cd90c5a04c49ba4133890a121c69b40c78002010409e8099028e053c37586e9018e04cc242865b0c6218b414882950c4633c46a08cd91a0a4a7c82e86368267053c020814700020044038873b0f821cd483380c70a0e04f404c86eb0dd21bb4388865b0c6218b414882950c4604cc6788ce90ade2db459b85a90622174c15141338dd61ba4376813104da088c66c856f16de3f645b4413185e60ba468740c78002010409e8099028e00440a786eb0dd24ee403887350f86419c32d828505220a5431180c519e6336c683822305d209b2062c81908c2117c67880c7002609b204cc14700221b4c36b80c50132059c7fb858c81331bb4375844b09c2131420f814f026211fc04c81331986317439b87430441026637686eb089613840db816d09ae13140a7870d0dae141c2c393a10be616dc2ab8e0f01d2388c03587370e761d0c3bc80991892311c63441318dda1bac22584e1036e05b426b84c5029e1c3437486ef0dae01c41e887350e6e1f0c3a181310b0e4e842f985b71576383c0cd8e230b2e28ca098c131044205ea098cc5d2242317a062c6ed0dd6112c262814f018a04d42438243038a471c0cf8130838b1c440e284e884871b4c36b81670b1d0716369870d0dd21bb437786d702da17dc0db8abb07a2066c2c48597267a388c5194135829e051c008841f018a04cc39b87430e6a1bb4375844b098a351423f8291052a090c6708d0b038a010c63140c58dda1bac22584c5028e00440a7870d0dd21c4437793b300a2014c27491cf018a05b42fb81b70b0e2aec09a819b090e33246318d5703820e120cdcb67025a28d2062c14f02ce305c24380710e6a1cdc39f875720ce1d0c3f3819b191e09a43168295018a339c85b8cd2833718c4311862d052a066c674929f1a1d066e021908118d504f60208147000200440a7813d033504ce37586ed00e201ac243847f01d63514699813318b9090e83387c30dd61ba432d8623183a4484230845f018e13fc280801304da090c6ac862f19ed090e37686eb0896135c7fb8d4e8337))) (q (q (ReplayFast.packedGroup 6 0x322c5e54ca5974628f46458b96822b158c08a821d0b9e16e264dcc9b0b6d327e14d8fc505b5327618d832909fd001600292ae9937158c8b9913b0b150c167e28279060a4cea64cc6df0b1d325e7628ada99274aa42e193410be932465e38edf14b5323e4d38d1e976f43a45db48638692218a505c39f141509ae178826a89e71bb42794269895e09a2634c6771d59303e0178c0e8d8704443614c638e3e3bda062c71f0189318638e89ea8d4b1a2491d46338c661a9262cc39b24b131263409394988f0cbc9b34c4382ca4dc2614c2f920c9309e2828fbe8cd3144433442fd80ca0bf2610c38d26a90086016802083af19dc9c9419783ae065a076c10501d9012e030804a983f0d2c8304c1b8ac64c1a60bc6772599305634192fc9823104c79f4c0f80364ba2010c0190041303638f92888f071a046dc44e38202138a007d0710f06003c8994c0b80a2103426d844e981307648fd4c0587da1c4a601c5b31ff9025e07791eb012d1fd63fa87118e2211fc23d84771bdd1fd63fa8c03090a12046fb4c039f56121c6f547f58fea3eb25f4d2c31f192f36382882b100e3d3a5e2c4270b2e23525e1c5a523124122359c80724ed1a3e20f8570861b0c3434786b2977b0c2428d86b4976f3f4406e4b818e321bcc8194b6f866608242004b6da4e2460a5b4c43f0af92d9e38f91dd10052d7e3448d5e9693483438046a78a2e1a9a5a2c12924712d0e10385f4966f1bac95c4b199c4e183a578c6ed233d2bae417837a95bb1c6c78847f58fea3eea4e8c687064e274256dce630aa617ba566ca711f8a0ec255ec44b08a201442744abb810601640758dc48d87142c3614ab9868a047c9a04a31969604b45184ab3a60e12dc0738ab18b9e4b7254cc18716e52a26339866d14f30c043544239856608e20abceff1d52055c6dd4a71860609e2533c3c3068a4662360c20f0d811d2633c874894cb158c8c84a63847e476a52cc7b50dc24d8a52bc325268d291e86e9102903b207435846c18666100235bc6c10d6e1c4a3c5c5fb0f6a1a143a489470452013c169878a948b019c9694a4181a23c6251bc101016d28d62598817203613a43718a3380a2441a510c479143f45248904a1980b20ba48344a1384e64a02399c7331d39282e107904a940f0e4413a83c924d912462e485f10a0e1642119c4650df6156c376843f0922449c1519281046600d24f5c6831abd275e8bc82610fc9273e2b585691fc126b638d91d2934f2d7c7e08b9a933719cc1708511252526662e392dc902f19ec40b46d38da6435215dc033056a0aec180869492cf18243da49659b9a3d942418f5e92c70e6c1b0495d8cfa0ab417048fb8a4e1ac246bc681233d232634182551cad218e1e18ed3023a0e2c1bf46978d2e4cd2420c69b2215097e12f91b0906f20dc094812b143d20de5228127159920be0488065060a3b52411c0910a1e486a410c70f07f5206629f84ec90274c844098e5902c23612409c15b02aa35e2401c71f23251fde70991a48feb1c442418df88fe718042fd865a81331c6404c8f2a8fe3073c10c47ef82223fd23f3c34323651f9634386208f9b1c7491d47c18d1a4cea3dfc67d055a19ca3dbc0350c120acc3dac4b321891e7e12f835e8f1702c4068810520360ada3c4c0cd214e043c8e884e88f0f041405847858d1249d21bec6e30db60df2394c0051b05045e08b83650e511dee30e86a90a2219ca3b3c08b01564bfa3b1c4ad0cf645123abc4db245901be23e806e8e9f42441fc47498bf61882247c40b091d170633e82e280e30444038426b86ca09aa17dc7f70b8101c617d908c80131e2483387cd0e6a117400480708d871b0c2ab473fa4520af2352c3050a2a1a92399c28107f1091680082448e5b06fc17588028987425c8f9400f801e09aa202c4050c4a1f2c82c929e80df03dc03744638a1e130a202c625080a1404231414182821d9c90046298c5618a2247c48f0e651c9605181b68e231c446f8847d1f611c4623a84791c0117fe2ff84a993ae12a42d385a113d518de4cc899b0b2e268a318c59f0b4a2eda2f4c8c91c15058e0ad816102c6394a2e8d359153116b629e89f48b57449c8d245a98b5216ac505812b140d16ae093812914c916a64d68997025a269a2b7c11720dd14c602984528707131c1c184c70a6111be23782e08ab3088c4b2454d876e07641d8453d9bda3b6c5114533865614be11d85e289ff174423080e689f7047c0c744f9803a00cc22844f38ab63d62267c091011e440a25fc5270bc912f63438c42892f022c047911488df0064015846e8927022c04790ce88df0cac133446181b20354048808d25e5117e045808f0e1e0b8222dc67d221d0c5e18b88f488af024404792948887025426a44298116023410281b287b34444338415382a63a021ebc08f011a445a1e8cda31c190e1606c80d70122023c72f4317811e02348de42e7a39e44a427442c78d0636fa151c14502e10a862218f2f233509b617082e31b5e42ca134c0310ad2090e2de93770b6d088616882f9076e076407341c7838a0aa485541c5806a0634844419f895617142db419b8bf600c4156834d0fae0b9c1db8511031a12ea0bdc08f01220b9a0b4c68708922e020afc2ad0bc60b8408180b2828f1c342fb413d860e19ba09ac51121e904ce84a8812826318d432d40c788ce) (ReplayFast.packedGroup 6 0x3c5c484868505b206da032c969121e056401183350ffa0c24032886510aa4ad42d0883e80cb015c0ac802300ca0fac953406580c6018403281531d6d0196487806300ca05640118335121a037c68e830900ce01840ab8ebb1d52361475f82f101ee1c8c5a4415792d2018c032837b11a205640118335121a037c68e83f30dda02c4030836502ae3ce41fb852712022edc46d43f3921e018c030887310261ff41f9890f0952056406f8023066a3474439806700ca018c0308855256a1fd47a58ed11aa64aec4298c051f510fce3fe90ad0162243c4398023041a4a9a058c159051a008c05880db872e0d82066d00f0cb502c63d980170ffa03340ac8023064e02c406d8867110e231c0938c41012a248c487891b07e60fc4926896903d231c206dc0db0ffa42b471380db0ffa42b40ac8023064e211c3d98017019a02c442c886d1d8e31044348969012a0fcc1f8924d10ad036e81b815900461ff4031806110da204c3aa83f101b51ece3fe815900460c9c453884d0eaa167c81b889681d70bcc07547558046018c030881307e21eca1ccc3990e3e084c1fe415982b21d543948023018a170c4a9415993220564416c6eb11ee008c06f80cd0ca2192c2a9855702b71a147f341598eaa23dc28d806700ca01840ad823b206e1ff4436829b10e6195c380882b100e1d3445f88b7109e230c2cf81590c1e20742028e9482b740dc0ad47fd9bda008a0adc75511ee146c011806700ca018c03089c310e60e7c14880570cae21b46ba8e731ce239d473b8e5501ea0ba40ad8723103a21923aac8f700460e5c3fe871f0eaa10023fec8f701be03343fe8fa70cae44342aa47fd91ee26444b4806100460e5c032829b0476096c28d87fd105a4b6c2ee482d92d2008c03180610b4a165c90488590b7e01b40f185e08ffb1ff43ff8807105a1bfc2cb8611126123f613082e291ef264474b865100c2019c24f841f1d1523c60958d7a91631a046af48738046015c513839f072e42b4458859f264e241443988db17de1ca2472c71f210d237e6f5835e8f9b474c06e41f58cfa19ba0f9c6810f99058e24c91b6817b07d405e81f282b301946bb8e7881b7058c0ac80da91571b942bd48938b8649e2011c057004626043228910804722ac011899081b7018c03081631afe05546b940238cb223c445589c300ae243c484839d052a0a4432092ab047e224c01192b3144d008e47e864100ae008c85680db019a018c030856d025645a43d387fb11be232c10b88e510e523c645586510c9e243a455ce970ca225ec455898d00ae195c48848e599661eca455c8fd0e0220ac40386110476239418483111156261c2f188f091cb1ab430686fd0c46395c32d48df9212240c307402380ae008c488413b918e4aac4ba402393860a44011813a9113107c8db40239cb2078c44491c10af6468c2bf841f0dca036c011819113860e944a788fd22de0ee405f83b311c922260f186571112270c1d2893f11fa1c0441a88df0f760f9418488f70bc624d247bc8f7112d39664e1839b00c64ed410387289ca7452c2bf48cb815e1a2417148899ca6232c4444e5780ce018405f926f1151232e033806300c21644465820702d9232e2df806300c225a47d1900a9113270c1cd8e5311121c0441587a306aa232a444c889025a232a729c9c3074a2642713c57f2346107c996485380ca018c1dc836506f6214a4e1c91b10d3018c4e188689c474ce47604c998dca326248dc06300c2204a48ac57d0dca0d72481c91b122a240a70ec51b1151383e40b86e12321383610492369c171b946d78e0785660eda6fcc2ad232e0ed4371834503c241f43eb43af8dce0ebc9c44ded873e37b2360c39f0d8137b60308dec826309fc0984df78cda19cc18093889bdf4a1482a4ded80c605c26f5c6e50af91b2e29c854909fd170616d85c10c9903c604686ca81df03bc71e80fd1c6103be07780f11ec9371604180891c3916be2d7850f25e136e637d858f1f6e1b946d8d101243936be2b585690069368e7cf86af1ecd360e0e9821c8b1b04341f5833a83a307442c64d798bf632ae6558a889adf1efc28887d69ab317ec68b4d578fb244da6a7c67d0c120aac337415382a6375a6a6c2ad219d09ae288932e827f07241b2813f04d51e5e0478796875707641d584fa81d703ac3914d49819e038c2ab4d45a03643048c845f38be63fe253dc59b0b2e29ea2e7c1890b9e45ca69fc5630b19270630384b90ce9268641b89a1025a2702330c6e10cc216f22cccbd10b322fd269bc3d3209a0c3a699c0d9096e16ec2de8ffb0dc219d2692c03b01e605740354d1d8222155a1c4c3892079072e27481cb09cd345e12b87e49a270aac30493109a170d248614cd58ab615f49c78cd51e3533de29386b499d701f49af4ce182920e448d24cd9808641e48364cd588164bb2666c50b0aad2b4e5698597158933165298597149132f68c38f36996b10e43a449a39fc619b22d6c511097505660ac8d6e8a7b14f42d689a3149132ce0f381631ae532c61538670938701840b845f3a5da3eda0e8c5f302ce07444e14cab8d3e45123c6c78d0eed2b3e5578a29025a2c7230fc0530c3e43aa4f9c24704aa00d23c6d0710f19270e73182170be5268e0938ad08253268c9d68129024e2b3a4d1c9f3134604b44e14c9b8ac6326a654ca5d17e2)) (q (ReplayFast.packedGroup 6 0x16aa110c0050441071e00281c68df3001437c41c5800a0712463c00522f113fe00284fe9187001485d48bf800a4a6245bc0052721229e00290aa863b001418e489d800a4ca244bc00526c1221e002907290e7001496b486d800a4c02434c00525fd048e002812290cf00147244865800a306a430c0051611216e00292f490b300148894857800a495242ac0052589214e00292b08dbb001436e484f800a475a426c005224d211e00290a8907f0014826482d800a422240dc00524c51ffe00292728ffb001485947ef800a47ea3eac00521611f0600291528f6f00148b647b3800a45423aac00521791ca60028ffa8de3001485f46cb800a431a192c0050649039e00280e68a77001429d4035800a00d2331c0051f91190611d83f28c5718f44d690228c2f0cfc1cd91d885830b042dd458b800a038c9bd928689cb001405791e104de44e483981b489bf167c22244a98d1202bc17044459e62460a0f8c5fb0dd6205c35c90e880c7018c32581f082b311140ac41f196ee47040f8431f8dc60d14494866e83e32ddc2b18b8500c62ddc18f8b8312262c34229841f095219540f844a996ee2e148df831e88a700149b1818b232212cc33b8c49203615243658841056219c21f8c00526c606348c884b30cee0eb452386711ff615241f7c0a109d10ebe1568f690f7d0c7e2258b7117062d942138c13170a018c33b89ad1b7e07c65c590fd11a906860028187228612e4844416786960acc1d8406396ee47040028167170a2ddc4898b0d00c617ec0d084b3218a0fc4159878b088e10cc6d78035031a4d8a0d0c1a10a9e2e24031864f16fe2d9429390fd1aa9018e5bb856316e206845c18063063e2c345c2816716ee12cc1f881f114fe28e41d78abf025a194a1d7cb0d16ee2e140d0806317122dfc5c1831f0b7e0fbc0b384b307e207c41d786db26c629fc51c86e90cf622749ab8617167628d40f583111fee1fbc65d43afa6c61ba425990c5102e0ac41d785170de21aa21f8d33323fd0fbe5bf8b7116ee2c345c590fd07e21c9c91c8abf03c604b443b8a38863f2e145328b7683432ddc2e1831f03422ddc2b1800517162e145868b7718a22dc4489918b0b6e28e425c83ef2472167c4f1874d157e3f841f9c39b20050fbe0028913161a04b455f8fe123610c7e0028b77170a244c5868b83063e12cc33d91910b761b842b4818b218a0ac436e83a1957a406a18fcb7103422d946578b8a85b30c7c1d6936282cf2ddc8e08166837b145c8694167837a193c0b341bd85b206f45c28b77161a018c259831f075a434218fc67b09661ed4338860106ed0b665bb91c1037a2c345bb8b85053a059c3278062853b46449cb86e10741018e5c18b7116fe2e245b2854f0896018a0decb770b862ddc0b38717170a06f42ae831e837b059c0d0cb71161a2ddc38b8b8505b228e43748e6f21d219e433e8b651706112c53f8427012a316c51b88150be9059e5bb81a1037a059c2e18b76837b470487e41678342059c81b90fc82cf2ddc2298b7703422e2c5c28b0d0ada167c4f18563237e4aa4882918d16ca062c1d684b709722b6c2c5871f23fa41f42a9933b0be22e0c2258167084e34520d0cb8b07722e245c28b0d053a2dfc1f98abf07de16fc0de8b710dda12a451c84df170619e42fd8d31167607943898c0507d235c465f823b117606843a4919b0bc6498462a44df96ee15745e68b8a89532ddc5bf85bf037a2dc42ae8b85161a061c9b1901916c906f65bb8b0d247204b451c81bd10ed0fbe14e8b7f17122e145bb83ef16e215748c88b650a9e10f62938d5487df0fcc55f829d17162e145bb8b0d247204b451c82d910ee0fbc39043f3853a2e241f981e10b7e2c345bf8b8b170a2ddc8ab83f10ffe2e0c3b685fb16ca12cc40b87b50a2e0eb4869429d96ee170c21e409381260a74165443d97162ddc1f98abf08a62ddc5869239025a04ac51c89e3040e21da1f9c43d07e5114e8e08b7087e72c344898b77170a2e2c1f88b8326760eb41f985b8887b2c344898b77170a0cfc3778b8b07e22e0c2fd83f30b6e1b9c25b862b21e90fce00289cf23610fc67eb823b2361018e2938062874312cc3da93870b750cc60028daf269e00d218fd191192d0b6642d8f150cc62122162ccfd058a31520acc005089e4d8c0c687b682af1b9c09dc00521b9037e39c87d48163028c6a64067853a1f02031c4271a71018633e871280af0014424918b055236ba013d303036d008e0028683015e0b84465831f066247840da80f10a721e14256850f0956005c60a91b10139005e01782a92605001601180050742270a002c061000a015c013801700c61944229406380ce018c9ce8061004602c40ac81b709ca4b9a033c06700c6018420f802302b20c9c3fe92a710ce2134427882d1f4a2182033c02302b201961cb806480c7008c0ac83f100ca008c058820d0e5101860ac829502b201943fe805702b2008c19383350612019c0318061093e204c28d865110ca2134430884f0d6a08fc40d40058afe015c0118005072e10f420f8e8b02b2008c19392c90275001602b80b10046037c24c800502a71c7c81740df82b20196146836080af008c0588057041a1c7c1f986ed02b2037c2bf84df0bed015e05883f30dda243c0118159064e1ff400b896900ca0e5c1f892e700ae42b490386410b4a) (q (ReplayFast.packedGroup 6 0x18a46fcb9f12421c0441988011342237c5894ead9656237c5eb4ea98e0220cc4008b3117c2237c5f84ea78a4e23ec25f876d0d6a4dac17681c120c52ec62cd84449207023c04582e084c30984344835f12061b8c5d8490384c2496c1af89030dc631b274fd13506b911be341808f011611bc16f4e598d0e1bac38986490e410fce12d83f294af081c52b4337866e1b423cfd25b04c21e7c8d9929b0892215260dc0330656248c3418c1a983f081c0db80a923c215ec93e857e970b14b44dd45fd8bfa0d72539c55d25d61f124ddca03183e167c5e58c1f0b4e2e142bf841f234639624dcc9b90b2e26ea0f4c1e914e53a76236911e9d2f09bc4308784920318ec12b86870ca224024c3c98711953a563c78a6e983f307c81b8abc9cb302fc5fb4c0f8dfe20ac3d18ae3181e0d5260fcc1f1b8937ae7d08b309b8b408c5984c1f9d2a40dc37f882b0f462b8c5e591691405135604a84d4981f40dc4cf4b999dda2caa4d0cbd317ae2f145cc4837934220dc4f844d58a4a13525a8c6df1b71290632b8a4094fb1b7c6dc846510a92906195868312012676210857092173f1414d47c194821f022c5c0e10b15094612d825092030b741718fc526d11e7e93389010fca1b8c3cf4853933a3a9c4858b508bfb1b9472c45f9a0fe37aa2c6c5f90bf90ce6340833880af495c02b425190a640fc128442da07e10b217cc2f90b1928860188c0e933702146e2455f8abe472a1c7c99b0cdd02661c78098822f017408b438389e20e0a3c4c0a50f11225e98d88968efb00e43be4a1981ea2862110c08b0441243e0158c1e8ea7158c487403f807e2882399c38b0e651cb607c872c838b41fc0e2415f8cfa057a391c2f30e4505860b087528d7b19f435e4a7b94f629f2608c6f31821240692d8900838f41fc0e348a7a0fe229a4ceca2d133a07b45274a878a4a3f1a53dd2cb14f616845434853a07e214a30bc6171661367634480a71b3938761848e1c9d2b094c8d88b309d1715347a24e8185c60b8418d82bc9ceb1edc0d84e738b36169c4fa4e71884a108c5874e6b9cd60f9202ac43b01560152735c9cd03ce28a255ecbcb14ba2af45014e6384b20d8272fc46d1b71396674f88549caf0e6c4394e558e3e031481785cb0b92152c29d8859064228d246fc8772356078c05485df0b7e015a132c70f05b9094646f857d04ca0942724c259235d290e38f8a429c871c7c109924c9c6f084c7214e27864e2b6a464c0a9119138565e58ae31f7a2972705c18b193a16ec37292f6993b062c2de4c898d0632746234145828a32226fdcbc70b3e28024f6cbcb0b2e2fc248ac59717d518c631889ec89970eac1ae443f8afe48b4265442d922a0d7421f842d10a937b61b0825910e537ae41f91d49b731b941a1911e95ef2bf42cb8af691ef034406780d304120f6c47b4db181ba2cc2698c2011a6128fe2cf8a3e8cc7327416e425184a2198a0d4c1770351258e08183db146914b612d89628a3f1794296851f209d36be98f83da831324d40c485bc9b47166c0314d7f873636ca6bbc0a709d135d618e93249ae7219c0db4cb38292164262bc567196530268828c5718112eee9d48bbb0b4a27c26a9c25d049600d247ec68711f934e606880e50aa934de3908b369a6710cc5c44ccda3de3332698c5c70be933f637585fb254532ee4fa9327149132ce37d9318993b3b2c16f43ff864a0ffa3b2c6ab0e5117f62fe85f28e97152429c80e68357034c071821c82fb409c95141198b4a1c0c41a87bb10662004415876903da41242f28e5d07c613d407e81cd05d6413c3f0874b012a3d6c3b281ab023205f260ac32b0bc527e660a8e8e93db27e42cb89ec992f0f0c8c74c95803602d262dc1f9030206c2558c563156131260fc83fc846f08dc3384c1b85520b721e7c3cd079e039a519c4e7146613a24dbc59f0b3626da60ace6b10ed304e1a283c31c2a3b4a604c5c31e392f361e183fc977b17142db819f11a612d425b8dfa976f0f0c1c58ecc97170f2c0734b89909a24c25c1c3971b6518162b2860496ff368c7cc4b67861222a259dc23b26a12c2642c88a695b70e7c4f94abd8b3e2d12279c60109e52ace2e18d3e94af1c6c2a285f6948f12e43364a39864e4da46b2497b92f602bc2654a358e3e424a513c12d0e9927ce38f924e93d74aa42e1913b1a7d275e2e180c4921308344288909018905be10381b1032e05ba34fc69d0d3e039a19cc33920611f364f586ed0f99273e1dc8c9493870c6c19480e6932303447f9421781a6038c10b456182fe0c72265d1c10af6158401344c78996264426484c71c6d26467c284cd1c75132e71e8f9309963e1a013c027036926362d888d292f747042bd857f0ac2157c227897b00a2009a4c3cbbd04dd26061a9823b12e925ee87f844e92eb478478088ca92d30c2446549539b1a40720ecc1d92115230e19988c2929f040c05b4005800a382a3cbc0050f2d03c600280f0927f00146dc4935800a36ba498c0051b61248e00289f29237001464e4913800a34ca488c0051a6d243e0028ab2921b00146044909800a2d9a19bc005066d24160028a46846700141194903800a4a92480c00513ad208e00288228c0700143014605800a181247bc00514ad210600288408ecf00143b348db800a41d2261c0050985234600291d080e3001403845ab800a) (ReplayFast.packedGroup 6 0x1f4109817303ba0a344ef4359870e0e8c1ac8bff070e12d481b83f3072e0d644f6900304761bfc41591db17ed1cfe1348461006912d6598835997060e5c81e84b5072e0d7436f86e506c249641c38e49062e395c0198041233a11942c4820f051a0d641fd901f14da1ca44e0875c86b30104387864504a60e1c72483171cae181c019804100fa0e5c3fc835916a6103439f849e8ff300c40198321059e2c9a39fcd390e330ad459c4387872e01041c3836106ba0c5c12c8a7c8d8b12e412146358526127a301c385126117f63038b0b1ffe1aa22ccc4b12189132e2878670896b195c02044858b3e27fa23ac6070ce90d66303866d0ce60c044fd433d8b32281216dc4b7227d0b0e59a8fd90c6107ce55884b510c904c61fb81b280830e5c02040db85b60b8c33e873e8083010405bc29306c1019687a93a480830e1c020839712122294032406b80621bdc74e406580d619541cb804100ca01ac38e8401040a0c5c377806306ba1b9436f8343206e17fc88f80b70d923742035c39706ba01049d383430dbe1b9418b83971bda48c4098911e80830e1c1cb835d072e01ac0f9836104b2094c38f8401042a1bbc06d88d71d9627cc1008a73062e0fec356885f07ba1b9436f833f10aa0d642c7938307b6018c81b840b060e1b144098aed008226cc4b282c283e70cd406dc0db00d61c7c1cb831700ca27cc200820114e60d7437286df0686163c1cb885f04b6211c098c46d0cb501ae1cb923100d5033688783d080d70e1c06681f300d503362428317019a0e5c2368dec819b01ac0f98317026201ac06686e50dbe0d0c88f8e491cae11d41cb8a8b0cb504c631f806b072e036c12c835d0dc621545c18253057618ec37b828d02620cf48628ccd0ff247bc41081ca867b2e0c13484b1164101ae0358719072e1152035c06b067a1216452865a88eb096c32d433d862e40dc035854f072e0d841ae88a504b2112c031885508da11d2035c655066a01aa0bcc6f70c0618d205bce63148901ae1cb8a9300d6449419e814915b101ae38e8397080240dc1fd81d31b660f6c536830720d61b4433f844b072e2a4c6d9871d08020fec1078a6d20d6074c1ed806305fe322405b82e5099640dc35683dd029e1fd424281710b0e05e42fe806a82f329ec6b68e011c0637c46d081791af92bb65a38aec94f70b0c53d49658bfa347c4b2921705d24afc0354a93870e2a4a56cc6fb15b12a4e38e839707f610040e98a9317060f6a539d32b029912165398b05090a121c7b64b059ba612046e74a73960a3752302c5090aa50b0e59e84811b8e373c1618d6687a31804302419d87a2357423c8e19188229cc0ce8e608c0b37a4302803496b34a445444b3d9ba635ac1618dc894e7399c23c8e68936726ac546859d136529c6018845093bf449480183da886340fc21849d9970e2d8c2938b7c916322c422749d593be275429389d893f74854339870f211e2082317c62f0535279e5398b3c93cb279c4fd852513c912d625a80e686b30d64124863f14e1279e291852b13cd2d4e04884b11cad2d3633e8d64968f2d1c6e084851e812d1e24384811b792cf67c792d51bc12ce63bd866e965f0c0415a4b2796163fbc3bd86071ffd2c2e3378671012204ea362c6c51fd6427a582d2cf1ee9010619a86ad07ba0102576cdc31e86120c7a5406b81ea0c64851806a903f207c2a94a9381a2038410c4a8b8d0a10cc8e147f9860e36ba2fec03b0072310223acbe908ea1fe46ef4431886217f2539ca731bbe11ec6ed4a7388fe4b42179c523175501067cf8de11ece3cec71f82f301ea010488e4475a57a11d46ec4a6d81ca410252ac10f0aa9292e2928421088528be75a860e93773b0c75f86af1d61260637d8149156525c64638921909a256246fc55d14e610342de47738b362bb2320c53f1d21185e2cd923c84c308ec166425f837e1dca126c25f137609341f98b30849b1c0441587a3049a40dc70a424d966226ec126820710ee2f82126c24d170a097a126c24d0e02098412f8b0510621cc45368b270c962cbc7e3852b0ca22c2a130c24d0e0220ac3d180dd1c2a1c0441587a315c6093412f8353047603743ec82610c2e47045e98a4b1bce0c443258bdc84c329d45a98a2f19162d1c1508b3d012a2d348db91a3083e4b6459c425f97ee26ec12f8b310e0220ac32091da84bf1c0441587a3049a26ec57188df04be2484380882b0f4628ec5088fbd04c1097e12f820710ee2f5c51d8a9291bf0934571825f0e0220ac3d180dd11be248652a8fbd206e2f0246fca3b0c2f2a5c5088c8b04c340dc545425f8e0220ac3d18b9914d909364dd8617049a40dc380882b0f463852126c9bb16b21c0441588350f461eec46f898115c609848f0820703c620cc400882b100e24841268b2b164e25c472691ba849b09848f0820703c602bc0da825f030646c411d824d1d2e146c4b8861117cd25c62cb85e491bf37ac46f49398842018a490d0371d9a2f0246fd03711be2e7c5c8859712423aa246fd03712e22ee446f86fd127239645b5497191be40dc5e5859712731c0441587e91d6d237e49c8b9f206e2e442cb88de927340dc380882b100e24e45f3924b177124e681b91e50e0220cc4008939178a25c47564939a06e24e2766cb1b24be46c249cc9391d513b160c3841a9d6f15c421089a18ca2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6c1a190370cae17fa1a1c02706b20cfc1cd8b0716521c0c41a87bb07c607b44e6434189664c543a942518ae22ed2035c06b00c5075e1ac81d704a20e6459942518732009c1ce82511669096e18984b3151109461cc83610ca218ec20885fb0cf20b0c013825b052a0e6c20b838504a20d0447e87e71196471c054844d10f22a2420780e30a2e053496f91b286831c0441a87bb0bf61bbc1af86e50dbe0d041a185cf00a206dc0f18e94870b105c01383610e0220d43dd8399073610743cf8384883b105c01383610c761c0441a87bb07320a542fd86790ca210441cd838511fa471c43c8a8901c6145c1608b24882f0d64583839986c2096c8d8436186b2009c1ce83f3004e0e7419f8b3506c20cfc5968387817e107c8db8b24870b29bc1888e6a86c30cfc013839d166a0d841298027067e0e6c599870110621cc44e68b1d165a167c05f8445083e2c544c38b4514510d86013839d067e2cd419f83590e0220ac41888070e622c945378b33163a2c1c59680bf1f8e492c20f851b20362c521aec4270aea492a1adc9e913ea2f144ff433f804e0a448d843179332039a177c571179d0b0e8e790f10cd90ae686c8feb036d0ad60568034849311ec03141d7804e0e741f9416f80c62c7459a884716da2cb2014c609005102de5968425163902d675584ea805304ec1ad808f1615009e6d980b710be075c1ae802902de1b8c1c28ded003e1b7c37280b704920d841298343004e0cfc5b980b5019e0f5212cc42b0cf612c429f84e682df36cc1ae80b70dee1b940b78249a63644142e18ded082616220b7c0b7005205bc1248359016e217c1c38ded08ae09344c242498dca1bdc05b80290c5a09242e18588849305bc1a186e50dee447a05bcdb3016d087e0c38569097216f20bcc0e51d4902de01480b7207e37b205bc179016e00a41248b31003e00c401986950cee0bbc58584b9043d092631f82c2843f0ad406880b5004d05e605b81790d2a2cc20bcc17908ca02dc0bc824908da2cc420b88790cda196c387845482f305e459841d786b20fca0bcc0b70c0e0964336870f08aa02dc30382590cda19f423a84d300663a8c0148879056a034400f80b502f200c40138569083a10b420f849b053608ec15c41798cb6007c018802d02f102de01480b70492075c81f8ded08161374218868124761afc27341d783ae23d46f641d7816e09240198417043e075c32a8359062d075e0eb83990587094c62c8a40843f02dc01482c3043e18b430e421f882e007c124851506b211b41cb86a915120384387867d247e02d410f81b6858702dc161843188da1872161c0b708160b0c208c25b0e910b0e05b862d08ca196a124c091082637b205bc029016e0924161868124761afc27484e7011602ac6f6841116610b0e12480b700520b0c21886430c3910c632784dd1cc610c4208865908a110460198031082210ac42a82531d2e1b0c46544dd8cf64c7489c8ded0747181c15dc2bb0b310b0e1ac80b70dde1c848748316849302dc124915906b202dc0488ded096209342578bde849300a40488ded096212bc018861d0586190c12442c389ba009a05bc0b70caa02dc32c80b70c9e0b0c41e844a858702dc32188a505850e5e06880d30d510b0e30e82c306b90d6e30e813b0cce197406b85fc85871b9437182c2816f02dc452852d06ba1b942bd86e306c208ec47a8ded083a107c15ccb2d166a2c743b082b8858710741c28dec816f02dc5a891d8816f0b0c05b42ef8c0e0e62161d0370cae1aec325844b11560d8205bc8a5016e191430e82c300ee126c149835b0dca1b8c20e838510e50b0e05b8651206e0e8c20f839704760b0c11d82ee8747127c28583a2816f40dc2a78b0d016e0d6437787f50896405c7318619089a27f42078b3504b609341ad86df0b9d0bbe59682ef166924263508592914b02444528dec915718d403182930fe9229612c8b30874734e432286a884b312e4592406b8b362ed2014c06b1afe4964014424986b21c8491d402980d600a412c8b310746398c5a9924506c2395c124860710a91fe62e18c9a84b346845968b3104b219643fc823b1fb22cd212cc02910be0e8c225806304b2211e59a859b16391fe60358e63108e0d6a12cce711a7900a659888a500d6190c32a923f0de61c3c3fc836104920964439808f0052035c2fe83848ff31bbc0198031003e181c2b287190ff237dc07080e50826420a452c35907e622ac035836104b209245a988a510a922ae59a83a306c2096c5968b1d162a2f1459448a58c0e23d443948558cf64314597866c908f1b941a18b250ff3090c04884b91cad1d765d089d88b9f1d2433c88611bed01ae6d9806b0cb20d8412c824906b21d741f98b25255248d42e18e9f0b9e0cc23aec35904362d5465f44b58e2e1c2a1f9c24d17fd0e8e455835c862f093459a406b862e01aa1c3c6df1cbd01ae6d98b3124b201aa19fc33f10aa0aec1c3406b86c20964035835d07461b7c387870a87a311c494b91cf01ca08da0cec19d161901ae1b0825900d60924439860706ba36cc36f8399082636e21d1c6ef06ba1b9436f86e3067e21546dc84131bed01ae1b0825b04b2092432d86ef00d621541e8406b8aca01ac32d43998cee305c336419d833a28a21cbcb5106b50e1e371859910a90d661c3839706b227cc1cc83210082) (ReplayFast.packedGroup 6 0x396a024c1950c961d242fd867900920fb4328863b0d862d6423a838501ca034c071902b13fa3a4c9168d5f207206cc09881c301990fb602486fd0c9605a43808749083e17ec0bd86790ca218ec5ac80e516720acc1f690fd0b9d0fb622488568093065432586790dd61c4c024863b0d864704182c6790c7619442fd8749202e27f438c80d101ca0c846bc875710c201340db80cd87ea0a6a024c6eb0cf21c4c3a4817b030e087c87f883f0bf215c406690f903ca0fb418281b300920a6a0b4c6eb08ca1a1c2f68465032a10bc37e817b0bf618e428f865109ba05a442b451d840e1972232c4650a3a2f82232c6790bf61d2428e864b08ca194431d8385206e27f2232c1950cf21bf432585fb0e9214742ef86510c76405c5ac80d3245a19e43a486510bf618ec16186eb1fce11ec232451d832a14744eb824c8bcb2b0c5438abe885f1bac21786870bca17b67f3824c8bcb1b1421786870dd6065432580270dfa05ec3a485fb0c7210747f38b370ca218ec5ac82c301a6038c37b85ed040e0e9c0e185e48def06dc0d880a907aa215c80b46c5885e065432586870dd63f9c12686390d7a0f4c1538b3708be009c37e863b0d8619742f581fb040e3dac0a683a71c45197639287528a4b157462d857d0cba4c32217c52517c214940ca824d085e2cc232ed22d01a2258a292c51d0c96149459285df8e92112421a817b107e215c2b8c5fb047218ec36145258a3a08443a4451da06e00160ca86fd0c96009c375867902f61d240028fe70bf6194431d86c3202e27f438c80d101ca0bdc6bc922d10c2013414d83a7040e06da269c027155d00167f38187043e43fc416800513322442250c5971745110658f82ef16210c765588dad05b61d4c18e82a705b910be06e820d10ed071e5108461030e106c3f28441085e206c02b81c7107e0aa40f083c50e8d0bbe418873110561f6428e42458e0220ac3d18acf06a9042608482e2842b08544204195832a0f74013860d0dfa0bbc15f86871aca274431d83270fa23f1414d839f0ca2192c25084d30a9e17fc2b88525106e35f474c8e791cfe39dc07b803d04460ba412283188a4b2b8c37e85ff0a4915c634385fb0e92453c8e380d31511134e17785710329128632584a10bbe2ff2250c19505de1a1c6b287d1064e18ec4e88fc50ca215c4250802705360e7c60780630b422fc2250c19505de1a1c6b2863b13a2192c2b886510bf61d241568435229e034c5ac8a890942134c64d45718d0e18da177c6510ae20bbc81b80630b362f2a292c52500c619742958b9e8a4b018c292865d9176347c1cf899e8ae30bbc81b802709ab2b8c7dc8bca85df1bf4328865d0bbe43f432587490bbe107c37f882b0fd20bbc32887490bbe1bfc415841f0fd21f640318571151e292426a8b968bbf47042ef44d38b7e1d2420f865109a61c044158d5700c51b0e33c85fb1f8a0c141388b388bbf1944361865d0bbe018a232c5fb0cf22d64071814d08ca164428b88788d87192c32e86510a9e35544d38bd48cbb19e40ca86378dd63f9a108c41f21e5065612686790c76192c3a48195042217ec160834f16490b0625988170f7e2a2428b80e305810d3e156838e826704cc88e4195a06e08440ca824d0e9210e437e865109b906561268027042219443a4903713fa1bac0ca85630bf610e480b834f0dce1bdc33c82c30c9617f41718295052e18dc2a785e48c6f158c36287f88bfb0144059839704a517967c78de11f3211f45864195849a1d2410884390ca240dc80b81950bf619e4325863b16b2034c8a782e3052a48bc514443982be01444ae42118c7610e20ffc1ff0422210221cc64b087114b62968bb28aeb15c40318b8d150a2a1c5a0447596b20e140728235167110e612686790e9217ec2ba903708ea10e42bc806a88eb40dc2ba86510e0220c43988da308e9177e2d08bd48aeb09343a4841f0cf217ec81b90f30af215d22e7c82b0fd209422bcc4b3102e2a241cb850b039515d681b824d0e92194437f88310e6220ac3f4841f0a5114b65cd899d16e914a62b884748a3b204447d84a10a3912462488b58890b165c242451f85561af228ec68d10f113764238b0c89a72d942bc8ba288f71c4c0db82070e4111d65a58bcf151e2e5c5438b7088cb2d649c280e313c110c67398b710b3e278a216cb95012a2a3220ec2ab071d105e09d867b2639104625680e688130ac407343bd845a44ba00ac409002a089a1ddc54f1f310e7631b85a5147d0e6e370866c8733111c3104389819601fa1c2c71901ca2d621b0c27304ea1c621aec6e10c0e113c2be435993ca27521a1c8410cdd0aee09d82bb006905be0b784ce867f00d425c890484a72c2c047813b148e00d2013c389004d079e58a835d163903260f680c883af145c544416f8dc24c6a08cc54f191e2c7a064c1e71419009e0eb864b06b20cfc0eb80c9004e0e7459a824d0cee195c578816e8193009c1ce8359067e075c356839b0192094c1958343166a27345838b2903da169415f88f311de2ba41dd83bd1fbe39744198801023228a44658b150bca14a428e904e823307b42d2851f02310d7e2d082fb8cae018a064c027073a0d6419f839b068629bc59489cd166a169458381ed15d223cc47783bd0e06397441988010bbe179427a82fb01910d0e013839d067e2cd4013839d03ae)) (q (ReplayFast.packedGroup 6 0x28ec54d46f7804e2b7c2d08cca8cff19fc1bb86ff2506107c8db8b2502be2f82362cb2902be2fc233fc67f1fae08fc50a9327136a1b0e1cf8d228cff0ddc0138ad70dfe2224941437783ce03341bb8c910cbb009c570437783ce0ddc361865d198a19fc250c4a1172d19fe1938d9b0cfd1b0e2d7865c86ef19740f38377064e0ddc65284450cff2f2c2f18b1c86ef3f5c11f83768cbb009c0f3864d95be18de5688bc515851816013853d0e9917f64db89ee8bf314f463c41e7a06e079a2efc02715ad173e3809283083e16368db8ad683cf03340f38e270b1a16bc5e38a2714b516be51d85998e9a2a3c0968a148b1b009c5708ad1195e2b0a0f3cabd004e03340f38a1b0e9a2b244de859f2471079e2c6802706ea14f419385e303cd16360138575938a2b4426f8ac286eb28ec1ba457194762b5a2b0c53d190d14b61c88cea83e700b40f942398c1208e2294c02b1835062600d81888a3f00c462b400f86ca003a28ec6ed21d1137638f8d3086731c7419c44078c0e1662119c233271d0fc60658d74822f40fc6b94045808a045a1c1c40707050ea64288e54831303540c4431f87520c7a198d25706610b661f8829d85b20a7226ac597197912460698912801f0bc400742218206088223ac8070922298c23a4491958649dc031447594fe49dc541446588f234ea224cbf1178a2f2a220c67d0bc625746d6808b0152110442c8d6f0dc604ec0c19196862f21445de831682bf0ab40af84390036007c8db84490dc606948cb44498f7e35bc25d4441855a0ebc1da91630a221582211c67d055a1f5c2a6869f1671103e51d8a82871f28ec1bb4385978e28046fd924686ef2a6c5418bc5151d0dd64da8a8309be2a3a1b5ca3b15a10d86211806286771c748e942519446025456141af8422216420740ff8b36108425140cd8c760012024c01910ce06ba002c6fd000a012407f864b019a1c8459b8db0819b1bf4325867900920334002c005166203fc5f78be1000b00140e382510676194421842518e92107c1b080ff0e9218e41b5820b245a1c1441587e9083e46ac128436b8cf203fc31c85fb0c961d2443b8b5920a606da19dc0ff0bf6192c00286790e92081c19d436189462c7219dc6fb02922acc24840ffa06e03fa0e3c17b0e9217ec22481c683ff1c6c0f181ff1cc903fe37e80490676192c69b80490c96001419d836b0d0e1d242fd843901fe0d845ac82170b9217c428589a286c31bec4f540ff99fa17ec3a4817b02921bec3438ab3071e1074153881b058632cc07f839126124c5a19dc33b004e0d8419d800506d730245f0436193da135219dc36100920cec3a4841f0c96194437e85ff08c90d86328836106761d242fd86790092001437582c30c961bec0a4836b0dca0d148d3938306ee4cea1b5c1490722428493f828716b206ac0b543618bf619e4002864b086a0d8219dc65100920e14220864b000a0f341a2874913fa19e42fd82c302f61bac93f893116b2013406985c9067616441b5837488cb1c1441588310fd21cc429444418e9227f42fd8679203e1104339813526750e162fd87490cf2192c232901713fa1c641c280e1031e4aa2232c0050c961d242fd86790dd60d1437d927f0dce2d640718fcb07650d861c8836124d9110637589ac886b0d14670442f840a1002024c651009106460a981910189106e224843512e10dd61ba829a881f30d418ecc952619084610681b083230444302404980920c9c1088191166108460c88f0f0009012631d9037009105a62ad86fb02924502024c191000a0844024868705ba0b8c1c5816926960fe494e81ad05363b4c326416987920f0c0b44049809206446d88210860b0e2c14d4211800a01240c88b31068a0f0c7698f0f0d0e0b8c1c5919907f204043f84049800a01241c588e480931c7c0c880050c6e19fc1088b210df601240a5889284a705242c6421187860e2c4104191800a17ec0c88749086a05ec2248920832306542fd87490cf2001437e86510c760e2c16181910bfe052407f85910ac64c5c2d787e310f106463a48005032208440bd87490ca2405c4fe86790c76192c2fd8305169a02a48e3825303ae0cc2182c00d0dd619e4389863b0c9617ec1b0830483231d24328863b13fa192c0028191063a0c9c33c85fb05ee1bac38c834524fd064633c863b0ca2192c2fd874903222d348a780d316b106463a4901713fa17ec33c8b59070a038c0c8431d8ca21bac00286790e9217ec325863b0586405c4fe838b24fe158c1a2926b0b9a2a242fe88611aca01341b0829a8323064476942ef83f24d4a0e3c4351241065633c863680934aa4649937b031d00160248b01000a192c2ef804915d1001600280491601001602480050e92107c3258b0315ee2bf457782ef0e0900160028b25009200143258679032a1bac7f38749083e18e43288701105620c43f48731038e01ac2ba41c795ea1dcc29640058cf206543758fe702f6009c37e80050d7a0a9c28e83a712020ca43a94169857a19444fe909a80930c745f08049032a0c74126816916621a1c6d68187038e106c3f290ff11be11342078896863b06540248639063a1d24325841f02d22c8c2208700863b01240b4831d0dfa192c69b431d832a01240bd8687063901260ca804902d236c21f6c2b310ad012633c81690dfa192c02480cd8e42) (ReplayFast.packedGroup 6 0x18ac1e383c50db2213c2ec88d30c7e1d920ecc06b065e28d48c2860d08de23dc5368291065e28d41068c47121a06c20c4c60d00d6058c23781d90cae18fc03588c926ba1bf4306844b0bfe1bfc418880b064a018c47b818900fe29b42a885d90e221a343138215174d0c96341871d08820a44690871283131c741978683269207e442087130bb243ec0c441d9865e1c741068a350c7a1b54634872501c2076407341638cae058a128c38f0c99058e035935d02c5062636a8d211a8e31a414c85510e21058e23a8431230501ae013806a82b3157c2ae8159236d01ae0358189049a0ddc0b1832514761d6c11d822104a21662110c2ad0bc62574203808b015a20fc453817904410c9657288cf156e0e1c1928a68870f1c0441887311056201c33d85711f8e12cc28d917b09cd0d7e11d835e82c72abc3a68387159d051e0b18aae80d701ac0a38ad707e2062412685330eb50fc659281478312051c126837700d60fc426ec4b308c219ec2b1831321a246440ed84dd09d2029c27f88411961137633d86bf19621d2a1f8c189028e09341bb806b08c20ffa17dd01b09d202b4228414786ee051c035871b16bd051e0c48377049a01ac17d814715ad07fe1568e8a828f0ddc0c4824d0cf6151403588d705f62174380882b0f4609341f8874d0a7a00040ff814687e32d047de8a2a85f7217438d83fe84031c144159271150901ae035820104a229a2100c7011056201c17d857080d70624126837700d61504100914b20350dae15988a680d701ac380882b06d62a6c54783e1942a322c534436b86d649c4031406b83120ddc38d824d0a3a01aa19cc571152901ae32b806a84031c0441587a30ae22a3c50a8fbd14d101ae0318189049a0ddc8df8701105601ac1008a69151e48f450a4201947649c45684189804e40dc10083e1031232a419c874c8313062459d875a84871184207418986ee1a241218b2508c212cc7ec823b064e2d3416e8d9d015a0a9c155873f126a06248c880e722964332121c4dd06ee491459286891fce1b5438f8fd30966090c9b1819f0582205c3da802f031242441f8869e89bb0ddc43d832f09ba0ab46a6840723da02b458486990a72176226ec3770e3a21ec59283ff8d1212cc87486d70daa16dc2de881703b61a6c420874b1aed0f861008ae306ee233c5578325881e2b5a100c20104a2173c10042fba2f646da122ca3b153d08062d7824504022b8c17d83770cf62b7c56888cf0e02165c05f84251066107c0318ad710020f84259901b102e15e470585430d3d0bee1bb80bf083e1c044198aab1552200455684b32036251c2cb8d450f0e1b8400e8854848b09142cc8a3b048b1c7c1bb820115c643a453486d506ee19ec1b580bf084a2b5c03186450af108061008245147619fc50a424595a22b7c2cb88d5084a0bea100c20106ee28ec50a8a8f0c2e48f42cf8a7f1c8626d2100c24506ee2b8c56b88d70dae21742a2871d064a13740cf82d904020ffa122c665048a2abc51d867f9dc22a3a122c245142d19961bb854514861994571899f06aa1eac41a86ff0cae2772332c377237e2aac51d85a90e99191e8ed8aab047e29aa2adc39f00fa0c9c16e864512150ce6713899e864b151426e885d0d020ce43ac81cb09560c9224cc68d2669103e25987bf075e1b8416c43e18dc2181c3048d4505b210ec0e2421597da2f145e44201840208521bbd399017108e61a582388173009c81b80cd01720dda1bcc34506bd0dde52d8ae1144e2f1a1afd1610c8e178a162c3b90e5d0a8e29388a884a302fc20f91b7046728ec54a41e78c021be20b4d3230a79058e51d8a6e8173058c7298169017202fc32283608173394c05c816982d21d345cb812d147905a60138ac28173009c059824d0e0202fc41a841f084e1eec0b4867d017215fc5a58245055a178c184831b07c20ee41d791630cca1dea05cc41f004e079c0af80b883cf009c568416982d215fc2d741698b9e2b420b1c1630166093460a80270cae11d46ff4163962a195c8bb8062824f168490540e18cee038417f8342817346dc55540b383ce0334093837717d6296c0b185a50b422804031855b16d219140598a9d017203345d28beb0cae2fe42938b6700fa0e7c4bf829b04a23084119816884a33f141628cd682c703340138ae1264e1b0c50041278cfe079c0938163174616843228b6482c7049c322816303ce19fc1bb8251064e2fc42f191c11649058e093864503ce19fc1bb802702c61bdc128c5a100c5058e84c8ade824f079c33f8377004e049c5618ba30b4a16844f48b650166103a093c12706be0ddc06686fd02c6196c059c07d0ab62da49918327073e0a6c64f8fc501660b7438786c082c7058c33f86c50b420d7c1bb806304a2149c151855b16d202e41bc91c115290de611f8fb285472854526823f236e1264671425194be2a845f1823f012a46dc9308c4a82c719fc36285a1024e0e7c1af83770dda009c57288cf157e149c03e855b05462da40b1839f004e0c9c40e829b0d1a2b8c33e8b4d02760b7433680b31f8a0de450541638a4e29a405c825118ca058c56b46c583ce0ddc0138adf0d8a1bde5298a9b047e02546259261236e2f52093c1e70cfe0ddc01381270b4a02fc20f91b713ed049e5298adf13fe049c3a64169a36e05a21afc37718c2079c33f86f706be))) (q (q (ReplayFast.packedGroup 6 0x51409d80350b92172c05280e704e2243c0a341d783ae19b202ac02700a901ee258803480ab015401e825b0dfa0934189807b074e348418ec7211fa1096e12d803d0dfa0934189c7210a39096e01e86fd00aa0a7490c4055807a0934035860d063a0154057832500f644344bd407b80d600f437e824d00f612cc91a8313156244f4868891b030a232c87e825b12450c966a6828d12b901ee03580af007a093433d8fd9047625740578b171c722c7a02ad037063a437c03e864500d600f4192824d096643440c284611faa437c308807b0476015409d4325864a28ec5694325950a165c548431d829e00f403581990dfa1c8418e82bf015e3f446908c6705321b3461d431d807a09340358339028e06f617686e103790806382882b24e2080451d8ac4863345c40e18070862f191c415403d804e00f217ccf6b0661096e258842b0c0e4422122c48521b5079633d80e5095a062411b41c3830606c20c4c67b095a142c273403d8e0220ac403917b007901ee33d825a807b15fc01e4077848a2b8a02dce831cfa3a247438e8d00b61abc1c1405b81fa03d46ef404781f62b2a01ec60d00d6016c023803d00ee01ec1028689015e0c9c6b2926504761c044158189268613940e0c41f24250626571925d13962c6a03dd03f041207e434480af064e359493282a701ce12b489c87850a6a227434a8f3280ef01ac02d91e1007b011c035803d1b6101c634a91f9056600d201ec6fd008e00f402d867b00d618340a3807b040a40fc14e80710daa181c304860103ca21a418b843b0cb501c6102903f041207e4112869f00e20f9c17c8135038501c681f81f90412089434f867b0632196c03b83f70642230c038902d095a070203bc20503f20624104869f038612c4256882f100a2c2403b905e838719ec86282b3116e3f14273887f03850c660fc867b07ea43a436c928d076622dc33481c1835a13a203dc147007a016c33d806b0dfa18340e086e30daa40843048601159a0c741f48c0500f60c9414d807d0fe501ee33d86d5063a301481083e90dc64be4304832505361fcc24d807b063212b442c432589a206da0e1c29b03860c6218ec6090c0e1d9c0db431989d6139c24e929c862f182430386e30cf60ec43b3866b09d50bb625991fe853b1bf42e88a3b04a326e42cf85a5158d0706023806b00b6051c0de81c11529089633d91f90cda4d0c20841c1808e016c03581470ae206f62598817272e061c70581bc82a712cc0c085ba807b016c023806b0cf61c7481084cf06761b6435683dd03321bf43068657066a4d7431f90df18d234846868291050a0a646728cf9187600f43be82e901ea319c18c8225014a02ac3ce8d010e724cdc0a988592686429407883b282a719ec1d183d108a211946a3404780d6016c02380af2619011e02d806b008e054c29f819180c6166c0b1cad114762a3a023c06b1b8a058c035871f00b619ec7ee80470e0a20ac531819103820a7454a41918e0a20ac531806b0e3e19ec810825103220702128c71f0cf63f748c88a6a808f01ac38f805b0cf63f7481081630dfe20c439880470382064414e8ad68383200c14a8a34832307841ed82ff060e47e2023c06b0e3e016c33d8fdd2042058c10688d3181a464428d853f0a6e2b5445486b106121a3451a91f90cda243402381b282c701ac02d820d15ba15143408851066a3c4c51a8729014a06da062d22710b101761cf842e80b703140c8805b1ca6128403586fd21fa1c04415825106b6169426f8bbe80b7064403587051056201c02d8b15062e2ea202dc163018a1c14419880110521eb4418873110561f640c882bf07ba0c74192832f0eda12fc67b915f11f6140c0e082ed01f20c54828879900b6017446c87af077e0d9a197c06b0e0a20ac403831717e10c960b18191063a1c14419880110621cc441587d9057e0f74192876d097e33dc8af88fb0a06070417680f911de4142192c0c516510c76382882b100e01ac5998bfd062f497c2204251864e0e7c10284010e1e156c11d91da842320cc40088310e6220ac3ec915f1d4d064681b8190835f0dac43441a1830e068487f91b68323031412841899b1a05341a683b2818b062403583a9032201ac1938a35018a07841ed82ff060e2cc433e91652455062681b816300c601ac0c88327146a389c0c483c508621c1441581af03b349c45e541af90a219f491582ad0db21b5491384228313058c03581890b862c920c8c71f02c618340c8868b1abe06bc03583a9035e01ac19781d8835f058c30681910d161c7c6af819100d6408c03588510e3e058c0d781d906660c8410883250b620c5c10a41af90a21c7c469858b031228d41998321042a236c432419180d606bc1d4806b02c60644035820d063a4de4082930c818b0314035431d835e01ac51a83c5078e21440b186fd10b208441d681530a16236c3f98674835f01ac0d7831d065f0ccc1908211065e08540ed80c4865f08444288c5b062e14ec4c6431d835e01ac0ec81530a9610fa0eccadb03b106be0358163035e0ccc190831c864b076c2c5431d90a21c7c3a982150b96162a10ac211063a0f520d7c06b10a2058c56d8a3514da06240f083db03b2034429281ae83b30dd42ba418994da214438f88d30b16207a0b1d0370312058c2248ba882c701ac0c4860d02c611bc1978a3503b2) (ReplayFast.packedGroup 6 0xb821f3d2fb07650f6e00d8a7087ab1a4425d43d19bea39f21e6c50b0d510eee12b8a38874f39b441c42b985720eea177c32704ae232a161c2a10009016e6f9805a857b1bac21984470c322e2213ac2590dd617ec6ac8c6d1a65055e343863b0df6274425e83cd0ca2055c0a4819f140e299c66a82bd0bf633f46ac82c300a21134430856503ae164a0abc3cd064e095c32784bd0d0e18ec375854f057228e41398275074e0bbc6d680a9028a147c0ab88c706e624c21d3c68704ae28e413a82730c9e0e9c2ff81291d310e9e4e882570df6071c1d382bd083646dc60943cd897a274437580ad07a2067c5038a67079a0af21e8c4bd015a095c328864f0d0e1bac51c827317fe0f362fd8d331ab10e9e4e8886305790d8637a84b4842b217c1d341f38e3e08344728b6f06c22f3419088c303e6172410a86dd11a50f1e2fd8b38877f1d2c27443a9854203321d1c3a3006a354c2238748874f1bac59a8be517fe0d142fd927e874317ec40b438f8e9646521c1ca5b07062b821c3c433088e21321c1c12d178d0bde17b8b26868f2cd40068be4816b02d42a740b1868a45848cb83cd068e108c19480b0868f181c0c1813b124602a44ae4099868a0f0c04c4259868e09621bad0ff0af90dae34f91b483e71c7c472836103e6230a1b3c43b0156251a1b0c3cb18910d6e2ce92b684570e8c115434389ba0ffa1a0c34522c10ce60278786865f181c2f9432580c60c5e58c8f3685e70d848b342e78d021d2c17386ab1e250b9e340874b01ce1e0c0e542b98eba2fcc1798b86853b14a401a4259848e344a112c67b232212cc0eb41f38ac62ef20e0c2771dd5067e1a38a12832319dc1a1416d8d8e13a20abc6fb0a3e45042b28034804b0aa401241458ea607cc4364123a21a335204bc019005a114498e4055a636067c073404997c20044592403980d6012405782bf00aa00f412681990656232c6a683d302461ab435d86c905220a4c6948d03185a314c68882f50072025a091c04900aa01ac19588cb0476070413740e1900e184a024c055009215042a280e11c4a437a070c03d01c2009c02a80490dfa048c1d38d210d91048e035803d00420154024824d0a92151435d86c90daa0c640fb822481c300f412680550092055c35d88170daa1b22052c67b096210ac273404980aa012401e824d0cf62bc401e8027014a1bf4126805500920e9c32b81910cf634848cf40a58092015452b806a809300f4126805500d619ec0248f77014a2c940b784b30682434434d81850276205a052c7cd00421ae442b83ed0c1247e2026c04d08a101260248027053a012437e803d004e4862024c0550c7e00f4126806b014a080c0fb860d0cf6195c02488410d2a009c070801b0156451c27482e709661a841ea8e1b04490126046802d01ae0364024931c81c300f4126805510821a5433d806b0c1a11448ca84e7035a12b4091891108120ed2052c14500aa00f4126867b00d618348b880e108a2432c01683a30d2a12c42b286b909d2474c61f80a50db2162497b884081c300f412680270cf64c740704123807a1c04415824d2036191a070c06b22e200f4380882b00aa093433d901b09ce41142588647038606bc41f81230566105c0708e8a828b195c02a4071815633fa02ac055007a093433d806b00e20dac0358071015e051402a803d049a05b4100853f00c6166c2d38325139108069228785095a47840fd820082db0154035835b00e340dc0388027028a01540c8853f028a009c038816d0321055e0138156832326ac51d85fc82db06440138645007a093402a91bf00d6491433d833b03f609640b685ef02ae20fc19c830e832301ac01e824d00aa45c42f88259004e19140b6c0550b96172401e824d237e4914035832f02af0c5c380407180aa00f4126867b00d601c40ab86ed057215fa0abc05500e214fc0138191028901c602a806b040e00f4126867b0dfa183492985f70e1a01c4886857b0afe11ec0d886e11816076c1894071828a009c0c8806b00aa081c8b8803d049a0964919925302ae01f40b6813b0cf619140eb84ad00e22c920b6c1c302da065c0d8414580aa00f4126867b00d605141b3836b8dda47847f5826f0f0a3ddc04884b310ae091c304841c86cf01ac0a280af004e015401e824d0cf61bf49228367074e34847e891e103f63fac934820086cf01ac0a2805506b7081c8f043318dfa051a100c7b713860a9c9324145a06e00f4013814500c6093402a91bf0401051e306865a828b4434322805500d60cc40fd803d0dfa009c0a283a71a420934922853f04b219ec389814706720c3c41f833b8156337a19cc53f04b219ec0d68183103249a421d8070866300f40138055049a491429f806b04b217c42e485cb028e45c4197c83f00e2060c18743138cf613a433690c5014a1e5a12dc183076d05160a28055007a46fc126422b896619ec1d04145a06e0512024c04908a105160a28063004e08020a2c05500d6081c01e824d0a7e4434929924522e205140abc67b096617142e384e9014a039c65586e1027606149b141458c8a01540358207249a45c401e824d221a4914386853f24a6096433d85cb0b92051401a813b03ae01c41ea81b309b6096c31a822b0b0a16040ab4071827601c487a81ae84b700f4126805500d614fc929820722e24434922802704b2)) (q (ReplayFast.packedGroup 6 0x2642ed80691bc102666ef8f9b05020a2c79c929f1e4901ce10280730117490c3944073a3be08141fe86a70e1e443c34f81db036101b6102839f0a26016c461400f808e003c1cf8ddd00d301f40314047801e08141cf814f03320f7402380730e761de404580bd00d23e4c2ed8f9480d3053c1cf8205008e01cc39d877907ba066404580bd03de06ec39b87430e6a1f0c0369121073e161c7c68069033248142ed8e4b25de3bf2045c39f040a003c783814f073e081404c804700e61cdc3a181990166481407780f10a2e230c0458e2081e308141cf8f0c81df06640a7839f040a026402380730e6e1d0c059920501de3c1471085130116230a077c205073e1c8c1418efe81670e7c1028f0880db01a4102806c813301a4102839f00b7077c0b9404781e603dc784400f840a0e7c048850f1186077c007806902e5003e14b83dd066a06641cf82050122143c46181b903c2076c0ef880307fa04c4613805b029e011c04c8d85016636446cc8d9520ae003c3bb40b38f1a415c6d585591b4d02666e08de51b1615646cf4047840a0e7c048850f1186077c1ee8335033206e40f081db10060ff40988c2700b6053c6ef8199051a36dc6da8d811b26011c6d2405b829e0a046d48ddf1b2e361407d811b0eea07ba016c08d01b21ecc2aa4005805a192c31d825702f600641c5802702ae09d4002402d8ca2016c67e802d071605ec02d8cfd0c9e006400e803312e217fc691405b8cf217ec1c580110c96281c0cf863b0e3100b6008817b0746194432780190716192c31d805b1aa6192c31d802c80b7071c00285ff057100b667e86790bf605ec37586fb00320e2c0088033003e1594880802d06e60eec15d8df709720462016c01f0dd6192c33c85fb02f6147c37d838b00b600cc016893f06f6104c20583ed0cd9016e01a884d23ed00b61e486790bf60e2c008803322021c641b783ba80330e2c008809907920f2c00c885f005a0cd41998c291186172402d80b30cb614ec2f840b381320f2c00c802d0666230c02d838b064e07cc19a83c90e3e004433c821521c20f1c16780b280b71bec300827706d500b61c580ef004e239481b85f880330264013801100560064428817b0412124c133802d0caa03c2016c011013221440bd8019004e03bc1048091011e00ac04683c90716099c11b867b0172094433a8661005a196441d840912ed00b6048808f0cea00640bd80d9019600b41c4844f0aa60d74425805a84a303641c586a90c8a0e24317423781b202440479111046d0826045808d071630a42f4888c81df02641e4838b004e00441ca8e27042603bc0158019012221440bd826704120cd412882370cf602e44ca425182f603640658091011600b400c808f1fde4444322867b089e154c05c84c7124908260bd802b0032099c42880d90122023c8728237222203c642e80b911d903be1c58dee813302641c58803206e009c2fc409987160524109873302e500461e1838b067a004440186fb220a304a008c37d002219ec769833d07162edc64b91e305620f0c04c846507f208240d680f109d20f3429a88790cb5004600883c3071611041fc401186fa02641a391e305623b4c1be820901e20e2c421800d192e0cf45db83c300220f347f285070506208470d866c80230e2c1be88431da606b40cc83c307ba00447be8e3d04fe0a0c792907b1ec90046013834525f20df4102801123c602641e182b3192e2edc1c5833d1da6060c0d688430562082407891a501de1dc44ac851502fe1e5c32f819907ba49ac13f86d7000a44ac301803704a23dfc71f83a71ecd0946128863114761742077c87901de1464233865a81df06642c385830af609fc14183dd104203bc336813b006e0a1c4f3843f088e3e04794907b1c81111e62786af0f3a2eec3e38f9522423e3a21fcdcd1ec2287c7b1437d868a325c19e838b176e3b4c1e1844710420fe421f844901661134336827f06f911361c583f9039e0e5c808821888930264008838b0786111c1fc8821087e28dc226443f867a0e2c1a292f9176e325c8f182b1002211d4336843f0eaa13a4080844888eb0f341cb8448888f0e2c2238d27068a4be41c58ed307864bdc3fb82db1185112633d81ca888f0e2c22483451da60f0c22390110fbd113662a8a61154602545d744478b7e0ccc19e838b176e325c8f182b100220f0c04c83fd0e1e10fc33683cd0396253c0598d1b1a3e31542648bae887f1b8436d85b718250cf62268ed3068a111c38f86a123c6325c334866b07160ac41e1809908ca4d2c1fc888712b20cf41b18f9f16fe3e7421f8f7e88cb0e2c220444d868a0e2c1e191a5088e1c348f1866b068a3b4c93f8e12889309ec421444787160f0c1fd84418506210a21fc2f50a061a4c947443b8412039a21cc1d70b6d10ce223874916f10d3e34385fb0c720ab43a4834f0f6a10e21c4c019071110c62bf8430885f098c1278034867b091419e441d85d24b9220dc58f0b22158c8044417807a0932208c08b012213a2204cfd917c9100634085410c920ffc21d804f09d903ae79a8dd71ef638d40758f8087ff08a4013826687ef19ec16085788627465c37187be85db19ec25982ed272e382c36b86e11fd20c4a1fac71f21c10fc631d85fb0d0a1ed440b84b305820a9c1e6878487db18cc13f874887d3121c03142e1854e) (q (ReplayFast.packedGroup 6 0x166c46a405b82f6016a0aec717165101460e78050826303a40ed41138cfa0b8207cc601065d03b6267819081d30bb40de40df8722067a05ec38d14cd028634e8762813b19f4160409b8b362672014c6010051025e11d83a880df185c5df4069879e0d02033c2c900ce0c2a02fc3271da60f0c1c5882107f60fe46b2871f035a04040e78a670431016e0cd834e80b345a43d487ed1e7901460d687c08087466c066403f802200f201dc8590499007e7bf8f7b08fe375a003c03b003e001c38d84610ac6114a01bc04f2361007e003871b08c200ec01b82b3003e014449a82d9038a1ae434a403b800e1c540b6401f800e1c6c2308681096600dc70584e905621d2a003c0690d02001c00f80b3030e0bb4021401f800e1a0491d8069007612cc01b81f107fe10040dc8f47003d00ee3408069000e48ec32581b9007600fc60180438e261b64809403f80d2192c0038681247606e432b8d5f003f1a0400f8f3309cd00ee340923b013a3f742db401f8d021504799833909d5001e3258007003e00de34084b302de29644b3867100b6062c34d88410e960fba00fc68100d2001c01d80370c7e195c00f8f7123020cd470580970db20ec41e282e68077061c01d832c806f1a04003923b013a16cc01b803b8db20eda01bc6812302007e1268ece800f1a0400384b300d2007c3898edd09561b647b982af011e4bdc3a586811b120cda00fc5b30e261bbc04e40078d021c4c0478681098a1b5c64e85b7000e13a427585390a921d2c17e87fd0f2e0b94356863f091a007c6698d0f1a1233a46838223017a026a00fc01f19ea31346798cd1044e1d04021401f803e00dc66c8c5c806f088c01b87810f36026c8368c6a806f1f4c3a182270086317a00fcce719ba336c28084a6800f1b5c2de83ad0b6e47fc64e80690efe00ec2a285390a921e1c07682fd0ffa1e5c00f8037000e08749b28218800f23e40038ccf198232dc66184051971001e35688f900b200fc6828d0f185633a4683847902ba001a01fc03f1a5a30cc6a58d4319e606fc0ae808909fa286201fc0f900de017c612803f19b901be6188d411a6a34ac678815d0a0202240df8a1880bf03e402f8d51007e30f202fc05f080a140467a8cef011204c202ccc8d18fa31cc63f840518e900ee36b91ff0b7a0634034877f075a023c34086ad098a072c27380d101d2040c08080a10da2123c08982b3006a100c01d806f01be01646928c77190231ec6418c7f08fa0bac04484f1037e1f8206fcc39185630bc61b8c33011213c402f813080df1cd439e87bd0f42129468488271a5d00ee6378c23198e3324661803b00de037c25241138dda0adc019865708a101a634080690226382c0da930b0d4a11bc195820b05c60b7405382a50f2e1d2c368420b82261a040da871326161a94237840f1c1601a48ac820b054a0b4c1df420b86561b64237868105be0ec405387290da214e442c83f2836b1c6c121915902db1c741f9414b96b62fd40f58a60822701a434085b30956044c0b6814b0e2505b636c832b25ee0ecc1db87ef014e152410a414b8656044c25780910d02248c1718265015a0aa401a4113a35a12cc0348463095e12ac2d980910d0200bc00d834d038a4bdc1db87ef0faa0a94053854905c60e3c0b6870d0e3a24440da885b0df6052c089861b077a0a3c13e8f1e836b0d3497b801b005e071438e89110e36342c10d416d80364c2c32b81b480d3495c1058c5124ae16dc36b856900d202b414e40699c161a04274816d00d21d2a10ac68105be0b8c8ca82a911a1082e2078027013908262e6917483f71a7c99a4129825231020f9c5b51f9507be00b80ee83c3095c1a741df996a03320cdc5fb0f7e093c131819b097200d20edc6850dd6005c2f680b28033006457141c78f620f020ddc205015e06cc1cf83270e9e49920dcc033003e099a0dac8b11e65055e03185a30b3a2efa098c8270e5a1e6208dc1cd1575046623b806281ef145c07340f38902018a06dc2250dae43a205ecf5d044d015e0578947017a12cc34488171a9e19c437086e30daa1b6c153936300ae130c06d4073830e0ab403940f1926a4ab401a40ef84ae033205ec1850ad64d8a059c1bd01b9026612382f8802b017c044801480af1e1436585b6802f478400b80570c961bac87482ef0c9e1c8202bc01702f61bac87480af0d0e3fac35e9269054e1eda00bc6870dd6026400b80330062007c7f58e96802f026434386eb1fd6095c00b802f015e1a1c04c8a51082219041778e810c7620fc0c1851f07cd005e057868709d20264528841100ae12ac2178fff0952005c0da4057841607ec34386eb229a1c4c2f58f6b00ae10bc13640998c960bbc375864f063901ce6fc884880db1c3c05183230e4901a615282de80b7063419f404789ae3f8c8e0844a805b443c34f401384e208c47454009804e2b8a003c5010c4a002404d8013000e0da422e400f852e01b4007839f066a0c84199820508e6279c284802d10063472007c205073e0ccc1908335001e1b2c284802d10063fd42aa807d00b61eca016c1e10de22144016400f801e011c102839f00d236a2007c047073e003c0348ddb00db10a4036400f808e0e7c1998321066a01cc00782971bc618941418dba801f0cd41908333073e003c0398047029e06641ee937d0f921f2c3bc9059017a) (ReplayFast.packedGroup 6 0x45ac448886b0262226a00dc055004e006a02ac003007a20ac3c88083010e0b3411d805500f61e440438083059a08ec001803d0fb202e406688e7123a061c8af81b1041a256a03dc82b0f22021c04182cd0476000c01e87690102021403d88e701d222048b58933086e056203dc67b000620ac2fd80430c42077c20f89451b46116202ac003129219e42fd80430c42077c495841f120e166c251401b800600f441587910106021c46082610bf61ab441887310006033431d81df116622f41d0868d0d6214ac56f871f01b5002e00188ff0132002c0b48a3b004e0062005c8ff001623cc008800d1295002e47f80990152006c1c5800a8037000c0b78fd8801723fc41580990152201c0848003010a002c4e6809d00aa006c05d82d105a6030403d80b8818302140448eef22763af205dc085010e3b8c89d8eae80f7273404e84d909b602b402a86ad0102021408b8669117e26ec4df913b0cd601ec65392a280ab1ab40018089010e39ec74382d105a619a405c84d907a1006e09b815102aa3c2c77981cf02022ae49a081930432006c09084e30da601541c0830306fd027604280831882385c89d8e1102aa38fa005c8ff013202a41b188310e6202ec00580c10186020c0a781612276027470881390ebe1e8419383151c61027619381610112021c61089f30326063c2b5809d026a060c3578f631e9a1a840c041358d5a02240438c27020a3d4c47485b7054e142427f409d831e00bc0c9856b09f6000c3568089010e04d468c8f531f2e0b4c3148ed90172199c04e4135831e064c2b584fb22761ab404386a1030233ec7ab8629072e04d4575418180061ab416986690301060e0018089010e1ac47aa8f930d1a0b4c35081818172383c47441618d5a02140448083010e3bbc7718e170cd20b4477a8ee913e61abc6138ef0822f0aac15488e88213497c89240a98006228c01f8890813302a404c40b78dd6005c7f388dd22be2ca2054c0a9000a23a2054c01113110266473801112dd01b6380800280af009c447400392aa015c001824311fe0264036896a8133456c3b590291f7a47044a2406d86a2091c4c940038006222a02dc0271171015e01388cc8097237402d891c8007264c121825112aa009c479800301ba03a447f896b009622b2029c187043e15740d0837515622442025c0890106021c0d18dbf131e0b2c3ca87dd030500b605b8b0c8007255404c91ab000602644c48689058e02040448083010e12cc02b84e91c5a0c0432183cc80070b1c04c896b000606cc4c789271336021404188e90a4e12dc52a8e1e800723a401685b30102020c0448087013238b4153886505560b6c37480610cfa06140c082c70332000c3928c4100da045c88d936d1c9e35a40258e4500a600a401a81d70816188c60e8e46809702ec005808901060584728402d8ac61bcc0c28181206e0b1c04c86e903320204041913d097202a43a9802d02260a9c497804b0a62093c62040a9a27a12e43748061030a0204491806c805b19f40448083010e00b40548e2d0cce10e2054c67d096e19a47f782de81330b1c4aa809912d602a44c780af0212149c49341098dd202140438ee705aa1c4c3848ef08153309c8684099836a1c3c38a809912aa06040c28109014602a4014866d0ce60aac3cb82f883074574493417f80521efa04cc0af0d4202641314109830e23a204cc1090d4202a404c86a1015e05fc35081971fda1ba437992e10b260f5407186a282ff02bc0f880a90102060c6088034821306d438a870f0102099c084811f814602a4057807302fe060c15685e303f607c401482f6821306d413381090e0e12e40cb841308322422084c081036a099c35087150e1e06b405480af023e09940f482f9006a3fb40cb81091f9a4b8a0f4c0a3015e07a46a78181096e00b47f7411f835a02a437482ab0cd600d47e6811f0e0e1b9a133c6a1015e098e474818718221302128c027048d093e05d800b0106021c6b18e2f02c238aa123c1a31cdd031633e82ad0189090e1218992836b1ba438980270345040e0c38081010a022404180870e3a460478a86d9194232b4622850f036a09ac08181050eb1090e01381a31b1d05b643d8216824f40dc01c8127177e08c45b0816d00c5049e118806309aa00e420b8169024e091c127823b0eb6090a127ca81182a2c3a123c169024e08c401c8b5d048e188c19842478b4200e438188310e622a0420b8b8f048e2e4c29586b109322c3a123c697161d049e093823100c5090e0138ac0846308c47298657082e091c0138242848f05a46578bbf151e2f3c151875b061214bc58e424395be2f145684237951e2c740398bb4846300f420b803900d605a45418227962a01cc5ce41699ca605a451d802715be18dc5118ae315ae03a455741699476009c56f819900d602fc20f858d15a2165c212923902d2018a10ec3c91715085e047809101ae03641ec421588fe018a105d09d05c507c601981e98cfa1824155810883b70c9c18241cb86a62b9203dc09100f5042633785ad0ce501fe94e810900fd07161a98ade81eb03d4174900d083906e67b08f7b07be3c12012c02501b903de0ea80f6836b21641d9419f88420d6a075c5631f95007e00f80ea819303244cb89a903d626ba064c0c903d22822028c051035a085a0c8c23b008505be11d805e82db))))) (q (q (q (ReplayFast.packedGroup 6 0x1a343c8803b096619c404984e881830934156867d076a08844ae811f0171000660c8001180d02fe34480af095e10ac2754097812e1d6a05dd1bf068502de56f806f149d02a6991865a81130974044409d8696381a042c59b0109017659580bf1636109c589400f801e017204cd2410d9d01ee07e84f500f502261cc80cc810f179455b40858b422efa041c1bf09ee03ec1e087b100f502065f581691535000e001856e808b000c022407b80061d42036cea102d6281202dc0c902d2214a02bc5c318c5015637985650b1d012e2b184670b9a1622024c425062d010e04a8dfc802300ec5f280110cb22dda01dc5df00762f64008865116ed00ee119803b17b240dc5da8043002e289c5264043807603bc5ec403b8086012401e401180b600445f283a500ae348a008c03b17c600445a7864b009500ee5f08011169e00ec31d804b80aa2f6201dcbdb0076015c0138ad7149a48f4025403b8d5a00ec02b8705106a1eec418873100222d3c02d814f12a2255c0cc806d00f62a52036c00300d900ee001802715ae015c38288350f7620c43988011169e1bf402d814f12a200ec3ad8bd9047618ec1d4864b17b62ed45f1923d149a07bc54a806d862240947e3878f061a0a7c07d852104bd004602d805700221c14415806d010208ec3f48957007a2f641d480cd08662ed459280cd0d0a08140e188c70d1e1882040c027260901b6382882b0f46009c56b806d06a50046592801117c101b60138ad7149a48f45da823b075202e45ec8039047e012454a405b804e2b5c02b89f700b62f940418081169e01b402d8be5004e2b5c02b808504760ea45ec8a3b0e0a2a54415832711961acc5ce408580b62f940138ad700ae35c2040c06d00b62f9401389f715ae015c0408bd50106381402b83a917b228ec3828a95105620d435987bb173a25a46514083a64e2932040c02715ae016c5f289f700ae1c0c41587a3010221bc526408180b62f94013805700da2b5c0408bd91c0a0ea2040c05b17ca015c381882b100e01b4040927717390206381882b004e2b5c5318a9512ae00e43448be115e201ee0588b2480db016c5f2802713ee2b5c9248bb480b727dc81b864f17b2009c56b8057176a109458c92b680af015c5ec805b0c9e2f9202bc47300ae4894025405780da015c57c406d80b62f941ca8bd50b2a012a02dc59b0095015e0138ad706c6015c5f2803b007a2d3a02bcb81008701545a7403b88e600ec5da860d17ca049c0358a3b0085015601d804ba06e2ed2021cc1f152900ee013804317ca15b456b803b14763f6454a823b017e287421389751739010e32c85df16ee109430a823f152a2f849b9832517a900ee5da8a4d15ae04b43a68be480371674031400b92be2afa001c0031bfe01b481b800a801b19ec25681890cd9002e4c48081003600ec005891711c2103c495800b803600ec41a87bb0ed226240428083010e0034021800b0096009c45e88e322d60ab443e80af24ca0a54714404b84762624040840f1ac2009c457400b810a1da44c4800b07ba020c48c8027116a45ac46e807310e9010e4c4800b07ba000c02180b9123201cc46e4043808625244c480030016238c1bc8038808726240408089010612cc2078027115e0264057912d1195003601d800d0c1a26240258918801b02143b48083002e010c006916b10f9010e00b8027131202042078099119900ee01d805500b6015c042808300161e4404382cb004e1da412e807b116a24648b58043153221d203dc24b04ba02144c485fb0ed20204041864b129a2314259893522d621548ff888480b700ec3c8800b0106021c44c82cb00f500ee3c88083010e25f401d897d0f22262400580030106021c02b8169125a0b2c01388b5117a2b9400385450cae08aa02bc89500ae021444d87691312020c8b5889101d221aa02ac7690006021404180cd004e016c02a407b8c9624f202dc08300161e4404382cb0c96263a00dc003098a006c02d807b019a25f203dc7a30f2208ec03d802706a6223a02dc4c5013a08ec02d409d9312002c1ee8003019a02e44a4807311cd016e26287a3004e0d4c4c48081118222f40cd88ae80772264496805a80371f6405b8944801b009c45e400b80da23fc415800b003602740548027001a1bb40d19180801b1da401d800d11e502de0448083237102663b4808501060262006c003007a0214041800d007e220c571916b126d00ee38e8003010202140448083010e23044738933000e45ac4408187034646046228f1502061b646568ca10a1e087c8ea81a700760b4c6d640a991c6000c4a48c97007902760018973130600fc475401b804e006c41587a30ed2192c0018085010623141a98983047618ec06682c307ea24f48b5894d037a2212021c8910f22020c04382608037192c475400b91fe002c001803d12fa009c466809d0dd6000c01e801b057e20ac44f87d90112020c0218017016e3f9c31c896122ba247a021c82b0f461da400180850106010c441916b06a6064449b40439056010c3d18eb3069d010e3d1876900060214041887106a645ac11d804311c102762fd8988813345ac438407b8106021c166401b800600f441587910106021c00d896f1146009c166823b019a01ec150893680f702144a587690006020c57188e922d604c4441401b803622b202ac88f1132) (ReplayFast.packedGroup 6 0xd9c05f84b300f603c2046c08d0e0220ac6e5804a811b443402583510a79022e02583510a7a012c0458bbf144e1bf41ce92388117012c76382451975020623080ba80f70aac4b3404b804e2b8c025808d011e29640084077880e248a025c027155e00642078010807b1c0441887311056201c3568019026e02bc34486fd042e1c84308823b1196044c18486b50a3649a43db81b6806f16dc008401980ee00dc01f8a6f006e009c01e87011056298c00c8168806f00dc51d804a80b71f140084037806e29ba025c4d3006f01ec04081270e0218340b4804b25063f6420f823b002200dc74789b51536273c53b40378022016c10d80b9128e406c3c38037236e16a4638407b8102049c38088350f7620cc40083630c1a05a402580dd00b628444d88a7511422a5c1f183e50b4a2f0c8be82eb039a01ea040c19b0022012c8e08377237e2af2025c081004e058c03b804b273202e4035834509e6048a03bc02700ed0206013804b010201bc03540818c1a05a41f0808080f3081c0cf404b8c1a00440c3804b0361017601886fd0292025c054839100f201d432d8293050e3c7c7e781c1017249b48e6903700ba022c316846d08ae2132045d1a9011638ca054c03102920e440b940978a5a00c6018809700df26040084031812e1c04419880110561e8c0a486fb0096078c81b80310722037c7e781c104ee11a41a4834524da018c0e98c29010a01bc03a914105261cfc05c406f84ee009c14d863f0476072c74d81c48063025c025806f006206ac05483450166428413f8d9d017102a6008804b006202a4037827f0172367408a40a98062012c4c88809261e025a018c09701be025c037804b006202f412a832700ea02e40ed80ad0b8100c61078097071a02a40a486fb016e00c42b385ab043a031c28f40b7812e02a403786fd006a15940fe820f2646281c073846b235203dc3aa85d90cb502a60378097004e1bf423780a880df009c04b81a500dd026e6488ae080df078c0258097206e01bc991806280df02143938adf00de02dc0b48a0c812f025c109804b00d6026a04bd037009601ac0138ae1009601ac648404b840a1bf4025800f040e093404b815b0cae1c8204bc04b001e081c11880970dc62cb4102804b2392004204bc04b001e081c1188b2d012e081437e804b001e081c118824d206e080c0fb802110ce4d0c07687210aaa00040408bc717f22e942cb843c812f0814126820301b203943a98010809708141039037040606b40d3859700962c72038c2a700e22e42025d037010a018c04b86fb009600420d6c1ad0366082400841b3840a080c04b81ad840e2ca204bc021012d069e0f18727034b16fc0a486fb1a7e0042024c04900c501ee0e3807a8347275c00841a18d021c74077419f90ee00420cdcbef0021065e6fc8313232e3fb437286df0b1105860c382ad00e60ed4706849110b101c6057868904160b8c81b807109d209bc74b840d1e6619140b041938d12045a0c8c7f5093e018a030c0af055a25746a680b1080e095418d883f03fd00060008060830b000490841838002079a0c0c001233d05f6000847a82df0004519416b8002180a0b0c00102f9056e00090e882b3000449f415580020dc20a8c0010d6d04e60008ed6826f00047e84135800249fa08bc0011fcd04260008414820700048f8410180021b2207fc001045903ee0008fe881df000438940c180021b9a034c67d07ae0d0415680690e52132a059c3d7012f0f3c21a405784ae005e02b800f019a025c00b8db1000209340ad80cc80af004400785fb00ae03343da84b3012e005c0748855046a158c00088170c52089204bc00f019a015c04b85fb002218ec1fb4097801e02cc013809715c502ce5e580630b36009c7dc8ae280af192c007c027001d014e1798062801f02cc02980570072112c007806b049a10c4382882b01822b4451d823681831e8c79889e922d22b0a02bc0b3001e014c0318057024e01ac103824d01de47840608bb1044d0306000806b024e40fc126863d163a03047ec40ef824e01ac103803922ee1c04415801110ee2a9c5318a828167394c0294057a06e018c029800f1696166c01c8445167d014e007805715fe25fc003824d165a014c008409b800e2bfa02bc00f00c6009c02b8007144a2a9430b8af280af093459680570e0620ac3f48bc701362e940748bd880af166c5e34041870a1972007c0ef001e40dc01e8384801f40dc0598063001e015c042400f81de010401e800f070622ea059c03d17b1003e07f80fb007a4d745fc800f17b202cc59640ff807a018c81b8ba501fe2f1a07dc10101f603bc01e90371921040607780fb007a0c9c08081bb1196276c702410180c603bc07d8199007a0f745f58979174a1684381882b0fd204040a7935d04222fe2080cba500c628040cf9037178d03ee000803d24562fda077c041007a2b8206dc0010c7902ae05584e8818308ec2f182c50181003e1cf871f11ca003c70e8b428193109403140c38002235a049c5e3055a088442289c28077182401782b3069602743da81a4800f0d8c0358007145a40dc5a58027144e2ad2003c36300d6001c05c823b0eb61972003c0271bfe0d8c0358ae1000e09343d1835304760884596400780760d8c035824d153a024c0038b2c812719ec5fc83110e0222a45a4882b0a36)) (q (ReplayFast.packedGroup 6 0xda058c0830021018e23e8062815f120c03140ad8a56018a054c59500c500462dc8010814b16ec00840a38b7a0042050c4b30021026e25b80108133062c00840978b6a0042049c5c50021023e2e18010811706340084089830e0042043c569002102162b580108107158c00840819b0e0262009c22f002501f622d81fa80f70fac901401384e6004a039cecb02bd008e01d80ad09b6008a02fc07d0d06017c764406b8a46018a02fc02701b60ee4007807b0476017c00580570f4a01cc035407f869a096a03ec2ad001d01ee38e868301dd01e62258f88800b00145fd406d800a01b2038c005025101ae002814a80cf0014216405f800a2f9202ec0051545015e0028b5a809700146004041800a2eba01ec005166900c60028bf4802f00145e84015800a2982007c00517fd002e0028ae6801312e40084007868a0302002d037000a002c0f780070c0a0022005c007002a0102003c005000e194412b8b3700ae033422f80df04a60af468b4007800e0054005819f1659002e00580070e0220d43dd8015040a00445ab89f91659002e004875b04760014003800f001640fc32b8017049a017c33e805d02c2257408f81968017002c0038017006208ec12680050cfa240c00a804b165900c60048d71002a245200bc00f000e00140048327073e08148728faf0ab5001e0028027002a001c713809a800f002c0038009002a296c57f8617012e018a005c0050016095c066864b17960fc4008400b802a2f1a002c0170e0220ac3d180091d66002c002817b0bf603343a4838700790016002803100121d340968b3101ba2972002cbcb151e00c45df8701106a1eec00580051696019c52481eb0f1e192c5e740678012002c3ad801104762c7407480cc802f005c005403180d6002c0048071006200440338651019a018c098861714b9005e00b800880630024005807900e2381400885fb0c9618ec01880cc80f3002c035859b134101c60058009002e002c3258b33001601c40028b3080e32c1c477807114dd01ae0048a8f0016192c5e7894100d61a1408b8b4b00e2005e7d7801680e30d8c3808831106a1cc43dd830b1f8e1e3c7ed82f5010501ae00580cd00cf08ec3ad800880630bb41fb40178ca2005a005c015178e00c4005805f0012005403c838480bb081c0e1921f0a7e45c402e813b12520c6202fc015165900c601880151d8e2faa018c0090256017c00a800b0062019c43b8b2c80cf00545ec405f802a2802005c027002a026c005805f2471002e004812d00be002c0338391002a283c5bd8293052e1dfc7364067802a2894007800700fa38da02fc00b001200542cd859700c601f402f812d00ce4c8c71b80071449019e03e801500624c8c0ba8afb073e001a02fc74d0011002e00a8dfb002a009c50d92388013009c5718027002a1974004864b15c90026005802700122b4451180150cba017c002870310561f6402b8a6908b2004420f86510f16018c5258ac280bf002c00a865d0cf217ec044802700122b444678ab700be019c53482570c76356412c80cd070e05aa02fc027002a1974381805f14d2015e328805680bf20c4398882b004e005432e84590022107c328878b010d002e00a865d004e002a004c02700be2b9403580710012065455b807b0017194400540678bf61c04415883100221e443988067061608ec3468817019901ee33c85fb0112009c0f78a69119e1c0c41a87bb1fb60ee455781af043e0042038c02700d62b8c0f786790bf602240138011155e06f454c406b802a197202fc0150c96197202ec67b067602940d7403f818235bc3df92f10f7e0ab409c403d826a004201cca65002100660818182802b394c01e803900d6006420b812701b619f410b801500962c5201ec03900d6006420b812701b619f410b804b195e2c7201cc03d195e017401f8701106a1eec00a8b1500720d1400c835f1fb1017601e8015195e2ea201fc03d195e00fc00a80192732017c589403f807a1c044158015007e3cc458a4039807200f400a860d167e137c02e89d2807b005401e8b1d00e20d140088ec5026901c600c83d700970584008403d802a0dda01cd3990022195c00c801501721a0c0c0803900c60214306844b0d5a1c044158363057e0cac464804b1ede01fc0708f891be20a1401e40398032005405c8683030200e45df865700c61834225849706560e4446482e305ba028c02581011f0e037c0a2852300e1012e00a865700a500f607a8f428073006432b86830302018c0428b6c802b40dc00a807b00c61c040ec882a80474c7445f4015a73240dc00c86fd007a008c00c86890102085c047807b0c1a1bf400a80930142196a00ac03d029e00e40458391163a146c03d806300961c0441887cf10561e8c2628019057e166c2128d610912122c0088241047a04cc25980a9002a04941aa40a99f0a138471d408b80f600643068b250d1209a425982fa807b00f404591bf002100f600c86890102085c04780390dfa02bc00080b102261c8401e82010dba179c0a98b228103030c00c80810021023e0d0801903260c9c465808f206e022a047c019064e435c1538689007236740b68c2101ce028437e814700f700e403d860d012d023603e8391028605c2011d1e1040a02bc344802302f901ee00c808d00f646b4008407b8032023481f80111662) (ReplayFast.packedGroup 6 0x3a04dc0d3006600242388111032240dc03ec02309f100a60118007206e00a2038c54700f900a60698033001211c401784f9032201c4014800c80e3034c019800908e2064408280cf009e00bc0c7819c80cf026c0548b1c809f40dc087810701a600cc01184f903220024238402980be00cc03380090052013c01c8025005e020c88f402980ce44a404f400d804600342ab81051c1206da006c5070a12038c006854f00ce01c403989e0801b141429b84f9003a003489c8db0801b19ec014800c813f4bb42f740198032360a040c019016d015600c8080800b0154002409d8032361a04dc15d0009004e00c801281330d840024095803205e2049c0190355024600c8952811f0064404408da47e0012045c0191461022600c9076810f0064621408580324db203ed36f000901ee00c91fc80ef00649204073a4f60012038c93b000901b622a800480d31c2400240678e2e0012030c6f50009017e379800480bb00645a5405b80320f4a02bc0190435014600c8ab6809f1c2c002403580322d5a012c3a50009003e002801920fe1bcc9a68c9900aa003c01a81af0049012e00c810d0101010e00c913080832fdc0648bca807f217c002403d815a2eb201dc83f05520ec201bc0050caa009c81b80050c9e001400c8bbf006e2b7c4b68beb019223c430a8bf113fe08fc54d83a51a2a112c0308b28806f2b7c5299037006e04b40118beb019235ea01bc03700462f1a01bc037177e001400c885f0de61c5c041808f03a100e61c98004806f00640028039169607ac2e9802715a200dc91f8659015a20949558309062208ec547826517960ab458e40378032009c10d80368073001c5e740378a7a31c2018c0c9145d008e32780048043141405940199702001200bc65900090056803854e802308fc4da400f8b22163c97b80eb061d002e0dc811924a100263218004800f1954002d03700e200f4005805d001e001c1a88085001208ec1ab87a70ff60784308800480170afc0054007807a001c007400b802200f2004c00926a2003a004c00f0016017c83f80a5055a458c8b0834d002a002406780770d060cac3314009a2c61a6483f88410faa00246a64015855a0544876400b801e00546a6895d0512003c00a8d4d055a002c7a4895d05160d1433e8217002e01b4086842304f6473200bc00f002a25740058345232e029408e8255002d0056007800b068a0ab47a483410cfa085c00a809f079e01a4211809b0dc200da00ac0a5001e002c00a8345232e0ab47a483410cfa085c01080170242047400c8b390db6473401180a7079e12b4338850b006201b4028857b011a05ba018c28104fa178a011c7d109c601b200bc345232e0ab47a488450cfa085c09d817f167207cc00c4015801e002c1a291970cfa085c04582ad014a005401d8407056900560528345055a0d041b6867d007e04ec04f82950cc5002e01c803123fa029400782ad0cfa085c00585e30cc6013c01d8407107e00d40459196801700e40528021001e008c002802705ae002c1108015002e366c02040398062003c4ae8d4d00f647d40ee828b051201b2018c0a5001e0ab41d79163076a144402182ad076a19f410b800901320ab48b183af0a2219f403e8fef0142198a004c2ad076200241d74023855a19f410b80310dc619cc01c83b50096008c004c09f001220fa025c2ad0dc607d46b780439a9a3fbc194809900f900e6018867d07560c7c02d40238cfa008c0394031855a19f40ff91610a9a03448fa83070cc6353401186708043078400740118022001c8114011a06e01c40088031004215143408351002e02146bd841f0072003a010c0110c9600140389037004100c60088071206e00c432580050043010400b802106a202147724031802206840388351206e0214038903706aa1ea43b7805d002e005402b8031008604bc041800f008205dc05080a28023004402540398142139a008c05d00e20d4401c9037002a019c01880850f26003c041808f006e028400880950351019e00a80570f72005a01cc08700e2019c02e8031001e0d4481b8017002a02f4002865121fa02b42b9917f0fd616fc3ed8039008224e4221408780e240dc1a880858176005a033c08f18c6019a010c23f00b9001e0108679000d01c6013800a8043009c00280211df2002a010c0a500b9001e04480070122032c06a80d701b20084038811709fd001e0778007010a021c37283b3076e0bfc73a4087802217ac0d84085812602c2003c0ef014a03740428007013601c40518517073502169a183b7076a1b8c09e4007836202e4390800700e207548694007814a037405c8087013a02fc067810f018221a401a91fd223202143358006818343fc39588f9032102fe073882303a6250c00840b983f210ea043c0870012028a052c089016202940d18df9001d02960078089055a0c4c00083b50122026c02f80c50e4101c604480a480cf488400780670e3e056a033c067244202fc0d18815018201c404ac041012a0172038c0272442068c81b807080cf40dc05f81a32442023c06080c3146e009c05c80710016019c1aa8d5b0082133464240c38e3e17d205ec0bd001503069108014817f488438f8001001d02f6329805c8173488405c81a3004e02ee005812d002902e681b8016816f47f40bc8556800f1bec00340b38106))) (q (q (ReplayFast.packedGroup 5 0x7468f8ff70a0e3e0c0198012803b09247c185131f16175401b4005802e40dc01f8019000601dc04a80230042001468f801d04920fa486580750051001600180e50012008c00b903709f209e4225803f012a142c28384e1003e021c002804c8043000c07280090046005c81b84f904f233b401f8019000e00bc68f8ff7004100ce0438590805f000c0118017206e01dc12483e900520a4c0438075009a43ac2018ebb1d0a011479140299bb6143428980b28033000c01f8077029e024c04a903701ca005c01180091f123dfc27c844b04f233b4178808d0e1e00a40b28de1005e347c00c8f8f0a1a02ac865402f802e40dc011844b000613bc0038ff709c23e7408d8e3e8053017c81b801700463b0409f82231e4e061430f8c98803309240318de08007005c0038003007e3822009c119042a3762001cd231a3e00fc001870f00d9000e00b8249001200bc1438ced002605940a78007000643d453c8019003a3d4475d898b1d09006600380090c3a005c94b8413006603e40eb4003802e09240798009005e0a1c6768293052e004c0b28075020e00a40a780230032000c81b90eb08e23a0c7bc8eb91e42100c0224003803a0bc40014033802e0024238805f26b60422001c01d1d763e447428f6106ca072427b80028033016c3ff801900fe0b7458580dc8053004c00b8009000e0184039806f0e1e382468f802f020e021c143838106f647341a287ff00c9004e00b8009000e40dc02f803f00da382402b870f0112347c009851f00520a1c017c02f1bc202bc0318f8921de3e3a017c0f307d209246ec90ef1bb500a604e80170056021c02a800f010e012c14d805500ae005c003802902ae1e241ac402b87020dec1a2808e8053015c00b80230096021c02a829b1bc21e2405780788027005c003803f1c12347c04e8057001240dc015801304f202440144013806611c4009402b82ae00dc05680a913e100a60158e2300ae0664017802913fe02b44e3402f9de63b047118140805701ec0214029839e0214409400381fa000a00ecf7b04923dfa009c07d03220a4c0118299050e004c11c802d00da019c7c4401383220a6468f80411a4609247c1400fa06e001c04d802901a600cc0048471004613e40c8800f00f6004c030803900e6026414d870f01fe405404b8014801f00cc00e802b005220fc00782290761003e014803301a60024238809b019e00bc0078013053601a401c80710b21003e01180290066002406984f908e206440078033003a20b407d86a10029003e004802902ce00cc015801d0076034c238804f019e00bc387800f00e601c6046814c801f1c3c345807300e2) (ReplayFast.packedGroup 4 0x284305402b806e40dc307880d100217742f080a903d62c740cf8a488053004c04c80370046002400380730e1e001468f80030b7e00840148047016500a67c485d71e05008620f801d010649aa00fd03700ba004c04c8007000a347c2a780230006009c01b803500a202a406480311f12022c27081b68027008c0099037007e017401b80490069004e0028d1f000e004c01f80808027001468f800300460024003903700be00fc6a48013091a0f6c00c814d003e16247fa810b02e9007e81b8003004615940268174802701b43878007000a347c01f8009003a002c28285090165002e0028d1f0006001c68e800b0025007628391cf0029006602f841b1fea1642009cf791ebe0f7c7814005802e00fc01b8007002e40dc0018023004e02b401e8bf9179e2b9405480c91df21d1455091e114bd000e0018005013203940098b7b00ed004e0308287010e00aa002c00301ca00240038005083e004c30e83cd0312006468f4013800a107c001803f0126025481b80170046001c00985050a9e44e400e854f0a0a44e4069867b0cda1a540f280b50c121d9a00ec0dd0059004e0028003206e005c0118d1f0032004c25680408033005c81b803f000a006401180531749006649c806b177d004e20f84e70cf60102002c03f0006005c0038019000a)) (q (ReplayFast.packedGroup 3 0x34f2000c0170006001c006801300360054064860f101e1eac1a980110002280a00ac023000e2802009d03700462f1c77c8003001f40dc54780011795003681b8017000e27140078adf15a2006c006819b155d003e81b801700462b840248ad0801b40dc2b0400380d2000a005c295000500261488002800f00940014005819215da001c0170016004c04c8037003e002428f9037000e008c03980051a3e153c38790b900062f1c0548f0b03d607b452d8a01001a4d7c0a49171092a0562005c01f0046001c0098099001201cc0028d1f0a9e1c3c00180290056107c010801d1fea142400c810b001e002c00a808302aa) (q (ReplayFast.packedGroup 1 0x40dc0068023178e016400a4005800a3be400740058192183c40687ed256e0324307880d0fda001440787ab206e03240118007134a0d4c00888cb0896) (ReplayFast.packedGroup 0 0x9c00080090016005c001800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29655 : (runProg 6 (evenMask 217) (s29655,get4 s29655 0) p29655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5887 := (m.poolC false [10] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h74 h84 h94 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s29655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z794,(R (R Z4893 u63 63) u127 127),Z794,Z794⟩,⟨(R Z1658 u94 94),(R (R Z5872 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2544 121),(R Z6874 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z194,Z4099,Z194,Z194⟩,⟨(R u84 Z1002 84),Z5258,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1829,(R Z6146 u74 74),Z1829,Z1829⟩,⟨(R u126 Z2812 126),(R (R Z7128 u28 28) u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4470,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5505 u53 53) u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),(R Z6478 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z7434 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z629,(R (R Z4706 u63 63) u127 127),Z629,Z629⟩,⟨Z1391,Z5696,Z1391,Z1391⟩,⟨(R u107 Z2226 107),Z6750,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3500,(R Z7740 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z810,Z4950,Z810,Z810⟩,⟨Z1723,Z5966,Z1723,Z1723⟩,⟨Z2611,(R Z6936 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z286,(R Z4237 u53 53),Z286,Z286⟩,⟨(R Z1046 u53 53),(R (R Z5311 u63 63) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1871,Z6246,Z1871,Z1871⟩,⟨(R Z2872 u127 127),(R Z7192 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4540 u53 53),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2036,(R (R Z6554 u28 28) u108 108),Z2036,Z2036⟩,⟨(R Z3315 u127 127),(R Z7523 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z663,Z4748,Z663,Z663⟩,⟨(R u84 Z1438 84),Z5736,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2259,(R Z6775 u108 108),Z2259,Z2259⟩,⟨Z3550,Z7769,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3915,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z884,Z5015,Z884,Z884⟩,⟨Z1754,(R (R u61 Z6031 61) u74 74),Z1754,Z1754⟩,⟨(R u116 Z2700 116),(R Z7000 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4291,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,Z5363,Z1077,Z1077⟩,⟨Z1922,Z6318,Z1922,Z1922⟩,⟨Z2913,(R (R Z7253 u28 28) u108 108),Z2913,Z2913⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4585 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1270 121),(R Z5609 u45 45),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2068,Z6626,Z2068,Z2068⟩,⟨Z3372,Z7607,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),Z4796,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5775 u53 53),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),Z6813,(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,⟨Z3633,(R Z7843 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4026,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z908,(R (R Z5056 u63 63) u127 127),Z908,Z908⟩,⟨(R Z1790 u43 43),(R u61 Z6079 61),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2751,(R Z7060 u74 74),Z2751,Z2751⟩⟩,⟨⟨(R u71 Z330 71),(R Z4383 u29 29),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),(R (R Z5407 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,Z6382,Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z7325,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z561,(R Z4659 u53 53),Z561,Z561⟩,⟨(R (R Z1340 u74 74) u94 94),Z5656,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u121 Z2119 121),Z6716,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,(R Z7690 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),Z4847,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6844 u28 28) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3778,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z798,Z4924,Z798,Z798⟩,⟨(R u1 Z1672 1),(R u61 Z5887 61),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),(R Z6889 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4118 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1007 84),Z5271,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1839 u52 52),(R Z6158 u74 74),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2818 126),(R (R Z7132 u28 28) u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4490,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z5522 u29 29),Z1182,Z1182⟩,⟨(R u71 Z2012 71),Z6510,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z3115 116),(R Z7448 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z638,(R (R (R Z4719 u53 53) u63 63) u127 127),Z638,Z638⟩,⟨(R u84 Z1422 84),(R (R Z5706 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6757,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3506,(R (R Z7744 u28 28) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4978 u29 29) u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z5982,Z1734,Z1734⟩,⟨(R u116 Z2640 116),(R Z6972 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z290,Z4248,Z290,Z290⟩,⟨Z1054,(R Z5330 u29 29),Z1054,Z1054⟩,⟨Z1898,Z6262,Z1898,Z1898⟩,⟨(R Z2876 u127 127),(R Z7217 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z453,(R Z4558 u45 45),Z453,Z453⟩,⟨(R u84 Z1220 84),(R (R (R Z5571 u29 29) u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2045,(R Z6566 u28 28),Z2045,Z2045⟩,⟨Z3325,(R Z7530 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4771,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1484,(R (R (R Z5749 u53 53) u63 63) u127 127),Z1484,Z1484⟩,⟨(R Z2264 u43 43),(R Z6783 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3569,(R Z7787 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3975,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),(R (R Z5020 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1758,Z6042,Z1758,Z1758⟩,⟨(R u116 Z2704 116),Z7017,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4308,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5376,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1928,Z6330,Z1928,Z1928⟩,⟨(R u116 Z2921 116),Z7272,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4627 u45 45),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u121 Z1277 121),Z5615,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2072,(R (R u61 Z6639 61) u108 108),Z2072,Z2072⟩,⟨Z3382,(R Z7614 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R Z4816 u29 29),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1584,(R (R Z5782 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u107 Z2432 107),Z6824,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3647⟩⟩,⟨⟨⟨Z141,(R (R Z4046 u63 63) u127 127),Z141,Z141⟩,⟨Z928,(R (R Z5207 u63 63) u127 127),Z928,Z928⟩,⟨(R u107 Z1799 107),Z6090,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2761,(R Z7075 u74 74),Z2761,Z2761⟩⟩,⟨⟨Z334,(R (R Z4407 u29 29) u53 53),Z334,Z334⟩,⟨(R u7 Z1135 7),(R (R (R Z5430 u29 29) u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u110 110),Z6406,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7343 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z580,(R (R Z4670 u63 63) u127 127),Z580,Z580⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5666,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2126 121),Z6725,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3452,Z7698,Z3452,Z3452⟩⟩,⟨⟨Z771,(R (R Z4858 u63 63) u127 127),Z771,Z771⟩,⟨Z1639,Z5841,Z1639,Z1639⟩,⟨Z2489,Z6853,Z2489,Z2489⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z802,(R Z4933 u53 53),Z802,Z802⟩,⟨(R u65 Z1695 65),(R u61 (R Z5915 u28 28) 61),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R Z6907 u28 28),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4199 u29 29),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5285 u45 45),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1848,(R Z6194 u28 28),Z1848,Z1848⟩,⟨(R Z2848 u53 53),(R (R Z7148 u74 74) u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4510 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,(R (R Z5534 u29 29) u45 45),Z1197,Z1197⟩,⟨(R u71 Z2019 71),(R Z6534 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),(R Z7464 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z647,(R (R Z4730 u63 63) u127 127),Z647,Z647⟩,⟨(R u84 Z1428 84),(R Z5713 u53 53),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6764,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3528,(R Z7753 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R (R Z4990 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z5998,Z1743,Z1743⟩,⟨(R u116 Z2649 116),(R Z6982 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z294,Z4266,Z294,Z294⟩,⟨Z1064,Z5342,Z1064,Z1064⟩,⟨Z1903,Z6274,Z1903,Z1903⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7238 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z461,Z4566,Z461,Z461⟩,⟨Z1224,(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),Z1224,Z1224⟩,⟨Z2053,Z6582,Z2053,Z2053⟩,⟨Z3335,(R Z7557 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z4780 u53 53),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5764 u45 45) u53 53),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2334,Z6788,Z2334,Z2334⟩,⟨Z3611,(R Z7808 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,(R Z5038 u53 53),Z899,Z899⟩,⟨Z1762,Z6058,Z1762,Z1762⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7023 u108 108),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4322,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R (R Z5381 u63 63) u127 127),Z1105,Z1105⟩,⟨(R (R Z1948 u46 46) u54 54),Z6350,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2928,(R Z7283 u108 108),Z2928,Z2928⟩⟩,⟨⟨Z547,(R (R (R Z4645 u45 45) u63 63) u127 127),Z547,Z547⟩,⟨Z1288,Z5632,Z1288,Z1288⟩,⟨Z2078,Z6670,Z2078,Z2078⟩,⟨Z3388,(R Z7645 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),Z4832,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1600,(R (R Z5788 u63 63) u127 127),Z1600,Z1600⟩,⟨(R Z2451 u127 127),Z6832,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3661⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4067 u29 29),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z944 84),Z5237,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1814,(R (R u61 Z6111 61) u74 74),Z1814,Z1814⟩,⟨(R Z2769 u125 125),(R Z7082 u74 74),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4418 u29 29) u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z5466,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),Z6418,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z7357 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4680 u53 53),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1379,(R (R Z5671 u63 63) u127 127),Z1379,Z1379⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z6732 u74 74),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3458,Z7713,Z3458,Z3458⟩⟩,⟨⟨Z780,Z4865,Z780,Z780⟩,⟨Z1649,(R (R (R Z5849 u53 53) u63 63) u127 127),Z1649,Z1649⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6859 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z806,Z4942,Z806,Z806⟩,⟨(R u65 Z1703 65),(R (R u61 Z5939 61) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2589 116),Z6924,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z269,Z4215,Z269,Z269⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5296,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 Z1856 116),(R Z6218 u108 108),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2854,(R (R Z7163 u74 74) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z392 1),(R Z4523 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),(R Z5544 u29 29),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2024,(R Z6546 u28 28),Z2024,Z2024⟩,⟨(R u126 Z3303 126),Z7505,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,Z4741,Z652,Z652⟩,⟨Z1432,(R (R Z5728 u45 45) u53 53),Z1432,Z1432⟩,⟨Z2255,Z6770,Z2255,Z2255⟩,⟨Z3545,(R (R Z7759 u28 28) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R (R Z5001 u63 63) u127 127),Z859,Z859⟩,⟨Z1750,Z6010,Z1750,Z1750⟩,⟨(R u116 Z2695 116),(R Z6994 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z298,Z4275,Z298,Z298⟩,⟨Z1073,Z5353,Z1073,Z1073⟩,⟨Z1914,Z6298,Z1914,Z1914⟩,⟨(R u116 Z2909 116),(R Z7249 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z514,(R Z4576 u53 53),Z514,Z514⟩,⟨Z1228,(R Z5594 u53 53),Z1228,Z1228⟩,⟨Z2059,(R u61 Z6611 61),Z2059,Z2059⟩,⟨Z3353,(R Z7592 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z705,Z4789,Z705,Z705⟩,⟨Z1553,(R Z5770 u53 53),Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6802 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3616,(R Z7819 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),Z5045,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1771,Z6070,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z7043 u28 28) u74 74),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4365 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1118,(R Z5399 u53 53),Z1118,Z1118⟩,⟨Z1954,Z6370,Z1954,Z1954⟩,⟨(R u121 Z2953 121),Z7299,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z553,Z4650,Z553,Z553⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5649 u53 53) u63 63) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2082,Z6686,Z2082,Z2082⟩,⟨Z3424,Z7667,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),Z4842,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u127 127),(R (R (R Z5827 u45 45) u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2463,(R Z6840 u28 28),Z2463,Z2463⟩,Z3672⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4083,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z969,Z5248,Z969,Z969⟩,⟨Z1822,(R (R u61 (R Z6131 u28 28) 61) u74 74),Z1822,Z1822⟩,⟨(R u126 Z2803 126),(R (R Z7103 u74 74) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4455 u53 53),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5487 u45 45) u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),(R Z6434 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z7377,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4689 u63 63) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1387,Z5687,Z1387,Z1387⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z6738 u28 28) u74 74),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3472,(R Z7733 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z787,Z4883,Z787,Z787⟩,⟨(R Z1653 u94 94),(R (R Z5861 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2535 121),(R Z6865 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z795,(R (R (R Z4900 u53 53) u63 63) u127 127),Z795,Z795⟩,⟨Z1659,(R u61 Z5875 61),Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z6878 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4107 u53 53),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5267 u63 63) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1831,(R Z6150 u74 74),Z1831,Z1831⟩,⟨(R u126 Z2813 126),(R (R Z7129 u28 28) u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4474,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R Z5507 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),(R Z6494 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z7445 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z631,(R Z4711 u53 53),Z631,Z631⟩,⟨Z1392,(R (R Z5697 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u107 Z2228 107),Z6751,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3501,(R Z7741 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R Z4951 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,Z5970,Z1724,Z1724⟩,⟨Z2613,Z6938,Z2613,Z2613⟩⟩,⟨⟨Z287,(R Z4239 u53 53),Z287,Z287⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5312 u63 63) u127 127),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R Z1893 u45 45),(R u61 Z6247 61),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2873 u127 127),(R Z7198 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z436 u74 74),Z4546,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u84 Z1215 84),(R (R Z5563 u29 29) u45 45),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2041,(R (R u61 (R Z6555 u28 28) 61) u108 108),Z2041,Z2041⟩,⟨Z3318,(R Z7524 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z674 u46 46),Z4749,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1439,(R (R Z5737 u63 63) u127 127),Z1439,Z1439⟩,⟨Z2260,Z6776,Z2260,Z2260⟩,⟨Z3564,Z7776,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3947,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R Z5017 u53 53),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1755,Z6034,Z1755,Z1755⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7009,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4302,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R (R Z5372 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1923,Z6322,Z1923,Z1923⟩,⟨Z2914,(R Z7256 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z522,(R (R Z4586 u63 63) u127 127),Z522,Z522⟩,⟨(R u121 Z1271 121),Z5610,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2069,Z6630,Z2069,Z2069⟩,⟨Z3373,(R Z7608 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),Z4797,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1580,Z5776,Z1580,Z1580⟩,⟨(R u107 Z2428 107),(R Z6814 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3642,(R Z7845 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4030,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z5195,Z909,Z909⟩,⟨(R Z1791 u43 43),Z6082,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2755,(R Z7061 u74 74),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4391 u29 29) u45 45),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5414 u53 53) u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1966,(R u61 Z6383 61),Z1966,Z1966⟩,⟨(R u121 Z2962 121),(R Z7333 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z564,Z4665,Z564,Z564⟩,⟨Z1341,Z5661,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6719,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3441,(R Z7691 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z758,(R (R Z4848 u63 63) u127 127),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5836 u45 45) u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2479 u64 64),(R Z6847 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z799,Z4927,Z799,Z799⟩,⟨(R u65 Z1689 65),(R u61 Z5891 61),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2556,(R (R Z6891 u28 28) u74 74),Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4119 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5273 u53 53),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1844 u52 52),(R (R u61 Z6159 61) u74 74),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2821,(R (R (R Z7133 u28 28) u74 74) u108 108),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z367 71),(R Z4498 u53 53),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1184,(R (R Z5528 u29 29) u53 53),Z1184,Z1184⟩,⟨(R u71 Z2013 71),Z6514,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3120 u108 108),(R (R Z7449 u28 28) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z641,Z4722,Z641,Z641⟩,⟨(R u84 Z1425 84),(R (R Z5707 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6759,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3517,(R Z7745 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4983 u45 45),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1739,Z5986,Z1739,Z1739⟩,⟨(R u116 Z2644 116),Z6974,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z291,(R (R Z4250 u63 63) u127 127),Z291,Z291⟩,⟨Z1056,(R (R Z5332 u29 29) u45 45),Z1056,Z1056⟩,⟨Z1899,Z6266,Z1899,Z1899⟩,⟨(R Z2877 u127 127),Z7220,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z456,(R Z4559 u45 45),Z456,Z456⟩,⟨(R u84 Z1221 84),(R (R Z5573 u29 29) u53 53),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2047,Z6570,Z2047,Z2047⟩,⟨Z3326,Z7532,Z3326,Z3326⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4772,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1485,Z5750,Z1485,Z1485⟩,⟨(R Z2266 u43 43),Z6784,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3570,Z7798,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),(R (R Z5032 u45 45) u53 53),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1759,(R u61 Z6047 61),Z1759,Z1759⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7018 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4310 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5378 u53 53),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1931,(R Z6334 u108 108),Z1931,Z1931⟩,⟨(R u116 Z2922 116),Z7273,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4635 u45 45) u53 53),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1279 121),(R (R Z5616 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2074,Z6650,Z2074,Z2074⟩,⟨Z3384,(R Z7623 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4822 u29 29) u53 53),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1585,(R (R (R Z5785 u53 53) u63 63) u127 127),Z1585,Z1585⟩,⟨(R u107 Z2434 107),Z6826,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3649⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4055,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5227 u29 29) u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z1802 107),Z6098,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2764,(R Z7077 u74 74),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z335 7),(R Z4411 u29 29),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5444,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u110 110),(R Z6410 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7346,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z593 u74 74),(R (R Z4671 u63 63) u127 127),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1373,(R Z5668 u53 53),Z1373,Z1373⟩,⟨(R u121 Z2128 121),Z6726,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3454,Z7705,Z3454,Z3454⟩⟩,⟨⟨Z774,Z4861,Z774,Z774⟩,⟨Z1640,(R (R Z5842 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2490,Z6856,Z2490,Z2490⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z803,Z4935,Z803,Z803⟩,⟨(R u65 Z1698 65),(R u61 Z5923 61),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2584 u49 49) u52 52) u58 58),Z6910,(R (R (R Z2584 u49 49) u52 52) u58 58),(R (R (R Z2584 u49 49) u52 52) u58 58)⟩⟩,⟨⟨Z247,Z4206,Z247,Z247⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5288 u45 45) u53 53),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1850 116),Z6202,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2849 u53 53) u63 63),(R Z7153 u74 74),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z386,(R (R Z4512 u63 63) u127 127),Z386,Z386⟩,⟨Z1198,(R (R Z5538 u29 29) u53 53),Z1198,Z1198⟩,⟨(R u71 Z2021 71),(R Z6538 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7465,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z649,(R (R Z4731 u63 63) u127 127),Z649,Z649⟩,⟨(R u84 Z1429 84),Z5714,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2241 107),Z6765,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3530,(R Z7754 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z4992,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,Z6002,Z1744,Z1744⟩,⟨Z2658,Z6985,Z2658,Z2658⟩⟩,⟨⟨Z295,Z4267,Z295,Z295⟩,⟨Z1067,Z5345,Z1067,Z1067⟩,⟨Z1905,Z6282,Z1905,Z1905⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7241,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z462,Z4567,Z462,Z462⟩,⟨(R u84 Z1225 84),(R (R (R Z5585 u29 29) u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2055,Z6602,Z2055,Z2055⟩,⟨Z3337,Z7581,Z3337,Z3337⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4782,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5765 u45 45),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2336,(R Z6789 u108 108),Z2336,Z2336⟩,⟨Z3612,Z7809,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R (R Z5041 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1763,(R Z6062 u28 28),Z1763,Z1763⟩,⟨(R u116 Z2709 116),(R Z7038 u74 74),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4342,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R Z5390 u45 45),Z1108,Z1108⟩,⟨(R (R Z1949 u46 46) u54 54),Z6358,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R Z7287 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z548,(R (R (R Z4646 u45 45) u63 63) u127 127),Z548,Z548⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5634 u53 53),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2079,(R Z6674 u108 108),Z2079,Z2079⟩,⟨Z3413,(R Z7646 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4837 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1601 u127 127),(R (R Z5819 u45 45) u53 53),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2454,Z6834,Z2454,Z2454⟩,Z3663⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4074,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z945 84),Z5240,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1818,(R Z6114 u74 74),Z1818,Z1818⟩,⟨(R Z2770 u125 125),(R Z7084 u74 74),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4419 u29 29) u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5467,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),Z6422,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7358 u28 28) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z597 u108 108),Z4683,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1381,(R (R Z5683 u45 45) u53 53),Z1381,Z1381⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z6733 u74 74),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3469,(R Z7714 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z781,Z4866,Z781,Z781⟩,⟨Z1650,Z5850,Z1650,Z1650⟩,⟨(R (R Z2503 u108 108) u110 110),Z6862,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z807,Z4946,Z807,Z807⟩,⟨(R u65 Z1704 65),Z5954,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z6925,Z2596,Z2596⟩⟩,⟨⟨Z270,(R Z4223 u45 45),Z270,Z270⟩,⟨(R u84 Z1017 84),(R (R Z5297 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1860 116),Z6234,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2855,(R Z7164 u74 74),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z398 1),Z4530,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R (R Z5547 u29 29) u53 53),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2030,(R u61 (R Z6547 u28 28) 61),Z2030,Z2030⟩,⟨(R u126 Z3304 126),Z7506,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z653,Z4744,Z653,Z653⟩,⟨(R u84 Z1434 84),(R Z5729 u45 45),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2256,Z6771,Z2256,Z2256⟩,⟨Z3546,(R Z7762 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z5008 u53 53),Z864,Z864⟩,⟨Z1751,(R Z6014 u108 108),Z1751,Z1751⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6995 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4276,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1074,Z5356,Z1074,Z1074⟩,⟨Z1919,(R u61 Z6307 61),Z1919,Z1919⟩,⟨(R u116 Z2910 116),(R Z7250 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z515 u43 43),Z4578,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1232,(R (R Z5597 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2061,(R Z6614 u108 108),Z2061,Z2061⟩,⟨Z3355,(R (R Z7593 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z4792,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,Z5771,Z1558,Z1558⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6808 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3619,(R Z7823 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4011,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R (R Z5046 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1787 u43 43),(R u61 Z6071 61),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2713 116),(R Z7046 u74 74),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4374 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),Z5400,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,Z6374,Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z7300,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z555,Z4651,Z555,Z555⟩,⟨(R Z1336 u94 94),(R (R Z5652 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6690 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3425,Z7668,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),Z4843,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1605 u127 127),(R (R (R Z5831 u45 45) u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2472,(R Z6841 u28 28),Z2472,Z2472⟩,Z3675⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4084,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z997 84),Z5251,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1823,(R Z6134 u74 74),Z1823,Z1823⟩,⟨(R u126 Z2806 126),(R (R Z7108 u28 28) u74 74),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4462,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),Z5488,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),(R Z6454 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7378,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z624 u29 29) u45 45),(R (R Z4690 u63 63) u127 127),(R (R Z624 u29 29) u45 45),(R (R Z624 u29 29) u45 45)⟩,⟨Z1388,(R Z5689 u53 53),Z1388,Z1388⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z6741 u74 74),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨Z3489,(R Z7734 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z788,Z4886,Z788,Z788⟩,⟨(R Z1654 u94 94),(R (R Z5862 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2538 121),Z6866,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z796,(R (R Z4903 u63 63) u127 127),Z796,Z796⟩,⟨(R u1 Z1663 1),(R u61 Z5879 61),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z6880 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4111,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5269 u45 45),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1833,(R (R u61 Z6151 61) u74 74),Z1833,Z1833⟩,⟨(R u126 Z2815 126),(R (R Z7130 u28 28) u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4482 u45 45),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R (R Z5517 u29 29) u53 53),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),Z6502,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7446 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z632,(R Z4716 u53 53),Z632,Z632⟩,⟨Z1393,(R (R (R Z5704 u53 53) u63 63) u127 127),Z1393,Z1393⟩,⟨(R u107 Z2232 107),(R Z6754 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3503,(R Z7742 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z4960,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,Z5974,Z1726,Z1726⟩,⟨Z2632,Z6939,Z2632,Z2632⟩⟩,⟨⟨Z288,Z4243,Z288,Z288⟩,⟨Z1051,Z5321,Z1051,Z1051⟩,⟨(R (R Z1896 u45 45) u53 53),Z6250,(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨Z2874,Z7208,Z2874,Z2874⟩⟩,⟨⟨Z450,Z4548,Z450,Z450⟩,⟨Z1217,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),Z1217,Z1217⟩,⟨Z2042,(R Z6558 u28 28),Z2042,Z2042⟩,⟨Z3319,(R Z7526 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4750 u63 63) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1440 84),(R (R Z5742 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2261,Z6779,Z2261,Z2261⟩,⟨Z3566,Z7777,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3959 u53 53),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),Z5018,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1756,Z6038,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7010,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4303,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R Z5374 u45 45),Z1082,Z1082⟩,⟨Z1924,(R u61 Z6323 61),Z1924,Z1924⟩,⟨(R u116 Z2916 116),Z7265,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4587 u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1274 121),Z5611,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2070,Z6634,Z2070,Z2070⟩,⟨Z3375,Z7612,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4798 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1581,Z5777,Z1581,Z1581⟩,⟨Z2429,Z6815,Z2429,Z2429⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4038,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,Z5198,Z910,Z910⟩,⟨(R u107 Z1793 107),(R u61 Z6083 61),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2757,(R (R Z7072 u28 28) u74 74),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z332 71),(R Z4398 u29 29),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R (R Z5416 u63 63) u127 127),Z1129,Z1129⟩,⟨Z1969,(R Z6386 u108 108),Z1969,Z1969⟩,⟨(R u121 Z2963 121),Z7337,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z577,Z4666,Z577,Z577⟩,⟨Z1358,(R (R Z5662 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6721 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3443,(R Z7692 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z761,Z4852,Z761,Z761⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5837 u45 45) u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6851,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z800,Z4930,Z800,Z800⟩,⟨(R u65 Z1692 65),(R u61 Z5895 61),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z6894 u74 74),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4120 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5275,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1845,(R Z6166 u74 74),Z1845,Z1845⟩,⟨Z2825,(R (R Z7136 u28 28) u74 74),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4502,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1191,(R (R (R Z5531 u29 29) u63 63) u127 127),Z1191,Z1191⟩,⟨(R u71 Z2016 71),(R Z6518 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3200 126),(R Z7452 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z644,(R (R Z4726 u63 63) u127 127),Z644,Z644⟩,⟨Z1426,(R Z5709 u45 45),Z1426,Z1426⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6760 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3519,(R Z7749 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),Z4985,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1740,(R Z5990 u28 28),Z1740,Z1740⟩,⟨(R u116 Z2645 116),Z6976,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z292,(R (R Z4251 u63 63) u127 127),Z292,Z292⟩,⟨Z1058,(R Z5333 u29 29),Z1058,Z1058⟩,⟨Z1900,Z6270,Z1900,Z1900⟩,⟨Z2878,(R Z7223 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z459,Z4562,Z459,Z459⟩,⟨Z1222,(R (R (R Z5576 u29 29) u63 63) u127 127),Z1222,Z1222⟩,⟨Z2048,Z6574,Z2048,Z2048⟩,⟨Z3327,Z7547,Z3327,Z3327⟩⟩,⟨⟨Z680,Z4774,Z680,Z680⟩,⟨Z1487,(R (R Z5751 u63 63) u127 127),Z1487,Z1487⟩,⟨(R Z2267 u43 43),Z6785,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3572,(R Z7799 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z895,(R (R (R Z5035 u45 45) u63 63) u127 127),Z895,Z895⟩,⟨Z1760,Z6050,Z1760,Z1760⟩,⟨(R u116 Z2706 116),Z7019,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4311 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5379,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1937,Z6338,Z1937,Z1937⟩,⟨(R u116 Z2923 116),(R Z7274 u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z540,(R Z4639 u45 45),Z540,Z540⟩,⟨(R u121 Z1280 121),(R (R Z5628 u45 45) u53 53),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2076,Z6654,Z2076,Z2076⟩,⟨Z3385,(R Z7633 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4825 u29 29) u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1590,Z5786,Z1590,Z1590⟩,⟨(R u107 Z2438 107),(R Z6829 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3651⟩⟩,⟨⟨⟨Z163,Z4058,Z163,Z163⟩,⟨(R Z940 u20 20),(R (R Z5231 u29 29) u53 53),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 Z1805 107),(R Z6102 u74 74),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2766 u125 125),(R (R Z7078 u74 74) u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4416 u29 29),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5451,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u110 110),(R u61 (R Z6411 u28 28) 61),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7355 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R (R Z4672 u63 63) u127 127),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1374,Z5669,Z1374,Z1374⟩,⟨Z2136,(R Z6727 u108 108),Z2136,Z2136⟩,⟨Z3455,Z7707,Z3455,Z3455⟩⟩,⟨⟨Z777,Z4862,Z777,Z777⟩,⟨Z1641,(R (R Z5846 u63 63) u127 127),Z1641,Z1641⟩,⟨Z2500,Z6857,Z2500,Z2500⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z804,(R (R Z4936 u63 63) u127 127),Z804,Z804⟩,⟨(R u65 Z1700 65),(R u61 Z5927 61),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z6913 u108 108),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨Z267,Z4211,Z267,Z267⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5291 u45 45) u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1851,Z6206,Z1851,Z1851⟩,⟨(R Z2850 u63 63),(R (R Z7154 u74 74) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z387,Z4514,Z387,Z387⟩,⟨(R Z1203 u20 20),(R (R (R Z5541 u29 29) u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2022 71),(R u61 (R Z6539 u28 28) 61),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3301 126),(R Z7479 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z650,(R (R Z4732 u63 63) u127 127),Z650,Z650⟩,⟨Z1430,Z5715,Z1430,Z1430⟩,⟨Z2253,Z6766,Z2253,Z2253⟩,⟨Z3533,(R (R Z7755 u28 28) u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z4995,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,(R u61 Z6003 61),Z1746,Z1746⟩,⟨Z2665,(R Z6992 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z296,Z4271,Z296,Z296⟩,⟨Z1070,Z5346,Z1070,Z1070⟩,⟨Z1908,Z6290,Z1908,Z1908⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7244 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z464,(R Z4574 u53 53),Z464,Z464⟩,⟨(R u84 Z1226 84),(R (R (R Z5586 u29 29) u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2057,Z6606,Z2057,Z2057⟩,⟨Z3351,(R Z7588 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z4783 u63 63) u127 127),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5767 u45 45) u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2339,Z6793,Z2339,Z2339⟩,⟨Z3613,(R Z7812 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4002,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z902 84),(R Z5043 u53 53),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1764,(R u61 (R Z6063 u28 28) 61),Z1764,Z1764⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7039 u74 74),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4350,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1112,(R Z5394 u45 45),Z1112,Z1112⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6362 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z7289 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z550,(R (R (R Z4647 u45 45) u63 63) u127 127),Z550,Z550⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5637 u63 63) u127 127),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2080,(R (R u61 Z6675 61) u108 108),Z2080,Z2080⟩,⟨Z3415,(R Z7647 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z740 71),Z4838,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1602 u127 127),(R (R (R Z5822 u45 45) u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2459,(R Z6835 u108 108),Z2459,Z2459⟩,Z3665⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4079,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z948 84),(R Z5243 u53 53),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1819,(R Z6118 u74 74),Z1819,Z1819⟩,⟨(R Z2771 u125 125),(R Z7088 u74 74),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4420 u29 29) u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5470,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),Z6426,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),(R Z7361 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4686,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1384,(R Z5684 u45 45),Z1384,Z1384⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z6734 u74 74),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3470,(R Z7723 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z784,(R (R Z4867 u63 63) u127 127),Z784,Z784⟩,⟨Z1651,(R (R Z5852 u63 63) u127 127),Z1651,Z1651⟩,⟨(R Z2504 u110 110),Z6863,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,(R Z4948 u53 53),Z808,Z808⟩,⟨Z1706,(R (R u61 Z5959 61) u74 74),Z1706,Z1706⟩,⟨(R u116 Z2598 116),Z6926,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z272,Z4227,Z272,Z272⟩,⟨Z1023,(R (R Z5302 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u116 Z1863 116),Z6238,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2863,(R (R Z7167 u74 74) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z424 65),Z4531,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,(R (R (R Z5550 u29 29) u63 63) u127 127),Z1210,Z1210⟩,⟨Z2032,(R Z6550 u28 28),Z2032,Z2032⟩,⟨(R u126 Z3305 126),Z7509,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z654,Z4745,Z654,Z654⟩,⟨(R u84 Z1435 84),(R (R (R Z5731 u45 45) u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2257,Z6772,Z2257,Z2257⟩,⟨Z3547,(R (R Z7763 u28 28) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z873,(R (R Z5011 u63 63) u127 127),Z873,Z873⟩,⟨Z1752,Z6026,Z1752,Z1752⟩,⟨(R u116 Z2697 116),(R Z6996 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4283 u45 45),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1075,Z5361,Z1075,Z1075⟩,⟨Z1920,(R Z6310 u28 28),Z1920,Z1920⟩,⟨(R u116 Z2911 116),(R Z7251 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z517 u43 43),Z4579,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1265 121),(R Z5604 u53 53),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2064,(R (R u61 Z6615 61) u108 108),Z2064,Z2064⟩,⟨Z3357,Z7598,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4793,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,Z5772,Z1559,Z1559⟩,⟨(R (R Z2346 u110 110) u125 125),Z6810,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3620,(R Z7827 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),(R (R (R Z5053 u53 53) u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,Z6074,Z1788,Z1788⟩,⟨Z2746,(R (R Z7049 u74 74) u108 108),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z328 71),(R Z4379 u29 29),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1124 u94 94),Z5401,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1960,Z6378,Z1960,Z1960⟩,⟨(R u121 Z2956 121),Z7308,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z557,Z4654,Z557,Z557⟩,⟨(R (R Z1337 u74 74) u94 94),Z5653,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u121 Z2115 121),(R Z6713 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3427,(R Z7669 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R Z4845 u53 53),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R (R Z5832 u45 45) u53 53),Z1606,Z1606⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6842 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3677⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4091 u45 45),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z999 84),Z5256,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1825,(R Z6138 u74 74),Z1825,Z1825⟩,⟨(R u126 Z2807 126),(R (R Z7118 u28 28) u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4466 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R (R Z5493 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),(R u61 (R Z6455 u28 28) 61),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z7379 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4691 u63 63) u127 127),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1389,Z5691,Z1389,Z1389⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z6744 u74 74) u108 108),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3491,(R Z7736 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z790,Z4887,Z790,Z790⟩,⟨(R Z1655 u94 94),(R (R (R Z5870 u53 53) u63 63) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2541 121),(R Z6870 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z797,Z4921,Z797,Z797⟩,⟨(R u1 Z1666 1),(R (R u61 Z5883 61) u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z6882,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4114,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5270,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1836,(R (R (R u61 Z6155 61) u74 74) u108 108),Z1836,Z1836⟩,⟨(R u126 Z2816 126),(R (R Z7131 u28 28) u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4483 u45 45),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5520 u29 29) u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),Z6506,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z3102 116),(R Z7447 u28 28),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z635,(R (R (R Z4718 u53 53) u63 63) u127 127),Z635,Z635⟩,⟨Z1421,Z5705,Z1421,Z1421⟩,⟨(R u107 Z2233 107),Z6756,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3505,(R Z7743 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R (R Z4975 u29 29) u53 53),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z5978,Z1729,Z1729⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6964,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨Z289,Z4246,Z289,Z289⟩,⟨Z1053,(R Z5329 u29 29),Z1053,Z1053⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z6254 u28 28),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R Z2875 u127 127),(R Z7211 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z452,(R (R Z4551 u63 63) u127 127),Z452,Z452⟩,⟨(R u84 Z1219 84),(R (R Z5568 u29 29) u53 53),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2044,(R u61 (R Z6559 u28 28) 61),Z2044,Z2044⟩,⟨Z3322,(R (R Z7527 u28 28) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4768,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1443,(R (R Z5746 u63 63) u127 127),Z1443,Z1443⟩,⟨Z2262,Z6780,Z2262,Z2262⟩,⟨Z3568,(R Z7778 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z891 84),Z5019,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1757,(R u61 Z6039 61),Z1757,Z1757⟩,⟨(R u116 Z2703 116),Z7016,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4306,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,Z5375,Z1088,Z1088⟩,⟨Z1925,Z6326,Z1925,Z1925⟩,⟨Z2920,(R Z7268 u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u107 Z526 107),(R Z4623 u45 45),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1276 121),(R Z5613 u53 53),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2071,(R Z6638 u108 108),Z2071,Z2071⟩,⟨Z3378,Z7613,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),Z4810,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1582,(R (R Z5778 u63 63) u127 127),Z1582,Z1582⟩,⟨Z2431,Z6821,Z2431,Z2431⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4042,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,Z5201,Z915,Z915⟩,⟨(R u107 Z1796 107),(R Z6086 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2758,(R Z7074 u74 74),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z333 71),(R Z4399 u29 29),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R (R Z5417 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u110 110),Z6398,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7338,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z578,Z4667,Z578,Z578⟩,⟨(R (R Z1362 u25 25) u28 28),Z5665,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6723,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3445,(R (R Z7693 u28 28) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z770,Z4856,Z770,Z770⟩,⟨Z1638,(R Z5839 u53 53),Z1638,Z1638⟩,⟨Z2488,(R Z6852 u108 108),Z2488,Z2488⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z801,Z4931,Z801,Z801⟩,⟨(R u65 Z1694 65),(R u61 Z5899 61),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z6895 u74 74),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4191,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z5276 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1847 116),Z6178,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2832,(R Z7145 u74 74),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z369 71),Z4506,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1196,(R Z5532 u29 29),Z1196,Z1196⟩,⟨(R u71 Z2018 71),Z6530,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3201 126),Z7463,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z646,(R (R Z4727 u63 63) u127 127),Z646,Z646⟩,⟨Z1427,Z5712,Z1427,Z1427⟩,⟨(R (R u107 Z2239 107) u108 108),Z6761,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3521,(R (R Z7750 u28 28) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4987 u53 53),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1741,Z5994,Z1741,Z1741⟩,⟨(R u116 Z2646 116),(R Z6978 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z293,(R Z4259 u29 29),Z293,Z293⟩,⟨Z1060,(R (R (R Z5339 u29 29) u63 63) u127 127),Z1060,Z1060⟩,⟨Z1902,(R u61 Z6271 61),Z1902,Z1902⟩,⟨Z2888,(R Z7228 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z460,Z4563,Z460,Z460⟩,⟨Z1223,(R (R Z5581 u29 29) u53 53),Z1223,Z1223⟩,⟨Z2052,Z6578,Z2052,Z2052⟩,⟨Z3333,(R Z7548 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4777,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1490,(R (R Z5752 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2332,Z6786,Z2332,Z2332⟩,⟨Z3606,Z7800,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,Z5036,Z897,Z897⟩,⟨Z1761,(R u61 Z6055 61),Z1761,Z1761⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7022,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4312 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,Z5380,Z1103,Z1103⟩,⟨(R (R Z1945 u46 46) u54 54),Z6346,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2924,Z7275,Z2924,Z2924⟩⟩,⟨⟨Z546,(R Z4642 u45 45),Z546,Z546⟩,⟨Z1282,(R (R (R Z5631 u45 45) u63 63) u127 127),Z1282,Z1282⟩,⟨Z2077,Z6662,Z2077,Z2077⟩,⟨Z3386,Z7636,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),Z4828,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1591,(R (R Z5787 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u107 Z2440 107),Z6831,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3656⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4060,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z943,(R (R (R Z5234 u29 29) u63 63) u127 127),Z943,Z943⟩,⟨(R u107 Z1808 107),(R Z6110 u74 74),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2767 u125 125),(R Z7079 u74 74),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4417 u29 29) u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z6414,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7356 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R Z4679 u53 53),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1378,Z5670,Z1378,Z1378⟩,⟨Z2151,(R Z6731 u74 74),Z2151,Z2151⟩,⟨Z3456,(R Z7708 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z779,(R Z4864 u53 53),Z779,Z779⟩,⟨Z1642,(R Z5848 u53 53),Z1642,Z1642⟩,⟨(R (R Z2501 u108 108) u110 110),Z6858,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z805,(R Z4938 u29 29),Z805,Z805⟩,⟨(R u65 Z1701 65),(R u61 Z5935 61),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6922 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z268,Z4214,Z268,Z268⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5294 u53 53),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1854 116),Z6214,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2852,(R Z7155 u74 74),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z389 1),Z4515,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R (R Z5543 u29 29) u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2023 71),(R Z6542 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3302 126),Z7494,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z651,Z4734,Z651,Z651⟩,⟨(R u84 Z1431 84),(R (R Z5716 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2254,(R Z6769 u28 28),Z2254,Z2254⟩,⟨Z3534,(R Z7758 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u65 Z856 65),Z5000,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1749,Z6006,Z1749,Z1749⟩,⟨(R u116 Z2694 116),(R Z6993 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z297,Z4274,Z297,Z297⟩,⟨Z1072,(R (R Z5351 u63 63) u127 127),Z1072,Z1072⟩,⟨Z1911,Z6294,Z1911,Z1911⟩,⟨Z2908,(R Z7248 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z493,(R Z4575 u53 53),Z493,Z493⟩,⟨(R u84 Z1227 84),Z5588,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2058,Z6610,Z2058,Z2058⟩,⟨Z3352,(R Z7590 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4787,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5768,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6797,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3615,(R Z7814 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,⟨(R u84 Z903 84),Z5044,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1765,Z6066,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7040 u74 74),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4358,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R (R (R Z5396 u45 45) u63 63) u127 127),Z1114,Z1114⟩,⟨Z1951,(R u61 (R Z6363 u28 28) 61),Z1951,Z1951⟩,⟨(R u121 Z2952 121),(R Z7297 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z551,(R (R (R Z4648 u45 45) u63 63) u127 127),Z551,Z551⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5642 u63 63) u127 127),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2081,Z6678,Z2081,Z2081⟩,⟨Z3422,(R Z7651 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),Z4839,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1603 u127 127),(R (R Z5824 u45 45) u53 53),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2461,(R Z6839 u28 28),Z2461,Z2461⟩,Z3670⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4082,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z952 84),(R (R Z5246 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1820,(R Z6126 u74 74),Z1820,Z1820⟩,⟨(R u126 Z2800 126),(R (R Z7091 u74 74) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4430,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R (R Z5472 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),Z6430,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7370,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z599,Z4688,Z599,Z599⟩,⟨Z1386,(R (R (R Z5686 u45 45) u63 63) u127 127),Z1386,Z1386⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6735 u74 74),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3471,(R Z7727 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z785,(R (R (R Z4882 u45 45) u63 63) u127 127),Z785,Z785⟩,⟨Z1652,(R (R (R Z5859 u53 53) u63 63) u127 127),Z1652,Z1652⟩,⟨(R (R Z2506 u108 108) u110 110),Z6864,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,Z4949,Z809,Z809⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨(R u116 Z2602 116),Z6927,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z285,Z4231,Z285,Z285⟩,⟨(R Z1044 u29 29),(R (R (R Z5309 u53 53) u63 63) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1866 u108 108),Z6242,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2864,Z7181,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z430 65),(R Z4539 u53 53),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,(R (R Z5559 u29 29) u45 45),Z1212,Z1212⟩,⟨Z2035,(R u61 (R Z6551 u28 28) 61),Z2035,Z2035⟩,⟨(R u126 Z3306 126),Z7515,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z657,(R Z4747 u53 53),Z657,Z657⟩,⟨(R u84 Z1437 84),(R Z5734 u53 53),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2258,Z6774,Z2258,Z2258⟩,⟨Z3548,(R (R Z7765 u28 28) u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3895,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,Z5014,Z882,Z882⟩,⟨Z1753,(R Z6030 u74 74),Z1753,Z1753⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z6997 u28 28) u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4290,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R (R Z5362 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1921,(R u61 (R Z6311 u28 28) 61),Z1921,Z1921⟩,⟨Z2912,(R Z7252 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R Z518 u43 43),Z4582,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1268 121),(R (R Z5607 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2067,Z6618,Z2067,Z2067⟩,⟨Z3359,Z7605,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),(R Z4795 u53 53),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R Z5773 u63 63) u127 127),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2401,Z6811,Z2401,Z2401⟩,⟨Z3632,Z7836,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,(R (R Z5055 u63 63) u127 127),Z907,Z907⟩,⟨(R Z1789 u43 43),Z6078,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2749,(R (R Z7058 u28 28) u74 74),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z329 71),(R Z4382 u29 29),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u94 94),(R (R Z5402 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1962,(R u61 Z6379 61),Z1962,Z1962⟩,⟨(R u121 Z2957 121),Z7313,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z559,(R Z4658 u53 53),Z559,Z559⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5655 u45 45),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u121 Z2117 121),Z6715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,(R Z7689 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),Z4846,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,(R (R Z5833 u45 45) u53 53),Z1614,Z1614⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6843 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3679⟩⟩,⟨⟨⟨Z189,Z4098,Z189,Z189⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5257 u63 63) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1827,(R Z6142 u74 74),Z1827,Z1827⟩,⟨(R u126 Z2809 126),(R (R Z7124 u74 74) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4467 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R (R Z5498 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R u61 Z6471 61),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z7413 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z628,(R (R Z4692 u63 63) u127 127),Z628,Z628⟩,⟨Z1390,(R (R Z5692 u63 63) u127 127),Z1390,Z1390⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),Z6749,(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨Z3498,(R (R Z7737 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z791,(R (R Z4888 u63 63) u127 127),Z791,Z791⟩,⟨(R Z1656 u94 94),(R (R (R Z5871 u53 53) u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2542 121),Z6871,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29655 ok29655)
