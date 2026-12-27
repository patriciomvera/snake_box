import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s19536 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116553870164012) (lf 90117) (lf 90117)) (node (lf 15704875170) (lf 1026932871938015304) (lf 15704875170) (lf 15704875170)) (node (lf 14832804045) (lf 138000521052208) (lf 14832804045) (lf 14832804045)) (lf 3359083)) (node (node (lf 1140957193) (lf 864790088797077556) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 9150666041026793046100) (lf 12416639157) (lf 12416639157)) (node (lf 1126029664987136170) (lf 666609715630997516) (lf 1126029664987136170) (lf 1126029664987136170)) (lf 864774695634173976)) (node (node (lf 18143619768341) (lf 954863182198407222) (lf 18143619768341) (lf 18143619768341)) (node (lf 55530505183301) (lf 1130496974085505032) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712130791) (lf 972878685991010346) (lf 16712130791) (lf 16712130791)) (lf 981868287690981400)) (node (node (lf 87045020344130017658339344) (lf 1026937269984591930) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12544182333624451366932) (lf 1130500273828397082) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3277083) (lf 7822284264148849655836))) (node (node (node (lf 1089541) (lf 1035933474257109036) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 128649974693960) (lf 7449600047) (lf 7449600047)) (node (lf 15101305049) (lf 16845832302) (lf 15101305049) (lf 15101305049)) (lf 3506547)) (node (node (lf 14161207443) (lf 8265006135112823734324) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184537) (lf 1144039658134208598) (lf 136902151184537) (lf 136902151184537)) (node (lf 69826438324271) (lf 828753600833699860) (lf 69826438324271) (lf 69826438324271)) (lf 8412526029114077249560)) (node (node (lf 119309428007061) (lf 9371900852629469298742) (lf 119309428007061) (lf 119309428007061)) (node (lf 56630687899719) (lf 137997836992520) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056429) (lf 882809985267433534) (lf 2056429) (lf 2056429)) (lf 9371981900930087698456)) (node (node (lf 55528357404707) (lf 1080990361923141690) (lf 55528357404707) (lf 55528357404707)) (node (lf 103367511405016791359471638) (lf 138001460477984) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211569) (lf 954848888681562140))) (node (node (node (lf 11074117765) (lf 954875276826345516) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 1144039658134208584) (lf 12282388627) (lf 12282388627)) (node (lf 8634112179769926238370) (lf 134704670638154) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473791)) (node (node (lf 117110136283283) (lf 9150539922645040398388) (lf 117110136283283) (lf 117110136283283)) (node (lf 368669) (lf 9371981937213971415130) (lf 368669) (lf 368669)) (node (lf 1666396739890462770) (lf 101165136691222) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 83568655548440)) (node (node (lf 119857237680274) (lf 8634112154473037873206) (lf 119857237680274) (lf 119857237680274)) (node (lf 12175328519691862294538) (lf 1103473178103300116) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3293443) (lf 810733699665920028)) (node (node (lf 12282290339) (lf 1144019866924679232) (lf 12282290339) (lf 12282290339)) (node (lf 66526426865737) (lf 137999715745828) (lf 66526426865737) (lf 66526426865737)) (lf 3457353) (lf 9150620974244193681436))) (node (node (node (lf 106507) (lf 1053968763756265516) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 1080980466318360660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135255434215590) (lf 101164197462024) (lf 135255434215590) (lf 135255434215590)) (lf 105557948629003)) (node (node (lf 1237015) (lf 100061329965110) (lf 1237015) (lf 1237015)) (node (lf 106115691389105) (lf 9372063008604333998182) (lf 106115691389105) (lf 106115691389105)) (node (lf 2040053) (lf 118759604551712) (lf 2040053) (lf 2040053)) (lf 1008889885857742872)) (node (node (lf 2214846487) (lf 1116998268757737530) (lf 2214846487) (lf 2214846487)) (node (lf 16107962572) (lf 1103473178237517846) (lf 16107962572) (lf 16107962572)) (lf 3162383) (lf 8633895967397272535068)) (node (node (lf 1515685) (lf 1144019866924793920) (lf 1515685) (lf 1515685)) (node (lf 136354476007576) (lf 134701315375142) (lf 136354476007576) (lf 136354476007576)) (lf 3490139) (lf 1080962874132037676)))) (node (node (node (node (lf 548875) (lf 125351036928044) (lf 548875) (lf 548875)) (node (lf 3020251173) (lf 116554004594760) (lf 3020251173) (lf 3020251173)) (node (lf 69825498701915) (lf 134701986463792) (lf 69825498701915) (lf 69825498701915)) (lf 3162479)) (node (node (lf 3288473609) (lf 98961818337332) (lf 3288473609) (lf 3288473609)) (node (lf 106115288719513) (lf 1035947767908483158) (lf 106115288719513) (lf 106115288719513)) (node (lf 15906726093) (lf 101164465258508) (lf 15906726093) (lf 15906726093)) (lf 981868287690637336)) (node (node (lf 48929945346057) (lf 1026920777310076982) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926090784102505085681668) (lf 138001058430984) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781943) (lf 972878686393663536) (lf 16577781943) (lf 16577781943)) (lf 1080947480969527320)) (node (node (lf 1335331) (lf 126450683002938) (lf 1335331) (lf 1335331)) (node (lf 121510330671253) (lf 137999044657178) (lf 121510330671253) (lf 121510330671253)) (lf 3244321) (lf 85767678918684))) (node (node (node (lf 4630585349) (lf 1144019866924613676) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 1008926169741606984) (lf 62126769446957) (lf 62126769446957)) (node (lf 7181475939) (lf 138001460740158) (lf 7181475939) (lf 7181475939)) (lf 3424633)) (node (node (lf 46730922074131) (lf 954862082686779444) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228341787) (lf 1144040757645852758) (lf 4228341787) (lf 4228341787)) (node (lf 202317723713584) (lf 101165002440724) (lf 202317723713584) (lf 202317723713584)) (lf 819738698957897752)) (node (node (lf 972878684850667656) (lf 1053942375477067830) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 48933166964805) (lf 1103486371706159116) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941725) (lf 972881979022852158) (lf 1941725) (lf 1941725)) (lf 819740897712635932)) (node (node (lf 12148056227) (lf 1144042956669141050) (lf 12148056227) (lf 12148056227)) (node (lf 48934106603593) (lf 16442441760) (lf 48934106603593) (lf 48934106603593)) (lf 3408183) (lf 8855392004271011168284))) (node (node (node (lf 13221798021) (lf 1026937269984591916) (lf 13221798021) (lf 13221798021)) (node (lf 1387137825643986964) (lf 1144040757645852744) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1603336999258325028) (lf 16442572894) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3892674567)) (node (node (lf 99516071190661) (lf 1026919677798563892) (lf 99516071190661) (lf 99516071190661)) (node (lf 69823350956087) (lf 9150612004428334268512) (lf 69823350956087) (lf 69823350956087)) (node (lf 2007219) (lf 7969849206241004863510) (lf 2007219) (lf 2007219)) (lf 1116976278525132824)) (node (node (lf 18143888236557) (lf 9371999931821271629878) (lf 18143888236557) (lf 18143888236557)) (node (lf 182524098199564) (lf 134702523645972) (lf 182524098199564) (lf 182524098199564)) (lf 3547567) (lf 8412526031313100505116)) (node (node (lf 12416508069) (lf 954868679890862144) (lf 12416508069) (lf 12416508069)) (node (lf 53332287234073) (lf 137999716040740) (lf 53332287234073) (lf 53332287234073)) (lf 3342667) (lf 819754091852234796))) (node (node (node (lf 1155085) (lf 1144042956669141036) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 9371927890719907987540) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040039) (lf 972852292611670024) (lf 2040039) (lf 2040039)) (lf 702645107706527768)) (node (node (lf 47830836387863) (lf 1053942375476838454) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953518256) (lf 1103458883646619656) (lf 12953518256) (lf 12953518256)) (node (lf 2023543) (lf 6272640672762163413028) (lf 2023543) (lf 2023543)) (lf 1116976278525247512)) (node (node (lf 4228112411) (lf 5771952186) (lf 4228112411) (lf 4228112411)) (node (lf 6107619411) (lf 1130500273559961622) (lf 6107619411) (lf 6107619411)) (lf 3293455) (lf 864776894657544220)) (node (node (lf 1450121) (lf 8412724209487914467392) (lf 1450121) (lf 1450121)) (node (lf 1558297154224275530) (lf 1130507971483648042) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408225) (lf 864791188308672556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495383084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719399) (lf 1053958868151468104) (lf 3288719399) (lf 3288719399)) (node (lf 12913153249393756520478) (lf 16443179078) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3375473)) (node (node (lf 1812111379) (lf 1035926877187293236) (lf 1812111379) (lf 1812111379)) (node (lf 12953526453) (lf 1144034160575987798) (lf 12953526453) (lf 12953526453)) (node (lf 1080994218402152652) (lf 972878683977744396) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 1080947480969183256)) (node (node (lf 10330573011789929414664) (lf 1116992771199664182) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111747289221) (lf 134699301781512) (lf 117111747289221) (lf 117111747289221)) (node (lf 206716307161176) (lf 107764488126532) (lf 206716307161176) (lf 206716307161176)) (lf 9371927857734559154200)) (node (node (lf 3422871587) (lf 1035947767908483130) (lf 3422871587) (lf 3422871587)) (node (lf 9003002017000365523092) (lf 137999715434528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162407) (lf 1053928081825792028))) (node (node (node (lf 2483200005) (lf 119852807815212) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 1117012562409111624) (lf 1466419) (lf 1466419)) (node (lf 7181459523) (lf 134703328510020) (lf 7181459523) (lf 7181459523)) (lf 3539321)) (node (node (lf 46732801155093) (lf 1116991671688036404) (lf 46732801155093) (lf 46732801155093)) (node (lf 483381) (lf 1144050653250650198) (lf 483381) (lf 483381)) (node (lf 1974509) (lf 972858889278636052) (lf 1974509) (lf 1974509)) (lf 8264961083723387158552)) (node (node (lf 85231410240267290920763402) (lf 9371927874227233570870) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1477229061188665412) (lf 1103500665357533196) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1720444884563640414) (lf 118753564753990) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 954848888547016732)) (node (node (lf 15369412773) (lf 954868679756546112) (lf 15369412773) (lf 15369412773)) (node (lf 66526963769431) (lf 1103478676735262756) (lf 66526963769431) (lf 66526963769431)) (lf 3195205) (lf 1035913683047989276))) (node (node (node (lf 319495) (lf 128649974693932) (lf 319495) (lf 319495)) (node (lf 1098979476296319124) (lf 1144046255204073544) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15906676901) (lf 828744803935240200) (lf 15906676901) (lf 15906676901)) (lf 819754091852234763)) (node (node (lf 117110136348821) (lf 9371927873127721943092) (lf 117110136348821) (lf 117110136348821)) (node (lf 12886466742) (lf 9150666047623862812768) (lf 12886466742) (lf 12886466742)) (node (lf 2023603) (lf 828753601236353050) (lf 2023603) (lf 2023603)) (lf 864774697110732824)) (node (node (lf 121506572230797) (lf 954868679756480570) (lf 121506572230797) (lf 121506572230797)) (node (lf 15906480325) (lf 137998642003988) (lf 15906480325) (lf 15906480325)) (lf 3227913) (lf 9371756723147742019612)) (node (node (lf 11879637129) (lf 8634031095177303195712) (lf 11879637129) (lf 11879637129)) (node (lf 103972048137830297584074776) (lf 134702523793446) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3424597) (lf 918833285130780716))) (node (node (node (lf 81000834017446539126980612) (lf 819754093060210740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505322663) (lf 9371954912317672259668) (lf 135802505322663) (lf 135802505322663)) (node (lf 2040049) (lf 6051198665889813790732) (lf 2040049) (lf 2040049)) (lf 7822122132363240767512)) (node (node (lf 84023517546408279781031942) (lf 864791189785149494) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 1103464381204840456) (lf 14161584323) (lf 14161584323)) (node (lf 8121147447) (lf 828759099599880230) (lf 8121147447) (lf 8121147447)) (lf 8855355973274968883224)) (node (node (lf 6375858207) (lf 126450682888250) (lf 6375858207) (lf 6375858207)) (node (lf 14295916739) (lf 137998776221718) (lf 14295916739) (lf 14295916739)) (lf 3162391) (lf 1008892084880883740)) (node (node (lf 90067113590792198824411146) (lf 9371972915721065496640) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1126020867820241050) (lf 138000118693930) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3375461) (lf 981884780365135916)))) (node (node (node (node (lf 1335443) (lf 954868679756480556) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 119852807929928) (lf 4228243499) (lf 4228243499)) (node (lf 53332690018337) (lf 138003206307928) (lf 53332690018337) (lf 53332690018337)) (lf 3482023)) (node (node (lf 12013707411) (lf 1144013269854797876) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 1117015860944044118) (lf 16711622837) (lf 16711622837)) (node (lf 69826572574823) (lf 828744804740546580) (lf 69826572574823) (lf 69826572574823)) (lf 7084360455804573614104)) (node (node (lf 101715094462601) (lf 8486457137089800208438) (lf 101715094462601) (lf 101715094462601)) (node (lf 954875284410613892) (lf 1130522262853320712) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1121531563521802424) (lf 12348932166) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 8855464059666025971736)) (node (node (lf 12013887651) (lf 1080989262411497530) (lf 12013887651) (lf 12013887651)) (node (lf 48934106488855) (lf 134701985955872) (lf 48934106488855) (lf 48934106488855)) (lf 3309863) (lf 7822338307344378200092))) (node (node (node (lf 10000343173) (lf 128649974579244) (lf 10000343173) (lf 10000343173)) (node (lf 12282405043) (lf 1080987063388209224) (lf 12282405043) (lf 12282405043)) (node (lf 15772475619) (lf 134704670638150) (lf 15772475619) (lf 15772475619)) (lf 3359103)) (node (node (lf 99516071190675) (lf 8265096207105371308084) (lf 99516071190675) (lf 99516071190675)) (node (lf 532525) (lf 9150593986731289870426) (lf 532525) (lf 532525)) (node (lf 974931) (lf 828753600967917590) (lf 974931) (lf 974931)) (lf 9371765728147973521432)) (node (node (lf 120407060603027) (lf 8634103147273783115830) (lf 120407060603027) (lf 120407060603027)) (node (lf 58829979607107) (lf 1130485979774369812) (lf 58829979607107) (lf 58829979607107)) (lf 140204511772862) (lf 1053928081825562652)) (node (node (lf 10846928735012479320070) (lf 1035933474257174592) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 66526426882073) (lf 1103486373316771876) (lf 66526426882073) (lf 66526426882073)) (lf 3211591) (lf 8412724189696705167388))) (node (node (node (lf 9739988966106397196292) (lf 1117015860944044076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1499191) (lf 9150611993433217990732) (lf 1499191) (lf 1499191)) (node (lf 61029808365607) (lf 882806691161735176) (lf 61029808365607) (lf 61029808365607)) (lf 126450682773515)) (node (node (lf 7822230220957885309074) (lf 9372062981116543303732) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 17047216310) (lf 9372026978707803340900) (lf 17047216310) (lf 17047216310)) (node (lf 1859795) (lf 101166210138144) (lf 1859795) (lf 1859795)) (lf 9371810764144247308312)) (node (node (lf 120956816408716) (lf 1026926274868150330) (lf 120956816408716) (lf 120956816408716)) (node (lf 1843405) (lf 134700240994326) (lf 1843405) (lf 1843405)) (lf 3195149) (lf 7822239228152575868956)) (node (node (lf 1368201) (lf 1026926274868330560) (lf 1368201) (lf 1368201)) (node (lf 136904298930329) (lf 137999849963558) (lf 136904298930329) (lf 136904298930329)) (lf 3490135) (lf 1008905279020367916))) (node (node (node (lf 13691363460) (lf 8486322028001467220020) (lf 13691363460) (lf 13691363460)) (node (lf 9076626847213796245654) (lf 8855473099850629562452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61030076604459) (lf 828743704692031500) (lf 61030076604459) (lf 61030076604459)) (lf 8855139800492854706200)) (node (node (lf 100065759912082) (lf 8633941017687197483062) (lf 100065759912082) (lf 100065759912082)) (node (lf 42336097181763) (lf 137997836353544) (lf 42336097181763) (lf 42336097181763)) (node (lf 7986798679) (lf 972878685722574886) (lf 7986798679) (lf 7986798679)) (lf 8486457120597125791768)) (node (node (lf 53330676293661) (lf 139646433034298) (lf 53330676293661) (lf 53330676293661)) (node (lf 1744981) (lf 137999044313114) (lf 1744981) (lf 1744981)) (lf 3293463) (lf 1080949679992553500)) (node (node (lf 1400994) (lf 9372062987713613070400) (lf 1400994) (lf 1400994)) (node (lf 14832853149) (lf 1130507971886301232) (lf 14832853149) (lf 14832853149)) (lf 3506533) (lf 1144014369366392876))))) (node (node (node (node (node (lf 155653) (lf 5771837484) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 1035940071326974024) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832803997) (lf 1103500667773452336) (lf 14832803997) (lf 14832803997)) (lf 3391851)) (node (node (lf 2214731789) (lf 98960878813236) (lf 2214731789) (lf 2214731789)) (node (lf 101717107974297) (lf 9372026969911710318676) (lf 101717107974297) (lf 101717107974297)) (node (lf 137454725906602) (lf 666609716973174796) (lf 137454725906602) (lf 137454725906602)) (lf 83567715909656)) (node (node (lf 13745439023113) (lf 100061330079798) (lf 13745439023113) (lf 13745439023113)) (node (lf 42336097181701) (lf 1103478674856214536) (lf 42336097181701) (lf 42336097181701)) (node (lf 16712130743) (lf 101166479163434) (lf 16712130743) (lf 16712130743)) (lf 1008889885857857560)) (node (node (lf 87046200935750735069642768) (lf 1080980466318344250) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1531270608053633044) (lf 138001058578458) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326235) (lf 9371810766343270563868))) (node (node (node (lf 872488965) (lf 1053947873035026476) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 131948912230472) (lf 1450033) (lf 1450033)) (node (lf 15101296856) (lf 1103489673596534846) (lf 15101296856) (lf 15101296856)) (lf 3252619)) (node (node (lf 12013756563) (lf 8486367063997741006900) (lf 12013756563) (lf 12013756563)) (node (lf 9150449853405433594008) (lf 1053968763756265558) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 13503584176538450182190) (lf 828759098391920660) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 8486313005409049673752)) (node (node (lf 828746454143238280) (lf 1008906378532274230) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12027664485213765386246) (lf 134699569905676) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2056413) (lf 7969876249829001691198) (lf 2056413) (lf 2056413)) (lf 9150666008041444212760)) (node (node (lf 55528894341157) (lf 1117019159478976570) (lf 55528894341157) (lf 55528894341157)) (node (lf 103367511432038939215052822) (lf 134703328296992) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244337) (lf 8265096193911231774748))) (node (node (node (lf 13221601413) (lf 1053954470104891436) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 1053968763756265544) (lf 1482805) (lf 1482805)) (node (lf 1876069) (lf 16845094986) (lf 1876069) (lf 1876069)) (lf 3506559)) (node (node (lf 86321931657349) (lf 9371900851529957670964) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564735) (lf 9371999951612480929882) (lf 1564735) (lf 1564735)) (node (lf 2023669) (lf 972878684648833046) (lf 2023669) (lf 2023669)) (lf 1026904284635545624)) (node (node (lf 14631002258) (lf 9371981917422762115126) (lf 14631002258) (lf 14631002258)) (node (lf 1679437) (lf 1130496974890811412) (lf 1679437) (lf 1679437)) (lf 3318163) (lf 7822230220953321111580)) (node (node (lf 15503646887) (lf 918839882871832640) (lf 15503646887) (lf 15503646887)) (node (lf 48933972287513) (lf 1103500666968145956) (lf 48933972287513) (lf 48933972287513)) (lf 3162443) (lf 9150666010240467468316))) (node (node (node (lf 221195) (lf 1080990361923141676) (lf 221195) (lf 221195)) (node (lf 11437512780695877238806) (lf 1117009263874195540) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711999717) (lf 7231979435594699227144) (lf 16711999717) (lf 16711999717)) (lf 918839882200645639)) (node (node (lf 30238247673875) (lf 981884780365168694) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115624272048) (lf 9150666053121420951658) (lf 106115624272048) (lf 106115624272048)) (node (lf 2007269) (lf 12348801056) (lf 2007269) (lf 2007269)) (lf 1026904284635660312)) (node (node (lf 4228128799) (lf 1144019866924613690) (lf 4228128799) (lf 4228128799)) (node (lf 1728595) (lf 1130494776001740822) (lf 1728595) (lf 1728595)) (lf 3211535) (lf 8855256896282189807644)) (node (node (lf 1351817) (lf 8412697187890150195264) (lf 1351817) (lf 1351817)) (node (lf 1117015867454554264) (lf 137999850258470) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3211615) (lf 1116991671687872556)))) (node (node (node (node (lf 286739) (lf 126450682773548) (lf 286739) (lf 286739)) (node (lf 3288703013) (lf 981901273039798344) (lf 3288703013) (lf 3288703013)) (node (lf 69825498701911) (lf 138000521347120) (lf 69825498701911) (lf 69825498701911)) (lf 3260783)) (node (node (lf 3288604689) (lf 981883680853540916) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 1053962166686400598) (lf 136902151184567) (lf 136902151184567)) (node (lf 16175177957) (lf 828753600296828940) (lf 16175177957) (lf 16175177957)) (lf 1008889885857513496)) (node (node (lf 18143619751945) (lf 1035927976699035702) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111747289283) (lf 1103486371437723656) (lf 117111747289283) (lf 117111747289283)) (node (lf 2039929) (lf 7969849220534656024624) (lf 2039929) (lf 2039929)) (lf 1116976278525362200)) (node (node (lf 2617548835) (lf 128649974693946) (lf 2617548835) (lf 2617548835)) (node (lf 9003002018649834406084) (lf 137999044821018) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277089) (lf 1008892084880998428))) (node (node (node (lf 1409392645) (lf 112155286896684) (lf 1409392645) (lf 1409392645)) (node (lf 11215908654132681342992) (lf 1035947767908483144) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6778806339) (lf 138001460871230) (lf 6778806339) (lf 6778806339)) (lf 3449251)) (node (node (lf 29139004497941) (lf 98961818452020) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959775259) (lf 1144042956669141078) (lf 3959775259) (lf 3959775259)) (node (lf 202317723713584) (lf 972878684514615316) (lf 202317723713584) (lf 202317723713584)) (lf 7084369463003828371480)) (node (node (lf 972878684850651272) (lf 1080963973643943990) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 40136939708425) (lf 1130507969470382092) (lf 40136939708425) (lf 40136939708425)) (node (lf 137455329968348) (lf 972881979425620030) (lf 137455329968348) (lf 137455329968348)) (lf 85765799641116)) (node (node (lf 15369281699) (lf 1117024657037197370) (lf 15369281699) (lf 15369281699)) (node (lf 66526426882133) (lf 16845094944) (lf 66526426882133) (lf 66526426882133)) (lf 3522871) (lf 9371900838335818137628))) (node (node (node (lf 7231862348606289805445) (lf 1053958868151468076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973740181) (lf 1117021358502264904) (lf 101716973740181) (lf 101716973740181)) (node (lf 195719848296484) (lf 16845226078) (lf 195719848296484) (lf 195719848296484)) (lf 3892674571)) (node (node (lf 117110136316053) (lf 1080962874132316212) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823216705591) (lf 9371972933313251541088) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056439) (lf 972859988790263830) (lf 2056439) (lf 2056439)) (lf 1143997876692008984)) (node (node (lf 15944730714125) (lf 9372062982216054931510) (lf 15944730714125) (lf 15944730714125)) (node (lf 1495237412451287052) (lf 138001058529300) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3383707) (lf 8486313007608072929308)) (node (node (lf 11208532105) (lf 8265096213702441074752) (lf 11208532105) (lf 11208532105)) (node (lf 66526963769369) (lf 1130496976098770982) (lf 66526963769369) (lf 66526963769369)) (lf 3391821) (lf 98959939239980))) (node (node (node (lf 42334217805837) (lf 1117024657037197356) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642841255) (lf 8634085149367948017748) (lf 105015642841255) (lf 105015642841255)) (node (lf 16712081637) (lf 5534689831825006821388) (lf 16712081637) (lf 16712081637)) (lf 702645108646051864)) (node (node (lf 47832447000599) (lf 1116992771199549494) (lf 47832447000599) (lf 47832447000599)) (node (lf 4765294659) (lf 1130480481410842632) (lf 4765294659) (lf 4765294659)) (node (lf 8523817079) (lf 828753601907441700) (lf 8523817079) (lf 8523817079)) (lf 1143997876692123672)) (node (node (lf 6375596059) (lf 119852807815226) (lf 6375596059) (lf 6375596059)) (node (lf 5839151171) (lf 134702523662358) (lf 5839151171) (lf 5839151171)) (lf 3326223) (lf 85766739279900)) (node (node (lf 1515657) (lf 8855446067257749012544) (lf 1515657) (lf 1515657)) (node (lf 1558295504352788506) (lf 138000118366250) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440993) (lf 100060390408236)))) (node (node (node (node (lf 1204357) (lf 139646432919596) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 1080980466318344264) (lf 4228259887) (lf 4228259887)) (node (lf 12913288357932669026334) (lf 16845832262) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3408241)) (node (node (lf 1812127763) (lf 1053941275965210676) (lf 1812127763) (lf 1812127763)) (node (lf 106115288703129) (lf 1026943867054456918) (lf 106115288703129) (lf 106115288703129)) (node (lf 62129856929895) (lf 101164465897484) (lf 62129856929895) (lf 62129856929895)) (lf 1116976278525018136)) (node (node (lf 84122774184073) (lf 1144014369366540342) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840311429) (lf 137997836664840) (lf 125907840311429) (lf 125907840311429)) (node (lf 25233924184) (lf 972885284000301124) (lf 25233924184) (lf 25233924184)) (lf 9150593950447406153752)) (node (node (lf 6644097059) (lf 1053962166686400570) (lf 6644097059) (lf 6644097059)) (node (lf 9003002018649834291348) (lf 134701314785312) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211559) (lf 1080949679992668188))) (node (node (node (lf 4630683653) (lf 123151745351724) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 1144034160575987784) (lf 3691421747) (lf 3691421747)) (node (lf 15772459235) (lf 134703328641092) (lf 15772459235) (lf 15772459235)) (lf 3187075)) (node (node (lf 46732801187861) (lf 1144013269854912564) (lf 46732801187861) (lf 46732801187861)) (node (lf 483373) (lf 8412724223781565628506) (lf 483373) (lf 483373)) (node (lf 16175177905) (lf 828747003898052630) (lf 16175177905) (lf 16175177905)) (lf 8486322012608304431128)) (node (node (lf 85232590831888008332066826) (lf 8412724203990356328502) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1477229061188665352) (lf 134699570413580) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 1720444884563640382) (lf 85767678689308)) (node (node (lf 15369281669) (lf 105558888218688) (lf 15369281669) (lf 15369281669)) (node (lf 53332287348761) (lf 1130500274499485732) (lf 53332287348761) (lf 53332287348761)) (lf 3227973) (lf 1080949679992782876))) (node (node (node (lf 581639) (lf 131948912230444) (lf 581639) (lf 581639)) (node (lf 9002839869819446395028) (lf 1144050653250650184) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130307497435301) (lf 101164196823048) (lf 130307497435301) (lf 130307497435301)) (lf 98959939239947)) (node (node (lf 117110136283269) (lf 9150593965840568942644) (lf 117110136283269) (lf 117110136283269)) (node (lf 139650863194294) (lf 9372026976508780085344) (lf 139650863194294) (lf 139650863194294)) (node (lf 2056419) (lf 972878684917268506) (lf 2056419) (lf 2056419)) (lf 8412580072309605793816)) (node (node (lf 121506572181645) (lf 105558888153146) (lf 121506572181645) (lf 121506572181645)) (node (lf 13758931085) (lf 134700107284500) (lf 13758931085) (lf 13758931085)) (lf 3260681) (lf 819740897981153308)) (node (node (lf 1450151) (lf 8855392024062220468288) (lf 1450151) (lf 1450151)) (node (lf 136904298930389) (lf 138001058676774) (lf 136904298930389) (lf 136904298930389)) (lf 3473749) (lf 954862082686615596))) (node (node (node (lf 112710479093893) (lf 7822239241346715402292) (lf 112710479093893) (lf 112710479093893)) (node (lf 7010591510958326464662) (lf 8855464092651374805076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136355549855972) (lf 6124985642184786214924) (lf 136355549855972) (lf 136355549855972)) (lf 702645110525100056)) (node (node (lf 100615582834835) (lf 8043645207327418089526) (lf 100615582834835) (lf 100615582834835)) (node (lf 15235326147) (lf 1130485978969063432) (lf 15235326147) (lf 15235326147)) (node (lf 8523800679) (lf 882806693175001126) (lf 8523800679) (lf 8523800679)) (lf 954846689658306584)) (node (node (lf 53328528777241) (lf 128649974579258) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295916691) (lf 134700241502230) (lf 14295916691) (lf 14295916691)) (lf 3211543) (lf 1026906483658801180)) (node (node (lf 90068884478223274941366282) (lf 8634112159970596012096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101305051) (lf 134702523875376) (lf 15101305051) (lf 15101305051)) (lf 3391845) (lf 1026920777309929516)))) (node (node (node (node (lf 1597587) (lf 105558888153132) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 123151745466440) (lf 7449468971) (lf 7449468971)) (node (lf 193520556818520) (lf 16443179102) (lf 193520556818520) (lf 193520556818520)) (lf 3359091)) (node (node (lf 14161191059) (lf 864790089333997620) (lf 14161191059) (lf 14161191059)) (node (lf 136901614280857) (lf 1144037459110920278) (lf 136901614280857) (lf 136901614280857)) (node (lf 62129856897071) (lf 828747003763834900) (lf 62129856897071) (lf 62129856897071)) (lf 810731500642664472)) (node (node (lf 119307280507017) (lf 8634031089679745056822) (lf 119307280507017) (lf 119307280507017)) (node (lf 1026932878448541828) (lf 134699301978120) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2089211) (lf 118759604551754) (lf 2089211) (lf 2089211)) (lf 9371972893730832941080)) (node (node (lf 15235113123) (lf 1117018059967332410) (lf 15235113123) (lf 15235113123)) (node (lf 52232641372183) (lf 138000520839200) (lf 52232641372183) (lf 52232641372183)) (lf 3195179) (lf 918820091662532636))) (node (node (node (lf 11074084997) (lf 131948912115756) (lf 11074084997) (lf 11074084997)) (node (lf 12148170915) (lf 1117015860944044104) (lf 12148170915) (lf 12148170915)) (node (lf 15504007363) (lf 16442441798) (lf 15504007363) (lf 15504007363)) (lf 3383707)) (node (node (lf 117108257235091) (lf 8412670159695316156468) (lf 117108257235091) (lf 117108257235091)) (node (lf 532509) (lf 9371972930014716657754) (lf 532509) (lf 532509)) (node (lf 811091) (lf 828755799991205910) (lf 811091) (lf 811091)) (lf 864774695634288664)) (node (node (lf 10470252690) (lf 8855464076158700388406) (lf 10470252690) (lf 10470252690)) (node (lf 12175256454401242972170) (lf 137998641659924) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 17114808510) (lf 1080949679992438812)) (node (node (lf 10847144907794593103878) (lf 1053947873035092032) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53332287332425) (lf 1130507971080994852) (lf 53332287332425) (lf 53332287332425)) (lf 3227975) (lf 8855464061865049227292))) (node (node (node (lf 79791760533807327459983364) (lf 1035953265466703916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239992635415) (lf 9150639015030982262860) (lf 30239992635415) (lf 30239992635415)) (node (lf 61029808136231) (lf 101164197134344) (lf 61029808136231) (lf 61029808136231)) (lf 128649974464519)) (node (node (lf 7822230218758660702340) (lf 864791188308705334) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1581121) (lf 9372063007504822370404) (lf 1581121) (lf 1581121)) (node (lf 1859763) (lf 91264163037216) (lf 1859763) (lf 1859763)) (lf 918817891968155672)) (node (node (lf 990878240020267148) (lf 1035933474257109050) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1974477) (lf 137998775877654) (lf 1974477) (lf 1974477)) (lf 3244301) (lf 819740899860201500)) (node (node (lf 11879620745) (lf 1035933474257289280) (lf 11879620745) (lf 11879620745)) (node (lf 136354476007636) (lf 1103500667102363686) (lf 136354476007636) (lf 136354476007636)) (lf 3178841) (lf 1026919677798285356))) (node (node (node (lf 13691486349) (lf 8633895980591412068404) (lf 13691486349) (lf 13691486349)) (node (lf 9076653869361651826838) (lf 9150621005030519259220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630363545429098538) (lf 7010429357724455305228) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9371648634557661675544)) (node (node (lf 12215058583) (lf 8855301946572114755638) (lf 12215058583) (lf 12215058583)) (node (lf 46734143692867) (lf 1103472077786349576) (lf 46734143692867) (lf 46734143692867)) (node (lf 7986798647) (lf 101166210596902) (lf 7986798647) (lf 7986798647)) (lf 8855392002071987912728)) (node (node (lf 35736342700049) (lf 1080976068271767610) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933972254741) (lf 1130493676758532122) (lf 48933972254741) (lf 48933972254741)) (lf 3490073) (lf 1116978477548388380)) (node (node (lf 15704875170) (lf 954875276826345544) (lf 15704875170) (lf 15704875170)) (node (lf 15101305045) (lf 1103489672657010736) (lf 15101305045) (lf 15101305045)) (lf 3359079) (lf 105557411708972))))) (node (node (node (node (node (lf 286725) (lf 119852807700524) (lf 286725) (lf 286725)) (node (lf 3288703019) (lf 1080976068271767624) (lf 3288703019) (lf 3288703019)) (node (lf 14832738461) (lf 134701986332720) (lf 14832738461) (lf 14832738461)) (lf 3441003)) (node (node (lf 3288473613) (lf 918833285130829876) (lf 3288473613) (lf 3288473613)) (node (lf 136901614297269) (lf 9372062998708729348180) (lf 136901614297269) (lf 136901614297269)) (node (lf 16175177963) (lf 666609718046916620) (lf 16175177963) (lf 16175177963)) (lf 954846689523761176)) (node (node (lf 18143619768329) (lf 981884780365283382) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042054213) (lf 1130500272620437512) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114783975) (lf 7231979454286396899370) (lf 17114783975) (lf 17114783975)) (lf 1026904284635775000)) (node (node (lf 87046201075363972919787536) (lf 1144030862041055290) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1531272257522401300) (lf 1130507970409906202) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3178785) (lf 918820090991411228))) (node (node (node (lf 1409359877) (lf 1080969471201902636) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622125) (lf 136347495612488) (lf 35737416622125) (lf 35737416622125)) (node (lf 1859683) (lf 138001460543550) (lf 1859683) (lf 1859683)) (lf 3375481)) (node (node (lf 14161240211) (lf 8633941016587685855284) (lf 14161240211) (lf 14161240211)) (node (lf 4228341811) (lf 1080990361923141718) (lf 4228341811) (lf 4228341811)) (node (lf 1974385) (lf 855785094202769428) (lf 1974385) (lf 1974385)) (lf 8855247886883911794712)) (node (node (lf 972861642219094152) (lf 1026920777310191670) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12027736542807803314182) (lf 1103472078054785036) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2007277) (lf 882809987951788094) (lf 2007277) (lf 2007277)) (lf 9372062965723380514840)) (node (node (lf 55528357404677) (lf 1144040757645852730) (lf 55528357404677) (lf 55528357404677)) (node (lf 1777753) (lf 16844898336) (lf 1777753) (lf 1777753)) (lf 3391797) (lf 8412670146501176623132))) (node (node (node (lf 11074183301) (lf 116554004594732) (lf 11074183301) (lf 11074183301)) (node (lf 3557187621) (lf 1080990361923141704) (lf 3557187621) (lf 3557187621)) (node (lf 195719848542276) (lf 16845226058) (lf 195719848542276) (lf 195719848542276)) (lf 702645106632753159)) (node (node (lf 99516339658901) (lf 981883680853770292) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738356244535) (lf 9372026973210245202010) (lf 35738356244535) (lf 35738356244535)) (node (lf 2007267) (lf 101165136855062) (lf 2007267) (lf 2007267)) (lf 1053925882802421784)) (node (node (lf 1286173) (lf 8855491097756464660534) (lf 1286173) (lf 1286173)) (node (lf 42336231399437) (lf 1103478675661520916) (lf 42336231399437) (lf 42336231399437)) (lf 3482023) (lf 810733700605444124)) (node (node (lf 126456052375714) (lf 8412634137495366893632) (lf 126456052375714) (lf 126456052375714)) (node (lf 66526426865689) (lf 134701181026340) (lf 66526426865689) (lf 66526426865689)) (lf 3195211) (lf 9372026939125384740892))) (node (node (node (lf 352267) (lf 1080992560946429996) (lf 352267) (lf 352267)) (node (lf 105015777091751) (lf 1144030862041071700) (lf 105015777091751) (lf 105015777091751)) (node (lf 1892581) (lf 855758700689211400) (lf 1892581) (lf 1892581)) (lf 918839882200645643)) (node (node (lf 47830433718291) (lf 1026920777309962294) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953567416) (lf 9372063010803357253738) (lf 12953567416) (lf 12953567416)) (node (lf 2007253) (lf 12348932128) (lf 2007253) (lf 2007253)) (lf 1035911484024619032)) (node (node (lf 6375612447) (lf 112155286896698) (lf 6375612447) (lf 6375612447)) (node (lf 5839167571) (lf 1130496975025029142) (lf 5839167571) (lf 5839167571)) (lf 3244303) (lf 9150404801462079504412)) (node (node (lf 12416589961) (lf 8855419045659984740416) (lf 12416589961) (lf 12416589961)) (node (lf 1794139) (lf 1130500274902138922) (lf 1794139) (lf 1794139)) (lf 3277151) (lf 1144013269854748716)))) (node (node (node (node (lf 548883) (lf 128649974464556) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 1008922871206674504) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332690001951) (lf 138001461477438) (lf 53332690001951) (lf 53332690001951)) (lf 3285391)) (node (node (lf 1204243) (lf 1008905279020417076) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 1080983764853276758) (lf 12416639129) (lf 12416639129)) (node (lf 16175177933) (lf 828755799320117260) (lf 16175177933) (lf 16175177933)) (lf 1026904284635430936)) (node (node (lf 48930482233365) (lf 1053942375476953142) (lf 48930482233365) (lf 48930482233365)) (node (lf 125908377182403) (lf 1130507969201946632) (lf 125908377182403) (lf 125908377182403)) (node (lf 206716307161176) (lf 972881985465417790) (lf 206716307161176) (lf 206716307161176)) (lf 1143997876692238360)) (node (node (lf 2885984291) (lf 131948912230458) (lf 2885984291) (lf 2885984291)) (node (lf 9003002018649834406036) (lf 137999044952090) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195173) (lf 1026906483658915868))) (node (node (node (lf 2483134469) (lf 116553870278700) (lf 2483134469) (lf 2483134469)) (node (lf 11216124826914795126800) (lf 1053962166686400584) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6778806307) (lf 134703328313412) (lf 6778806307) (lf 6778806307)) (lf 3473785)) (node (node (lf 46731190542357) (lf 981883680853655604) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 1117024657037197398) (lf 34638576050203) (lf 34638576050203)) (node (lf 202317723713584) (lf 101165002637332) (lf 202317723713584) (lf 202317723713584)) (lf 819738699897421848)) (node (node (lf 1269787) (lf 1144014369366655030) (lf 1269787) (lf 1269787)) (node (lf 48933166964745) (lf 134699570216972) (lf 48933166964745) (lf 48933166964745)) (node (lf 2089087) (lf 972881980499361854) (lf 2089087) (lf 2089087)) (lf 864776894657429532)) (node (node (lf 125906229436579) (lf 1144050653250650170) (lf 125906229436579) (lf 125906229436579)) (node (lf 48934106603545) (lf 16845226016) (lf 48934106603545) (lf 48934106603545)) (lf 3277119) (lf 981870486714236956))) (node (node (node (lf 73735) (lf 1117009263874179116) (lf 73735) (lf 73735)) (node (lf 99517816152213) (lf 1144042956669141064) (lf 99517816152213) (lf 99517816152213)) (node (lf 15369789637) (lf 5460866824533992112136) (lf 15369789637) (lf 15369789637)) (lf 126450682658827)) (node (node (lf 99516339626117) (lf 1144013269855027252) (lf 99516339626117) (lf 99516339626117)) (node (lf 96114251527134608856825886) (lf 9371981940512506298464) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 2023651) (lf 972859989193064470) (lf 2023651) (lf 2023651)) (lf 864774696171208728)) (node (node (lf 18143888187405) (lf 105557948629050) (lf 18143888187405) (lf 18143888187405)) (node (lf 182524098150412) (lf 1103486372243030036) (lf 182524098150412) (lf 182524098150412)) (lf 3178761) (lf 8855247889082935050268)) (node (node (lf 1368229) (lf 8412670166292385923136) (lf 1368229) (lf 1368229)) (node (lf 66526426767385) (lf 1103478676869480486) (lf 66526426767385) (lf 66526426767385)) (lf 3375445) (lf 864790088797028396))) (node (node (node (lf 80999653353768227677749252) (lf 1144050653250650156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642841239) (lf 8855446078252865290324) (lf 105015642841239) (lf 105015642841239)) (node (lf 1974501) (lf 5682263784414951669772) (lf 1974501) (lf 1974501)) (lf 7084252369413516525592)) (node (node (lf 84022336846697872777953286) (lf 864791188845625398) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 1103463281693196296) (lf 5033730115) (lf 5033730115)) (node (lf 8121147495) (lf 972878685588357156) (lf 8121147495) (lf 8121147495)) (lf 7822338305145354944536)) (node (node (lf 4228112407) (lf 123151745351738) (lf 4228112407) (lf 4228112407)) (node (lf 5839151123) (lf 1130507970141470742) (lf 5839151123) (lf 5839151123)) (lf 3195157) (lf 954848888547131420)) (node (node (lf 828759099600830600) (lf 9371954901322555981888) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 137453719216338) (lf 138000118399018) (lf 137453719216338) (lf 137453719216338)) (lf 3490145) (lf 954863182198259756)))) (node (node (node (node (lf 1335429) (lf 105557948629036) (lf 1335429) (lf 1335429)) (node (lf 7449485359) (lf 1117009263874179144) (lf 7449485359) (lf 7449485359)) (node (lf 12913288357382577635358) (lf 16845832266) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3441009)) (node (node (lf 10134659219) (lf 1080962874132086836) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184565) (lf 1035951066443415638) (lf 136902151184565) (lf 136902151184565)) (node (lf 69826572574827) (lf 7969849200743446724620) (lf 69826572574827) (lf 69826572574827)) (lf 1143997876691894296)) (node (node (lf 101715094462613) (lf 8633995060882726027318) (lf 101715094462613) (lf 101715094462613)) (node (lf 125908377182341) (lf 137997836697608) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712130777) (lf 107764488323140) (lf 16712130777) (lf 16712130777)) (lf 9371954879332323426328)) (node (node (lf 11476967587) (lf 1144034160575987770) (lf 11476967587) (lf 11476967587)) (node (lf 52232775721031) (lf 137999849668640) (lf 52232775721031) (lf 52232775721031)) (lf 3227943) (lf 1116978477548503068))) (node (node (node (lf 4630814725) (lf 125351037042732) (lf 4630814725) (lf 4630814725)) (node (lf 3959873587) (lf 1026943867054456904) (lf 3959873587) (lf 3959873587)) (node (lf 15369789635) (lf 138001863524420) (lf 15369789635) (lf 15369789635)) (lf 3219847)) (node (node (lf 83417800140907063963435012) (lf 7822338320538517733428) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 483357) (lf 8486511200076538052698) (lf 483357) (lf 483357)) (node (lf 1974449) (lf 101165136347158) (lf 1974449) (lf 1974449)) (lf 8633895965198249279512)) (node (node (lf 85232590957989897477251082) (lf 9371954895824997842998) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1477229061188648968) (lf 137998105427980) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 1720444884563509310) (lf 1026906483658686492)) (node (node (lf 125906229436549) (lf 1008911876090298432) (lf 125906229436549) (lf 125906229436549)) (node (lf 66526426882121) (lf 134702523777060) (lf 66526426882121) (lf 66526426882121)) (lf 3342661) (lf 1116978477548617756))) (node (node (node (lf 1122313) (lf 136347495612460) (lf 1122313) (lf 1122313)) (node (lf 1098977826827436180) (lf 9150539935839179931724) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003074083391570215076) (lf 828753600028393480) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1053942375476805639)) (node (node (lf 6641530511650192507012) (lf 9371954894725486215220) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 17047224511) (lf 9372063005305799114848) (lf 17047224511) (lf 17047224511)) (node (lf 2056403) (lf 101165405290522) (lf 2056403) (lf 2056403)) (lf 8486367048604578218008)) (node (node (lf 86321998758028) (lf 981890277923356730) (lf 86321998758028) (lf 86321998758028)) (node (lf 15906480269) (lf 137998642298900) (lf 15906480269) (lf 15906480269)) (lf 3293449) (lf 7084369465202851627036)) (node (node (lf 12416508041) (lf 9371900858127027437632) (lf 12416508041) (lf 12416508041)) (node (lf 123709622493337) (lf 1103486373450989606) (lf 123709622493337) (lf 123709622493337)) (lf 3490133) (lf 98961818288172))) (node (node (node (lf 10470137988) (lf 819754093999734836) (lf 10470137988) (lf 10470137988)) (node (lf 9076653869361651925158) (lf 9150611997831264501844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925227) (lf 6272559594774731063308) (lf 1925227) (lf 1925227)) (lf 8412417942723020161048)) (node (node (lf 100065759912082) (lf 8412580088802280210486) (lf 100065759912082) (lf 100065759912082)) (node (lf 124258908405955) (lf 1130488177992351752) (lf 124258908405955) (lf 124258908405955)) (node (lf 8523800663) (lf 101166210400294) (lf 8523800663) (lf 8523800663)) (lf 8265096191712208519192)) (node (node (lf 35736342732817) (lf 131948912115770) (lf 35736342732817) (lf 35736342732817)) (node (lf 14698569923) (lf 137998776385558) (lf 14698569923) (lf 14698569923)) (lf 3227927) (lf 1035913683047759900)) (node (node (lf 90068884532267570048622602) (lf 9371981922920320254016) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14832853205) (lf 138001058758704) (lf 14832853205) (lf 14832853205)) (lf 3424613) (lf 1035927976698888236)))) (node (node (node (node (lf 1597603) (lf 1008911876090232876) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 125351037157448) (lf 4228243495) (lf 4228243495)) (node (lf 1585320401457315872) (lf 16845832286) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391859)) (node (node (lf 10403111059) (lf 864790090273521716) (lf 10403111059) (lf 10403111059)) (node (lf 12953526425) (lf 1080989262411497558) (lf 12953526425) (lf 12953526425)) (node (lf 69826438324327) (lf 101165002129428) (lf 69826438324327) (lf 69826438324327)) (lf 7822230218754297856024)) (node (node (lf 119309428007063) (lf 8855392018564662329398) (lf 119309428007063) (lf 119309428007063)) (node (lf 1026937276495052932) (lf 137997836861448) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056427) (lf 118759604600920) (lf 2056427) (lf 2056427)) (lf 8634112137980363456536)) (node (node (lf 8338730055520019054755) (lf 1144039658134208570) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103367511432038939215151174) (lf 16443179040) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244331) (lf 8855355975473992138780))) (node (node (node (lf 13221568645) (lf 136347495497772) (lf 13221568645) (lf 13221568645)) (node (lf 12148170899) (lf 1144037459110920264) (lf 12148170899) (lf 12148170899)) (node (lf 15772442819) (lf 16845094982) (lf 15772442819) (lf 15772442819)) (lf 3408255)) (node (node (lf 99516339626131) (lf 8486457135990288580660) (lf 99516339626131) (lf 99516339626131)) (node (lf 434221) (lf 8634112174264247173210) (lf 434221) (lf 434221)) (node (lf 811059) (lf 855785094336987158) (lf 811059) (lf 811059)) (lf 83567716024344)) (node (node (lf 119857237680274) (lf 9150611981338590085174) (lf 119857237680274) (lf 119857237680274)) (node (lf 12175328511995280900106) (lf 1103472078591655956) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 3187075) (lf 1144000075715149852)) (node (node (lf 10847144912193109417990) (lf 1080969471201968192) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 66526963769429) (lf 1103489671851704356) (lf 66526963769429) (lf 66526963769429)) (lf 3260743) (lf 9150611967044938924060))) (node (node (node (lf 9740205138888510980100) (lf 1053967664244621356) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638307581975) (lf 1008922871206690900) (lf 34638307581975) (lf 34638307581975)) (node (lf 13208400242012121219142) (lf 972878683709308936) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 128649974464523)) (node (node (lf 7822230220957683957892) (lf 100060390441014) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592305) (lf 9150639029324633423974) (lf 4362592305) (lf 4362592305)) (node (lf 1728691) (lf 104465953177632) (lf 1728691) (lf 1728691)) (lf 954846689523990552)) (node (node (lf 120956816359564) (lf 1053947873035026490) (lf 120956816359564) (lf 120956816359564)) (node (lf 1974497) (lf 1103472078725873686) (lf 1974497) (lf 1974497)) (lf 3260685) (lf 8412535038512355262492)) (node (node (lf 1450149) (lf 1053947873035206720) (lf 1450149) (lf 1450149)) (node (lf 123159866671256) (lf 134701315244070) (lf 123159866671256) (lf 123159866671256)) (lf 3277145) (lf 1035926877187244076))) (node (node (node (lf 385041) (lf 8855256909476329340980) (lf 385041) (lf 385041)) (node (lf 9076653868811560468630) (lf 9371981933915436531796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630361895557480490) (lf 7231790286609372577804) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 810731499300421656)) (node (node (lf 12215050386) (lf 9150449851752004452406) (lf 12215050386) (lf 12215050386)) (node (lf 55530236715075) (lf 1103473177297993736) (lf 55530236715075) (lf 55530236715075)) (node (lf 7986667575) (lf 101166210727974) (lf 7986667575) (lf 7986667575)) (lf 9150539907251877609496)) (node (node (lf 53330676293657) (lf 116554004594746) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531272257522516036) (lf 1130494776270176282) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195163) (lf 1144000075715264540)) (node (node (lf 1917099) (lf 112155958018120) (lf 1917099) (lf 1917099)) (node (lf 15101305037) (lf 134701986136112) (lf 15101305037) (lf 15101305037)) (lf 3408231) (lf 4832313388))))) (node (node (node (node (node (lf 286731) (lf 123151745237036) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 1117004865827602504) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332690034775) (lf 138000521216048) (lf 53332690034775) (lf 53332690034775)) (lf 3457387)) (node (node (lf 2214731785) (lf 954862082686664756) (lf 2214731785) (lf 2214731785)) (node (lf 12953526455) (lf 1026940568519524438) (lf 12953526455) (lf 12953526455)) (node (lf 15906726117) (lf 828747003226963980) (lf 15906726117) (lf 15906726117)) (lf 83568655433752)) (node (node (lf 48930482233367) (lf 1008906378532159542) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042086981) (lf 134702523547656) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114783927) (lf 7969849217236121141290) (lf 17114783927) (lf 17114783927)) (lf 1053925882802651160)) (node (node (lf 87046201075363972785569808) (lf 125351037157434) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 119311307415701) (lf 137999044624410) (lf 119311307415701) (lf 119311307415701)) (lf 3211553) (lf 954848888547246108))) (node (node (node (lf 2483101701) (lf 1116998268757737516) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605713) (lf 139646433149000) (lf 35737416605713) (lf 35737416605713)) (node (lf 6913040483) (lf 138001460576318) (lf 6913040483) (lf 6913040483)) (lf 3408249)) (node (node (lf 1220629) (lf 918833285130944564) (lf 1220629) (lf 1220629)) (node (lf 4228341803) (lf 1117019159478976598) (lf 4228341803) (lf 4228341803)) (node (lf 24696987758) (lf 882806691967041556) (lf 24696987758) (lf 24696987758)) (lf 9371756720948718764056)) (node (node (lf 972878684850667668) (lf 1035927976699150390) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12027736550504384708614) (lf 134702523580428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2007261) (lf 972881979022819390) (lf 2007261) (lf 2007261)) (lf 810733698323677212)) (node (node (lf 10773132750418740527108) (lf 1080992560946430010) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 53332287348821) (lf 16844931104) (lf 53332287348821) (lf 53332287348821)) (lf 3359031) (lf 8486457122796149047324))) (node (node (node (lf 13221666949) (lf 1008922871206674476) (lf 13221666949) (lf 13221666949)) (node (lf 3557072917) (lf 1117019159478976584) (lf 3557072917) (lf 3557072917)) (node (lf 195719848542244) (lf 134704670687320) (lf 195719848542244) (lf 195719848542244)) (lf 98959536521227)) (node (node (lf 117108525703317) (lf 1008905279020646452) (lf 117108525703317) (lf 117108525703317)) (node (lf 69823350956091) (lf 9372063002007264231514) (lf 69823350956091) (lf 69823350956091)) (node (lf 2007251) (lf 101165136986134) (lf 2007251) (lf 2007251)) (lf 1080947480969297944)) (node (node (lf 18143888236565) (lf 9150639002936354357302) (lf 18143888236565) (lf 18143888236565)) (node (lf 182524098199620) (lf 1130500273425743892) (lf 182524098199620) (lf 182524098199620)) (lf 3514795) (lf 8264952078723155656732)) (node (node (lf 11879637157) (lf 8855355995265201438784) (lf 11879637157) (lf 11879637157)) (node (lf 66526963769417) (lf 134701181157412) (lf 66526963769417) (lf 66526963769417)) (lf 3260747) (lf 9372062967922403770396))) (node (node (node (lf 614411) (lf 1117021358502264876) (lf 614411) (lf 614411)) (node (lf 105015777091735) (lf 8855419056655101018196) (lf 105015777091735) (lf 105015777091735)) (node (lf 1974503) (lf 7969849198544423469064) (lf 1974503) (lf 1974503)) (lf 981890277923356679)) (node (node (lf 30238650343447) (lf 1035927976698921014) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953567408) (lf 9372063014101892137072) (lf 12953567408) (lf 12953567408)) (node (lf 2007221) (lf 972881979022753824) (lf 2007221) (lf 2007221)) (lf 1080947480969412632)) (node (node (lf 2080595991) (lf 116553870278714) (lf 2080595991) (lf 2080595991)) (node (lf 6107603027) (lf 1103478675795738646) (lf 6107603027) (lf 6107603027)) (lf 3260687) (lf 9371765730346996776988)) (node (node (lf 1515697) (lf 9371927879724791709760) (lf 1515697) (lf 1515697)) (node (lf 52232909840411) (lf 138001058709546) (lf 52232909840411) (lf 52232909840411)) (lf 3318163) (lf 100059450884140)))) (node (node (node (node (lf 548899) (lf 131948912001068) (lf 548899) (lf 548899)) (node (lf 3288719403) (lf 1035944469373550664) (lf 3288719403) (lf 3288719403)) (node (lf 69825364451415) (lf 134703329247300) (lf 69825364451415) (lf 69825364451415)) (lf 3309935)) (node (node (lf 1543675923) (lf 1026919677798334516) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297241) (lf 1117012562409111638) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906676941) (lf 855785093665898508) (lf 15906676941) (lf 15906676941)) (lf 1053925882802307096)) (node (node (lf 48930482233353) (lf 1080963973643829302) (lf 48930482233353) (lf 48930482233353)) (node (lf 125908377247941) (lf 1103489669972656136) (lf 125908377247941) (lf 125908377247941)) (node (lf 25233924214) (lf 104465953570878) (lf 25233924214) (lf 25233924214)) (lf 8265123213309972791320)) (node (node (lf 2886000675) (lf 139646433148986) (lf 2886000675) (lf 2886000675)) (node (lf 9002984002601856041108) (lf 134701180551200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227941) (lf 1035913683047874588))) (node (node (node (lf 4630618117) (lf 5771952172) (lf 4630618117) (lf 4630618117)) (node (lf 16174817457) (lf 1080983764853276744) (lf 16174817457) (lf 16174817457)) (node (lf 7181492323) (lf 1103500669115629636) (lf 7181492323) (lf 7181492323)) (lf 3506553)) (node (node (lf 46730922074117) (lf 1008905279020531764) (lf 46730922074117) (lf 46730922074117)) (node (lf 532539) (lf 1144046255204073558) (lf 532539) (lf 532539)) (node (lf 24696987696) (lf 7969849205141493235732) (lf 24696987696) (lf 24696987696)) (lf 819738700836945944)) (node (node (lf 50031738724379) (lf 8634058111277509328950) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166948361) (lf 137998105133068) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438225983) (lf 972885277557702724) (lf 69826438225983) (lf 69826438225983)) (lf 85766739165212)) (node (node (lf 12148056197) (lf 918839882200711232) (lf 12148056197) (lf 12148056197)) (node (lf 53332287348809) (lf 1103473179177041956) (lf 53332287348809) (lf 53332287348809)) (lf 3350935) (lf 1026906483659030556))) (node (node (node (lf 188423) (lf 125351037157420) (lf 188423) (lf 188423)) (node (lf 1098979476296319140) (lf 1117024657037197384) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15906676933) (lf 828743704423596040) (lf 15906676933) (lf 15906676933)) (lf 819754091852234759)) (node (node (lf 117108525670533) (lf 8265123228703135580212) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200686117047) (lf 9371999954911015813216) (lf 140200686117047) (lf 140200686117047)) (node (lf 2023635) (lf 101165404782618) (lf 2023635) (lf 2023635)) (lf 7822284261949826400280)) (node (node (lf 86322065875085) (lf 918839882200645690) (lf 86322065875085) (lf 86322065875085)) (node (lf 14832738501) (lf 1130507970007253012) (lf 14832738501) (lf 14832738501)) (lf 3211529) (lf 9150395794262824747036)) (node (node (lf 12416589991) (lf 8486457142587358347328) (lf 12416589991) (lf 12416589991)) (node (lf 103971162662587912732344344) (lf 1130500274633703462) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3391829) (lf 98960878764076))) (node (node (node (lf 81000833945388945089052676) (lf 819754092120686644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015642742935) (lf 9150593983432754987092) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040037) (lf 666609712812425228) (lf 2040037) (lf 2040037)) (lf 702645109585575960)) (node (node (lf 84023517438318590189256710) (lf 7822284278442500816950) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033746499) (lf 1130484879457419272) (lf 5033746499) (lf 5033746499)) (node (lf 8121147479) (lf 7969849213937586257956) (lf 8121147479) (lf 8121147479)) (lf 918817892639277080)) (node (node (lf 6375596055) (lf 125351037042746) (lf 6375596055) (lf 6375596055)) (node (lf 14698586323) (lf 137998776188950) (lf 14698586323) (lf 14698586323)) (lf 3227925) (lf 85767678803996)) (node (node (lf 58827831877675) (lf 8486529200181396406336) (lf 58827831877675) (lf 58827831877675)) (node (lf 137453719216282) (lf 138000118562858) (lf 137453719216282) (lf 137453719216282)) (lf 3514795) (lf 100061329932332)))) (node (node (node (node (lf 1597573) (lf 918839882200645676) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 1144030862041055304) (lf 3154468903) (lf 3154468903)) (node (lf 1843297) (lf 134704671424600) (lf 1843297) (lf 1843297)) (lf 3457393)) (node (node (lf 10403094675) (lf 1116991671687921716) (lf 10403094675) (lf 10403094675)) (node (lf 12416622745) (lf 1080987063388209238) (lf 12416622745) (lf 12416622745)) (node (lf 62129856929839) (lf 972854491634925580) (lf 62129856929839) (lf 62129856929839)) (lf 810731499703140376)) (node (node (lf 119307280507029) (lf 954863182332723254) (lf 119307280507029) (lf 119307280507029)) (node (lf 1026937276964839618) (lf 1103500665089097736) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16711884985) (lf 118759604551750) (lf 16711884985) (lf 16711884985)) (lf 8486529178191163850776)) (node (node (lf 11476983971) (lf 1035953265466703930) (lf 11476983971) (lf 11476983971)) (node (lf 52232775720983) (lf 138000118136864) (lf 52232775720983) (lf 52232775720983)) (lf 3260711) (lf 1144000075715379228))) (node (node (node (lf 9463472261) (lf 126450682888236) (lf 9463472261) (lf 9463472261)) (node (lf 3959840787) (lf 1053965465221333064) (lf 3959840787) (lf 3959840787)) (node (lf 15369789603) (lf 16844931142) (lf 15369789603) (lf 15369789603)) (lf 3416479)) (node (node (lf 83418980732527781374738436) (lf 954862082821095476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532533) (lf 8855446081551400173658) (lf 532533) (lf 532533)) (node (lf 974947) (lf 6272631657866327261206) (lf 974947) (lf 974947)) (lf 8855256894083166552088)) (node (node (lf 85232590957989897410068490) (lf 8486529194683838267446) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 58829979623499) (lf 1103464382010146836) (lf 58829979623499) (lf 58829979623499)) (lf 17114808566) (lf 1035913683047645212)) (node (node (lf 1026919682161262724) (lf 1026926274868215872) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48934106505241) (lf 138001058660388) (lf 48934106505241) (lf 48934106505241)) (lf 3162439) (lf 1144000075715493916))) (node (node (node (lf 40133852274697) (lf 139646433148972) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098979476296204436) (lf 1117004865827684428) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1892455) (lf 855785093397463048) (lf 1892455) (lf 1892455)) (lf 1053942375476805643)) (node (node (lf 7822122132367603810436) (lf 9371972909123995729972) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 139650863194294) (lf 8855473108646722584676) (lf 139650863194294) (lf 139650863194294)) (node (lf 2056371) (lf 972862188216320026) (lf 2056371) (lf 2056371)) (lf 8633941001194523066392)) (node (node (lf 120956816408724) (lf 1008911876090232890) (lf 120956816408724) (lf 120956816408724)) (node (lf 130305886822541) (lf 1130488178931875862) (lf 130305886822541) (lf 130305886822541)) (lf 3178765) (lf 819740898920677404)) (node (node (lf 1515687) (lf 1008911876090413120) (lf 1515687) (lf 1515687)) (node (lf 136903762026649) (lf 1130507971215212582) (lf 136903762026649) (lf 136903762026649)) (lf 3359063) (lf 981883680853491756))) (node (node (node (lf 112160656171140) (lf 8412535051706494795828) (lf 112160656171140) (lf 112160656171140)) (node (lf 9076653869361651925142) (lf 9371972926716181774420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61030076801099) (lf 6493920523659648335884) (lf 61030076801099) (lf 61030076801099)) (lf 8486204919017992585240)) (node (node (lf 10201784466) (lf 8486367065097252634678) (lf 10201784466) (lf 10201784466)) (node (lf 1613893) (lf 134699301470216) (lf 1613893) (lf 1613893)) (node (lf 8523800631) (lf 101166210433062) (lf 8523800631) (lf 8523800631)) (lf 8412670144302153367576)) (node (node (lf 53328528777233) (lf 136347495497786) (lf 53328528777233) (lf 53328528777233)) (node (lf 14698569875) (lf 137998776516630) (lf 14698569875) (lf 14698569875)) (lf 3277079) (lf 1053928081825677340)) (node (node (lf 90068884532267569981440010) (lf 9371999937318829768768) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832853197) (lf 1103486374122078256) (lf 14832853197) (lf 14832853197)) (lf 3457381) (lf 1053942375476805676)))) (node (node (node (node (lf 106663500726404) (lf 1026926274868150316) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449468967) (lf 126450683002952) (lf 7449468967) (lf 7449468967)) (node (lf 193520556769312) (lf 16443179118) (lf 193520556769312) (lf 193520556769312)) (lf 3473779)) (node (node (lf 12013723795) (lf 8043645206227906461748) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 1117018059967332438) (lf 16711688377) (lf 16711688377)) (node (lf 61030076833839) (lf 828752501322055700) (lf 61030076833839) (lf 61030076833839)) (lf 810731501582188568)) (node (node (lf 119307280490633) (lf 9150539923744552026166) (lf 119307280490633) (lf 119307280490633)) (node (lf 1026937276964839556) (lf 134699302109192) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2056411) (lf 118759604731992) (lf 2056411) (lf 2056411)) (lf 8855473066865280729112)) (node (node (lf 1351717) (lf 1053968763756265530) (lf 1351717) (lf 1351717)) (node (lf 103367511432038939215151126) (lf 16845832224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178801) (lf 9150503880653881835548))) (node (node (node (lf 10000375941) (lf 139646433034284) (lf 10000375941) (lf 10000375941)) (node (lf 12282388643) (lf 1117018059967332424) (lf 12282388643) (lf 12282388643)) (node (lf 15772442787) (lf 16845226054) (lf 15772442787) (lf 15772442787)) (lf 3441023)) (node (node (lf 117108525670547) (lf 8855392017465150701620) (lf 117108525670547) (lf 117108525670547)) (node (lf 434205) (lf 8855473103149164445786) (lf 434205) (lf 434205)) (node (lf 679987) (lf 882806692101259286) (lf 679987) (lf 679987)) (lf 954846689523875864)) (node (node (lf 14631010459) (lf 9371972910223507357750) (lf 14631010459) (lf 14631010459)) (node (lf 12175328519691929477130) (lf 1130493676355878932) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 3195139) (lf 810733698726395932)) (node (node (lf 88859811120685952352403462) (lf 1116998268757803072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53332287332377) (lf 134701180829732) (lf 53332287332377) (lf 53332287332377)) (lf 3293511) (lf 8855473069064303984668))) (node (node (node (lf 10201669764) (lf 1117018059967332396) (lf 10201669764) (lf 10201669764)) (node (lf 11437512784544503578662) (lf 1026937269984608340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 13208400238163494748198) (lf 101164197330952) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 105557948628999)) (node (node (lf 7822230220957885309060) (lf 954863182198292534) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738356162593) (lf 9150666050922397696102) (lf 35738356162593) (lf 35738356162593)) (node (lf 9224480056518695862450) (lf 12348604448) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 83568655663128)) (node (node (lf 2214846491) (lf 1080969471201902650) (lf 2214846491) (lf 2214846491)) (node (lf 16175079629) (lf 1130493676490096662) (lf 16175079629) (lf 16175079629)) (lf 3326221) (lf 8486322014807327686684)) (node (node (lf 12416491657) (lf 1080969471202082880) (lf 12416491657) (lf 12416491657)) (node (lf 136354006204568) (lf 137999850127398) (lf 136354006204568) (lf 136354006204568)) (lf 3391835) (lf 1053941275965161516))) (node (node (node (lf 9961448981879765155846) (lf 9371765743541136310324) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 106115288719541) (lf 9150639019429028773972) (lf 106115288719541) (lf 106115288719541)) (node (lf 137454793089250) (lf 666609715362562060) (lf 137454793089250) (lf 137454793089250)) (lf 83566776385560)) (node (node (lf 1253401) (lf 918834384642572342) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 1130494775062216712) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114800375) (lf 7969849215037097885734) (lf 17114800375) (lf 17114800375)) (lf 9371900836136794882072)) (node (node (lf 53330676293649) (lf 1008922871206674490) (lf 53330676293649) (lf 53330676293649)) (node (lf 1531272257522515988) (lf 1130496975293464602) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244315) (lf 864776895194464284)) (node (node (lf 15704875170) (lf 981896874993221704) (lf 15704875170) (lf 15704875170)) (node (lf 15101304989) (lf 138000521019440) (lf 15101304989) (lf 15101304989)) (lf 3457383) (lf 112155286781996))))))
set_option maxRecDepth 524288 in
private def p19536 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14f629e85609b4b2fe412e8b68851b0a344ae4d89802201fc6d2853e970306545c045b38c4616ca6b6c0951bed353e6eb807e9777158c03f4b818a3a07fa5bfcdef03012df66f6855a96f7024c0764b6d880e2b2a5abc06503e12ce6157889296570ac415b895c832f14740cb4869809a021c0b0818101da36ec2c446299aee025c6c28d6d1672042c5ad4197832e07ea2a0c5e70a81177e30685668b9f18dc2ef459d8c5618a22b4c56900fd09de5c28d8516d9089e6c28b82844b17642f7864283e718dc2e741e583ca0894113859d1b0a09dc5b68ba102c2013c5fc8d8317d2083c032808b00fe158c60686350b36075c0f9818f17ad21960eb8c0c8cb730342a8c1eb161909de6c285510cb6135c2658277050e21922a8c2db10c90a3616d851d051a15446a7465b85ce147432d48658a3614744068869058e208a2cec227044a07945c2851b0a3a16744068869058e208c32ec28705c516762ce8b848cb70a344ae459d8a3614742ce880c844f36a4112c1e509ae132c28d851d044a089c32d8d851c0637a416a8279045e070c4328dff10c1196e0f28227044a147432d822f1b0621945bf81d316fa085c6ff8dd88cb707946c48224844f146c28e8868844b089c5c2822509ae132c28d851d10d20b1c16588230fee0a1c0e982748b3b21a416587f6851b146c28e828d058a0b2c4fb428d8a3614744a482c711f1089e0f38d85044a135c265851b0a3a09dc43487f705963032112c51d1019079626b84cb0a3614741598d4f044a089c0f28d851c0637a416a8279045e070c4d38dff133d0796113822505662e0c5bc851d051a07946fd8b570d89089e11282b3044e079c5c14551859223a20e3c1c704e9089e6a784d7099614746c281e704ee23a41728b8112b908961598d4f09ae132c28e8da916f63614703822517f20b9c113895c844b381c28e822512ba0a4415e8892844b381c6c28d4f09ae132c28e8225044f0b2447481d704f9089611382251b06361428e865d0cb62db45f48e050406081c5eb8bbb1656063c0ef814103ee2c345a7859d1c02040c311855100b1381e6c28d4f09ae132c28e82e304ee25744748b81859230325bdcb83170214740fe8b7f040607845bd4b5796ae041457a453589ea102c29a4e058392073c5dd820317f1380e28d82d88283147c0a04e018a3e008c0128b2b169e050604b814f028137fe24c8d8a9adb04140818b3a8c7318ec31c8d6c9bfb2dfc23c8b889a9b353457a4dfb8a36099c16c4df9812e35da59fcb3f02022d7a6f4c51b1bd137de13380f49beb188c2ca4df396ca2d0c5808df1820603b26f7c5891bdb188c2a84de380a2378a6f5c04f00fe36e40784de985aa0a1c16c4de78a3a07f45f64de58116022457c428d8a360a7414682d29bc7009402c4de197b2116c61b45598c6a15626efcd3f0be1363e2608d8f0be1377615589929bb7010403a4dd980ca01440c78dcb03e6164c31a859a9b6f36dc2ca4dd78ac218cc2ab4dd586a6374e0218078845b0214106822c9ba300dc03a4dcf8a3a146c4d28495133d056e29180370072056a6e6c56500fd16ee31185ba831306241004dcb831e06ea6e4c0871735371e177839b064d36a628d8da89b8b0064100400380b2000c0764dc388f230526e0c06d045636fe2ac8dbd8c6a16826ddc6230ae936e62ba8db78c4615926dacdb5171605bc5ab4db582ce05ac5ba4daf8a3636ba5dbcbb704062f9a2b8c6330ae136ce0278027010e04146d8c0591af701fc6bd854c8b0318342c042658a360b8413282d29b5f0b6416a826505d1364e6c985909b5b059c0764dab8c6616426d4c2d91b1a0b526d3c6350af916de31985b69b4b18d42b14da38b0a060a6d0c08b1b35367e28d82d505b6366a6cec51f027d14f629e854d00b1366e0c085851b3314f42b0807e8b2f06e42bbc5770c1a165a6cbc0ed00b236562b88d938c6615322b6c6350ad936460e982e89b1f18ec30d4d8d850e0ba26c5c51b1b120b641438c209b13146c16a45438a861662301c6370c05361e2cc807f0a8615a26c2c51f1afd360e28e81fc9b03063c0dc4d7f813a050a6bec22b00fe167c6bdc6330ac135e60ee82e88c2f190425485458a8a185a2a5c4eb0a9614ca6bbc51f028535062758d409aeb13ac28745ab878e35722a4c5490b5535ce15a87348a8f0dfc2ea85110a8e18ba6b8cd670a97152c31c441d82e610726b7c4ed0a1935b627585348b4b18dc2d24d6b89ce35aa2a5c54b0c4a14421cec4f906420e726b5c23904a1207e40f82af10110a2e28184e1051614626b4c4eb0a21359e27b85348b4f18ec2d345e98b9e18dc2f44d6581d609822e8c62b0ba115ee2a3857a9ac717342ebc63b0bad110600c801b08813586075839e9abf14c425386390c7618426aec50d0bd7106c314862b0bd5356e1d48d5986ca0df26abc51b0a5535562de8d538c1a15da6a8c4e109fe14626a7c51b0a3a26a26a6cb1507ce2c726a5c1b5035a007a6a4c4050a55351e0cb81f89a8b143c2238d438c4e17ce31b85f287d70cdc1f54d418a1e14cc3128d3f8c7618e269ec0a5027934ee69d8a6d07562a5a69dc3b1077a298269cc4f10a2134de1b88373003d34d611484ae87d3101c1b483e893af275c1d883b51369275e4d983c713ad248e69a8903078e248a69ac3b1076a241a699c3210661) (ReplayFast.packedGroup 6 0x1340fa806500fe1594311857512aa11e45ec8b7111c62d424aac04d16ee2d544718be283eb013402a81f517962d94033825d00fe36e46f9493182da2ddc5b888f388f22d92471c25d1be117165f8845b179515f628d8bf117962d94297825d1285158e012810300b112862db854c83e3002c28f851d170a07c45f441f58016147c28e8b8917da07c66e28142826305b40b88b751b0a2e2a005c00b010e02245cd81310016021c55e4131801602240438b9b03a607c4098851f0a3a07d44988c2a83eb04c40f882ad0a36147c4ca851d1326134c26584611322127470341f18016021c60e41898112372209bc2df12a904d647188f281eb0b7c479400b81ea36a409884a1032e2a2c55f89a900c601340c480f50942065c702807f0ac618d42e2813103ea2afc4d48063009a062407a84a1032e381403f85630c6a17142cd857d02620ab409b8135001a002c048814503e2081c101851f02620ab428d899500c62dec597852f00ea2d540228bc8957f12840cb8131151612840cb8be917e226a4031804d031203d4702807f0ac618d42e281310a3e146c6da8b7a89432afc59a813109412cd655f8c251b062afc0c480f50262147c28d8bf1187a14bc1738dff172d2afe4d48063009a380c03f85650c4616542b186350b3615f42b086330a9a062455f8b35055a2f5c6e58c2a966b132c26984610262018c28f851b0a3a264c4ca8137026a26440058091028a12740f88b55186a081c023807516692afe55f8d8317952afe26584d308c226a4031804d1c0601fc2b186350b8a14740fe8bf116f6116c6fb49a982d2057c5d0418981ea36a407a8bff01ea2fe40b48063009a302c110807f0ac618d42e281311352065c5f2818916f52a4622e861d0bf926a626584d308c2147c28d8bf9179e302c60381f78a5e116c560418997f207dc60540f5831226a40c481970a3603d454882d904b209bc031804d17d630fc10d807f0aca188c2ba8abe952303d40c4819702622a2e5f584a1987e309461e81f78a3e146c156852f132903d607a81890a360b6412c81970262362c54584a103ed2a2e07a81890a360b6413781970262018c0268b6504362dc403f85551b9e158a250c0630a3e146c28e809307362a2c54884a11bd503d60c4819700c6013407a8e0b00fe158c31a85c50312065c5bd40f58312065c0988063009a382c03f85630c6a171407a8be903eb30ac2aa8c2681eb018c026807f0ac618d42cd857d026203d415681f481eb04c428f851b1b6a03d24d4c16913512dee098806318962fbc2aa8c42957f2dbc5bd8ba48aab0bbc2aa41f783ee2fba498cddd184d07d609a813700162e020c4c1f50312146c16a82e11262304a55ec51b05aa0b845cf49318312362c28d82d505c22f4c28d818905b20964031804d043e116c2b3c93100fd07d60b581f4882b085c6c0418983122f5c098851f09a6132c28d851d184a1184615845b157a2b0424a84b5157d06267018daf02d2018c026807f0ace18342f281310a3e134c265851b08c206245ef8be30a5e10545608321146506260b48063009a01fc2b286230b2a04c428f851b0a3a376422d899115820ab4165852f17de06240df4dd982d2018c026807f0ac618d42cd857d026203d4156818f170204d22dcc5b91b9f18d42e24db58a5e37ea20ac52f082936be098851f0a36147461e8c3f0a5e265415681fd17d530a603f8db901dd26a6096851b02be36d45d0826f05b12686252851b0a3a26a424c8dcf134130766c18b9697030b040f842cd834e0adc11540f58aca188c2ca85610c6615345f8819717c60b0c701804d0a3a2e040c58db7040206e407f801904b2097407a8b76800709740014265842608745e741f79896099410d8063009a063c22d8d8682630b3409880891bb2301a098c2cd188604c40fb8c2884cb2f7c1328dae83ef0b346d4851b183a0b520fac15f175504c61668c4b00c601340b4822100fe158c31a857d0b3638340cb8bef08f20ab40fa81f7001604c2706c2cd1896018c0b4804d044201fc2b186350b362f7c6c18bef08f20ab40c781f69c0f079c6104c2b9b1630aa61ac04d187e381c61a4de1804601c2166c3e7188a360c5f6821b02d6018c02682cd00fe16b60438ba6859b0f9c6228d8317da086c0b5804d0a36159431185750b2a0b3461382d904b2383c7068bd8859b159c30685ad188a086c0b582ad0a5e0b346f08c0105be2e9a6f0c1d3188a134c265851b08c237844d24e0d84de38345bd8ba69c1f01346c04c1d85c230722b5c56b00fd07d6156847903e938365ba83e716e1382e10c8be9043630aa0fac2c103e938260f28dfd17192cbe5978b3507ce155623c8340843308642aa4e0780520cac02e426584ca3072434c10510d12dee0828b7a9c0b15e41098be89c07380c10f822117ad380e5f1821d1855380611782e69bff0b7c4f34dfb855226526fbc51f0a362fa45f6852f07ce2b026e5c45b1b95361e6c381ba9bbb11e46ee461d8c6e18742604dd983ce3072471c51f0a36238c16282c9132923ce28f851b11e6279c16589549b6f01346db4dd79bda168a6dbc02700b12e065f88b811791365e0268db08af308641078bf88a7b013429e455584422fc2001c04d0006179c2cc81b9001600146cb4003809a15542bc8002926336dc0de48e38a3e146c49882c711c5)) (q (ReplayFast.packedGroup 6 0x16202dc04d00b506e602881b880e30184038413380c604ca192c053064901b6030806c867b019c19e432380a60c8a193c053064d06fe02881be837b01440de40f1809e03c2077c04f01dd0cee033833a867f019c19f406f80c201ba1a0c067068115f631585f48af318dc2e545758c46163a2b7c6230add159631986088ac718cc2e145618bde17b22a8c5ef0bc115062f785d88a7f17bc2ea453d8c32181a29dc6190bfd14e630c85c08a6f18642fb43918c760e4228cc63b0c01130631d85fa890716bc2da44818bce183a23fc60d0bc9115630685dc882b18342c540118c6a00421f8c6350b610fbe31a858c87db188426043938c3e13021c8c61b0981004629f80108303021c0268180871f014420a438d8126013c6d6425389ce094a12ac4e704a90e2e28d853a8673146c29b42d58a3614e2156c4e507190aa628e8480854f147c1f7428d8a3e0fc213bc51f07d909be271845484cb13941c9425789ca0e3a128c4e50715093e2728390844f1474241421b8a3a11fa10cc4e704a10806273825683ef139c12741f589c2146208ac1151ad9002e0058b1883bf002c58941d180162c320e5c48f0a55065e087818283032dfc02c4141887a007a09bc09501f104c66de859a81eb00dc02f407f8b5e1722018c07f182a01fc60680f5026201fc0dd80670062065c0e58201026e08045fa8b9f02da013c04582df176e35f209bc0671b0a07440fa403181ea01fc09881bb03c600c209ac061010a0834016806c80ff03d4098807f00162c540ea8bd903be2f040c58c2704ca36145b8804f04ba06e42c886330b3e135c265827d180204b40f282e7174e022c16f88db045607bc6f3407f83d60502018c2e71b0a135c265827d00ce04b40f281350672361409b826503ea147c0a1808d012e01fc5ca8b91167609740c58031037200442a0859880ff147c0a180971b3a05140b682651b0a04dc0fb808b05be01fc6be85610c66360c2c2818102022cfc1018b4283ef04dc5e78b47176636940c5859701d907d66c28b5b16d22d7c0b1808b05be35f41018d8316c905060058b0d160a084c1738d83028107460298b6e828336140058b051bca2bcc57c816d05be0504577810100163614579804f00ce36740a28d9a8283002c5808b0502822bac10382a70ff503b6047810101d9073e00d8013063906ee0058b08826303d40f4813082b7370c6104137809e01445b14131825a07940058b15164211e46c18b0081eb002c07a813115ea07545c141318262219407a413181ea04c417381d9032e04da098c0f5001606ec07a800b02b603d40e8800b164212d4005819716020ab423c851d134e26840e781c305ca04c20ddc1d11619056e0e88b1481eb03d42ba403d807a017a07ac0f502b505f6005855082b7002c32d41318a3a0ab40fa4119841a02146be40f582620b9c13280f517b230045d3805105be022c621800b162a2e9c622816900c6147c28d852f00fe279c4b18561025e18cc3c1858502b604640c040f5826203d40be411981fe017a07ac13105ce147c0dd81f705be03d45f18bdf07ce199c08c41f784322eaa07ac2e701ea0144173811905be134c2658461187a116c154895a81eb022c028826502d2018c62583e700fe07dc07a856504b2188c2ca81df0372062c5e441bb8016147c28d8b2115f2353458e82df0a5e279a0bec2e700162c145e78b9b1816014408c8c0682f701440dd411984ca05a4031851f09ae132c28d83e70a5e07dc09a89e704fa0464388817d02f6104c03f85df0bc908661f381eb03ed04de005851f16022c1457c8d4d055a04da0fbc4d7099609d4171813483eb11e41464131801604c40f484cb09a61184005851f0a362bfc5908b131a9a07dc58e41f19a9e01c20c4c75305921da2098c1e91619002e47181310a360b6412c82d505b6147c0a1808d1b3a05146c2800b031221a40b78baa83132d6c0b28b74801704c400581e50a3e146c0c4819705aa0b6416d825904de08642d681f11b3a050c0a2808d03ea11e46c542198262062428d82d904de065c10c851f0afa050c0468d9d028a04c428d82d904b20b5416d81f50436362a10cc18911c6147c0a1808d1b3a05140988df90a360b64137825905aa0b6c0cb804d0c5207d40328d9f00fe2cec012853c83e3021c0058b78831306246d48130831304c400584d70996146c16a82d905c2089c13c41318262309c005813103ca06245eb819717d211e46154189801604c413b818902c22e820c4c1f102622fe40058277170a147c0a18097169e040c0c48de30a9a18cc2b0821100ce013403f41318016079409881970afa36144988131032e15f428f8143012e07c40c48d85043201342b18b7116a22fb4012810300ca36c22b1c131032e15f428f8143012e07c40c48d8504320134033807f001607940cb8579009a1584319854d0b8a11e42b18b428b8b1584319854d009a158c5aa457991e62dda100c5791c0a2f920f8c00b03ca080461581f108f2309a0f8c20103e115f60058e088403074c09841f596ca21a45cb41318016079428f851d026230fc5c38143003208045f58479186d04c600581311c06079428f84d7099614744718d85028609f400c808d012e08040fa80870afa2eb423c8ba68afb132c269846117de17142be48e3801615d60f28b8d1b0637f20fac00b03ca) (ReplayFast.packedGroup 6 0x3c261ec4ef187901c6016807096af0d945ab4609805618222cac10b0b2930060158c0090cb0a4443240ed809e03b22c2c0810b091936243864c971b03145c64c3f808206da5adc2c305cd192e2ef82b1057a192a329c0b116b5191e257822305d1177e32382b30ca506fe07d85df0255063e0c781be8f6f1edc15a898e987b0eac1b283a0986f0fec1564c3589f213bc27a8ae0949330d45248493149930d624c849514852c260118b08985715f42544c29823603d2613c36f05192c260408b0900b13096244843d043501d60218074983b0eb41d983b914dd2e7e2768427173e143a5efcbdf0a1d3056202815c982710041274c0d891e138c605c3fd1aad301e1b3837c969f132c29545878056161a2bac4e509c20f6a13dc16f073603ba036c20d0316084413d806d05b6156c2ba8df5169e06e41218259054501b6106806c8007084404480028b97058404385ca8b2f165c2c44c01829a020c0374bff8ade15fa2f0c3fd0bc1161e0a685868bb300ac04185d897f313641274bf5962a129a2e5c1050b9601625f8c54d00b101c6106807097df126422e4bed97da316c1978d1097db0cb41948c5897d70cac6894be9962a35d25f2c18f0b1d0e36011838c800705b400145a187de16820c9c48f1a9106460c9819107212f8e2868bdf872218922dac4e50b692f662738d4897af008c6d845d9829a17625e7c4eb0a612f2e0c58ba6979304841c383e297830bbc19d4bb787ea14aa2ecc06f0bb202da073c4270889038e07380e31b110c961758324820f31740838c50976704046284bad975a04140858c98975b32740818cb49757041467145b5891a16d24aac3f90a5515064aa81f6873b13e42a0839c974f08442c7419d89b213740ce4ba587f205725d0c2eb06520c8a3dcc7af07621ee20dfc217037d24ae0ac86010f4b025c0a146f789de13c437b89df055e263237bcb8b12551a8635086f70cea02c43d246f7815602cc37b46a18d421d2405688ba973f189c2f984449737141419c4b9786e20c6a5cac305172310a42224b8d850635aa5c5c507059e0b525c4c30108892e1e18288f2970b14a45c1c15902ae00fc03c4b81847a030412a4b7f87aa24c25bdc0a7040112ae25582e28beb3154679832b19e915f62be861484af0bdc12b405d8bea01725bcc49d198d2dde0568b5a96eb029c1bf4b7187da2dbe29f837c96d3122c2954149993a326c0a48c7896cb32dc12e8ce896c70d9c1bf4b5f89fa35925adc365075a0dfa5abc4fd01d60eb4056839f1ac60dfa5aac52902b12d4621484468c6313c431845498a920982318c2610a2215262a486308957088c25541998332066c26f45b985de0c9c2dc8340969f062c0d34b47852603241004b4389e614ca59fc19503f1216e15c885a8c7318e43124b3b8852351259ac9bf057220f2597c44b1643350c2874b1d88521122425c9d10572212a58cc4a9162b15143164b1390f60adc47c4b0d87ce0cea584cb7d00d9170601985c08147028c0a14b05809e30a2098c20f045604c45ab4b01813a03f257fc503050a07d257ac2cb1ae11da61508abc85370a6c3b48af515fe220415c87ca95ff1da457a82bd056e1fea44cc899057a204a57cc3fb08451da614d876915eb0a8428184ff157b0b6417246178c2e14ca3b4c2b305620abc3e6429b89a22af414d872d8ed20abc15a82b30e591da657a876905721caa57ac2bb05821fea579c427088d0a6e268829b1af207da577c4c10be12bae31e84270be6111a321c5610c852afe1ff8422957b0a6c545c0c5043126a606282970431269e1fd852a93430fec12840df812e04ea06cc0df002603624cac4950a65264e16182e493230dbc1284605890a14aa18fc57d0c090c5e18b8017063d255626d826e92630fd41b782ac91e707cc2f9844509760df2471c36f049d21a6149820090cb06c41004667861e09ba32dc4e70a55196630984a68c9b10cc10d463b87ee09da31bc22f05d118d631385108c67033c1274435886e10d400f462b86de09da314c0d104a9188e06382ac8c4306c40fb461f853a0ba230dc12102ad1866033806508f9183e32682b30cb116fe14882008a871674288447d885211f2003c0510b7e16ec2a18dcd000e05ea306c3f7051903c6027839b1b8e35540784609829a01b2303c439043518061ff815c864b00a419583250942016a2eec0a3027510fe16f8163030104fe24385dc814b04ec09f80a504ed1086210852a828310fc0a045ff8802139429545fb880614aa2fbc507067117d66c9817a8bdf08e40fb45ed96fa01ba2f3c48905510b8617082d08bcb020401180588bc31234295409981ae037c04c81f68bbf025407e4587830601bc2ac858685e30bc418e45dd88660aa22ecc56f0ab5175604a80f68b9737bc0c145c988020ab2258c4b10a551716270852a8b8736646d142fb85f602da2e0c37b016d16d6200852a8b63139c27082a2807700ec02f45af86aa01e22d6c4890a55166e00c809f043206da2a0c54107d9166600285979bda01622cac15f028e00940c042f185e60bc426f438d80b236541c64591842209ee042802d041a1642139c27309a209ea2c8c0611b810466030811883e301840f8458f80a2361a2b3c0510acd163601c805e8b1705846d9455580ce1552076c16101d916160308de080bb013402e4059809a))) (q (q (ReplayFast.packedGroup 6 0x29c26e0c36f06e6050a55cc04701b52a3e120814293f337045478ab89297252c4fc4c35986a390247ec1b511f9379e15787ca976738c41d583c1136521666f38858975b2eb46298bb3189d39c61868371049d39be16482c70fcd39b6157880a9cd70b0c6a04e69855e204a0cac19503fd37e60ac8df902b9396e72d896d078225fa72dc3bd1cb5399e15e82b1100d399615982b10fc9398e04780ee9cc30b2c4b34e5581ee09e24d6ce5510d9252e4d682c51295152627585491ad1397e15982b912c523f66a58e511cbd23ae47588fc9cbf02f410c4e5d858e23726f1cde51bc5396e1e389669cb3342c67782031a0d395e13c80a18142137a72acae503de26b2729c0bd003d394611d823d003d29c61868a709c9f20f442c83bb109929c60688a7091fb258416588fc951f102c5474a719702095411d801e8e1f034410047038e1e1c0c5384e4d818a0802536c40f12d126d616382c911c1234e46983c1077a26d2387ca53150a0eec56a470387820ef451e47019a1a342416f8ce08d970b1436546118e021c3c2078702877f0efc30847118e22101c3864a3994da2a5c1d48a389c97254416588ee91d70b2416388ea9c930ffc2e24e4788060572722c3f904ed390e04b8158913b227c207889c9c8313b45544e3f8a3a38f61ff852a9c7738f471d83c307521c3271eca650dfe0edc50b4e2f9c5e0eac71783c50da138ee51383ad0dd538e6207859c9c5f27241dc86ce9c5b38bc71683c3075a289234ec69d079a22a271bc3c1079a1bca71ace35105e0f343434e35876a0ee43414e339c660eac1e286869c6721141dc86849c6326c41da89c8824b2c040924e2f94c61bf41db8a149c5b1ba41d4870a9c5723e436b80eb13b938a62148b8882230cac0884e2789d613bc5574e259602055a6b0c40f1ac1388e6f9850c9c430a4431b4e1f81d6330a70ece1303ed2c6624a8b191ad135861b48d609937124c64d46598be619625bac1f316e9386e14a82e49c33363c5794e17860e0c144ff4e15892608126ecc40305591a2e34583cd10652f3e17b8dd8873f0c2c1274225844a0e7a2cec59d179d18fe24a82048c7313ac31c45438a6a150c31f4e13835206bc00f447b853a18da104c1af04a9081610286130be6180c5a8820908f51fbe15e87ee97c713c45f14d438a1a350c5a84e118be607cc5a88e1106fd371e15c868e80e701cc60a48a19b8e22826efcddf16a1218e15e88629c23029c0cf82549c1f073413c431f833e07da102c42909520814105831f08f5383617b8448951b10242058a8c8e031024205870088f710a423d4e0986ca3822705c2b9109d217615c885c9c130eec6b24e0785721a326d4c3071b5118463088a0907661b726fdcdfb14360eb43704e0593ba0ae44284e0385262a2a6ffcb151ad137f624a8dca9bf70ea41e187028c230ebc1e486f2845308a425444c1898218426adc2ff1ab537de14e812a99d30bfc6034319892a129a00ac015003a0c62621c4f109da2462538ca71078e285a469cce91395230662188b111a60eec4604c439bee310c1e388a89bef22bc1e088b899d30f1c4d84c4b9bf6312c6748df6983b37ec6258de50dfa30745314dfb9bfe37f46fd4dff94ba29bc1da8a0c9bfb0eac1e08a1a9bf728ec1d48a989bef298c1d78a149be713ac27884ed128510de21b81ab04dd37c61d888aa9bdf10bc249847a9bd713c4277887491a31f5415c889c918b231446884071199231620584091189379e34983b310a937961e583b1078e1b7a6f1cde307720f3450d4de38dc20ed43814de189e213bc4784dbd880636f41284b6989c62da25e7c495179d37765fa8d689bb30d8c1284dcb963235d26e4c499094d371e15e82b71039185627a85328ba3174430a441d881610726e2c32117dd2a1e2048a869b870b2429a4dc1881e102454c4dbd849e031c1f04db9857a20826dac3c7143936ce2078a929b5f350c2864dad81162f2a2f5c5eb1ad12c865908b909b532dbc5c84d65860a2e545b7cb6f0bf10fa61f4850c914735944514be384662f8a6d2c30711e51a9e05686a69b07360c2fc4da386420ed4288862d0a7611726cfc23309f60e426cec42f093a326a6cdc40b0835365628482789b2702c43374d8989fe0ce26c3c4ed0a1d36161d587329b0714fc1c24d8195920e9c54f4b2b860e3562452cb2b11490fa631385cf07d135f626a852a9ae30ad43a04a8788162a1a44dcd71113518ce20083110c65150e27585429ae30adc158894c9adb006c00b80da9acb0abc44848a1911a0abc4504249846609226b1c40f118d2f7e21784ed17bd355629f85f89a9f102c3d6459d8b3a18fa6a6c3bd078228da688c09d027929e631385128a6313cc24c8530948b125424e8a4485430a841724771892a127453c467b816602c433d43bf877e1dc2674c3b1078e282265bc40f15292ce64798626837f06fc09448a59672229253ec49314f918e631c851099370c8422e4c5b860a356a2a5c4950a9516762ce8d7498b312645a1431f863e111a628c895056a1d32625c3bb077a0e9c512477187760e9c36f47478e8e0afc15887708e8f223415a8746988b1d0c15882bf0ed91d0e3a182b5110d310e1dd83bd1161226e44d82af110524ae1ff892a95eb13dc57a459b812a166a2c3c0830b0d2fbe2798bee832f021c0cb40f182de) (ReplayFast.packedGroup 6 0x3732099c5650b3d03c6219826e80c70b7c0c24051990601447378c7280a304cc63b8c7f190a116c0288c6b00c60964078400788b6001a099cd9900a231ac0b78c7f0736087c003800988b63212003c00700120c9a078c25d05c231ea031cc7f00a231ac0468c8301e23202028c06300a231d40e48c73013a31b410f8c7f190a320c22d816b00c9018e4fa8c4d01122f92028c13318f6014463c82671cb9014604e8c6d039231cc00c81fb1902018c10f80510ad601fc23a864d02d20f9c64141698036004c1a0833f05da0d0c18d8c7c826702746368169039231cc10f808d003232140ea8c7f1906320422d852f07ce04cc30585c70946155423a81fb18e904ce6418c8107ce160423f8133082605dc63741d5990a02746368063043e05a40e48c7300a215a42408c8303aa116c63f41d58a5e087c2518475013a31b40b481c918e6087c00c81fb00ca31d20e4c26918fe0274636821f03aa31345f881c902d6320a0e4c1d5189a014c0318c71039236c2638c0ff01f5087e6428c7118e6087c642410f810e043c02d4d99811227d46264bf181122fc2638c21517e1072601381c897e3074c63b41d583aa31e25f2cc7703ce31e2050c09f01410b861708c78839331e40e48c708acf058c1098d9884d309a463c406580ca2f920dec165190500060de85671b5600045f84e6f83ae31e272ecc6f02be2c0463649f583d631e24d2c48d170922060fb8d6b008a035a413c827055e20420a5c6a905660ae44404149829605224a1c9f5134a0b144a1493f927e27c4162899c996b32d447a82cb12b132d616482c711c9314e4fa82c9058e239a3fcc7f90fd21fec16588288ff339bc3fc82c510251b2e35386cb0db11a9e35386b8929733846298109196923ae475894a8f4f0abc40047518cf61bfa354c2b7057a0ac43fd40dd808e0372006c00d064519de33b87a701621d2a353c6a90d5519ee33d86a70ea127861648e5c930b24844c282c513a9263e4c7892d058a2782752c2b905761cba129ce1304a53a8e1b283ab06fd3a861408d6a9c5f38cc15c8e2e8c2b34fc30a4ca582063292706c363097638347444bf988020c3c5fc86089d3f36bc5c84e9d860e2e4274dc4e3098a130c27084731d33074c2304b7d96fa161274bc4e309c2070c2394e9588c211ca2edc5b70bb52d0e1618b42894312844c84e9387820f1434d4d8f9b1e11122afc55f02553a460f482e89d1f087c1088c089b03062c53ac21102f523062ac8c008e2b0d4c18b47118e2230b4607832d03d62c3a388c329065e30440f58b108de7139c27084e51182138c72781a31b0229d234fc69f0ce602cc37946118c221c4438a4ddf9bbe265272bc4010c8136de24984a68bf713942fd48f384f2395c07b45a191e618d2107c0891b6d080e200830f04a1069e41089f303de256a0c6c089041e06340138203045616840d34dd79bae36da5dbc4e50a3e2eda746c4ef080e3572112c36509ea14d420583a704493a2e1ea82649d070fcc1ff813c990f00dc03c43ef808201e2166cb95078236ba0a5ce830296321a146c5931bea0fbc2d182cc8137025c04d828c9d13100c1274e87850217ba742c49909e6357a741c14d190d333e10e81bc93eb27d44ad82cb11ed32262008264897f12fc1d04c879912051c643414b8296333a43dc87b095d041e083810f020a330a2cbc0230b2d03be04980ee830f165c0c345cb8046172a740c1e705cd081e103820f0455375e6eb822a9cff165c0c24e7d8046016a73cc7e10c3f0ac44074131831a080c098455f83d2187a241c4830abd39de04e80f68b1f00e406d400f8026017a004c009001e163a329c1f30ca539ae15887fe8a870ec42a140b99ca2007c05c821885070a0c731c2cf05c9372e0688d6a9b4f10440998da70bc5190628e84890b8912ae24c84aa8afb129c2be844481d3316407486409b0f12645fa8d869a67195c4ca4ce98a761902074c49901d1337e62c865709512bae0d88c268caf0b0c32b44ab95e62bac2f982c30c2612aa575caeb18b1336e13f8d6a984f09fc2f74bab892a39ac17382231b952c560128091028e021c0998e3100b526461778322928f02440af8132833707f40fc819b0435065e20c8165032d24be1fa8c26923733e412e8d0c871b02041c648f9998a2eac62f46238806188a43dcb150a1d1d8667a86b5873633ea333c2310721195e11182e285f3040417c46558a362da2304c48f0ccd01c604280708667020c304430387ea2642147c503051e39da036c08100d9038e02780e285f30584731400580b200140bd40e581ca0d6448a419189ca0f7c60b40e98a8a129a072c6b50cae19541ae83391b122e6c48689451252133c274894712820edc190850d0c4e18b431281f30a7215142eb87611a660ccc253827706060be402b849b125e0da41d080e901ca04145dd8cdf0022075c0c88cda8d6b39e435a88f88ec30fcc1fd892f19d2246a35ac6b50ec20adc14b887a9cf31d8414e86b48ec3243435a8e79128e24a427783b50ec20f5448d850d06b2189c48a81f31ab51d86474842307fe0ad43b04e7b8a0a0b5273cc4ff1cef0f640fa4e75847a08626a6c3d5084529ae6a68a11078e29aa6b3c4091acd16466848ced1922164467c4e739a3a0e6c68b4e4187ce2f02079c0f304f138c66d3854e8d530b1c3544a71862a)) (q (ReplayFast.packedGroup 6 0xaae1c982ab13fe25944fd8369135e119c5038a0309da28042138367171623fc305862713fa0eac6b74369855e2592155c39308fa14f42338cb5141632d41b484251422285450784ed1716240411a82aa884b1094525842906ce0c1c5c883390be213a42838391046a2442212c367084a36a419c83ab0a0e154450f4425860e290c5448a2086d310941b48b8b1202285450784271886182c3138d6f06ba312a212cb8b060e0d9c2128a471222109c11a84fa884b2e2c2428367060e1544485823509e2363c212821a8aa30c1c21384ed1512363c11a89028a7b11f4716839308ce14f41838551137e26e454489b28aa30abc23e453d936e11f64b7896707db25dc50c8b9b12e10e4e6c48e1685570aac1b4c36914110aae214833707260fb429e855108fa0aac1f54e17973611ca4a5c47312961182518cda514f128ae1d5896894330c1c72944fb89f6363a505ca0b146228ac70b8a8914313a36159883a9cfb3974737c2b3055e205272ec7fd05722532729ca8912d1393e4db896e9c8f259c71bc2b3105938c665a896e9c5b0abc4d849b7855e26da712c74103461e320bcc1790dc131be1fb85ac8dd31ba46374e1f92d20eac4b34dfb861620426f7c0cd1ca5028605080f6993710bc64d4dbf80f205726d9c2eb061136c614982e49b5f123c1fe865a9b330a4417449938796264c31c4d6d86ca182a6b1c3b11d193586068862909ba3a226aec0d10c5213741564d599ab209526abc4e507f6355a56ec305084e2b725bdc19f16f5356626e8c3691c7034474443f587ea238a114c4930451246e48d8cc29a9b034474484dd04312fbe2138321088a2bbc5f74d3d86de34f2674c0cb052635e44344ccf839a3a52353c2b30d4d32d61598834994b1dac642c2c10ff9320e40482c10ee52356160876a8c0b055c0ae8b010c09233e2018264918b231446a88ce99030ac440046a58d4a393a63fc33905b131ae2778c6a98fb0fec1324c7b9a6e093a63cc37706ea007a3a7c2b505621d3a63bc3cd076a1c2263ac9471c6201625d2cca518ad040e0818060858f022402682151b6106260c482c70ef923566b188d4959736cc56548338812101c51345c78b8e1a961e083bd106519e619f867901661a9252ec2b505822002423c2c10ce505564238154947705540ae83f902850166012808702160162423cba51afd1ba66f18a3b07661ba22e3c5c7108d27d652e89f498e70b3c13f82e498e313741b883731c2618a2637cde30e1628941e48a988f57109c5c4475584061364304439d875e0da4203839c845b01c46df822c8ea327844bc467b8cf61d443d580ab118506260c482c7858e1e0c1658754858f0b1c162876698a30b1c31c493f996a24fa07ecc5105620afc3bc409f813e03f229ac2cb0a6931b615889868e8b31b444482b50e8931b615f82b10edd2b262328ac898d713c4275892c8bd710242f54ac793f22b1a4a5c439129516060af8580840f02141034adf890a086a200c3fb15bd0e7e200839e98b7020473e4c4d872a2e824a3c147128d2f5e2858bd68c570fd43154c3589de368a5f8c0c71c8d2f9627a8d608b37004c2cd4bd789d630d2519c6f51c5928a650c8a33081628a25dbc0d501b2011c18140ef82ce03ba5a7c1e91a112a2621383ab1511168618383bd0b41255628f895496732ce42894b2b858a2b8258ac51b0bf52a265448d5895cb13bc1de8d5c95c712345db4ae1846a2d7a56fc3d305592b765448c5a958b0f543114ab781fe15da55acbf50a192abe1dc8e1e95133554222489387f635323efc7df0566224a52eca5d15be12745714a5d892a126456e49f595c22b9c2498ae4854f3394663810518c10186030804d01022f5a146c18b041a0214016828c814b0294153494b9a8e089a45ec4270a6233a45f742178932085a37ac6f5076a38da37ac6f507720f1450446f58dba0eac36f43bf877e37ec50686f5076e2972408c40104a115de1c385768df30ac43e746cb99b232e40828c54838b07140f64285850a17ba353c2b50e5d1a8e14a867783ee13440fa4605990e048a2edc2b1102103c624380f08b8f171c30285da8c1708d430e4605874e20ba2edc82d0b8f0eec1d78844890700bc184848300dd17065298a3d0762289a2cfc1610305043608685c08b03042c58a457d85820ad44084577808e35b418e456b808e0bc21e7c677079e02b405986a2879f1be405588bc86470a4c0fb42d588320e5419185db079d0b4616882d48ad30b1416589c088231064208456583de37ba129c29707f6032c15684dd06e20dcc1294555936a23c22a4c9f915a91206244821a889736bc225447f803a07e2209c11f0b190d0614b8e4c8623147430242e38622304a0e3c239184e09fc0e382e2867f0cfc05680b10e990cfe3d480ab117d0c6e2038aae85c32a242058ab485bf2adc5468ac484d310e42198472842f109c2be4065842e0192083c1071295097617b8e9e80bb009c02e421f8636010e021815c83f711b41b041d5859608d407583b90a9107261d58b2a837b130c5a7416985662232076ce2502450146045816880131a9c36582c905961aea003c25d01da15dc667400198fe00040de8c6e800339bc639800917ca08444fa8c4d1b32014400380fd01ee096407f8000800f32145f28e6f18e631ac1088d99000e0e6c6414169842a) (q (ReplayFast.packedGroup 6 0x39f402e82ab0f22072412e83a50b82248c1c98de5018e188c10f84d50b690e4e4b6842519d2123212ec40309ca0c441fc8751072632d427b86f9059635a43128d3f1ace189c20184e5062218ac2758a2d0852097430544f79ad213ac3138a370852182c12e8425856222ba12ec3630806034412e824e87270fe44b7896d084a33a435e840309ca0c444b98d690c4e17cc06884f712d60dbc12782f707262c7227bc4090522264a1fcc40309ca0c4415589791482244c52684f10852144431385f30c1618e406883931c1907263c8805d1cfa21a402e8e7d0f2216fc352847d08f62bd415584f703920fe42a141c995ea35a43128d3f0c4e150c28f81c9091a14d4356448d8dc2075450d41c983e6196c24682b3039220b223ec05d1cfa1e443528e01058611f23c8c35d00b91e361d28abe8d5b0ac445546a5855625e47108639856222ca2dfce7d00ba23741588e2110e10fbe30085e107dd150e5148409081e286a27dc0c5052e049a23ec96d0a8625a202ec4fb00ba1a9c652805d8df20174201875109e2034423e85bf0d4a0acc31c83a50d5918e616586390f1a18ac418478d881e20ba352c05d0ea211f42df84f10f1a0e94352862b12d51e3606884030d5b3574467819f12e11a961558d690c4a175c35282c519d21af45f289688d4b29b431c45bf92de393c67484f78dc6075450e447d855624444bc4393833e16fa02ec6f90d4a1f3c15586a50f2e1ab402e8ca5056a0acc3c387930f1a0e4c16584f708fa152c41587908d4b13ec02e87fd056620d41d28abf0d4a20b241ac2b3107e20d441682b30fd620ec16584eb08fa0acc2a588391057147c2738c6f105520fe155883e8ffb139c155896f12ce28ac46e84f112f225d423e89651cfa147c5d58c6f12e5017602e86a700ba32923cbc979056a1e5a356c9fd11b915a65ba863c80bb13ec02e82ab0ad2189c718890305861ff43568905078a398450b4905858624141658db10d791ab648083c51b621ab23fec7510ffa0b2c488c2b3107d1ff64b3897512f236944b284050ffa18fc4b9851d0912196a481c903074a2afc6254905874a1bac3818293018a1682481c05d055615a43128d3f1c62189c3a884f1120a0acc418882d052207cc6d2836716c6182c0538429043220e441584d7120524164b3897512f236944ca896512e61474481c48917b11d4646e82b30fd516861ff81571afe049a2b4c50f1aea13c4489405d80ba0da21c9c5a10f0d017602e829705560e4c1a080c5052e0ffc0ab8d7f03c6048a02ec2ab058a0b4c51983df00ba3432162c2c50ad223b21c9cc4b07b60b4c1c985691a19017623981e703ae07ac0f084571a1633fc6338cef0422062c044805c8ad30b142b4894c8727244c48888ed11ba2414481840f18a10b163a882c513c2244a155c39308e20aaa0ccc19903fd1f3e3e78976855726bc37c89fb1cfa0e4c1558ce9136e1daa4fec2b50ead27ee1ae83928df31be4212425387aa094a4dfc2b111b926de272851b08060344295848d07c2087a2a8c2c315c1151e2a88546935f0ad4642476b8d4e1daa4b8c2f7165d22c626e89a084cb3a04172421f88060ab41328371043d1a6e458869b077222aa024c40301a235744678c3700922e5a47fca3f0dc60ee450e48d5877227f2453cdf1115d20560f180ec8f1303d4300477f87ee364a2fec8a9057e1e1a2d0c79507561e2229ec6030bf90fde05980ad0d350c1e18386da86d33a943bf82c110290aae29e8471055616841fb853d091a146c32d86f906d116861b485a11c6d1e1614e83de8b43168435383688b430aac29e85a10f0a0d741b48c4b196a0acc37c883d105620e44178c73060e10a41b284ef0fd608d45b8478587f2191c18841c9907a20ac0e4882e8c8f130c19c4635884e13e470c453d9b120da429e86351c620da415586470b42312c5c582b31c6e1e1427887ea8f0b0acc28686270df2146c27387eb18de20e4214860b06ca20ba323c3590c6b18d471b83688c6b0d8471882ab0c8e0e9431a8a05149e1bdc23e8a4e8c8f0fcc21146358b4238c41b482b305620ad441e8635074a0eac55f87888c6b2e2c51888ff0f0a13c455f850d0c5a151432383df0526229a2d0ce6f06d336241b443ed860e168425b84b916de11121b4c97712de39741f6842512ce0da41b2896887db259c1f6896488fb369431a43ed87da25ba155c2ab08e211f22a3c5470ed521a623d8c1c8f9f0ad43ca478b856222c2155c2ab0c833a344ba4607880a1902155c2ab08fa181c3c586f985661be23c5c2ab08fa39f430387cf0d4e10143c547cf852a35441ac83dc8c0f25bc3fe860711a91e3e11881f68f17380c06280a302ad181e202864112e61ff470a846912e115461588d708a8f0afc441447d88fa391a27dc53d12ed11f673e82ab1c6211f427d853d856620f227dc2ab1cfa38c423e82b310620ac415982ab0f9e31cc1b382b309f61fac11a84f110721a9c214860b0722189c2f8850d16a238cc0cf834089f7139c1b382b50a3612245ec8c0b0eae1e2c27883bd0a1a189c30584270c0e1e3a23ec97712d60d9c1b4842591060af43fe436998e62374278836912e6387c1488d4316f6151a1b4cc7311ba13c4273851b09122f64605876b1cb6151c28680a7015a189c35e85f310d2067c5cd8af312e10aae15584710725) (ReplayFast.packedGroup 6 0xb0c25d8da30a5e0e2c4fb473f8a1a1cf631685451b6d1c76551871d1656267a39dc93b126e24e427c892481cb25044a280e51252109c6e289488e57137440043ed877a0fb2368ca7103591b16159873e8d1f100c6ae45238a4637e2136c2ab1481027e136809e873f0dc41cf428d84220a32036c02300d91a1611c8880830f021c0c3466b82d6369a208c1650821159e04585668cd302246eb44f989f2326a329c8fd11b5186615b89d10dae194c4ee45f9856e0af43f4442b84ea1aa217ec2fd08561112246cbeb18b909d61a08291018233a424685090472070c5758e871ad62e341418275033e029c324860304c60b0c31b8b51043a17e429f8ea30f6e13ac6ef448d81820d0410fcdb117360b62060c0c1047214241a0829103ab070c13c85d51ad503061a080c1074a0a443118619157e378a060c1d50fa603020eac34105220754285862307be1234334821f08ca244433582b3130e2abc472466b909e2abc3f946698cd20acc46f86bf155e25f2334c8450fda2abc342448d891a0acc362898b155e23a2246c68f0fee2abc42841d581820d0428580d108061cec15683e101a2219414886d11c42255a060c3410522030423281d50a1208e40e1848d1d0d195e0238098843f142c2218823043d192652e876d05661cc2311c1371cea03e230cc61905820acc3358753155e1dba30cc619056a19fc4018aaf0fcd18663948733155e19a2060c341018207565cd81d481830a442848239038635ac13c80c101ed07563018c6b0a1a189c2f981d5033e06c45a8826283ab0d0414881f704620754232826283ab31ac30183410522115c6a181d505820acc233877d0cae0872301c62305820acc3bb41d598d6143431386030c4a188c74f84290c3200d430e81d50fce0ad439441d583aa0ad4324867f1032200a0eac72b0e6619a40ea873c8c47203415a87388683142c3608341074a1cb44238b8d1352137431187fb0f4d0d06360872d0ad6211c5c683410dee1f340cf84f11a85208e16684b91ac91e9e44a82b90f4d1fee1e081c88d831cb42b587d30d820e9471786bb81a231c46ec46678852199a336c66d056a1aea3e9c5090472070c1408d6b04f202f407b46c18d82119437b46c1910e143431285a70c4e1f343968e9f1a8610a417b819f1ac21b043e982b312a2199c4a947d38fa6206c6b687fa8d831cb44438e9f05ee350c0cf8d610852143431285a70c4e1f3415c82af0fa6200c333c3650cce38422b5c56b10460acc4ae456b85720abc40643698d820da41e6856a8d830ae415d866907721cca1e2c89107560f1436048918d7e0ee44be488789de13c46f082af11c11c1e1e683b50e0d092e26e824b110d205e18283010dd91b46638839f115d15ae1da86d085e3224440b42c9930a392c16482af11bd0826273856b04120bc232bc54b0cae2c620cec19d003d228e0d780470401221e1cf880090330db40da480f884a384c1004801847610941718e508fa72064400884516561a123c8c62d0a8a0c62254c4950c2618f469984a8897f03ac25f8b5e81730a5c72880b88e770a4426e837306e23872218c36b0fa60acc443436b857a320214ec7911b72228a131cc83056635ca10ec21d0ef20acc39d421d856a0b0440740ed853a03b20dac5a701d62d7c131818b043a05ec2c9801108620dac1c840b98172006470e41ad81a2358474481b50359255e1ff8291115e006c00b849100f2196c6bb8158929f0a5c0df4943835e2d1a493c2bf0ec5248e15f875c8b832a1c2e0491387ce31d23c5cc5312851a7634e878a911f13b444746b981621ae2170c2e1081232da488c6c305661a323bac7750e6e0ad4405477585820acc3ba49058ebe0ad447345dd8bba037c10c49038566255a44cce65113120e641c82b305621f22457c8db035e06a445748dd8572171a46dc1f70402033472848af9bde394410c48299cbe39a441443f990120fe23e6c7cd05720abc3f347cd91b60acc3f446a98d52052c6f387cc912b2064159895091230acc4a7488f89de13c449347fd8ffa201a0d6c1ad1a6d21a620180d11ce2357415683731a95181614e8604908f06c41a0483f861a08ec21246058806031c3024825908e1a1a3e5c7cb055e0ae440747cb904a0acc4af47278f960acc15a82b10e4d1f2e39f87cb057e1caa39fc2c1057a1cfa41cc86f057a1f9a40fc50b043d0fbe27389a9018a0d0426b83ee8def207c15c86f6906b0ae43f9480985620af4404483182420b92416c07916a90106020804502b91af615886bc90570dcc3dc4821958a36f2403c7dd056622423fec2bd0fc30ac4405461f8c3e1f6e3f082b31129187e15e861e8f7306cc0d5801e871b041c308838c8f2f06c4743438d992e31a4666838d19ad1e4615b88a28f172084159895a8ed70aec15c87348ea30aec3dc46f785662562370cb8d0e591ab64ce82af13e11a9636182b50ce911266aa84488d3b0abc15c880a8c730fcc29545c195962aca133c26704f116fe69b84de8b6b00e412745358572201a133c23904ce03dc04a8218884b034c2124511879a289a27bce930d39123613c859b110111f637b8e2684ff09fc6e5422588162b92070c0e104491096060801e81e7090407943f9911e0acc3ed43938922196a02ec21f00ba25dc12e8e210f15097659a821f83921dac15a847c8393))))) (q (q (q (ReplayFast.packedGroup 6 0x2a40e486a900d2012406583fd074a03140ab8b0109f5049612980cb874a142c0928c4b01960c3c644412591ba0e94278850f0c4a34fc065831f191101260e4806901521aa41d28049024a0682088c2bb0572361408841a185760ae475283b50e65012603481c911ba012403483a50d5221a4396404980d20e9435484f10392143c31380a90342012409281110be60aec0d6412587fe0314300812502ad068646e83a509e2143c31380cb03421d4421482571a8906861d284f1034208dc34741ad875606b43cd4049819635640248237833e2cea0d6ce9d0f5d0686278850f0c4a34fc13640698e5a1aa4054884703921aa403484f10a1e189431387a70dee199c0d040498ed60f540244125990e0492034c0a903921aa4178872d019613c4287862d0a8a189c2bc8237035a21a436884030c360bdc186830f1a9611b409c815d055e01a419f834b05720cdc40242f185e21cb21a0c8a7078e0ed4463433f92f634d43ff431f85ee2c84136c26d1b6a2a4a136c3b5146a370c13642ad885217cc30e8b5104620c7a14ec429088a2f3c1c841c983921cb212bc257033e08c412a4257885217cc30e8b9106c6095a0e4c0a9055a13c428786270b9e17cc14e80a9067e0d045d981c910461bda1a0c0a9053a13c428786270be6173c3d3833f87fe2b1406383d516fe0d8c0ae8157119e04b417b8b9113c60fac1a989c4853b0a7415680a8859b240c40e42ad908e1aa214ec4f1053a234c28686250c4e1aa437b87a70cce254c159881a853b275c14e42a38e56086214ec4f105460a74166846d055a27ac55a849513d90b3618781ad11410ab6201865506c10a7614e89e88547100c27280a90a160a8c23682ad061e123c6be8820854702a415182cc85e30a7437b41c98a160722166c4f10a1a18bc2b0829d13b2366c4f842a388060a8c32a82ad061e06b435442ad89e2143431785610c5a15143138579028a03fc16682f10cca270c33189c70b56129c257841f081a0ab2178c403018e13c4285815d00d20d341a482f7066e20840d683f5113e0d8c4f28be308ee2ad2166c65f0cc226f420f84a7083612bc0b282ad892e3682151c29d13b2358c31589e2853b13c46a18b21033e0bdc6b086a881530a7471780a8853b02a41b482a3053a02a41d286bb05720adc33e42a3853a1a0405483a5057a1a6435d866c853b02a41d2829d0d760da214ec0a9079a0ee4285882f057a1a6a12dc6ef076a1b6a11ec673076a19ba11bcd4d061a194a0dcc0f91759069e06780bf086904c633c833f0df5039617882af05721ffa057c2b1026102a63e680a91c0a02bc360888f0152143431285d701ca212c0d38dc7111e143431285d70b4e03ac5958c3d12e60c8438e41a78d8238ac4f98c3d064226ea057c0a90a26189c3ef80e50c3102a63e680a9034e1aa43608d390c5a14ec15782b9015e06843e584f9101502be41b80af1075069e23681a709e2207c16686f6836b0fdc3bf8740834f03943d341a185720abc401411185760ae439840af8e7a34e2054cde101ca143431385f3015223bc4768b9511ea119447688f11bc21434316853b037223da054c0e50a163784286862707be17cc05483410546119440f80af046e27245ca89d8815f1b3c5ca86d28153039405489c913b6378428686270be626cc5ca89d908da0e8a054c0e51bc2143431285d70c5a14ec05486cf0daa1b341b2842f17be0c8422f825b187902a60728de10a1a189431381a109ce142c1ef862f0af6175c2d3862d0a7607cc075823703ae07840f5800b053a0ab41b28c3d00a60db430789b90222029c05480af04aa256c0d384dd0462134411e8ae1036a066407c8b64822304441c0436d9bc21434313842f0642182c4a642ad939e274c27c89b0853b11b4075850d0c4a175c2d386270be60a7461e82ad13722e544f742ad8642207a14ec9cd139e26c421483211b4612fc24e82c3071627520d0c50b07be0a8c11b86cf0daa1a641b281a0846f03ec557422989ce38f20efc2f7034b31c447141a1885e367a072c42b111e14343168545053a0394476890b121a207c3f5822908da243a072c29d0856223c286862d0a7603940ef82ad0342069447881b989f211b447d41a5853a077c156842b111e1434316853b01ca068415b887509f211b443e41a1911e14342fc842f0c5a14ec31385f310ea194432788770f920c8461a8b5105fa06840d2845f093e21bc0dc859300220db411b861c855b0a740728b1283bf0a74072842b10f20adc47b40e58e5a100c215888f0a1a189c2f984e50a1631c406886d71d120ab417b83e10f120e840728b91106a23d2072c62d0a76189c2f9892912720c8407287ab03be178448a43a1926e2e444a0429d8e5a0a7444d86d7103d0a76396842b111e0a741d086a90a1a18942eb85a70c4e17cc63880d10dae3a2417b8b910da627bc4ec842f0642368c25f849d05860e2c4f8429d8d5214bc14e842f0e5a10ac447850d0c4e17cc3128c7101a21b5c74482f71722382c1908c35093a381c2eb85a7097e0b0c1c586ac853b14bc396842b111e143414e86270be631c406886d71d120bdc5c8885a8a5f1cb4215888f0a1a18942d388a518e2034474482f70e3a14bc36bc1b10da114be5cf885c87471cfc4ef43a1911e143431285d70b4e1b5c71589dd13e60c8425f83a10746) (ReplayFast.packedGroup 6 0xebc38541258e260edc54c410982120a4467483e10576115c6748d17024a317407a81e303b207a46488ced19f234240c2c18b051a29d2092cc1906560494689412f891e17fa092c36106a217fa084cce907c22e6c23981b10eaa0d82064c0c9025e0422064c0c9021333a40e382d91c35032e17882de81930874674829518e6188c23481fd0192032c08484931a06049439981ef0edd049615a82c1100504263d882b51311032e0fe84690196331c0758d191a060c8447381ef0fe9032e2348493019603ac48240cb997611e466040c988d233a410e882501920a5423480ca81af136c17a40cb9a320c843ba40c989261dd204dc425043101ae035809b074a28cc57f86a3052a188c0fa8d510a0238ec0f180c9148a331c68c8c610732042436f40c981920cfc63040c9892a1dc424e83a91549026e064809b0f9e0a4406b80c901360f7c15d8465019608e407dc50903a9032e3118cc3019603ec53180eb123d032e06586fc81af0a4406b40fb824a03ac07d41258eca061449e40fb8f6a061454f40d78192026c5cd83df08e606c44328099008e00e4052c26d1a25026e23480a501ae026c14a81c90c4629246638a4908de03ec09280eb0d4e25a2092c7eb040a242207dc6e50d06385437140a581ae029404d40cb904a0d946b286a4814b11a423780a50196068423783651aca098a065c1251049029614a84690392188c05280cb033603ac07d40cb819629f466340d7825e192404d846908de035c41281a184c62e542f88519030a1ec439985650edd0616056818481af13fc14a81c905ca0b0c0fe846f08d2192428d809b0c460d9409281a11aca1cec472893701ae1fca0d0c36501d613f465d81db03422ddc3b981ef0e6906862e985cd0a76169c57081a083b710a41828cbf1b1e08c4104412586ca3594092868d0e2e035c361419b92fa0ad43d04173930207bc42440fb9232237c3f684f901af14f42b240a58d7e0ad4338409b852a072431180a501f629443738793121e288c5098b77015a03ac5ab85cd1932103c2d38a2f07e6026c70d80d7058601143c78b5e81f702940e480fb02e61ecc38480ad08de2a740c2c3051b062e520b9c1c901f60a543118173030a1d8c07584690f8a2de43df4185839203ec0b98b770ba614ec234846f06ca359456c8ad709ea36720b9c36508de359438c40a5814a04be23782aa81f7298454186fb052a188c48e80eb08d2032e3b88cc6814b029406587b3056a2632065c29503920d9406580fb0ec61de407584fd05ca08d416182610b5207cc1568d5b0f7630343ce40fb86ca07245bb8d650b9a169c14a846f133224ec2a882e481970d9436386b7046a13f46b2871908c6303438f83910de1029614a81c90c461ea437d891d14c2260c07585dd196604bc53383f30149032614880c9019603ec1df83dd19c20efc1ee836d0e4a2b540b987c681f70efc1ee81f50cee13442808219046e292468f40cb81920efc0658ad10e461f0c5568a8115ce2ddc2f4841c81970efc1ee81f50cee13442808219046e347c5228a5081930b941ee83bf1aa20b3c07d8ce1198639cc3858a9902e61ed2035c19b059a06143e78db105260ba40ed82cd0586088c14180cb06920e2c1d48ab10f6a12541578c21019236bc03b8a57192601ac42a434985260b340ed82831a3e12542be87c681970b0c111838b01960ea454f8ab1172a12546154283859a0d320edc29305d20a0c4a781db03ee134419c418583360b346d882c305260e941a48383030a294c5128795142a125427a8365055e15a4299418583360e0c1a483a5059a36c414982e9030a1194065c2c304460e2c06587b50f8e1ef41b2849509ea14cc156863c81970b0c15780a7019635941bf8a9f15b6173424a8614819712e41b28a9f15620c1406584a88717298c542849509ea185a0c2c293082e27d46108ce508e636bc43280ff0192047c08b807718c206146634383859a0a4c1c182ab0f2a25dc60682af140e20f40fe80c903de01ac03b8c8c87072e6c166829305d20e941a48e17181a088c1c18a63154e1ed452b8493055e0bfc05384ad0ba20e121c1c2cd074a0d2470b8c0d05060a4c1c1836507161d943bd87c10f3e13f411a8391885e0bfc5b8438b86ca0a4c15780a706fe174c29d84f9056a268a1c1ca7b09260da61908d1886930b341a4434d90d60acc4d542cd85260ba414783d90cee076c4a7419b85260b3462583db03362e6c1a6836914a60db624a8d1e86d3312c1b48a6f15320d946b28ac886d30d341ed8c4b1a3e12542328a851562382456d434d87b6312c5738ad1155a0d2e2058d1c83370f6c625847305260d84247819b1a36347c23c8d0086931f0c15a89aa867f0cb468c431f86c20c6e1a8834f0b890b3614982cd1af2309a16fca9715a6103c16f42f1951a0c6c16f42cd9b121da20c2c08702c2324c2cb8184857727d468f42af840217746ed814884db31741958d1684cf35e4100425788a2113c45881f6838f140c11c8c27052a071c0e6826684a7195c1004237808a035c00d8d1708de078c18e848c83930a546138cdb0472140c34280951c1d06b61e683b50e0906864cc84f9132d049638c84f90e2d044615588b280931f34024856a819717cc0f9844509760e0a054c7a7077a01a616682af0a69012605481c90d5201a402481250222)) (q (ReplayFast.packedGroup 6 0x6e00e801b046d00766908c63065a348a00dc32f06523192004c189059209d40568008802f007400b835f003a08d41ff84e7002e0c4404c81b107de094c0ca806b08e20b4c02488eb003603443c480d303a9026603582d3046a00741ff84e7002e0c4402483ef03ee1c3c26e84d709a217845b48471033223ac00dc31704ba0f7c5198098802f08d4457801702e60074273801b04c211bc0f7401b82e6007411a801b018a0f642d0401b803a05cc2378017046a0ffc00d821902ba135c724849106ae035a00dc235003a05cc10d806b05a6027c00b846f014e03440fb819f038e006c07c846f0b1a07447248491082e05141aa819a8437007411a817309ae392410d835101ad086e0b9823509b61374068846f062e0bd20b9c09f002e01ac02482d304ad005e11a88af046a005c10c80d1003a086c0fb81b10a3a39242448317087a05cc11a80170432007410d81f70a3a39240d780bd091209320e3c2c9127e0b1418281c68437005c0fb81b10475005e11a88af002e00741ff8201046a22bc00b870f043611bc1138317052109360a1882c8437136c11d8487043508ee04f8472840309340ae822700f107fe15982b912c1066e62b8cdd197a172c647409f846a01ac169819b151607dc310825303ba078c0e684690432034451983df013d066e11a801d033606861ff80c5102a39320cdc46908ca136c268819b199e08020cdc23508d2119403580d1014e0b4c1ef8a3304ba09d4686409f820e08ea00ec235115e068403582d3046a139c00e840504d1007600e8235034201ac14681ff052611b4238825d08ce0b4c273819b013e09a601884b0833701241698d4d033609a46928d05135a1a7424e856a852701ac23888eb051a0122141c42708ba2bbc22341a186c230940d0828300d60b4c1498d0e850701ac1b08c25009223ac23781a1127e1e2c3fc87cb1c2a15aa0d0c06b046a0d84612804908d223ac169828300620682141c4690876005c00e8d4d05ea31e414142938f9615ac249869c838f0b240e38009075a0a4a06bc4dd01ad0aa671186270dee1e9c6d280e4854706c40784295984a22ba149c93f05921e2c0e38365084e11241c0429189ba136c17a88ae851b10f456f41c7931e155416589b512a507160e381c485070f6c62581a91a5509d649f88eb059209d418283850ba614fc29b862f0a1a12dc222427591d60f04164426d899a2b7a0b9c37505e902666918d07013209a40b982ff060a2962134c301060a2952133cd291a0e11e469642638a3a16b2130c51f0c71095e47589f51a1d05e60bc86cc844f394423f822684a7166c07c424b8a3a17fa11dc70112361aaa11bcc670656349a11ac06b0e59089e26d85e6843f2db455d421d83f20aa2104c16f19a9076e0d48d1c838f0b845608407155107161708acc835327e42a48ac7080e2ac20cdc85f0566266a069cba5197903361808305108102e65e483e30496095204dce33109a0f0c349406b80d60a44133406b813601ac06280cd00bd026e04d829505d202e40ee8c268173026c14a82e51b120b6204dc0b900d60a4406983ff01360f7c0688d4d02ba228c0cd807881a70f6c67483e0817302e40ed86a281830bcc23f821c817301ac06080d3157e049405c800b0343139c1a88d488213123c5ec40c180d62afc06082911c420d8424781b10a81034e0628df6818301ac7108291115e11cc21d829105ea133c26e8ccf03ed02e60358abf1c420d8204fc403080a0c5a04dc0c5013d01ae148806b19d2071c71080c100d6026c08480b903ee0804268883f05d211cc1348e988173030408481a904d202e204dc0c100d604241348d7903ee08ec10080d30136137417a4109818201ac72b81db0d460f4c1b040c180d603041fd8d79184e07dc10084d70476034c32d809b02120c2c41f81c5092104266c88d7903da030403583fb03ee135c32d84b309ba06844d040c18c6e01ac06081f704760804069809b09ae042441f838906160e4a084c0c1043e01ac0fb84dd019320441b040c19c4203040648208818301ac67480c108d21f3c0358ce908d204940608108824b0494374421f80d633a41f080c980d60324301409b9ca2026a092cde30249042616d81090c0501ae03582911d2108260d88472814b2fb405240b983f2089a035cd99052202e4035822f03ba309c12981f701e2134426d8e9908e631fc70d40b9852208246138323047607140358209064608ec0fc813f017211cc613821e81730a4405c421d8bce0c5a104c2911af1076e0ee829505d1071611784670389011e023831c813f0a4c04f82e480d73884035409994fe0bfc52d406b8c0601ac285820907be076c14881b110ca026402385410a52123c211836084130a4c10481f709a217bc63f8db0841306c40ed806a800b0224108822b0b4637b46fa8004840b10840f7c3590921076e285827508e501ae16d806a83ab1b2415986928393150c51488331479027e10c809f0245008e0128023000102e6166894303920d840fa84cf0996133405c831b05e907266c482e903ba17bc10082d91061042603580c9052204220e3c03b00be034c10041099d2204241fd81bb0cb6068412b8c5d1a2e124419583511a2506860d082e903ba2e040fb84dd09b608ec17a880e8343113c248819b870e0c2c151410999d20424092c1250792) (q (ReplayFast.packedGroup 6 0x101460a8159012e050c72284cf18fd030e0cd800504ca10140de8c7e80e7125444c4057818601ca023c17b0fad005e0ea8c38800b011c0cd8005074a2afc28582bd00ae181400b4057874a2afc2e34047833600141d28abf06810016002821d008e110c0cd81af000a038c58a84910c0a20e415584f108ea144c31382bd0c4a169c31685450a7217cc29682db06021eac22581f7094e21ec19a82150cd2015c2518133045507de119869110a6218c0fb8b5e81c7144c3138da506d500160728047035e144c3ed8deb0886177c31285a70c5a151429c86270be60b6c41c82ab05fa0c045c487ab094e0cd422584bd085a21ec044802704460b9c161863104be082c10a80e3000906be44c81af0886207c6ba862f0ac218b429c86270af217cc06b81a70436087615e8e6a843735d431785610c5a14e431385790be6087415987d0835f066c2858abf05b20684172862b0f0903361b781c6808f110c02384e50336086c201831106ba11ec15584671bc620e4278850d0c4e17cc06682bd044e38a473540cd8fbe38a407240478886142c10d835d008e11ec1558c1d08ce20e4278850d0c4e17cc0d782bd019a2e4411341af8be61f7c0d78b871169089e43087ab108506860d0892a843b22340d38884843708bc16c82e684030afc3ac41ff857e1d9a0fbc2c31cf507be2138dc4803b205c00e40d79cce035a0f3c3711bf5077e00487da83ab0cac61741d182b21e940ae41a180f206840098142838f0ffc13b41b1856225fa0d7ce291d3a22a20d3c7ab078e106c1808e290812102c1a385b90661005600a80d081e303c41dc83b50dd503c6288870c81a713640d38e88802b00545c580f1074a066c2368abf01a600540d881af1bc506c62858d3b14d62eac38141af8512031c5f88c87025503c600a8b8b01e1069620180cf02b903c6232846d01a6002407841a187fe2e0a078c8991bfe03c20cdc0090e4d03c6078861e8333096c1e688d4832b2fa418c4015802a05ce0048838802b13c4004801508da11940b4c61f0a1e18b42a280f182e605a2068c0090d51005606880f10866121c28e821d0bf600520c4c2bd1c6905f615e880c82f70acc445417385620af44068db7101505a63ef8db7100d0426004861e81fb226418c880c81f7138c2438e3e81f30ac440240e58fa20acc44240d782d21f62068c46d01ae034400480e50a8e0afc15e83c10e61039606b80d10012151c1e0874281a311b406b800901a203942a38893079a08f2072c2c1112638d206bc00901fa11940698009111e1434316853b0a8a151c06b80e5057a1ccc39b84f90e7103963ef8db70e95035e16082bf0fbe36dc3ee40d388da0d84243843301e2034c00a821c81a7138c28e8487134d03463a383c70df1031663b8a2307721b9a060cb7d0bc902f61e08c06802f005c42c409f880e2b9200bc68b07960ec43434009802e0a6411a80090472140c5c68ea1050a02f404f4009802e362400440b998f23912054c31304dd027e0e68e5481330c84141406d8382087202ec05d003d01a62388360802f01ac04c80170f2e005c03480090a36042411a4069802e01ac024823505461b5c00a81f9027d017663c82f4808f09b419c401b8a1606b447f40178036005c02e8069008e01ac7174069803601ac370405d9b9608d2023c01b0472005c11a8b8d01f6006c11c801703ee067c0358a790be61bdc579869c8037002400d806b0092005c273823507fe0684023805c8037005c0358049046a01a414a801a80d301ac0248017046a100c023c0d10e1e069410c88a30401005e02382970a1601a402383fb0502002400b806b0e5a034416884d10c5206bc6df4017808e0a5c285801700d3027c11a401780d60a04024800909ce005a023c28100d6002414b804709ce017602486f70f4e005c0728e2f1461011e140806b0dee1e9c0548b39060a207a00dc0690dee1e9c1f680e4802f12246054009802e11b400440178012005c14c806b0036011c47580490a3a1214114872c808f006c03582d30012005c14c80990e5a0124242817d0451006e00b829900d6011c00b829900d6026411a806b00ba006c11a800908ce01ac37b869d173e077c154405d874a1aec054401b801208d4242851d17b1002603580170532011c03587cb00d6005c14c809900d620a400d806b001211946f9850f0c4a34fc15c87f918b239b200dc06b002e00242328df30a1e189c0f982a3090e0bdc14b84e700ba258c4e086d9079a006c36b89d5180e25544f3405d80d600242328df30a1e18b42a28dc90d39011e024809880370ad43c14009802e0a640048472801712241254009802e07ac0058009046a005c14b829900d6079c0f0801b1baa180200dc0d1008e03041ef8a3300920b4c23f88eb04ce3964433400b846a005c035800b00920a640d2829700ba0b4c47583df0035002e0058439002e07840eb825509a21182005c235002e029c0358299034a097414b82d307be09d400d4009802e0a64239801703d6115c00b829900d60a5c0f381e103ae0d8405c8c1d07c6002c27382d304ba00240a2840517b2098c02488eb19fe342c6778c6700da0d5464a400985a6002467f8d0b19ce33bc6338211031605ec6d5854d00b2083c6578105026e332205cc72d1ac202e435d409f87c21aea04cc1ff104d007636e83070dc5) (ReplayFast.packedGroup 6 0x5e4337400d99ea044407b841318aa031c6798029010e016c2a6800d19f501c603781110826031c03880d9022e32e467a85f50d6a02ba037c13b02222f4c2098c55010e0634668806f02a604a42a6856303260d8467d8cf719ea0d0c7204193934a1712094c0c719e604442098c55005203dc094805a80df031c679811108263154014814501ee322c0ac806f0ab6063e6f685f518b506360638cf30222104c62a8029028a03dc0a78c8b02b201bc2ad8ded0252316a0acc34519ed04ee088807107b504a606385f4822301c467c8c4b19f6142c67c8cd9018e33cc07b8419022233d2063c07105ee33d40638cf91896354467d839519b211a4237847108322a4c51c8a95042e2a6a063c0c706a20d3c0c740c780e20f6c18b846b06c102ee08f803c80e301c46798cf519f618ac05d84130bea02bc0e4839b1b1232e408b83e0817733ec67a8cf906520e54057407180e20e240c6407199ea064c67c8071034233ca038ccd9032633e41bc80f719ee0bbc03880bb18aa0cb40d240bb822600f2038ccf706a6322c66c819319f20d0c1bc8cb9073206bc038832d02b101c665c80f70176031c09481e303d233ac67880710ab636ec077813a835f0bbc07b81a585aa33ea0c9c34306f20e1c679841318aa33642fa8192834333d419480af072a33ea0c9c087005203dc02d854f07e236cc67a40f781ee33620c7cbd117a614aa0c6cbd117a612c41b04159807a3152080c095019d03de07f815918aa03dc65c81010b1a328207bc15918aa03fc007c00f01ed056602a815881b7002406d4167823632e209dc13b19a1056607f86cb0216175465041558c76131c131413982720ddc306412f836a1b743c380ab11510466271826f0a42137a088c395065231342de845507a1037e2ae82bd0665033e1c38ab88197002428e800b051e0a1c00483590c9a056439340c389c6146c0c940bf88de0442057c0af001222aa057c2b112d10286158897880f7014c0338dcc803300640ae406d800a012202ec05d0b822a82032c3b107d100362b885b70736003413d405d8b82087a025c6eb0e420c8438640199c86163a005c01908de002c02583df00b9012e005801900f601941fd804a80cb0a1c6bc404b89c602fa005c2870016006423782db07c2049402580f503d2078c2c881450e4d012e00c846f001601ec025846d06c211bc092828707c2317423684651716138c16d819317ae14343128d3f01b2028403283cf0cf6010c5a1400b83b2002c00c846f09c602bc1ef8a3301b22e2c236806d039a064c00a406d850e070c23782bb0866121c03640af803201ec23780af07f6138c0e680bf83960052057c3e103ce02fa03dc1a10031012e1f081e703f5002e00c846f050e0b6c00583df146631740e981cd1a1233b40448d471a0202bc0c6400b8032002c0e68bf90029002e14380190186398c0e1804b0c6e002a025c019018607040e9865d04d609c41fd84e3039a2fe403d804b089a0c542df404b809631ea061c46f050e0f8409281e712622e2c0ed80bf839a0052050ccab078a0ac427b406584e639dc669859519c1007e15f812e80330a1c7318019003e017655f8726803f01740e1801908ce14240fb801f07be1394102405d803e0a1c0504019803e0a1c1f0812500ba02fc23984570a12070c00c806501ea05546ca82411476163c067805e80cb0a1c67080c319f2317404381f900ca3402061c16102be330c73b8cd2817f0a1c31b405d803e04941f0828700ba03d464880a108ae14240e1801919f20a1c16d825903f234040c78df50b46081c5a740a38422046202ec01f024a0f84143805d014318dc239405d850e142400c805d03f2340202ec287038633e462e8259071e36ac2a68ce100b232ac0b385d501be03545db803f0719007e2388287003e02843934043826219ec24c83ce803f0a1c2818469051613841ee81d5035e1c9c2fd8403043a010c02e82870a0609e4120823108e211a414583dd080608740a2801909c20b6c05f84910146007c0618577034a18440e281c901960a9c36584590932124c1048ace834b317c68a8ce311f2080a021c28b07ba0a1c2818607034a010c0f6421d80be00f42da41d583a63632097c4091a9d03361ff80c7061e3a2a005c2e508de002c06640a1957e075405083de819b03344fa8d8b025d0686237816a814302840d04203805206020f3c1e70eaa20ac101421b8816082e20d86430a6106de22680d2834b140c00c81b7187e0692104cac3073a2aaa05fc955017e12420fbc43908c105562ea81548347068c25541c795e6126432c41a1851613840fb81a08143147430381c680bb028422080f68087100c28e801909ca08240e98e7704f22a3c05c805d019e010a104cb850a5506861ac81a083ef147c102401f873e0b8c00f41d586b203320e3c2e903a606840d781c68017002c066c0cd034102660d18098837b1c3437586ff15ba1c820d7c50309c2136426e88f2817f0dbc31980b880bb0fd406780bf028201720b3c241012a059a0acc159034105ee3a78897057e1dea0b5c16b0fc60acc44b416b857a176a0b3c1c31b29056655f83ff0c6e147c13b84c7099e13644a582048033006411f81c11ca904ce068800580120012071c35106a6148c71e40c38186082465940c382ce05ac662400584ca066c00280c306aa)))) (q (q (ReplayFast.packedGroup 6 0x6a022c039001201141d583a5157e3112022c00900721e343a24039801200e41d880d68073002406b83c7015d006e00d809d007203c40ca8094803700e437a83a51bc6006c6ab8009011a114c4d08c7d06e6011455f80d4807302740368067007218fc078403980721bd40338de300da0fec1d2807d07721a2471c869480fb215c2758d75092a189c3128d41100617cc152829c80db06240048443005e0f3415540679bc610a437a83a507f6019c23e850f1a8a189c31285f3053a09140ef406780da17dc0338b2109d603c2033c35f00ce0c040cc40398dea02741d2850b12620c0c17b892f012e0494033807d01e213ac59081ad0072023204ec70700cf019c1dc80ae812b0314236801a81270ebc10d409197160012037c00900dd019e35e8066811b1d5400a401d8d420c04182801d0f3202ac45a4087881e3a12032c4ef00c9020612186f880ff0afc3ab407d87e60ce4267827680f70a7c1ef40778c120052038c2b100cd01be01782bd0cfd019e004802e80bf12640f784c1094d016e09783cf06421a7a02ac117020100fe0de871a803303d400c4039861a1ee201bc36f027212043198140806712546ee402f8cfa0acc34b40258ec612643af4013801206c445c400f89da05a2006ccd9004a33cc67b800d1942003c64583451802156401b8cf4801f004c0178039004a33ec0b28cf7001a328467a805500f6003c6dd80710be9003e01c800d19420094679803319f6059467b80f700aa01ec2dd8ded00b626440078c54806f00e467b8cfb02ca019c02980551775004e009802f19ee009467982ed19f6003465080f719a20f9c4a3857f0b0636ec03f8b0d068a0bfc645858118aa30a465c876101dd004e0068ca1004a33cc0198cfb19ee03dc0098cd10122051c1f3803f016d004e017802519e633ec0b28cf7001a328407b8bd117a6004c20b807d1916017c0438c55006e01ba02fc0f7001a328467b8cfb02ca00946798013082e01f4645802f00ee32e4614805e80fb0d142c3405f80720034650802519e600cc67b8cfb02ca019c07b805e80ef00e40068ca119ee33ec0b2806701ee023c0498b04802700bc01c8cf7004a33cc176800d194200cc67d816500ce004c1b0834319ea014c02a8dcd177636ec2d98559061230042fa8c8b00e330a4040809480ab021c04580de802700e40068ca1004a33cc0198cf719f6059403380f700aa004c03b807d00e2017e62a804d00be3732038c0711ba2322a03ec08b02ea05dc678822f139501de02a802500261e8c03b808b02fe33c4117878080ef03dc01280130ce200bc0878787007233dc679800d194200cc67d816500ce37342b780b7011e32e408d85f480e300bc01c802519e633dc67d816500ce00346508083029a0d140878112802733cc67b800d194203dc1fa8d3d027a304c009808d00ee04a202ac025001a01c402a8dc11d1101c601c800d19420094679803319ee33ec0b2806701ee31540438d9680ab00bc0128cf319ee03dc1ad805519160d1405d811b0dd901565e88bd302a212c2017c03919ee00946798cfb02ca019c0068ca119f20dec0178c5500aa334403883e50276027468888cf00fa0ca467a407d99f633e420c8a0d1d06108a038ccf919ee33ec0128cf300ce059401c802f18aa0bb40a984110bc6373c088833a80ab02440a383e7021a00fe5ff8946807301c401c8c5519ea003e67d839b007e003a01cc055004a17d40128cf319ea03dc03e832519fa126c01c864080e301f40068ca1004a33cc0198cf701ee01c462a8cf50bea031a038c15901b500e625a8038804b009465c8cfb012602d40384093873633d2012c15f02ce334401283e51afd009667a815f18aa021c0068ca1004a053c67b8cfb02ca019c07b80591b2e15342a98563082a2f04049834319fa0d8410a84b519e1059e62a800d194233dc4898cfa82bf33d467d803d023633e420c814f19ee059403380f700a607a4678808b0b86056610a8cfc82a70e5467a414f801a32840a2814d00ea322a09dc00d194233e41bd8cf701ee32e4093808f01ea04a664583450bb1044e4608bba82230d0c1a28c87191500be026832f010e35ec017410f81ee013c02686451972046c62a400f801e32e206fcc5501b707a467840c78942016a05dccb90ec202d60068ca1011e053401580f705f215cc6a9856d01be02d204ac2f91971024e07b84170306059467d4081873600fc73b8cb8807f0e541cd816719f100be014810e801b066c0408cf3005e322c66c814f19a2057c0068145082e03dc01f8c550052021c0c1858900bf37b42fa805a807f00bc645814f19a200fc0a2800d082633e402f81131972024c20b8cf719f60f9c1cb866a810300bc038cdd5191501be2d78420805f33640378c55005e33cc0068bd117a601c467c838708420d44227831680e3051407b8cf5065a316c2a98415032e33ea037c02f19e6003405d8abe807333f410a8cf0805f00bc0418cd8805f00bc67c82f7001a051420b80f719f6104c62a8cd902ca060c0c78588805f01c465c814519ea0ca41758159005e03dc037848318aa0de401c407180e20e6467a407180e216f45d08cf480e30514006841701ee10542cf8cd880df316c04085ec8073025401c811301b5003666c81110826031c2fa811101ee01bc038806b0252045c0068cb88253) (ReplayFast.packedGroup 6 0xcac04640a1981e0d4c593409f89c2064204ec4b51d35025627184e1035204cc02e409195fa2c4422d8b1e80170024005408d80121be2032c1b30119004e1e0801280b7003c06840418092003e19c819b013a016c00a800f012a0ffc020807903a1016e04e8c0d001f0024393809d018600540078b3f027d003e0cd809d001e02442838505012a002406188390ffa035c218805b0fbe039403282b31112027c44540658fae1f5419b806480b7016c1588233057a0d9c5ef880c801f1414004800f0ff9025604a809d97160266002809780120fe204ac4e3012a25540cd4095891e114400a409381fe033c0dc409189162c540cd408d81520052043c0870a1e13bc04682b1056e2e2c4a9408d8a1e021c2778b8b00122342043c0091aea143c27788cd057a215a009c3c70025020626284e31d2900de01b82c680ff00dc6d6407d806e159a028c03700a101c601b8d9680df00dc5e5406d806e2e9a008c037002101a601b8bba80cf00dc2c54045975a048c022405f87a60072023c05b0012011a02dc2bd01f1012e27284e107bd00ae085814d0056059458482b903010116038806e80730d5c5aa815d012e033a01bc0090c950096004802500722262012c04503360094002827f01ae00dc6ba862f0ac218b429c86270af217cc15e82b301ca069c441403780121b140128005057a011413f80d7006e0acc445840904fe13ac2d58882806f009400282bd008a09fc57180370fb618fc3ef40458012011415e80d7056610c41128888808b00e401fc009113100e604880258012052a00fcb49169614aa00ec29f08e2002400f828b003a0234022801f1aa20a2c00e887f007e21d402f8870803b007c00e8025005d007600f803f003a35441458039119a012c45940398516007401f804500b6012c01c806701ad00e6205803880cf2afc2a3405b807e007c07482cb1111012e07f80eb009501160048067008a007c01f801d051621f401780eb0c82012e19083b7199604dc6584045803e0024465401f857a007c12184711cf1007e01f801f05ee011424c804b00b611bc636405b807e011424c846f06d238c2025c0e70be217cc69f861319bd0116252801f008a07d4265831e808b3a440228469003a35441458067195604dc68b8107009501160338d5115f238ea00fc01f1aa20a2c022892d007e07d426789bf0642345c1d783a9126a2684490404588de007c14587ef051600fc00f805b008a01a44838abf00fd01a6036803e80b70204492809312662afc4914045807e0c8424c801f03ea13a41458bef013222f4182840f0fe20c0c3f6401f807e016c237804500fa024c636805b008a00fc0fa84cf00fa024c25282431aa201a474282bf003e1024128830308061eb203ec0af00db102c742405b9aa20284237804504661294121803f03ea133c6a8805b082e00fc0fa84cf1aa22a8403480c9003d01a61dd807c80b70c841d7841706c234bc4088d3100b6101c182863b1575011674880a508de08cc73380af048600fc0fa84cf157e26842fe8e3104860d9415f86351c4a1cba01fc00908d21ff200ec1f509a211a40538219003a1ff2012c29b03e90076238801d004a07d426880a70432133c6a8801f080217241b0401f916e29942378a6114be068c422401d804a07d426880a7043211c4237801d003e02fc45486411262021c456401f83ea134410c84cf1aa20c8400f84011262035c46283af1a61007e46188bf00be22ea00ec46f08e2009400f80a703ea133c6a88233003a00fc2e48013008a016e02d8a77084e0e7431d8a6880b7024c539863b084e0e745334045942e19047188247038d00fe034801d88de11c40fa84d1014e08642678d51157e30dc01f855f026204bc350801d17de19ea01fc3fd084500e61d98d1c804b0de401c80b1004a11a46a8846f00ce00fa01cc02503ea134405382191aa2233423780bf15ba235a012c05b008a00e455f81f509a2029c10c828b08e211bc03680ad005e04ac0938b01004901b63a687410e920c145f7405b808a0d9401c8abf06f2007c0fa84d1014e086427484691aa208cc05980b108e211bc2af86750086016c2138a90808b00e455f81f509a2029c10c8744807307d426880a7043200e4036847108de232c0578045119101b601c80b108e211bc05780670e0a1c24022c305042d00e60fa84d1014e086406b83a7069500966e88148803f01b4238828b008a025400f80b30eb611a4012809d03ea13440538219015611bc01c40ab89d21d5c04c8728803f011400f809505160802022c09d003e11c4036828b157e011448b891d0026024c4804045957e11c4033809d012a01b414580b10d5e0114358409d803e0254234828b123202c403386b2803f025405381f5099e11a41458dd9003e0afc3af401f83ea133c053828b126210046ec809508e201b42748e67124e126400f8d5e812b11c403681f509a2029c10c84e9099e11a46a8828b10f221f424c8095080224c44628d5e812b0a2c0fa84d1014e0864439828b08d207d4268821910f221d44388add011b11bc43b407d860a344a036cd5103ea13440538219051621fc0ff8d5103ea13440538219051621fc2678dd900ce1ae4490406785163a440df40458162029c14580450d6e0a8416180e1024d011620583a7041500e643b80b30eb9006e02280391126)) (q (ReplayFast.packedGroup 6 0x5ea003c009045e001c15e800510d6219c24a886c800f001446c80070fb500160688005012e003c00880870c5a15142368465001200a2008c0110036096400a805b00120ac40138899003e065400b861e803705cc0138087002a0ac4004801f004a18b42a2801b08da0c6430f40278c9a006a012c05b007d006e00a8005101100560cd800900b622640048431002a0094015802701f600243ed87df0036152c6fe859d05ba0b0c11182e711390056012802b004e00243ed80150fbe00cc1e0808c802b0ffc243843300ca02e40d58155002900960158009004e1f6c06b83bd1ad2189c0f9802f008e009401987de804b121c2198065011a02e40d58437002a0bdc012402f877a17aa015c009000a0fe2013c00508da025a012c0bd06fa011c1b1863a803f05f43ef4005803e03441178d8d0009007e00f8025001239e2012c01f004e0094017880c804b0344007801f000a021c3168545094e009424a802a805f0ac4012402d84ee011a013c025004e0344007801f1b0e00ae1588812804f007c01287e101a2001428481c303ed009606880050012003c00f87e51b0e1f7428481c3004a07dc3ef4025800a1e44043401f81a200140078025057a007c0138009019601cc3ef4027857a077a00fc2bd03be03440028bf5010d004e28e81fd17cd000e0018e3c8023066c00980170022007c07d8360803f01240098605011a00240208049003e009c3ef802f079a226458c854b04462d6a013c01f001201040b984f10562143c15e862d0a8a03f200fc0170211004e0088013061e034c2404013800600442478013033e005c004808d003e033471e803b03c206ea00fc041061e226441c80d70c3e35d41e385eb0c4e011c01985a507ea1f7c0538248802700440cd8013036e01da009c01f008200440cd80170012023401380130a2618b42a284650053226430f8dc90ff9009e0018015091e38f426a84cb09a6135c0718118803f004421984810029005e23680118266026437b4007892a1f7a001c017011a001c001809d09c6139460f8bf3042a30441948c0f0052078c18b84a5176a0d0c11680a0800f000c00381eb004e046c04f4007800607ac04f800303c607ac008800717690046001811f182d001e001802d000e03fc0ec81eb011a066c0a2802b0a4e149460f8b6b1836303c00f800d173a0854027816f006a023c0c5808b00a201a4008856f05f500b6293815d033500ae04e8bf28053000c26184e103b20202013c00303d6305a00bc1eb0005001e27184e50e29000e001852709c6130c27084e5098e001c04680270052005c17b831706a60d0c1af8277189630e46208b3105de0ce404a805d0352009404385850c4e155c2f9856317220cf200bc711002d00a60158002804f009c003802916e600b40588c46805b0234003832d187500a65d4810502c202746028c49042a02240168c31005201c2016c09d180a085427184e5062e0d4c0308b32804f000c013802b86ba15d2013c08d000e305c1968c10800f149c27084e5000e2c6c0138af109c213941ed8b11073600b4583402789c21394013802b07be2c5a016cb1100a60274581800309c613941af831715ee2c3c0b282eb163e01442dd832703ae0242015c4e109ca28ca013cb070a4e1384272811d000f2c5c2118c4a800702a40468003000e2c5c0138b0f06522c42013cafb162e138c272831706b202b2003c4e309c202a4001847308ae023404e84e309ca02bc04d80848007138c27084730c8e009c00180070152027422b802b05d207b474b82d6805702740eb80b100562ec45cc8bcd16ce3a3c033402b809a02240158b8f178e2ebc5ae816500a201b40828598805702240158b9316b205bc037402b811205940378be116c2085403340278006001c054809d09c6138460d8bc5180a2ea423981d708ae2f746c08dab0a9a083c02c810516a604545b9400795ee2c6c003816509c61384239845701522bec04e80271605000e00180a915f62c2c04e8b030156115c57b8163000e009e03f8afc800f075c5834003805600b40558457006e009c2ba84170006048c0254003813a0b9c26184c903ae09f42d880ff0006001c044820f0a9a154c6d584151b022f745c98bd502e2018a003c09d17ee2e645e6800716cd009e046804b01fe0484013832b1821009e04e802717ee2e646048b670442019a013c04d041e15340138c2300fa2e8a013c4e309ca139c18b81cf06a603740a2820f0a9e15640138135165210fc591403789c200b427283df011a00ac013802d013a03fc08e811700aa30441958c2317f630cc5d18163006d015627184e5062e0d4c60a819a805700b405484e309ca139c5dc808d177e0cac5de831706a62c940598b5d00aa2cf45e2802b171d02ce04e8bb10426138c273816d0206018455b8b3c81631384272811d07bd00b605584570152027427184e5011a02bc0168b17010b300c61c832b185e0c5c1a98b31182e06140eb8bda805b023404e84e309ca026c5818b0b1622084c0298329161e0c5c1a9834315d200b4042820d03e2058c57b409b811a027427184e109ca0cbc1968c2d17fa0c5c1a98343165a083406080ff013502be57d8bbf065a2f0a056c08d09ca004c37940ab89c61384239400381fe0274090811d15da2d145a08b4d00062cda054c4e3098a130c2708cce814b) (q (ReplayFast.packedGroup 4 0xba4303800703fa015c202850303ba074c0f480f30376171400780170019003e01680150339001623d80048003000400840058022000e00280030039000600380008007000c1ee400d80222d541aa819306c10016002806b0e4d002e6c48010800b004400e85170a2a001463f82e4800b004400e8517000a0f5c005400580220034201801d07ae1354002824e801b0044201801d07ae00342e28517007a06ea006c011003a100c1c3806b07ae057401c8dd2800b16340dd400380120014000c46f00be362414f800900020ffc00c82e50376002c16c400180be0a7c004800305b603640078ca7195a3274654816500a602946278dd103d2078c0ec80011946327c051800c801f017c0e7829f0006002406c8b4b003a0b6c20b803d00ea32b464e8c4f0002020c0b280230016024c73f40038006006c007829f08d2362400380090cf60f3c279863705d20b94021813104460b0c30b400f8006003a003c3d90039000e05383ff02ae000c09681e5006237a40ad80128007029c300814505b6105c0018355190e01e4010801f17160a1c065800b05d203fc147800719ca061c630401f814e18041ff800306aa321c0ab801b160203b4022807b157d006e004805f0009003e004800e802f0f940a1401586ea011a008c009000b00140b5400f800a) (ReplayFast.packedGroup 1 0x90d52004414f80090e4e0014001800106c1000e0088003000e002c55e40078022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19536 : (runProg 6 (evenMask 217) (s19536,get4 s19536 0) p19536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h80 h84 h86 h93 h100 h103 h104 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s19536 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5225 u86 86) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z5657 u100 100),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R u126 Z2391 126),(R Z6512 u101 101),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3801⟩,⟨⟨(R u7 Z335 7),(R Z5327 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1422 84),Z5786,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2770 u101 101),(R Z6895 u101 101),(R Z2770 u101 101),(R Z2770 u101 101)⟩,(R Z4771 u86 86)⟩,⟨⟨Z547,(R Z5444 u100 100),Z547,Z547⟩,⟨Z1724,Z5984,Z1724,Z1724⟩,⟨(R u121 Z3046 121),(R Z7648 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4868 u107 107)⟩,⟨⟨Z779,(R Z5545 u93 93),Z779,Z779⟩,⟨(R Z2160 u58 58),Z6252,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3446,Z4981⟩⟩,⟨⟨⟨Z35,(R Z5242 u86 86),Z35,Z35⟩,⟨(R u7 Z1149 7),(R (R Z5676 u100 100) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2491 104),(R (R Z6568 u28 28) u119 119),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3840⟩,⟨⟨(R u65 Z428 65),Z5345,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1439,(R Z5806 u107 107),Z1439,Z1439⟩,⟨Z2840,(R Z7097 u28 28),Z2840,Z2840⟩,Z4793⟩,⟨⟨Z588,Z5472,Z588,Z588⟩,⟨Z1773,(R Z6028 u119 119),Z1773,Z1773⟩,⟨(R u126 Z3197 126),(R Z7769 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4897⟩,⟨⟨Z871,(R Z5578 u93 93),Z871,Z871⟩,⟨Z2213,(R Z6316 u80 80),Z2213,Z2213⟩,Z3546,(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5258 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1277 121),(R Z5697 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2556,(R Z6658 u101 101),Z2556,Z2556⟩,Z3884⟩,⟨⟨Z476,Z5380,Z476,Z476⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5831,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7251 u28 28) u101 101),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4817 u93 93) u107 107)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5499,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1897 u39 39),Z6118,(R Z1897 u39 39),(R Z1897 u39 39)⟩,Z3325,(R Z4940 u100 100)⟩,⟨⟨(R u84 Z945 84),(R Z5597 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2256,(R Z6380 u101 101),Z2256,Z2256⟩,Z3656,Z5049⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5303 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5758 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2665 u99 99) u119 119),(R (R Z6847 u28 28) u119 119),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,(R Z4423 u100 100)⟩,⟨⟨Z493,(R (R Z5422 u93 93) u107 107),Z493,Z493⟩,⟨Z1637,Z5868,Z1637,Z1637⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7449 u28 28) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4842 u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z5519 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),Z6182,(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,Z3382,Z4962⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5624 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6446 u119 119),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3739,(R Z5205 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5229 u86 86) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u30 Z1081 30),(R (R Z5663 u100 100) u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2404,(R Z6530 u119 119),Z2404,Z2404⟩,Z3818⟩,⟨⟨(R u7 Z340 7),(R (R Z5331 u93 93) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1426,(R Z5791 u107 107),Z1426,Z1426⟩,⟨(R u126 Z2806 126),(R (R Z6936 u28 28) u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4776 u86 86)⟩,⟨⟨Z555,(R Z5448 u100 100),Z555,Z555⟩,⟨Z1734,(R Z5992 u28 28),Z1734,Z1734⟩,⟨(R u121 Z3059 121),(R Z7693 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4873 u107 107)⟩,⟨⟨Z811,(R (R Z5554 u93 93) u107 107),Z811,Z811⟩,⟨Z2180,(R Z6272 u101 101),Z2180,Z2180⟩,Z3471,(R (R Z4993 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5246 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,(R Z5680 u100 100),Z1197,Z1197⟩,⟨(R u57 Z2512 57),(R Z6592 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3860⟩,⟨⟨Z444,(R Z5353 u100 100),Z444,Z444⟩,⟨(R u30 Z1450 30),(R Z5810 u107 107),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7130 u28 28) u99 99),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4799 u93 93)⟩,⟨⟨(R Z597 u80 80),(R Z5477 u107 107),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1820,Z6066,Z1820,Z1820⟩,⟨(R u126 Z3207 126),(R Z7783 u101 101),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4922 u86 86)⟩,⟨⟨(R u84 Z892 84),(R Z5583 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2244,(R (R Z6338 u80 80) u111 111),Z2244,Z2244⟩,Z3574,Z5018⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5271 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5701 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6706 u111 111) u119 119),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z4197 u86 86) u93 93)⟩,⟨⟨Z480,(R Z5384 u107 107),Z480,Z480⟩,⟨Z1560,Z5841,Z1560,Z1560⟩,⟨(R u121 Z2953 121),Z7261,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4824 u93 93)⟩,⟨⟨Z654,Z5505,Z654,Z654⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6130 u28 28),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3339,Z4946⟩,⟨⟨(R u84 Z998 84),(R Z5608 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2260,(R Z6400 u119 119),Z2260,Z2260⟩,Z3670,(R Z5193 u86 86)⟩⟩,⟨⟨⟨Z247,(R Z5309 u86 86),Z247,Z247⟩,⟨Z1375,Z5767,Z1375,Z1375⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6878 u111 111),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4734 u86 86)⟩,⟨⟨Z500,(R Z5427 u93 93),Z500,Z500⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5954,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z3018,Z7489,Z3018,Z3018⟩,(R Z4847 u100 100)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u57 Z2095 57),Z6192,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388,(R Z4966 u93 93)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5632,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6460,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3759,(R Z5209 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5233 u86 86) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1135 7),(R Z5668 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2423 u39 39),(R (R Z6542 u28 28) u99 99),(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3826⟩,⟨⟨(R u1 Z392 1),(R Z5335 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1431 84),(R Z5795 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2821 u86 86),(R Z6997 u28 28),(R Z2821 u86 86),(R Z2821 u86 86)⟩,(R Z4781 u86 86)⟩,⟨⟨(R Z570 u28 28),(R Z5452 u100 100),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1756,(R Z6002 u99 99),Z1756,Z1756⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7741 u28 28) u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4882⟩,⟨⟨(R u1 Z825 1),(R Z5561 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2187,(R Z6296 u80 80),Z2187,Z2187⟩,Z3498,(R Z4998 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5250 u86 86) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1235,(R Z5685 u100 100),Z1235,Z1235⟩,⟨(R u57 Z2524 57),(R Z6618 u111 111),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3864⟩,⟨⟨Z456,(R Z5361 u100 100),Z456,Z456⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5816 u107 107),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z7154 u99 99),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,Z4806⟩,⟨⟨Z620,Z5487,Z620,Z620⟩,⟨(R (R Z1839 u40 40) u52 52),Z6086,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7827 u99 99) u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4927 u86 86)⟩,⟨⟨(R u84 Z905 84),(R Z5588 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2248,Z6358,Z2248,Z2248⟩,Z3633,(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5281 u86 86) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1337 u94 94),(R Z5706 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u116 Z2599 116),(R Z6754 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4255⟩,⟨⟨Z485,Z5396,Z485,Z485⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),Z5850,(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R u121 Z2957 121),(R Z7322 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4829 u107 107)⟩,⟨⟨Z687,(R Z5511 u93 93),Z687,Z687⟩,⟨(R u104 Z1962 104),(R Z6148 u101 101),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3353,Z4951⟩,⟨⟨(R u84 Z1002 84),Z5613,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2267,(R Z6410 u28 28),Z2267,Z2267⟩,Z3710,(R Z5197 u86 86)⟩⟩,⟨⟨⟨Z270,(R Z5315 u100 100),Z270,Z270⟩,⟨Z1385,Z5773,Z1385,Z1385⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6887,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4741⟩,⟨⟨Z519,(R Z5434 u107 107),Z519,Z519⟩,⟨(R u65 Z1694 65),Z5962,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3022 57),(R Z7578 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4856⟩,⟨⟨(R u7 Z725 7),(R (R Z5527 u93 93) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u121 Z2117 121),(R Z6212 u101 101),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422,(R Z4972 u93 93)⟩,⟨⟨Z1044,Z5642,Z1044,Z1044⟩,⟨(R Z2346 u101 101),(R Z6492 u119 119),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3775,(R Z5214 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5237 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R (R Z5672 u100 100) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2461,(R Z6556 u28 28),Z2461,Z2461⟩,Z3830⟩,⟨⟨(R u65 Z421 65),(R Z5339 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1435 84),(R Z5800 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2830,(R Z7043 u28 28),Z2830,Z2830⟩,Z4786⟩,⟨⟨Z580,Z5468,Z580,Z580⟩,⟨(R Z1760 u100 100),Z6016,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z3120 u128 128),(R (R (R Z7753 u28 28) u99 99) u119 119),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4891⟩,⟨⟨(R u65 Z854 65),(R Z5574 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2198,(R Z6306 u80 80),Z2198,Z2198⟩,Z3505,Z5002⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5254 u86 86) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1265 121),(R Z5690 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2544 121),(R Z6638 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3880⟩,⟨⟨Z469,Z5375,Z469,Z469⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5821,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2940 57),(R Z7217 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4812⟩,⟨⟨Z632,Z5495,Z632,Z632⟩,⟨Z1888,Z6104,Z1888,Z1888⟩,(R (R Z3260 u111 111) u128 128),(R Z4933 u86 86)⟩,⟨⟨(R Z938 u20 20),(R Z5593 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2252,Z6366,Z2252,Z2252⟩,Z3644,Z5036⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5296 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1341,Z5741,Z1341,Z1341⟩,⟨Z2626,(R Z6840 u28 28),Z2626,Z2626⟩,(R Z4403 u93 93)⟩,⟨⟨Z489,Z5417,Z489,Z489⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),Z5861,(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨(R u121 Z2961 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4837⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5515 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z6174 u80 80),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3373,Z4956⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5619 u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2287,(R Z6428 u101 101),Z2287,Z2287⟩,Z3722,(R Z5201 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z5322,(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z1391,Z5780,Z1391,Z1391⟩,⟨Z2735,(R Z6891 u28 28),Z2735,Z2735⟩,Z4748⟩,⟨⟨(R (R Z543 u67 67) u107 107),Z5439,(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,⟨Z1713,(R Z5972 u80 80),Z1713,Z1713⟩,⟨(R u57 Z3032 57),(R Z7593 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4863⟩,⟨⟨Z774,(R (R Z5531 u93 93) u100 100),Z774,Z774⟩,⟨Z2136,(R Z6236 u80 80),Z2136,Z2136⟩,Z3428,(R Z4976 u93 93)⟩,⟨⟨(R (R (R (R Z1070 u69 69) u86 86) u87 87) u93 93),Z5652,(R (R (R (R Z1070 u69 69) u86 86) u87 87) u93 93),(R (R (R (R Z1070 u69 69) u86 86) u87 87) u93 93)⟩,⟨(R u126 Z2384 126),Z6500,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3782,(R Z5221 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5226 u86 86) u93 93) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,(R Z5658 u100 100),Z1077,Z1077⟩,⟨(R u126 Z2393 126),Z6518,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3803⟩,⟨⟨(R u7 Z336 7),(R (R Z5328 u93 93) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1423,Z5787,Z1423,Z1423⟩,⟨(R (R Z2771 u101 101) u119 119),(R Z6898 u111 111),(R (R Z2771 u101 101) u119 119),(R (R Z2771 u101 101) u119 119)⟩,(R (R Z4772 u86 86) u100 100)⟩,⟨⟨Z548,(R (R Z5445 u100 100) u107 107),Z548,Z548⟩,⟨Z1725,Z5986,Z1725,Z1725⟩,⟨(R u121 Z3048 121),(R (R Z7651 u28 28) u119 119),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4869 u107 107)⟩,⟨⟨Z780,(R Z5548 u93 93),Z780,Z780⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6256 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3449,Z4990⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5243 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,(R (R Z5677 u100 100) u107 107),Z1182,Z1182⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z6570,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,Z3854⟩,⟨⟨(R u65 Z430 65),Z5347,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1443,(R Z5807 u107 107),Z1443,Z1443⟩,⟨(R Z2851 u39 39),(R Z7118 u28 28),(R Z2851 u39 39),(R Z2851 u39 39)⟩,Z4794⟩,⟨⟨(R Z593 u80 80),(R Z5474 u107 107),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1787 u39 39),(R Z6042 u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u126 Z3198 126),Z7772,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4901⟩,⟨⟨Z882,(R Z5579 u93 93),Z882,Z882⟩,⟨Z2214,(R Z6318 u80 80),Z2214,Z2214⟩,Z3547,Z5014⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5264 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1288,(R Z5698 u100 100),Z1288,Z1288⟩,⟨Z2560,(R (R Z6664 u101 101) u111 111),Z2560,Z2560⟩,Z3885⟩,⟨⟨Z477,Z5381,Z477,Z477⟩,⟨Z1553,Z5834,Z1553,Z1553⟩,⟨(R u121 Z2949 121),(R Z7253 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4820 u93 93)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5502,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1924,Z6124,Z1924,Z1924⟩,Z3326,Z4942⟩,⟨⟨(R u84 Z952 84),(R Z5599 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2257,Z6386,Z2257,Z2257⟩,Z3661,Z5054⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5304 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5759 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u116 Z2694 116),Z6848,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4425⟩,⟨⟨Z496,(R Z5423 u93 93),Z496,Z496⟩,⟨(R (R Z1654 u94 94) u128 128),Z5869,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7450 u28 28) u80 80) u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4843 u100 100)⟩,⟨⟨(R u7 Z713 7),(R Z5520 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2083,Z6184,Z2083,Z2083⟩,Z3384,Z4963⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5626,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z2294 u100 100),(R Z6448 u119 119),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3752,(R Z5206 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5230 u86 86) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1087 30),(R Z5664 u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2407,(R Z6532 u119 119),Z2407,Z2407⟩,Z3822⟩,⟨⟨(R u7 Z342 7),(R Z5332 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R Z5792 u107 107),Z1427,Z1427⟩,⟨(R u126 Z2809 126),(R Z6961 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4777 u86 86)⟩,⟨⟨Z557,(R Z5449 u100 100),Z557,Z557⟩,⟨Z1743,Z5994,Z1743,Z1743⟩,⟨Z3071,Z7701,Z3071,Z3071⟩,(R Z4874 u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5555 u93 93) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2183,(R Z6284 u111 111),Z2183,Z2183⟩,Z3472,(R Z4995 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5247 u86 86) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1203 u20 20),(R Z5682 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2515 57),(R Z6600 u119 119),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3861⟩,⟨⟨Z452,(R (R Z5354 u100 100) u107 107),Z452,Z452⟩,⟨(R u30 Z1455 30),(R Z5813 u107 107),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z7133 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,Z4800⟩,⟨⟨(R Z598 u80 80),(R Z5478 u107 107),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1822,Z6068,Z1822,Z1822⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7791 u111 111),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4923 u86 86) u93 93)⟩,⟨⟨(R u84 Z894 84),(R Z5584 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2245,(R (R Z6340 u80 80) u111 111),Z2245,Z2245⟩,Z3579,Z5020⟩⟩,⟨⟨⟨Z87,(R Z5273 u86 86),Z87,Z87⟩,⟨Z1317,(R Z5703 u100 100),Z1317,Z1317⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6708 u111 111) u119 119),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z4199 u86 86) u93 93)⟩,⟨⟨Z482,(R Z5387 u107 107),Z482,Z482⟩,⟨Z1566,Z5842,Z1566,Z1566⟩,⟨(R u121 Z2954 121),(R Z7274 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4825 u93 93)⟩,⟨⟨Z657,Z5508,Z657,Z657⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6132 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3341,Z4947⟩,⟨⟨(R u84 Z999 84),Z5610,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2261,Z6404,Z2261,Z2261⟩,Z3672,(R (R Z5194 u86 86) u93 93)⟩⟩,⟨⟨⟨Z267,(R Z5310 u86 86),Z267,Z267⟩,⟨Z1378,Z5770,Z1378,Z1378⟩,⟨(R u116 Z2703 116),Z6884,(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z4737 u93 93)⟩,⟨⟨Z503,(R Z5429 u93 93),Z503,Z503⟩,⟨(R u1 Z1663 1),Z5956,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3019 57),(R Z7491 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4848 u100 100)⟩,⟨⟨(R u7 Z720 7),(R (R Z5524 u93 93) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2097 57),(R Z6194 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3390,(R (R Z4967 u93 93) u100 100)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5635,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6468 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3760,(R (R Z5210 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5234 u86 86) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),(R Z5669 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2425 u39 39),(R (R Z6544 u28 28) u99 99),(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3827⟩,⟨⟨(R u1 Z398 1),(R Z5336 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1432,(R Z5796 u107 107),Z1432,Z1432⟩,⟨Z2826,(R (R Z7000 u28 28) u119 119),Z2826,Z2826⟩,(R Z4782 u86 86)⟩,⟨⟨Z574,(R Z5453 u100 100),Z574,Z574⟩,⟨Z1757,(R Z6004 u99 99),Z1757,Z1757⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7744 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4887⟩,⟨⟨(R u1 Z827 1),(R Z5562 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2188,(R Z6298 u80 80),Z2188,Z2188⟩,Z3500,(R Z4999 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5251 u86 86) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1239 57),(R Z5686 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2538 121),(R Z6626 u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3866⟩,⟨⟨Z459,(R Z5362 u100 100),Z459,Z459⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5817,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u116 Z2917 116),(R Z7178 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4808⟩,⟨⟨Z621,Z5488,Z621,Z621⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z6090 u111 111),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4928 u86 86) u107 107)⟩,⟨⟨(R u84 Z906 84),(R (R Z5589 u100 100) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2249,Z6360,Z2249,Z2249⟩,Z3635,(R Z5026 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5282 u86 86) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1338,(R Z5707 u100 100),Z1338,Z1338⟩,⟨Z2605,(R (R Z6783 u28 28) u80 80),Z2605,Z2605⟩,(R Z4259 u93 93)⟩,⟨⟨Z486,Z5401,Z486,Z486⟩,⟨(R (R Z1602 u79 79) u93 93),Z5851,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u121 Z2958 121),(R Z7358 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4832⟩,⟨⟨Z696,(R (R Z5512 u93 93) u107 107),Z696,Z696⟩,⟨(R u104 Z1963 104),(R Z6158 u111 111),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3355,(R Z4952 u93 93)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5614,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2280,(R Z6412 u28 28),Z2280,Z2280⟩,Z3712,(R Z5198 u86 86)⟩⟩,⟨⟨⟨Z291,Z5317,Z291,Z291⟩,⟨Z1388,Z5776,Z1388,Z1388⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6888,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R Z4742 u107 107)⟩,⟨⟨Z522,Z5435,Z522,Z522⟩,⟨(R u65 Z1695 65),Z5964,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3029 57),(R Z7589 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4859 u107 107)⟩,⟨⟨Z771,(R (R Z5528 u93 93) u100 100),Z771,Z771⟩,⟨(R u121 Z2119 121),(R Z6222 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3424,(R Z4973 u93 93)⟩,⟨⟨Z1046,Z5643,Z1046,Z1046⟩,⟨(R u126 Z2377 126),(R Z6494 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3776,(R Z5216 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5238 u86 86) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R (R Z5673 u100 100) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z6558 u28 28) u111 111),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3833⟩,⟨⟨(R u65 Z422 65),(R Z5340 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1436,(R Z5801 u107 107),Z1436,Z1436⟩,⟨Z2832,(R Z7058 u28 28),Z2832,Z2832⟩,(R Z4787 u100 100)⟩,⟨⟨Z581,Z5469,Z581,Z581⟩,⟨(R Z1761 u100 100),(R Z6018 u111 111),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7755 u28 28) u101 101),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4893⟩,⟨⟨(R u65 Z856 65),(R Z5575 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2207,(R Z6308 u80 80),Z2207,Z2207⟩,Z3519,(R Z5003 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5255 u86 86) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1270 121),(R Z5691 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2547 121),(R (R Z6642 u99 99) u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3881⟩,⟨⟨Z470,Z5376,Z470,Z470⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5827,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2945 57),(R Z7228 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4813 u93 93)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5496,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R Z1893 u39 39),(R Z6112 u80 80),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R (R (R Z3261 u111 111) u119 119) u128 128),(R Z4934 u86 86)⟩,⟨⟨(R Z940 u20 20),(R Z5594 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2253,Z6368,Z2253,Z2253⟩,Z3645,Z5044⟩⟩,⟨⟨⟨Z163,(R Z5298 u86 86),Z163,Z163⟩,⟨Z1355,Z5748,Z1355,Z1355⟩,⟨Z2632,(R (R Z6841 u28 28) u99 99),Z2632,Z2632⟩,(R Z4405 u93 93)⟩,⟨⟨Z490,(R Z5418 u93 93),Z490,Z490⟩,⟨Z1606,Z5862,Z1606,Z1606⟩,⟨(R u121 Z2962 121),(R (R Z7416 u80 80) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4838 u100 100)⟩,⟨⟨(R Z703 u94 94),(R Z5516 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z6176 u80 80),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z3375,(R Z4957 u107 107)⟩,⟨⟨(R u84 Z1008 84),(R Z5620 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6434,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3725,(R Z5202 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),Z5323,(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨Z1392,Z5781,Z1392,Z1392⟩,⟨(R (R Z2741 u54 54) u61 61),Z6892,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4750⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u107 107),Z5440,(R (R (R Z544 u67 67) u79 79) u107 107),(R (R (R Z544 u67 67) u79 79) u107 107)⟩,⟨Z1714,Z5974,Z1714,Z1714⟩,⟨(R u57 Z3033 57),(R (R Z7594 u28 28) u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4865⟩,⟨⟨Z775,(R Z5539 u93 93),Z775,Z775⟩,⟨Z2151,Z6240,Z2151,Z2151⟩,Z3437,(R Z4977 u93 93)⟩,⟨⟨(R (R (R Z1072 u69 69) u86 86) u87 87),(R Z5653 u100 100),(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,⟨(R u126 Z2386 126),Z6502,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3784,(R (R Z5222 u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5227 u86 86) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z1078 30),(R Z5660 u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u126 Z2394 126),(R Z6522 u111 111),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3805⟩,⟨⟨(R u7 Z337 7),(R Z5329 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1424,Z5788,Z1424,Z1424⟩,⟨(R u126 Z2800 126),(R Z6900 u119 119),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4774 u86 86)⟩,⟨⟨Z551,(R Z5446 u100 100),Z551,Z551⟩,⟨Z1726,Z5988,Z1726,Z1726⟩,⟨(R u121 Z3055 121),Z7652,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4870 u107 107)⟩,⟨⟨Z783,(R Z5550 u93 93),Z783,Z783⟩,⟨(R (R Z2162 u46 46) u58 58),Z6260,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3469,(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5244 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1184,(R (R Z5678 u100 100) u107 107),Z1184,Z1184⟩,⟨Z2507,(R Z6576 u99 99),Z2507,Z2507⟩,Z3858⟩,⟨⟨(R u65 Z431 65),Z5348,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1448 30),(R Z5808 u107 107),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2878,(R Z7128 u28 28),Z2878,Z2878⟩,Z4796⟩,⟨⟨(R Z594 u80 80),(R Z5475 u107 107),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R Z1788 u39 39),Z6046,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u126 Z3204 126),(R Z7775 u119 119),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4903⟩,⟨⟨Z883,(R Z5580 u93 93),Z883,Z883⟩,⟨Z2242,(R (R Z6324 u80 80) u99 99),Z2242,Z2242⟩,Z3564,Z5015⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5268 u86 86) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1293 30),(R Z5699 u100 100),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6672 u101 101) u119 119),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3973⟩,⟨⟨Z478,(R Z5382 u107 107),Z478,Z478⟩,⟨Z1554,Z5836,Z1554,Z1554⟩,⟨(R u121 Z2951 121),(R (R Z7254 u28 28) u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4822 u93 93)⟩,⟨⟨Z652,Z5503,Z652,Z652⟩,⟨Z1931,Z6126,Z1931,Z1931⟩,Z3335,(R Z4943 u107 107)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5602,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2258,(R Z6390 u111 111),Z2258,Z2258⟩,Z3663,Z5055⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5307 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1372,(R Z5760 u107 107),Z1372,Z1372⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6849 u99 99),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4427⟩,⟨⟨Z497,(R Z5425 u93 93),Z497,Z497⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5871,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7452 u28 28) u80 80) u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4844 u100 100)⟩,⟨⟨(R u7 Z714 7),(R (R Z5521 u93 93) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u57 Z2086 57),Z6188,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3385,Z4964⟩,⟨⟨(R u84 Z1013 84),Z5629,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2295,Z6452,Z2295,Z2295⟩,Z3754,(R Z5207 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5231 u86 86) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R Z5665 u100 100),Z1088,Z1088⟩,⟨Z2408,(R Z6536 u28 28),Z2408,Z2408⟩,Z3823⟩,⟨⟨Z387,(R Z5333 u93 93),Z387,Z387⟩,⟨(R u84 Z1428 84),(R Z5793 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2812 126),(R Z6972 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4778 u86 86)⟩,⟨⟨Z559,(R Z5450 u100 100),Z559,Z559⟩,⟨Z1746,Z5996,Z1746,Z1746⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7737 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4875 u107 107)⟩,⟨⟨(R u1 Z817 1),(R (R Z5556 u93 93) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2185,(R Z6292 u119 119),Z2185,Z2185⟩,Z3489,(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5248 u86 86) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1205 u20 20),(R Z5683 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2516 57),(R Z6602 u99 99),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3862⟩,⟨⟨Z453,(R Z5355 u100 100),Z453,Z453⟩,⟨Z1461,(R Z5814 u107 107),Z1461,Z1461⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R Z7134 u28 28) u111 111),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,(R Z4801 u100 100)⟩,⟨⟨Z599,(R Z5480 u107 107),Z599,Z599⟩,⟨Z1827,(R Z6074 u99 99),Z1827,Z1827⟩,⟨Z3211,(R Z7793 u119 119),Z3211,Z3211⟩,(R Z4924 u86 86)⟩,⟨⟨Z899,(R Z5586 u93 93),Z899,Z899⟩,⟨Z2246,(R (R Z6348 u80 80) u119 119),Z2246,Z2246⟩,Z3610,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5275 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1322,(R Z5704 u100 100),Z1322,Z1322⟩,⟨(R u116 Z2589 116),Z6713,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4235 u86 86)⟩,⟨⟨Z483,(R Z5389 u107 107),Z483,Z483⟩,⟨Z1577,Z5846,Z1577,Z1577⟩,⟨(R u121 Z2955 121),(R Z7287 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4826 u100 100)⟩,⟨⟨Z663,(R (R Z5509 u93 93) u100 100),Z663,Z663⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6134,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3351,Z4949⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5611,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2262,Z6406,Z2262,Z2262⟩,Z3707,(R Z5195 u86 86)⟩⟩,⟨⟨⟨Z268,(R Z5312 u86 86),Z268,Z268⟩,⟨Z1379,Z5771,Z1379,Z1379⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6885,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4738⟩,⟨⟨Z514,(R Z5431 u100 100),Z514,Z514⟩,⟨(R u1 Z1666 1),Z5958,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3020 57),(R Z7527 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4849⟩,⟨⟨(R u7 Z722 7),(R (R Z5525 u93 93) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z2099 57),Z6200,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3413,(R Z4969 u93 93)⟩,⟨⟨(R u84 Z1017 84),Z5637,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2342 u101 101) u111 111),(R Z6472 u101 101),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3762,(R Z5212 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5235 u86 86) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),(R Z5670 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2427 u39 39),(R (R Z6548 u28 28) u101 101),(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3828⟩,⟨⟨(R u65 Z415 65),(R Z5337 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1433,(R Z5797 u107 107),Z1433,Z1433⟩,⟨Z2827,Z7005,Z2827,Z2827⟩,(R Z4783 u86 86)⟩,⟨⟨Z575,Z5460,Z575,Z575⟩,⟨Z1758,(R Z6008 u101 101),Z1758,Z1758⟩,⟨(R u116 Z3105 116),(R (R Z7745 u28 28) u111 111),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4888⟩,⟨⟨(R u65 Z843 65),(R Z5565 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2194,(R Z6300 u80 80),Z2194,Z2194⟩,Z3501,(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5252 u86 86) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1248 57),(R Z5687 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2541 121),(R Z6628 u119 119),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3868⟩,⟨⟨Z461,Z5363,Z461,Z461⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5818,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u116 (R u104 Z2923 104) 116),(R (R Z7192 u28 28) u80 80),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,Z4809⟩,⟨⟨Z623,Z5493,Z623,Z623⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6100 u119 119),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R (R Z3234 u61 61) u64 64),(R Z4931 u86 86)⟩,⟨⟨Z910,(R Z5591 u100 100),Z910,Z910⟩,⟨Z2250,(R Z6362 u28 28),Z2250,Z2250⟩,Z3641,(R Z5027 u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z5283 u86 86) u107 107),Z141,Z141⟩,⟨(R Z1339 u94 94),Z5715,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2611,(R Z6808 u28 28),Z2611,Z2611⟩,Z4353⟩,⟨⟨Z487,Z5402,Z487,Z487⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),Z5852,(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨(R u121 Z2959 121),(R (R Z7359 u28 28) u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4833⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5513 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u104 Z1966 104),(R Z6168 u119 119),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3357,Z4953⟩,⟨⟨(R u84 Z1004 84),Z5616,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2281,Z6414,Z2281,Z2281⟩,Z3713,(R (R Z5199 u86 86) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),(R Z5318 u107 107),(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨Z1389,Z5777,Z1389,Z1389⟩,⟨Z2719,Z6889,Z2719,Z2719⟩,Z4745⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5437,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R (R Z1706 u99 99) u101 101),Z5968,(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨(R u57 Z3030 57),(R (R Z7590 u28 28) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4861⟩,⟨⟨Z772,(R (R Z5529 u93 93) u100 100),Z772,Z772⟩,⟨(R u121 Z2126 121),(R Z6224 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3425,(R Z4974 u93 93)⟩,⟨⟨Z1047,Z5646,Z1047,Z1047⟩,⟨(R u126 Z2380 126),(R Z6496 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3778,(R Z5217 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5240 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R (R Z5674 u100 100) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6560 u28 28) u111 111),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3835⟩,⟨⟨(R u65 Z424 65),(R Z5343 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1437 84),(R Z5804 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2836,(R (R Z7072 u28 28) u80 80),Z2836,Z2836⟩,Z4789⟩,⟨⟨Z582,Z5470,Z582,Z582⟩,⟨(R Z1762 u100 100),(R Z6020 u111 111),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7763 u28 28) u111 111),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4894⟩,⟨⟨Z859,(R Z5576 u93 93),Z859,Z859⟩,⟨Z2210,(R (R Z6310 u28 28) u80 80),Z2210,Z2210⟩,Z3521,Z5009⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5256 u86 86) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1271 121),(R Z5692 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2550 121),(R (R Z6644 u99 99) u111 111),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3882⟩,⟨⟨Z472,Z5377,Z472,Z472⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5828,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2946 57),(R Z7248 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4814 u93 93) u100 100)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5497,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1894 u39 39),Z6114,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3318,(R Z4936 u86 86)⟩,⟨⟨(R Z942 u20 20),(R Z5595 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2254,Z6370,Z2254,Z2254⟩,Z3647,Z5045⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5299 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1358,(R Z5754 u107 107),Z1358,Z1358⟩,⟨(R Z2634 u52 52),(R Z6844 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4407 u93 93)⟩,⟨⟨Z491,(R (R Z5419 u93 93) u100 100),Z491,Z491⟩,⟨(R u30 Z1608 30),Z5864,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2963 121),(R (R Z7444 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4839 u100 100)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5517 u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6178,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3376,Z4960⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5621 u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z6438 u111 111),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3729,(R Z5203 u86 86)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5324,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1393,Z5782,Z1393,Z1393⟩,⟨(R (R Z2744 u54 54) u61 61),Z6893,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4768 u86 86)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z5441,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1715,Z5978,Z1715,Z1715⟩,⟨(R u57 Z3034 57),(R (R Z7596 u28 28) u119 119),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4866⟩,⟨⟨Z777,(R (R Z5542 u93 93) u107 107),Z777,Z777⟩,⟨(R (R Z2157 u46 46) u58 58),Z6244,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3443,(R Z4978 u93 93)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u86 86) u87 87) u93 93),(R (R Z5654 u100 100) u107 107),(R (R (R (R Z1073 u69 69) u86 86) u87 87) u93 93),(R (R (R (R Z1073 u69 69) u86 86) u87 87) u93 93)⟩,⟨(R u126 Z2388 126),(R Z6506 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3786,(R (R (R Z5223 u86 86) u93 93) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5228 u86 86) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,(R Z5661 u100 100),Z1079,Z1079⟩,⟨Z2402,(R Z6524 u111 111),Z2402,Z2402⟩,Z3806⟩,⟨⟨(R u7 Z339 7),(R Z5330 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1425 84),(R Z5790 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2803 126),(R Z6922 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4775 u86 86) u107 107)⟩,⟨⟨Z553,(R Z5447 u100 100),Z553,Z553⟩,⟨Z1729,(R Z5990 u28 28),Z1729,Z1729⟩,⟨(R u121 Z3057 121),Z7656,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4872 u107 107)⟩,⟨⟨Z784,(R (R Z5553 u93 93) u107 107),Z784,Z784⟩,⟨Z2177,(R Z6268 u99 99),Z2177,Z2177⟩,Z3470,(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5245 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1196,(R (R Z5679 u100 100) u107 107),Z1196,Z1196⟩,⟨(R u57 Z2509 57),(R Z6580 u101 101),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3859⟩,⟨⟨Z440,(R Z5352 u100 100),Z440,Z440⟩,⟨(R u30 Z1449 30),(R Z5809 u107 107),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z7129 u28 28),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,Z4798⟩,⟨⟨(R Z595 u80 80),(R Z5476 u107 107),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1791 u39 39),(R Z6062 u28 28),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u126 Z3205 126),(R Z7778 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4921 u86 86)⟩,⟨⟨(R Z885 u20 20),(R Z5581 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2243,(R (R Z6328 u80 80) u101 101),Z2243,Z2243⟩,Z3572,Z5016⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5270 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1305 30),(R Z5700 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6690 u111 111),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4191 u86 86)⟩,⟨⟨Z479,(R Z5383 u107 107),Z479,Z479⟩,⟨Z1557,Z5837,Z1557,Z1557⟩,⟨(R u121 Z2952 121),(R (R Z7256 u28 28) u119 119),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4823 u93 93)⟩,⟨⟨Z653,Z5504,Z653,Z653⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6128,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3337,Z4945⟩,⟨⟨(R u84 Z997 84),Z5605,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2259,(R Z6398 u119 119),Z2259,Z2259⟩,Z3666,Z5056⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5308 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1373,Z5765,Z1373,Z1373⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6852,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4437⟩,⟨⟨Z499,(R Z5426 u93 93),Z499,Z499⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5872,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7457 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4846 u100 100)⟩,⟨⟨(R u7 Z716 7),(R (R Z5522 u93 93) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u57 Z2089 57),Z6190,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3386,Z4965⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z5631,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2310,(R Z6456 u28 28),Z2310,Z2310⟩,Z3756,(R (R Z5208 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5232 u86 86) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1132 7),(R Z5667 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2413,(R Z6538 u28 28),Z2413,Z2413⟩,Z3824⟩,⟨⟨(R u1 Z389 1),(R Z5334 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1430,(R Z5794 u107 107),Z1430,Z1430⟩,⟨(R u126 Z2815 126),(R Z6992 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4780 u86 86)⟩,⟨⟨Z564,(R Z5451 u100 100),Z564,Z564⟩,⟨Z1755,Z5998,Z1755,Z1755⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7740 u28 28) u119 119),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4876⟩,⟨⟨(R u1 Z823 1),(R (R Z5558 u93 93) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2186,(R Z6294 u80 80),Z2186,Z2186⟩,Z3491,(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1226 84),(R Z5684 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2518 57),Z6614,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3863⟩,⟨⟨Z455,(R Z5356 u100 100),Z455,Z455⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5815 u107 107),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z7141,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,(R Z4804 u107 107)⟩,⟨⟨Z609,Z5484,Z609,Z609⟩,⟨Z1833,(R Z6080 u101 101),Z1833,Z1833⟩,⟨Z3231,(R Z7799 u99 99),Z3231,Z3231⟩,(R (R Z4925 u86 86) u100 100)⟩,⟨⟨(R u84 Z904 84),(R Z5587 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2247,Z6350,Z2247,Z2247⟩,Z3613,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5279 u86 86) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1336 u94 94),(R Z5705 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u116 Z2598 116),(R Z6738 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4253⟩,⟨⟨Z484,Z5390,Z484,Z484⟩,⟨Z1586,Z5849,Z1586,Z1586⟩,⟨(R u121 Z2956 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4828⟩,⟨⟨Z683,(R Z5510 u93 93),Z683,Z683⟩,⟨(R u104 Z1961 104),Z6136,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3352,Z4950⟩,⟨⟨(R u84 Z1001 84),Z5612,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2264,Z6408,Z2264,Z2264⟩,Z3708,(R (R Z5196 u86 86) u100 100)⟩⟩,⟨⟨⟨Z269,(R Z5313 u93 93),Z269,Z269⟩,⟨Z1384,Z5772,Z1384,Z1384⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6886 u80 80),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4739 u100 100)⟩,⟨⟨Z515,Z5433,Z515,Z515⟩,⟨(R u1 Z1672 1),Z5960,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3021 57),Z7535,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4850 u107 107)⟩,⟨⟨(R u7 Z723 7),(R (R Z5526 u93 93) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u121 Z2115 121),(R Z6208 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3415,(R (R Z4970 u93 93) u107 107)⟩,⟨⟨Z1032,Z5638,Z1032,Z1032⟩,⟨(R (R Z2345 u101 101) u111 111),(R Z6484 u111 111),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,Z3763,(R (R Z5213 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5236 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),(R Z5671 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2454,(R Z6554 u28 28),Z2454,Z2454⟩,Z3829⟩,⟨⟨(R u65 Z418 65),(R Z5338 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1434 84),(R Z5799 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2829,(R Z7031 u111 111),Z2829,Z2829⟩,(R Z4785 u93 93)⟩,⟨⟨Z576,(R Z5464 u107 107),Z576,Z576⟩,⟨(R Z1759 u100 100),Z6014,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z3117 116),(R (R Z7750 u28 28) u99 99),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4889⟩,⟨⟨(R u65 Z849 65),(R Z5572 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2196,(R Z6304 u80 80),Z2196,Z2196⟩,Z3503,(R Z5001 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5253 u86 86) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1254 57),(R Z5689 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2542 121),(R (R Z6632 u99 99) u101 101),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3875⟩,⟨⟨Z462,(R Z5373 u107 107),Z462,Z462⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5820,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2939 57),Z7203,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4810⟩,⟨⟨Z625,Z5494,Z625,Z625⟩,⟨Z1879,Z6102,Z1879,Z1879⟩,(R (R (R Z3258 u111 111) u119 119) u128 128),(R Z4932 u86 86)⟩,⟨⟨(R Z915 u86 86),(R Z5592 u100 100),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2251,(R Z6364 u28 28),Z2251,Z2251⟩,Z3642,(R Z5028 u107 107)⟩⟩,⟨⟨⟨Z159,(R (R Z5284 u86 86) u107 107),Z159,Z159⟩,⟨(R Z1340 u94 94),(R Z5723 u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2613,(R Z6839 u28 28),Z2613,Z2613⟩,Z4355⟩,⟨⟨Z488,Z5407,Z488,Z488⟩,⟨(R (R Z1604 u79 79) u87 87),Z5854,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u121 Z2960 121),(R Z7392 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4834⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5514 u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1969,Z6172,Z1969,Z1969⟩,Z3372,(R Z4954 u100 100)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5618 u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2284,Z6416,Z2284,Z2284⟩,Z3716,(R Z5200 u86 86)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5321,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1390,Z5778,Z1390,Z1390⟩,⟨Z2731,Z6890,Z2731,Z2731⟩,Z4746⟩,⟨⟨(R (R (R Z541 u67 67) u79 79) u107 107),Z5438,(R (R (R Z541 u67 67) u79 79) u107 107),(R (R (R Z541 u67 67) u79 79) u107 107)⟩,⟨Z1712,(R Z5970 u80 80),Z1712,Z1712⟩,⟨(R u57 Z3031 57),(R (R Z7591 u28 28) u101 101),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4862⟩,⟨⟨Z773,(R (R Z5530 u93 93) u100 100),Z773,Z773⟩,⟨(R u121 Z2128 121),(R Z6232 u119 119),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3427,(R Z4975 u93 93)⟩,⟨⟨Z1049,Z5649,Z1049,Z1049⟩,⟨(R u126 Z2382 126),Z6498,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3780,(R Z5218 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5241 u86 86),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1148 7),(R (R Z5675 u100 100) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z6566 u28 28) u119 119),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3839⟩,⟨⟨(R u65 Z427 65),Z5344,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1438 84),(R Z5805 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2838,(R Z7085 u28 28),Z2838,Z2838⟩,(R Z4790 u107 107)⟩,⟨⟨Z587,Z5471,Z587,Z587⟩,⟨(R Z1764 u100 100),(R Z6026 u119 119),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7765 u28 28) u119 119),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4895⟩,⟨⟨Z864,(R Z5577 u93 93),Z864,Z864⟩,⟨Z2212,(R (R Z6312 u28 28) u80 80),Z2212,Z2212⟩,Z3545,Z5010⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5257 u86 86) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1276 121),(R Z5696 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2551 121),(R (R Z6652 u99 99) u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3883⟩,⟨⟨Z473,Z5379,Z473,Z473⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5829,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2947 57),(R Z7249 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4816 u93 93)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5498,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R Z1895 u39 39),Z6116,(R Z1895 u39 39),(R Z1895 u39 39)⟩,Z3319,(R Z4938 u93 93)⟩,⟨⟨Z943,(R Z5596 u100 100),Z943,Z943⟩,⟨Z2255,(R Z6374 u99 99),Z2255,Z2255⟩,Z3649,Z5048⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5301 u86 86),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R Z1363 u28 28),(R Z5755 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2637 u52 52),(R (R Z6845 u28 28) u111 111),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4421 u100 100)⟩,⟨⟨Z492,(R Z5421 u93 93),Z492,Z492⟩,⟨Z1614,Z5866,Z1614,Z1614⟩,⟨(R u121 Z2964 121),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4840 u100 100) u107 107)⟩,⟨⟨(R u7 Z707 7),(R Z5518 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z2070 104),Z6180,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3380,Z4961⟩,⟨⟨(R u84 Z1010 84),(R Z5622 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6440 u111 111),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3735,(R Z5204 u86 86)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z5326,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1421,Z5784,Z1421,Z1421⟩,⟨(R (R Z2766 u101 101) u119 119),(R Z6894 u99 99),(R (R Z2766 u101 101) u119 119),(R (R Z2766 u101 101) u119 119)⟩,(R (R Z4770 u86 86) u93 93)⟩,⟨⟨Z546,(R Z5443 u100 100),Z546,Z546⟩,⟨Z1723,Z5980,Z1723,Z1723⟩,⟨(R u121 Z3045 121),Z7601,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4867⟩,⟨⟨Z778,(R Z5544 u93 93),Z778,Z778⟩,⟨(R (R Z2159 u46 46) u58 58),Z6248,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3445,(R Z4979 u100 100)⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u93 93),(R Z5655 u100 100),(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,⟨(R u126 Z2390 126),(R Z6508 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3789,(R (R Z5224 u86 86) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19536 ok19536)
