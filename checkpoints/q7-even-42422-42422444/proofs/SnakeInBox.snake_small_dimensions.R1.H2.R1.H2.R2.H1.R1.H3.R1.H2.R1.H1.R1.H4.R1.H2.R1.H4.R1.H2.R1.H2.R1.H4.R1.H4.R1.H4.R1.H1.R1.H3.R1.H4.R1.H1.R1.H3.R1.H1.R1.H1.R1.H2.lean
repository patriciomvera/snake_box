import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29381 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953475354635) (lf 57349) (lf 57349)) (node (lf 6778298403) (lf 1103489671851704356) (lf 6778298403) (lf 6778298403)) (node (lf 57729259987013) (lf 8560262117887677497380) (lf 57729259987013) (lf 57729259987013)) (lf 130307900137643)) (node (node (lf 352267) (lf 126454307012636) (lf 352267) (lf 352267)) (node (lf 8633913991695749628042) (lf 1103503968992739416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 8560199085085080240196) (lf 5436465227) (lf 5436465227)) (lf 1859763)) (node (node (lf 46732801187861) (lf 13691781196) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 8560199052099731406856) (lf 12282388643) (lf 12282388643)) (lf 65426915254343) (lf 3178785)) (node (node (lf 18143888236565) (lf 1103509461182251016) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 891794094777892884) (lf 12953575583) (lf 12953575583)) (lf 778329) (lf 3424597))) (node (node (node (lf 1597573) (lf 116553870278663) (lf 1597573) (lf 1597573)) (node (lf 6912663591) (lf 1103512761730449446) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874249) (lf 999890383050047526) (lf 57729796874249) (lf 57729796874249)) (lf 1080994218401956012)) (node (node (lf 774704907278172292) (lf 11543543852) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739076749) (lf 7305586267904576503816) (lf 130303739076749) (lf 130303739076749)) (lf 16040714443) (lf 15973728446)) (node (node (lf 117110136348821) (lf 15435874376) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566636692) (lf 7305577262904345001996) (lf 134152566636692) (lf 134152566636692)) (lf 972895731106496662) (lf 3457325)) (node (node (lf 990879889489084556) (lf 1103509461450686476) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730115) (lf 7969714100451206758426) (lf 5033730115) (lf 5033730115)) (lf 15504007331) (lf 3318163))) (node (node (node (lf 1409392645) (lf 14362435670) (lf 1409392645) (lf 1409392645)) (node (lf 3825524745) (lf 134703730999352) (lf 3825524745) (lf 3825524745)) (node (lf 8634058123378647646346) (lf 8560181056392919564330) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16175194319)) (node (node (lf 1695879) (lf 12080414772) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 6272640657369000624136) (lf 7449600047) (lf 7449600047)) (lf 6107603027) (lf 3195149)) (node (node (lf 10805764245) (lf 16107864148) (lf 10805764245) (lf 10805764245)) (node (lf 100617260679318) (lf 7010483400919983849484) (lf 100617260679318) (lf 100617260679318)) (lf 1558295504352788506) (lf 3506491)) (node (node (lf 12819112095) (lf 1103512760522489876) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 738678303577374752) (lf 55531042054213) (lf 55531042054213)) (lf 108203214755541699262988326) (lf 3285391))) (node (node (node (lf 1105927) (lf 1966215) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1103512763743715396) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 972885277557686328) (lf 121509793849485) (lf 121509793849485)) (lf 132507057856689)) (node (node (lf 1543675923) (lf 16107618358) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 8781442887394336833544) (lf 132504104607917) (lf 132504104607917)) (lf 1531270608053633044) (lf 3326229)) (node (node (lf 1269787) (lf 1103463281693196296) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 936825693676175372) (lf 104466155389082) (lf 104466155389082)) (lf 14832803997) (lf 3260743)) (node (node (lf 1335331) (lf 134700509626394) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 8191120070829955956772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 57731273498697) (lf 1138695)))) (node (node (node (node (lf 155655) (lf 12214919222) (lf 155655) (lf 155655)) (node (lf 3557072901) (lf 1103500666968145956) (lf 3557072901) (lf 3557072901)) (node (lf 44535120453641) (lf 765703199876530214) (lf 44535120453641) (lf 44535120453641)) (lf 129207851638955)) (node (node (lf 1400971) (lf 7822230229749414133804) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 1103512766159634536) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 8781695121958818873412) (lf 5302214727) (lf 5302214727)) (lf 2007221)) (node (node (lf 10182981059645553156100) (lf 126456722931812) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 6863008549520194945170) (lf 8560289124092278980616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 65426780905495) (lf 3227943)) (node (node (lf 1279039888305635348) (lf 1103469879031496716) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325087) (lf 7231862349700968775702) (lf 12819325087) (lf 12819325087)) (lf 729169) (lf 3359063))) (node (node (node (lf 1204363) (lf 16106717195) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 1103496269324222506) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 7969876236634862157862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1648378493627318350)) (node (node (lf 7527046286980775231620) (lf 100067638165556) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 6493947543058389352456) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1712209) (lf 3227907)) (node (node (lf 10256632915856606773254) (lf 117661435084876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638441930775) (lf 8191020978444014092300) (lf 34638441930775) (lf 34638441930775)) (lf 5973401685) (lf 3375413)) (node (node (lf 2214846491) (lf 1103472078591655956) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 747682204297248794) (lf 13624713411) (lf 13624713411)) (lf 57731139018789) (lf 3391845))) (node (node (node (lf 4630683653) (lf 128649974808587) (lf 4630683653) (lf 4630683653)) (node (lf 3288637449) (lf 134705744511032) (lf 3288637449) (lf 3288637449)) (node (lf 44535388921869) (lf 909823886718599216) (lf 44535388921869) (lf 44535388921869)) (lf 131407411994799)) (node (node (lf 927837191354269830) (lf 7527109351664846848054) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 16040468655) (lf 7969741112153366380552) (lf 16040468655) (lf 16040468655)) (lf 14295916739) (lf 3326221)) (node (node (lf 14563942551) (lf 16107880534) (lf 14563942551) (lf 14563942551)) (node (lf 171527639580724) (lf 738667308461096972) (lf 171527639580724) (lf 171527639580724)) (lf 122610245066907) (lf 3309887)) (node (node (lf 14966579355) (lf 1103473178237517846) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115943860034904068) (lf 855771894291824672) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 131407277777063) (lf 3359091))) (node (node (node (lf 581639) (lf 774704904525938716) (lf 581639) (lf 581639)) (node (lf 90068884532267570048622602) (lf 1103503967784779846) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 1044943972181000248) (lf 114912724033677) (lf 114912724033677)) (lf 1085498367919587504)) (node (node (lf 10134659219) (lf 12482838586) (lf 10134659219) (lf 10134659219)) (node (lf 131954281685166) (lf 936823494652919816) (lf 131954281685166) (lf 131954281685166)) (lf 121510599237829) (lf 3277079)) (node (node (lf 102815008792731) (lf 1103472077786349576) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 8560199054298754662412) (lf 34638576148527) (lf 34638576148527)) (lf 6376087639) (lf 3195211)) (node (node (lf 6644129827) (lf 1103472079396962336) (lf 6644129827) (lf 6644129827)) (node (lf 98531217821735768159698950) (lf 8560081973902582349860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16108036326) (lf 10470121500)))) (node (node (node (node (lf 286739) (lf 131953878720570) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 1103478676869480486) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 8560081975002093977638) (lf 48933703852101) (lf 48933703852101)) (lf 1062978719843958954)) (node (node (lf 80999653353768227677749252) (lf 105564659810348) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510409228) (lf 6051162634893771505672) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 8560262136579375169606) (lf 7449731143) (lf 7449731143)) (lf 2007277)) (node (node (lf 117110136283283) (lf 1966272) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387139475112869908) (lf 5903624713299868942348) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 119311441748167) (lf 3522857)) (node (node (lf 88521223397517) (lf 1103478675124649996) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 7453250300183650320406) (lf 106115691323553) (lf 106115691323553)) (lf 1859683) (lf 3342681))) (node (node (node (lf 1597587) (lf 1053954470104891403) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1103489672657010736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 8560226090190170095654) (lf 129206509478091) (lf 129206509478091)) (lf 13503516619794991923246)) (node (node (lf 385055) (lf 12886376500) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 8559982879317617229832) (lf 3288719399) (lf 3288719399)) (lf 132505178595533) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 126457528238156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104730989123407855638) (lf 6125012663782550487052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1549287205854937160) (lf 3522869)) (node (node (lf 2080595991) (lf 1103486372243030036) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 972862187813404698) (lf 14161600707) (lf 14161600707)) (lf 1603338648727093284) (lf 3539301))) (node (node (node (lf 11074084997) (lf 1138788) (lf 11074084997) (lf 11074084997)) (node (lf 7046733833) (lf 1103500668712976446) (lf 7046733833) (lf 7046733833)) (node (lf 1495237412451287052) (lf 1071953475719856176) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16040911023)) (node (node (lf 5435957261) (lf 12214403126) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 765686707202113544) (lf 12819226791) (lf 12819226791)) (lf 14430134419) (lf 3260687)) (node (node (lf 14563844233) (lf 16107913306) (lf 14563844233) (lf 14563844233)) (node (lf 1414164371814629402) (lf 7453232280287582666764) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 999920078253867162) (lf 3178821)) (node (node (lf 1318945) (lf 1103489670912180246) (lf 1318945) (lf 1318945)) (node (lf 954875284410613892) (lf 747687701855387684) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407143297191) (lf 3539315))) (node (node (node (lf 1630343) (lf 102265050841116) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 1103500669518282826) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 972891874627551288) (lf 130305886822541) (lf 130305886822541)) (lf 974931)) (node (node (lf 10403111059) (lf 8634058113476532584506) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 7969849198544423469064) (lf 3557187619) (lf 3557187619)) (lf 9003002018649834406036) (lf 3195163)) (node (node (lf 120409073901723) (lf 134699301666824) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405495) (lf 7010456383720266088468) (lf 106115691405495) (lf 106115691405495)) (lf 14967070935) (lf 3440973)) (node (node (lf 15235063971) (lf 1103500666699710496) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 936838887815708708) (lf 127008023109831) (lf 127008023109831)) (lf 16108036326) (lf 94564711235595)))) (node (node (node (node (lf 1106053) (lf 128655746490474) (lf 1106053) (lf 1106053)) (node (lf 98967120789636) (lf 1103490771497566246) (lf 98967120789636) (lf 98967120789636)) (node (lf 48933166948361) (lf 891803990382542886) (lf 48933166948361) (lf 48933166948361)) (lf 15906726061)) (node (node (lf 95118293049477) (lf 954857685714108460) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 5903624711100845686792) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 8560289163674697580624) (lf 14966989007) (lf 14966989007)) (lf 16040845503)) (node (node (lf 12147925125) (lf 1035945568885194824) (lf 12147925125) (lf 12147925125)) (node (lf 99517816152213) (lf 6493920523659648335884) (lf 99517816152213) (lf 99517816152213)) (lf 122609976631495) (lf 3260715)) (node (node (lf 121506840682637) (lf 1103492968776024076) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115624206496) (lf 7969849206241004863510) (lf 106115624206496) (lf 106115624206496)) (lf 6913024035) (lf 3473755))) (node (node (node (lf 872488965) (lf 14227767307) (lf 872488965) (lf 872488965)) (node (lf 7046750245) (lf 1103509463866605616) (lf 7046750245) (lf 7046750245)) (node (lf 129207314768067) (lf 8560081977201117233194) (lf 129207314768067) (lf 129207314768067)) (lf 132507192090799)) (node (node (lf 1433739) (lf 954862083760619572) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 738665109437841416) (lf 4228243499) (lf 4228243499)) (lf 16107839694) (lf 3227913)) (node (node (lf 12282224791) (lf 119860995244116) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 7305604284502109274124) (lf 105015642841239) (lf 105015642841239)) (lf 52232909840411) (lf 3178809)) (node (node (lf 6375596055) (lf 1103496267847827476) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 7674755346455666966554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029942616103) (lf 3457387))) (node (node (node (lf 13221601413) (lf 15704580202) (lf 13221601413) (lf 13221601413)) (node (lf 7046897673) (lf 1103496271069052996) (lf 7046897673) (lf 7046897673)) (node (lf 130306155323595) (lf 972881979022753848) (lf 130306155323595) (lf 130306155323595)) (lf 132507192074449)) (node (node (lf 3288604689) (lf 119858981978166) (lf 3288604689) (lf 3288604689)) (node (lf 1369121227842879504) (lf 792708304966385672) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1744981) (lf 3178773)) (node (node (lf 118757994446996) (lf 128658296356966) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015911211163) (lf 8560081960708442816524) (lf 105015911211163) (lf 105015911211163)) (lf 14832853205) (lf 3342661)) (node (node (lf 106113677910173) (lf 1103503964563554326) (lf 106113677910173) (lf 106113677910173)) (node (lf 116561924366468) (lf 765702100364902436) (lf 116561924366468) (lf 116561924366468)) (lf 1044962122311188646) (lf 3219847))) (node (node (node (lf 9195012228) (lf 116558702215196) (lf 9195012228) (lf 9195012228)) (node (lf 6862972516324592599178) (lf 1103500669920936016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 7674737355146901635140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007267)) (node (node (lf 14161240211) (lf 128655343566906) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 8560172030501967134728) (lf 12550840499) (lf 12550840499)) (lf 1761367) (lf 3375389)) (node (node (lf 8043618172539944263818) (lf 1103492968507588616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691372719) (lf 747678905762365460) (lf 106115691372719) (lf 106115691372719)) (lf 14967038159) (lf 3211601)) (node (node (lf 12013887651) (lf 1103475378200330276) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575865442438) (lf 7674755351953225105444) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 58830516477995) (lf 11543863340))))) (node (node (node (node (node (lf 90117) (lf 12080701492) (lf 90117) (lf 90117)) (node (lf 29140078338083) (lf 1103490771363348516) (lf 29140078338083) (lf 29140078338083)) (node (lf 40136939708425) (lf 8781623046772594769956) (lf 40136939708425) (lf 40136939708425)) (lf 131407411962059)) (node (node (lf 614411) (lf 128653330300956) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1103509466550960216) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 7969930296323065118788) (lf 5436465223) (lf 5436465223)) (lf 1728691)) (node (node (lf 10182836931262867980292) (lf 14228652116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 7969930263337716285448) (lf 12282388627) (lf 12282388627)) (lf 48934106488855) (lf 3211553)) (node (node (lf 18143888236557) (lf 1103512759717183496) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 936830091722686484) (lf 105015911309471) (lf 105015911309471)) (lf 6376071201) (lf 3473749))) (node (node (node (lf 1204359) (lf 117656804573256) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 134701583368234) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 1044926379994841126) (lf 57730333745161) (lf 57730333745161)) (lf 1957999)) (node (node (lf 918820095354028164) (lf 126455380754476) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 792728653582860428) (lf 7969669054559328321544) (lf 792728653582860428) (lf 792728653582860428)) (lf 14966972615) (lf 15973728446)) (node (node (lf 117110136283269) (lf 15704342600) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 7453151215494289850380) (lf 1499191) (lf 1499191)) (lf 999917878962077846) (lf 3506477)) (node (node (lf 990878240020267148) (lf 1103512759985618956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644342851) (lf 6272631660065350516762) (lf 6644342851) (lf 6644342851)) (lf 15772442819) (lf 3408225))) (node (node (node (lf 2483134469) (lf 14630838362) (lf 2483134469) (lf 2483134469)) (node (lf 7046897703) (lf 134704133701688) (lf 7046897703) (lf 7046897703)) (node (lf 8634058124478159274122) (lf 8560199070791429079082) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194287)) (node (node (lf 1433759) (lf 126455917625396) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 6494001586253917896712) (lf 11879702699) (lf 11879702699)) (lf 6107619411) (lf 3244301)) (node (node (lf 10134659209) (lf 119861129461846) (lf 10134659209) (lf 10134659209)) (node (lf 104465886920854) (lf 6125057699778824273932) (lf 104465886920854) (lf 104465886920854)) (lf 122610379350219) (lf 3522875)) (node (node (lf 14966595743) (lf 1103466581167652886) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 8560027928508030550048) (lf 55531042086981) (lf 55531042086981)) (lf 128108608643271) (lf 3309935))) (node (node (node (lf 73735) (lf 1966091) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 1103492972668338246) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 1044942872669356088) (lf 130305886871693) (lf 130305886871693)) (lf 132507057660081)) (node (node (lf 1812111379) (lf 105565599105082) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961004) (lf 882780298319167496) (lf 105564995961004) (lf 105564995961004)) (lf 1531272257522401300) (lf 3162391)) (node (node (lf 50031738724379) (lf 1103464381204840456) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 1044912086343680012) (lf 102816283967642) (lf 102816283967642)) (lf 14832738461) (lf 3293511)) (node (node (lf 2617548835) (lf 1103489671180615706) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 8560054952304818077732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7047274597) (lf 1105931)))) (node (node (node (node (lf 155659) (lf 12214255627) (lf 155659) (lf 155659)) (node (lf 6778429477) (lf 1103503965503078436) (lf 6778429477) (lf 6778429477)) (node (lf 57730333745223) (lf 792724797640802342) (lf 57730333745223) (lf 57730333745223)) (lf 1071986469458690250)) (node (node (lf 1663115) (lf 98967589650476) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 5460866824533992112136) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 8560199086184591867974) (lf 6375989323) (lf 6375989323)) (lf 7986798679)) (node (node (lf 10537312403) (lf 1572964) (lf 10537312403) (lf 10537312403)) (node (lf 1482805) (lf 8781695088973470040072) (lf 1482805) (lf 1482805)) (lf 103367511432038939215151174) (lf 3260711)) (node (node (lf 1279039888305635340) (lf 1103472078054785036) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819292335) (lf 8560027923010472411158) (lf 12819292335) (lf 12819292335)) (lf 5973352481) (lf 3424599))) (node (node (node (lf 1335435) (lf 1105992) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 1103500667370799146) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 7969885243834116915238) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503516619794991923246)) (node (node (lf 253969) (lf 102266661453876) (lf 253969) (lf 253969)) (node (lf 1062946280693858444) (lf 693629113164054536) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 5436448841) (lf 3260675)) (node (node (lf 10256777031044682629126) (lf 8486484170782192386124) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339772698647) (lf 8559955859918876213260) (lf 31339772698647) (lf 31339772698647)) (lf 48934106603593) (lf 3424565)) (node (node (lf 2214846487) (lf 1103473178103300116) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 7969759136447480545306) (lf 14161584323) (lf 14161584323)) (lf 1603338648727339076) (lf 3424613))) (node (node (node (lf 4630814725) (lf 16106946571) (lf 4630814725) (lf 4630814725)) (node (lf 7046832165) (lf 134706147213368) (lf 7046832165) (lf 7046832165)) (node (lf 42336231399437) (lf 936845484885475376) (lf 42336231399437) (lf 42336231399437)) (lf 16040943823)) (node (node (lf 1140957193) (lf 102266795671606) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 8560036922513145774088) (lf 11745452199) (lf 11745452199)) (lf 14295916691) (lf 3162383)) (node (node (lf 14563860617) (lf 14630551642) (lf 14563860617) (lf 14563860617)) (node (lf 1531963) (lf 7453223273088327909388) (lf 1531963) (lf 1531963)) (lf 122610245001371) (lf 3326271)) (node (node (lf 12819095703) (lf 1103478675795738646) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 1044923081459957792) (lf 117111747289283) (lf 117111747289283)) (lf 128108608413863) (lf 3391859))) (node (node (node (lf 1122439) (lf 810733701544968220) (lf 1122439) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 1103509465343000646) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301325) (lf 1071965570347876408) (lf 121510062301325) (lf 121510062301325)) (lf 1085498367919390896)) (node (node (lf 10403094675) (lf 112162668904506) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 972852292208754696) (lf 1466419) (lf 1466419)) (lf 119311307415701) (lf 3293463)) (node (node (lf 120407194837147) (lf 1103473177297993736) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148511) (lf 8781559983183671934988) (lf 34638576148511) (lf 34638576148511)) (lf 6376054815) (lf 3244363)) (node (node (lf 11208532131) (lf 134700912279584) (lf 11208532131) (lf 11208532131)) (node (lf 118211393151171) (lf 882795691481956388) (lf 118211393151171) (lf 118211393151171)) (lf 16108036326) (lf 810742494416699403)))) (node (node (node (node (lf 548883) (lf 12483354682) (lf 548883) (lf 548883)) (node (lf 810742502000967812) (lf 134701314932774) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874309) (lf 8781442903887011250214) (lf 57729796874309) (lf 57729796874309)) (lf 1071985919098699946)) (node (node (lf 81000833945388945089052676) (lf 12886310956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 630578718380752904) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 8560289158177139441734) (lf 7449862223) (lf 7449862223)) (lf 2007261)) (node (node (lf 10537312389) (lf 13690830920) (lf 10537312389) (lf 10537312389)) (node (lf 11363446580124630417428) (lf 6051198665889813790732) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 122610110881991) (lf 3162411)) (node (node (lf 86322065875085) (lf 134699570102284) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567408) (lf 8560081966206000955414) (lf 12953567408) (lf 12953567408)) (lf 6913040483) (lf 3359067))) (node (node (node (lf 1597603) (lf 131955086163979) (lf 1597603) (lf 1597603)) (node (lf 3288653861) (lf 1103490772168654896) (lf 3288653861) (lf 3288653861)) (node (lf 120410282221763) (lf 8560262118987189125158) (lf 120410282221763) (lf 120410282221763)) (lf 132507192090855)) (node (node (lf 647199) (lf 1035926877187407924) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 720650710928326664) (lf 4228259887) (lf 4228259887)) (lf 14027440332) (lf 3383707)) (node (node (lf 10671546515) (lf 128656551526476) (lf 10671546515) (lf 10671546515)) (node (lf 93696104703966975552176150) (lf 6272586616372495335436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14564384981) (lf 3359031)) (node (node (lf 4228112411) (lf 1103489670777962516) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 7969876230037792391194) (lf 15235342531) (lf 15235342531)) (lf 1892455) (lf 3359079))) (node (node (node (lf 13221568645) (lf 15435874315) (lf 13221568645) (lf 13221568645)) (node (lf 3825606665) (lf 1103509464806129726) (lf 3825606665) (lf 3825606665)) (node (lf 1495239061920055308) (lf 8560172052492199690288) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 8855513644349823500462)) (node (node (lf 2214731785) (lf 112162400469046) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 7453250292487068925960) (lf 16040452263) (lf 16040452263)) (lf 14698569923) (lf 3293455)) (node (node (lf 14563942537) (lf 15435874404) (lf 14563942537) (lf 14563942537)) (node (lf 1414162721943142426) (lf 7453250294686092181516) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 999920078253801626) (lf 3195205)) (node (node (lf 2214830097) (lf 1103490770423824406) (lf 2214830097) (lf 2214830097)) (node (lf 112163408068740) (lf 7231871364596804927524) (lf 112163408068740) (lf 112163408068740)) (lf 1071984270166999238) (lf 3252619))) (node (node (node (lf 1122313) (lf 12886179868) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 1103503968053215306) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132676) (lf 1044949469739221048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811059)) (node (node (lf 12013723795) (lf 119859250413626) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 7305793433487435923464) (lf 3557187603) (lf 3557187603)) (lf 9002984002601856041108) (lf 3244315)) (node (node (lf 120409073868947) (lf 1103486371437723656) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405487) (lf 720657307998093332) (lf 106115691405487) (lf 106115691405487)) (lf 122610245099679) (lf 3457357)) (node (node (lf 11476983971) (lf 1103503965234642976) (lf 11476983971) (lf 11476983971)) (node (lf 963883583311200390) (lf 1044925280483213348) (lf 963883583311200390) (lf 963883583311200390)) (lf 1966313) (lf 1053936877918584843)))) (node (node (node (node (lf 1138821) (lf 1572999) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 1103496269055787046) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259970569) (lf 909818389160460326) (lf 57729259970569) (lf 57729259970569)) (lf 16175177933)) (node (node (lf 112710479093893) (lf 116559775957036) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 666607515399782408) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 8560289168072744091736) (lf 16040730831) (lf 16040730831)) (lf 1949918)) (node (node (lf 14295408773) (lf 14362001480) (lf 14295408773) (lf 14295408773)) (node (lf 134152566751396) (lf 666609714423037964) (lf 134152566751396) (lf 134152566751396)) (lf 122609976533143) (lf 3309867)) (node (node (lf 121506572181645) (lf 1103496267310956556) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953452704) (lf 720660606532976666) (lf 12953452704) (lf 12953452704)) (lf 7181459491) (lf 3490139))) (node (node (node (lf 1409359877) (lf 14228217940) (lf 1409359877) (lf 1409359877)) (node (lf 3825606695) (lf 134702925594680) (lf 3825606695) (lf 3825606695)) (node (lf 8043708269824413548682) (lf 909820588183715882) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175194343)) (node (node (lf 1695883) (lf 116560312827956) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 7453223270889304653832) (lf 7449468971) (lf 7449468971)) (lf 16107839692) (lf 3260681)) (node (node (lf 14429708439) (lf 14227898452) (lf 14429708439) (lf 14429708439)) (node (lf 105015642742935) (lf 7453178237092054122508) (lf 105015642742935) (lf 105015642742935)) (lf 1558297154224275530) (lf 3359035)) (node (node (lf 6375858207) (lf 1103500665894404116) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 7969930273233320935450) (lf 1613893) (lf 1613893)) (lf 57731273252903) (lf 3506539))) (node (node (node (lf 11074183301) (lf 15704342539) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786848202788) (lf 1103500669115629636) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 114912724082829) (lf 891820483057057848) (lf 114912724082829) (lf 114912724082829)) (lf 132507192074417)) (node (node (lf 5436088337) (lf 12214632502) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 7453277314084833198088) (lf 106114751783085) (lf 106114751783085)) (lf 48933972254741) (lf 3195157)) (node (node (lf 118757323341960) (lf 16108011622) (lf 118757323341960) (lf 118757323341960)) (node (lf 102816351084699) (lf 855760899175546892) (lf 102816351084699) (lf 102816351084699)) (lf 14832853197) (lf 3162439)) (node (node (lf 12953329823) (lf 1103509462121775126) (lf 12953329823) (lf 12953329823)) (node (lf 47833655337027) (lf 7453250307880231714852) (lf 47833655337027) (lf 47833655337027)) (lf 1071984270166769830) (lf 3416479))) (node (node (node (lf 1138699) (lf 117658213859356) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 1103503968455868496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 7969885260326791331908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007251)) (node (node (lf 7748434236364146507923) (lf 16107651130) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 7674737322161552801800) (lf 12148170915) (lf 12148170915)) (lf 48934106587207) (lf 3440925)) (node (node (lf 8043618171440365453450) (lf 1103496267042521096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691372703) (lf 8560081965106489327636) (lf 106115691372703) (lf 106115691372703)) (lf 14967038111) (lf 3244369)) (node (node (lf 15235113123) (lf 1103478676735262756) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 7969903257133114802212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1630363545429098570) (lf 918833285130780683))))) (node (node (node (node (node (lf 155653) (lf 12080021515) (lf 155653) (lf 155653)) (node (lf 3557138469) (lf 1103492970386636836) (lf 3557138469) (lf 3557138469)) (node (lf 48933703852103) (lf 8560289139485441769508) (lf 48933703852103) (lf 48933703852103)) (lf 131407411962027)) (node (node (lf 1155211) (lf 16107405340) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 1103512765085892696) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 8560226106682844512324) (lf 6376005711) (lf 6376005711)) (lf 134155586912434)) (node (node (lf 10182981046450943836164) (lf 14362869846) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 8560226073697495678984) (lf 12550824099) (lf 12550824099)) (lf 47834326425623) (lf 3244321)) (node (node (lf 15944730714125) (lf 1103463281961631756) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 1044916484390191124) (lf 12819325111) (lf 12819325111)) (lf 6376005665) (lf 3490133))) (node (node (node (lf 1335431) (lf 128649974579211) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 1103489672254357546) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1071947978161717286) (lf 1663051) (lf 1663051)) (lf 61030076833871)) (node (node (lf 918828891447050372) (lf 128654404042796) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062946280693907620) (lf 5903651732698609958920) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16040714439) (lf 3162371)) (node (node (lf 7822230220957683957892) (lf 1966152) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772796951) (lf 7674512144379207122956) (lf 31339772796951) (lf 31339772796951)) (lf 999917328870719638) (lf 3522861)) (node (node (lf 990879889489035404) (lf 1103466581033435156) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033746499) (lf 738675005042491418) (lf 5033746499) (lf 5033746499)) (lf 15772442787) (lf 3514795))) (node (node (node (lf 4630618117) (lf 14630469643) (lf 4630618117) (lf 4630618117)) (node (lf 7046750217) (lf 134704670638136) (lf 7046750217) (lf 7046750217)) (node (lf 1679437) (lf 882802288551723056) (lf 1679437) (lf 1679437)) (lf 16040943847)) (node (node (lf 1695903) (lf 128654940913716) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 747672308692598792) (lf 11879702695) (lf 11879702695)) (lf 14430150867) (lf 3260685)) (node (node (lf 14563860629) (lf 14362116182) (lf 14563860629) (lf 14563860629)) (node (lf 855784546461073558) (lf 6272631652368769122316) (lf 855784546461073558) (lf 855784546461073558)) (lf 121510733373595) (lf 3244351)) (node (node (lf 10671579287) (lf 1103469879702585366) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 747685502832132128) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 128108608643239) (lf 3342703))) (node (node (node (lf 188423) (lf 1966219) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1103496271203270726) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301381) (lf 936857579513495608) (lf 121510062301381) (lf 121510062301381)) (lf 132506789224625)) (node (node (lf 1812127763) (lf 12886425658) (lf 1812127763) (lf 1812127763)) (node (lf 131953275027628) (lf 891787497708126216) (lf 131953275027628) (lf 131953275027628)) (lf 119311307530437) (lf 3211543)) (node (node (lf 85231410240267290920763402) (lf 1103466580228128776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 7969876222341210996748) (lf 855786745484361882) (lf 855786745484361882)) (lf 995415378645057692) (lf 3342663)) (node (node (lf 2885984291) (lf 1103490770692259866) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 792723698129174564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7047274569) (lf 10470088732)))) (node (node (node (node (lf 286731) (lf 12214951990) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 1103509463061299236) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 7453277330577507614758) (lf 48933166964745) (lf 48933166964745)) (lf 1071986469458690218)) (node (node (lf 1155085) (lf 100067101294636) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458404) (lf 5682227753418909384712) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 7969930297422576746566) (lf 7449731147) (lf 7449731147)) (lf 7986798647)) (node (node (lf 12147925139) (lf 15436611686) (lf 12147925139) (lf 12147925139)) (node (lf 31339638464533) (lf 5534689831825006821388) (lf 31339638464533) (lf 31339638464533)) (lf 103367511432038939215151126) (lf 3309863)) (node (node (lf 1279038238836817932) (lf 1103473177566429196) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292319) (lf 747680005273993238) (lf 12819292319) (lf 12819292319)) (lf 663585) (lf 3178841))) (node (node (node (lf 1597579) (lf 1138760) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 1103509463463952426) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 8560181054193896308774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1648378493627121710)) (node (node (lf 385041) (lf 981890283963367476) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 7010456377123196321800) (lf 1433647) (lf 1433647)) (lf 5436416017) (lf 3285391)) (node (node (lf 10256777044238822162438) (lf 119860458373196) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307581975) (lf 8781316788803793485836) (lf 34638307581975) (lf 34638307581975)) (lf 5973401673) (lf 3473717)) (node (node (lf 4228128799) (lf 1103478675661520916) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 8560054946807259938842) (lf 15235326147) (lf 15235326147)) (lf 1603338648727339044) (lf 3457381))) (node (node (node (lf 9463472261) (lf 1106020) (lf 9463472261) (lf 9463472261)) (node (lf 3825508361) (lf 1103490773108179006) (lf 3825508361) (lf 3825508361)) (node (lf 44535388872717) (lf 972874282441310256) (lf 44535388872717) (lf 44535388872717)) (lf 16040943791)) (node (node (lf 2214731789) (lf 981890284097585206) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 8781397851398063046664) (lf 12819226795) (lf 12819226795)) (lf 14698602707) (lf 3211535)) (node (node (lf 10805747849) (lf 8634112174264247173210) (lf 10805747849) (lf 10805747849)) (node (lf 34638576050203) (lf 8560027917512914272268) (lf 34638576050203) (lf 34638576050203)) (lf 120410684874907) (lf 3350935)) (node (node (lf 14966579351) (lf 134700241190934) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 8560172043696106668064) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526599) (lf 3424627))) (node (node (node (lf 1237127) (lf 98966515908636) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 1103512763877933126) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323533) (lf 936859778536783928) (lf 130306155323533) (lf 130306155323533)) (lf 1085498367650955440)) (node (node (lf 12013707411) (lf 116560715481146) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 1044909887320424456) (lf 3691421747) (lf 3691421747)) (lf 121510330671253) (lf 3326231)) (node (node (lf 102814874558611) (lf 1103475376321282056) (lf 102814874558611) (lf 102814874558611)) (node (lf 1432179320012783646) (lf 8560262104693537964044) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 12913148743045081579550) (lf 3293515)) (node (node (lf 11476967587) (lf 1103489671583268896) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 891802890870915108) (lf 127007486173379) (lf 127007486173379)) (lf 16108036326) (lf 94567328710700)))) (node (node (node (node (lf 548899) (lf 12482723851) (lf 548899) (lf 548899)) (node (lf 98967590576290) (lf 1103486373450989606) (lf 98967590576290) (lf 98967590576290)) (node (lf 44535120437257) (lf 855775192826708006) (lf 44535120437257) (lf 44535120437257)) (lf 16175177963)) (node (node (lf 81000834017446539126980612) (lf 11543314476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 8559919828922833928200) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 8781695123058330501190) (lf 14027448523) (lf 14027448523)) (lf 1941725)) (node (node (lf 12147990677) (lf 1035944469373550664) (lf 12147990677) (lf 12147990677)) (node (lf 1387137825643986964) (lf 6124985642184786214924) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 122610110881943) (lf 3195179)) (node (node (lf 121506572230797) (lf 1103489670241091596) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953567392) (lf 972859988790149142) (lf 12953567392) (lf 12953567392)) (lf 7181475939) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 13691347020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825524773) (lf 1103496269726875696) (lf 3825524773) (lf 3825524773)) (node (lf 129206375243971) (lf 792726996664057898) (lf 129206375243971) (lf 129206375243971)) (lf 16175194347)) (node (node (lf 81605370723245044590002182) (lf 12080185396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 6125057697579801018376) (lf 7449485359) (lf 7449485359)) (lf 131955422773452) (lf 3178761)) (node (node (lf 12282159251) (lf 16107798604) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730988573316399126) (lf 693631312187310092) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14564376788) (lf 3408183)) (node (node (lf 6375596059) (lf 1103490770289606676) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 8560172040397571784730) (lf 14161633475) (lf 14161633475)) (lf 65428391796839) (lf 3359083))) (node (node (node (lf 10000375941) (lf 15436177510) (lf 10000375941) (lf 10000375941)) (node (lf 7046897713) (lf 1103490773510832196) (lf 7046897713) (lf 7046897713)) (node (lf 114912724082885) (lf 7674755358550294872112) (lf 114912724082885) (lf 114912724082885)) (lf 132507192107241)) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 7969759126551875895304) (lf 16040583343) (lf 16040583343)) (lf 14698569875) (lf 3326223)) (node (node (lf 87970997764232) (lf 15704342628) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015911276715) (lf 8560054939110678544396) (lf 105015911276715) (lf 105015911276715)) (lf 990912328639266970) (lf 3227973)) (node (node (lf 1297054836638056464) (lf 1103496267982045206) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 116561454579844) (lf 7453232293481722200100) (lf 116561454579844) (lf 116561454579844)) (lf 1071984270166999206) (lf 3449251))) (node (node (node (lf 4899086345) (lf 1035913683047874588) (lf 4899086345) (lf 4899086345)) (node (lf 129205167055019) (lf 1103509465611436106) (lf 129205167055019) (lf 129205167055019)) (node (lf 8117504253868195217548) (lf 1044953867785797688) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 679987)) (node (node (lf 14161207443) (lf 12483067962) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 7674728314962298044424) (lf 3959873587) (lf 3959873587)) (lf 9003002017000365523092) (lf 3277083)) (node (node (lf 6862900449933387776138) (lf 1103489669972656136) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 7010483405318030360596) (lf 106115691405471) (lf 106115691405471)) (lf 14967070927) (lf 3490125)) (node (node (lf 12013854883) (lf 1103509462792863776) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 1071946878650089508) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1925227) (lf 131952938418187)))) (node (node (node (node (lf 1204357) (lf 1572875) (lf 1204357) (lf 1204357)) (node (lf 98967590576260) (lf 1103500667102363686) (lf 98967590576260) (lf 98967590576260)) (node (lf 57730333810761) (lf 936839987327336486) (lf 57730333810761) (lf 57730333810761)) (lf 16175177901)) (node (node (lf 112711552835717) (lf 117659287601196) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577765) (lf 8559955857719852957704) (lf 130304007577765) (lf 130304007577765)) (lf 13893198023) (lf 1949886)) (node (node (lf 14295670933) (lf 14630469704) (lf 14295670933) (lf 14295670933)) (node (lf 134152566751380) (lf 7010429357724455305228) (lf 134152566751380) (lf 134152566751380)) (lf 999917878962176198) (lf 3326251)) (node (node (lf 720662262378037388) (lf 1103500665357533196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 7010483408616565243930) (lf 1597507) (lf 1597507)) (lf 15772475619) (lf 3539291))) (node (node (node (lf 2483101701) (lf 14362402902) (lf 2483101701) (lf 2483101701)) (node (lf 3288653833) (lf 134703328297016) (lf 3288653833) (lf 3288653833)) (node (lf 8634004080183119200394) (lf 7969876238833885413418) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507192058063)) (node (node (lf 1302663) (lf 117659824472116) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 7969732104954111623176) (lf 4228243495) (lf 4228243495)) (lf 1728595) (lf 3326217)) (node (node (lf 14429905047) (lf 126458065109076) (lf 14429905047) (lf 14429905047)) (node (lf 104465887019174) (lf 8781343810401557757964) (lf 104465887019174) (lf 104465887019174)) (lf 1558297154224275482) (lf 3440955)) (node (node (lf 10805829787) (lf 1103503964429336596) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 8560226083593100328986) (lf 46734412161093) (lf 46734412161093)) (lf 61029808136231) (lf 3539307))) (node (node (node (lf 13221666949) (lf 15704612970) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786177097736) (lf 1103503967650562116) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 121509793849541) (lf 909834881834975288) (lf 121509793849541) (lf 121509793849541)) (lf 132507191877809)) (node (node (lf 5436219409) (lf 126456051843126) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 7969786148149640167432) (lf 132503030849709) (lf 132503030849709)) (lf 1531272257522516036) (lf 3227925)) (node (node (lf 118757994446984) (lf 16108044394) (lf 118757994446984) (lf 118757994446984)) (node (lf 104466155454634) (lf 882782497342423052) (lf 104466155454634) (lf 104466155454634)) (lf 14832853149) (lf 3211591)) (node (node (lf 12953329821) (lf 1103469879971020826) (lf 12953329821) (lf 12953329821)) (node (lf 47834058006599) (lf 7674611236765148987428) (lf 47834058006599) (lf 47834058006599)) (lf 1071983720075411622) (lf 3383707))) (node (node (node (lf 106507) (lf 119857237147676) (lf 106507) (lf 106507)) (node (lf 8633913991695816810634) (lf 1103509466014089296) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854109071898083468) (lf 8560181070686570725444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007219)) (node (node (lf 1220629) (lf 12885721160) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 7969885227341442498568) (lf 12148170899) (lf 12148170899)) (lf 52232775721031) (lf 3490077)) (node (node (lf 8043618172539877081226) (lf 1103500665089097736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575607) (lf 855765297222058004) (lf 12953575607) (lf 12953575607)) (lf 1004422578034032798) (lf 3342673)) (node (node (lf 1351717) (lf 134701180715044) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 8560199067492894195748) (lf 44535120453701) (lf 44535120453701)) (lf 1630363545429098538) (lf 98962757812235))))) (node (node (node (node (node (lf 548869) (lf 12080734260) (lf 548869) (lf 548869)) (node (lf 6778363941) (lf 1103496268921569316) (lf 6778363941) (lf 6778363941)) (node (lf 57729796874311) (lf 6494019617145101828134) (lf 57729796874311) (lf 57729796874311)) (lf 131407411765419)) (node (node (lf 1269899) (lf 864790096044785708) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 1103509466953613406) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 8560262135479863541828) (lf 7449747535) (lf 7449747535)) (lf 2007253)) (node (node (lf 10182981059645083369476) (lf 14631305306) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824083) (lf 8560262102494514708488) (lf 12550824083) (lf 12550824083)) (lf 52232641372183) (lf 3277089)) (node (node (lf 18143888187405) (lf 1103466580496564236) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 738672806019235862) (lf 12819325103) (lf 12819325103)) (lf 778273) (lf 3539285))) (node (node (node (lf 1597575) (lf 128652189450312) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 1103490771766001706) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 7969849215037097885734) (lf 58829979623499) (lf 58829979623499)) (lf 61030076833839)) (node (node (lf 918828892453707914) (lf 16107536428) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1062946280693907596) (lf 6272586614173472079880) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 16040845519) (lf 3195139)) (node (node (lf 1237015) (lf 116561923440716) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 7969660049559096819724) (lf 34638441930791) (lf 34638441930791)) (lf 1777753) (lf 3309873)) (node (node (lf 1302559) (lf 1103469879568367636) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 6272640667264605274138) (lf 13356277955) (lf 13356277955)) (lf 1053968771877191842) (lf 3375461))) (node (node (node (lf 2483200005) (lf 14630871130) (lf 2483200005) (lf 2483200005)) (node (lf 3825606693) (lf 134705073340472) (lf 3825606693) (lf 3825606693)) (node (lf 44535388921925) (lf 891809487940681776) (lf 44535388921925) (lf 44535388921925)) (lf 131407411994831)) (node (node (lf 1695919) (lf 16107601972) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 7453232278088559411208) (lf 12819243183) (lf 12819243183)) (lf 14698586323) (lf 3293453)) (node (node (lf 10805764233) (lf 126458199326806) (lf 10805764233) (lf 10805764233)) (node (lf 3825655861) (lf 6493992581253686394892) (lf 3825655861) (lf 3825655861)) (lf 122610245066955) (lf 3277119)) (node (node (lf 12819095707) (lf 1103472078725873686) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943859833552900) (lf 8560081971703559094304) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 131407277777095) (lf 3482023))) (node (node (node (lf 319495) (lf 6641602571436743295004) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1103500669249847366) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 972886377069330488) (lf 130306155323589) (lf 130306155323589)) (lf 1085498367919587536)) (node (node (lf 82814444134824463330082835) (lf 131953878171706) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1080969475564880044) (lf 909801896486043656) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 117112149942421) (lf 3227927)) (node (node (lf 85232590831888008332066826) (lf 1103469878763061256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 8560172032700990390284) (lf 1564735) (lf 1564735)) (lf 1826911) (lf 3162443)) (node (node (lf 2886000675) (lf 1103496268250480666) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 7453277329477995986980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7047258185) (lf 10469212171)))) (node (node (node (node (lf 548875) (lf 102263910105146) (lf 548875) (lf 548875)) (node (lf 99517413499043) (lf 1103512761596231716) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259986953) (lf 7969786164642314584102) (lf 57729259986953) (lf 57729259986953)) (lf 1071986469458493610)) (node (node (lf 42334217805837) (lf 102266124582956) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 5903588682303826657288) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 8560226107782356140102) (lf 6375989319) (lf 6375989319)) (lf 7986667575)) (node (node (lf 14295408787) (lf 15705047146) (lf 14295408787) (lf 14295408787)) (node (lf 1387139475112869924) (lf 5682263784414951669772) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 122610110882003) (lf 3408169)) (node (node (lf 88521223397525) (lf 1103475376589717516) (lf 88521223397525) (lf 88521223397525)) (node (lf 7084410014100092207262) (lf 7969741119849947774998) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1585318751787155488) (lf 3277145))) (node (node (node (lf 1335443) (lf 112156897542155) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 134701986021424) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 7969930279830390702118) (lf 120410416455883) (lf 120410416455883)) (lf 1648378493358686254)) (node (node (lf 647185) (lf 105565196681268) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 7453178234893030866952) (lf 3288719403) (lf 3288719403)) (lf 12396576851988690042896) (lf 3318163)) (node (node (lf 10256777044239291965446) (lf 13691027532) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 93696104730989123407855654) (lf 6051225687487578062860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5973385289) (lf 3506485)) (node (node (lf 6375612447) (lf 134700106973204) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 855768595756941338) (lf 13624729795) (lf 13624729795)) (lf 1603336999258325028) (lf 3506533))) (node (node (node (lf 10000343173) (lf 819211) (lf 10000343173) (lf 10000343173)) (node (lf 7046897701) (lf 1103496270666399806) (lf 7046897701) (lf 7046897701)) (node (lf 1495239061920104516) (lf 1044931877552980016) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16040911055)) (node (node (lf 3288473613) (lf 12886392886) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 6494019600652427411464) (lf 16040452267) (lf 16040452267)) (lf 14430134467) (lf 3244303)) (node (node (lf 14563942549) (lf 128657491050586) (lf 14563942549) (lf 14563942549)) (node (lf 1414164371814629418) (lf 747674507715854348) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 999920078253867210) (lf 3547567)) (node (node (lf 14966841503) (lf 1103486372377247766) (lf 14966841503) (lf 14966841503)) (node (lf 116561924366530) (lf 6494001601647080685604) (lf 116561924366530) (lf 116561924366530)) (lf 127008828350631) (lf 3506547))) (node (node (node (lf 1368199) (lf 100066027552796) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 1103496271471706186) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793800333) (lf 972888576092618808) (lf 121509793800333) (lf 121509793800333)) (lf 1085497268139327664)) (node (node (lf 14161191059) (lf 117660227125306) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 1071931485487300616) (lf 3959857203) (lf 3959857203)) (lf 9003002018649834406084) (lf 3162395)) (node (node (lf 120409073885339) (lf 1103478674856214536) (lf 120409073885339) (lf 120409073885339)) (node (lf 1432179319744348190) (lf 693635710233821204) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 122610245099727) (lf 3342667)) (node (node (lf 12013838499) (lf 1103496268653133856) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 909817289648832548) (lf 127008023044291) (lf 127008023044291)) (lf 1908966) (lf 918828887084204043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483387450) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 1103489671985922086) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745221) (lf 882796790993584166) (lf 57730333745221) (lf 57730333745221)) (lf 15906726093)) (node (node (lf 81000834017453136196747268) (lf 112161729380396) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 5682263782215928414216) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 8560262142076933308496) (lf 14027448519) (lf 14027448519)) (lf 16376496348)) (node (node (lf 14295474325) (lf 14227767368) (lf 14295474325) (lf 14295474325)) (node (lf 1387139475112755220) (lf 6272559594774731063308) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 119311441649815) (lf 3244331)) (node (node (lf 88521223348365) (lf 1103490769752735756) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624206496) (lf 1044917583901818902) (lf 106115624206496) (lf 106115624206496)) (lf 7181492323) (lf 3440987))) (node (node (node (lf 1089541) (lf 14228185172) (lf 1089541) (lf 1089541)) (node (lf 2617548809) (lf 1103500667773452336) (lf 2617548809) (lf 2617548809)) (node (lf 129207314784459) (lf 7453277332776530870314) (lf 129207314784459) (lf 129207314784459)) (lf 132507192090831)) (node (node (lf 1302667) (lf 112162266251316) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 6493992579054663139336) (lf 3154468903) (lf 3154468903)) (lf 131955422773452) (lf 3211529)) (node (node (lf 14429642899) (lf 117661971955796) (lf 14429642899) (lf 14429642899)) (node (lf 105015642841255) (lf 7010456379322219577356) (lf 105015642841255) (lf 105015642841255)) (lf 1794139) (lf 3424567)) (node (node (lf 4228112407) (lf 1103492969312894996) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 7674737332057157451802) (lf 15235375299) (lf 15235375299)) (lf 61029942616135) (lf 3441003))) (node (node (node (lf 11074117765) (lf 131957099675659) (lf 11074117765) (lf 11074117765)) (node (lf 7046832137) (lf 1103492972534120516) (lf 7046832137) (lf 7046832137)) (node (lf 121510062301387) (lf 8560262124484747264048) (lf 121510062301387) (lf 121510062301387)) (lf 132507192107185)) (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 8560054936911655288840) (lf 1450033) (lf 1450033)) (lf 8043744303020015894674) (lf 3490067)) (node (node (lf 972865490509791368) (lf 1966180) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911276699) (lf 7453277316283856453644) (lf 105015911276699) (lf 105015911276699)) (lf 999919527894007962) (lf 3260741)) (node (node (lf 10805829789) (lf 1103500666028621846) (lf 10805829789) (lf 10805829789)) (node (lf 954875284410613892) (lf 8560036937906308562980) (lf 954875284410613892) (lf 954875284410613892)) (lf 8781695141208057757862) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 10469572636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167022243) (lf 1103512764146368586) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707800064226900869260) (lf 1071975465952673848) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1666396739890462770)) (node (node (lf 12013756563) (lf 126456320278586) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 7969876220142187741192) (lf 12282405043) (lf 12282405043)) (lf 9003002018649834291348) (lf 3326235)) (node (node (lf 8043492070650799079562) (lf 1103490769484300296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575611) (lf 8560027921910960783380) (lf 12953575611) (lf 12953575611)) (lf 14967070879) (lf 3178833)) (node (node (lf 15235080355) (lf 1103473179177041956) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575395639430) (lf 8560172045895129923620) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 61030076604459) (lf 11543085067)))) (node (node (node (node (lf 1335429) (lf 1573003) (lf 1335429) (lf 1335429)) (node (lf 3691372583) (lf 1103509463195516966) (lf 3691372583) (lf 3691372583)) (node (lf 48933703852041) (lf 972868784883171366) (lf 48933703852041) (lf 48933703852041)) (lf 15906480301)) (node (node (lf 112711552966797) (lf 119858310889516) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 675614714654539784) (lf 130304007577741) (lf 130304007577741)) (lf 14966972619) (lf 1818814)) (node (node (lf 99516339626117) (lf 819272) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 7231790286609372577804) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 999917878962176150) (lf 3375405)) (node (node (lf 990879889489084564) (lf 1103503963892465676) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4765294659) (lf 7231844337501482516506) (lf 4765294659) (lf 4765294659)) (lf 15504007363) (lf 3277151))) (node (node (node (lf 4630585349) (lf 14362001419) (lf 4630585349) (lf 4630585349)) (node (lf 7046832167) (lf 134703462531128) (lf 7046832167) (lf 7046832167)) (node (lf 8634058124478226456714) (lf 8560172049193664806954) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132507192058031)) (node (node (lf 1433735) (lf 119858847760436) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 8560027915313891016712) (lf 7449468967) (lf 7449468967)) (lf 5839167571) (lf 3178765)) (node (node (lf 7896026205551422750854) (lf 128657088397396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104465887019158) (lf 720652909951582220) (lf 104465887019158) (lf 104465887019158)) (lf 1558297154224209946) (lf 3473723)) (node (node (lf 10805829783) (lf 1103509461987557396) (lf 10805829783) (lf 10805829783)) (node (lf 55530505183301) (lf 6272631663363885400096) (lf 55530505183301) (lf 55530505183301)) (lf 108203214782563847118798886) (lf 3162479))) (node (node (node (lf 13221798021) (lf 1966087) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786848186376) (lf 1103509465208782916) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 112713566560397) (lf 936856480001851448) (lf 112713566560397) (lf 112713566560397)) (lf 132507057856721)) (node (node (lf 1204243) (lf 128655075131446) (lf 1204243) (lf 1204243)) (node (lf 132504104607919) (lf 8560081958509419560968) (lf 132504104607919) (lf 132504104607919)) (lf 1531272257522515988) (lf 3277077)) (node (node (lf 118757994430600) (lf 1103458883646619656) (lf 118757994430600) (lf 118757994430600)) (node (lf 104466155454618) (lf 909804095509299212) (lf 104466155454618) (lf 104466155454618)) (lf 14832804045) (lf 3227975)) (node (node (lf 105563922088092) (lf 1103472078994309146) (lf 105563922088092) (lf 105563922088092)) (node (lf 56630687899719) (lf 7969759141945038684196) (lf 56630687899719) (lf 56630687899719)) (lf 1908841) (lf 85771235328007))) (node (node (node (lf 221195) (lf 10469802012) (lf 221195) (lf 221195)) (node (lf 8633913990596238000266) (lf 1103512764549021776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 7674755369545411149892) (lf 1695823) (lf 1695823)) (lf 1859795)) (node (node (lf 29139004465171) (lf 1572936) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550856883) (lf 8560181037701221892104) (lf 12550856883) (lf 12550856883)) (lf 52232775720983) (lf 3522845)) (node (node (lf 1286173) (lf 1103503963624030216) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 882786895388934164) (lf 12953575599) (lf 12953575599)) (lf 6376071249) (lf 3375445)) (node (node (lf 3557072931) (lf 1103486373316771876) (lf 3557072931) (lf 3557072931)) (node (lf 48933166964805) (lf 8560226089090658467876) (lf 48933166964805) (lf 48933166964805)) (lf 1630361895557480490) (lf 1053941275965161483))))))
set_option maxRecDepth 524288 in
private def p29381 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c3d646ab8fba1aaa3dac7dd0f691ece3ee87b28e9b1d343e247918e9a1e423bec74d0ef91d663a687588f431e843e1479f8f821e7a3c7c7c10f1d1c1e3e087068d4f1f6435347538fb21d4a33bc7d10ced1b5e3e786768d571f2433b40e78dae039a00bc6ab002d1aa635480168d4f1a9c00b46a58d4a005a69ac0e500ca34d26d7c1a91b5d1b3e24b86ce9ad301bc6b44cf7811233da678c08919e133ce0448cf2995b01c4656443b811610ea054c0850151029604280a4863f1a2418f422980de08a221ec08b087911060458440846301bc118422d80de08b2115c06f045508be037822e850302241404279811209e213dc08904f509f6044827c994b0224652427f811209fa278c68709e10fd603883f4827f01b409f40a3810a028a050c0850141029e04280a689ef1a1c27b44f38d0e13ca277c68709dd13d634384f4863b1a2418e43218d120c8218dc6890635328e0438ca282ef021c0bb4175810e05d20bdc08702f50fde03883f687f301c41fc43f380e20fca66ac68919a9333e1d78cce9b630b546ad4daf80fe038c0c081649b5b168c01a4dab8c2e1a5a390c7c70e4136a60268cb287f701c41fd47198c6a1a8237ac7190de91d263d087489b4f08ec6d347098e121f4c3a24da784822b6a3b7c74d0edd1bbe3eb86ee825303840944da581d600d26d1c1bf0191368601983d69b3f07ac10b4ca78e2a09aa368c089194d02d636880b49b3b009400f80789b37125c0644d89893203226a4cd4901291b7e3e086de8ebf1d6c35a46b180c6020c3588d8a8d9f01bc2e583f88d9702d436787d30ebe1b2c3eb86b5081236246c647698fb21da26ccc0890586032221fc08b087d365e0318d968d5f02d4357812a9b2f01dc00383e08887022c2214d9580de0b140644d91836601fc6c84d9380c636226c8c0e5065a354a6c7c0390129362e2408063074a362a6c6c0631b1710241f147778eee12ba6c4c00700ed1b5636a80b49b0f018c0954d8582720cfa478c6cb01691f6e1a685f70a7223c23e5c7db0f9619da6c1c66505d13606031803f083601da3a3c7c10e8d35fe33282e49afb1b9c3794d31802e02d469886a68e371e8438d47558fa61d526bdc1ed054d1d963a687649af3196c1744d499a9202d2366c6cd016934ce1a680b51a6605926bbc2c90ccd35d601d806301a6060403b86db020535ce03180cb012201dc6b8c6b90d8509961a682649adf130c2b4853c9a4701bc69147198f821c626b6c77d0e9a1b22363c71b0f421b1a6b5c29b05c5353e042829b1a9d35a616282289acf14940a4851c9acb05041ca4d23858a348a3cac7db0f29358e0a0833e8da71b4c05a4d6185de0c426afc2ef06a13576177830e8db71b6c3ec86b69ab7126c06441f785de07da38ac0b51a621c52389c7d70e2535660e780c89aaf079c2de82229aab1f4c38446b98fa61ae26a9c065016a1abc09841f7861e07dc1a8473b8fba1cea360c7d90d8135462d68d2b8cee34ac3d34d4f80ae02826a6c7d90e29352e0d48183016a024c6a4c6cb0fae1afa6a3c085009a0282358c765016a1ac436a4d458d9e02d26a1c7d30ebd1c3638687a10ec535061d2850707d11ab603286ac9a7f014465942d985b202d269ec065025134ee0458d39892a0322393c6af01691ab635680b48dcf1f4c37346af8dce1f4c36746ad8d5a1b4216cc6d305b21abc39346e38fae1b8a693c0b51a4e1ad269bc7c10de91ba60ee839a8d5b1ab437481289a6b06c409446f18fb21bc23adc7d70eb534ce3788d318fb21b320bcc08702f11c2e37487c10e1534be37187d70d6934b63ec86da9a571f743e4421d81120872666c08b199934a6357870c843b0b3413e4215842a007c10e417d810e03c40be4d278fae1b2a692c06f05a2348e0f582289a4301bc16881eb0455347e0108033042534760298cb29a37021c0be4d198c761a72686c13d06020cfa0fbcd0d0e7507d60fa81f70d09345e09e83409a2b058c0c44d138d120bdc18e4d1199a200d2399c7dd0e65343e34384c50a66158408b84f09a1b1f743944d0b8d0e0be408e831c9a13130426f47cd85da088419747938f9a19da37dc6fb0f031f543c046b38d661e4c29d4d078a7a0d44682c79b0f4a1d02681c77f1a031f743c94cff8a7a33f633b87970faa1f323c4c7dd0f1133ee1af8361060a09ea395c7d50e5533e616f80c899ef07ec167827a99eb19e46544cf3859a09e2678c2cb04f533be2958ced897e1372675c01d00620f420f7c1ef03da0d8a674c35f06c6339e04481ed059a09ea672c37706bd32ee1d78cba99c7022c24e83af088533866708b03080e2bf2670ccdd160a102c57d4cdf8946073428d857c99bb10742028afe99b714846614001800e00140008483080a140c1f0812b19b31d8466bc7c10dd1170e1fa85c30d09335617c831a99a702ec060803499a307bc0f88684999f01c424e83f2999b127c2214ccb8cce19bc1648cc9894e0322663c0ef09ad331624c8cc3838615f2660c61f0d2d32fe24c84b8997b043410780349977022c24e843a995f022c1d48cae9973125c65bc071074e0fd265ac497097132ce0358078996301ac24b83f4995f115424a843a995b125c1f94cab8cf632a62b18696994f0b3c13e4ca583e609e23d4c7db0f51328e07c8176994313242658034993f15a464ec4c30a75) (q (ReplayFast.packedGroup 6 0x214043819d034203f408a85630aba20d4423880d1076201c1a384c11ac21cbc3c284e1078621425b8c6350cd52cde5b88187166d3c2e0c0818316393c2626685710aad2df605b81de96b72ebc5ad818516f92f265ad818317913c1e16581f30455358e6c08d2f1a79084e0f58d69058a0b8c109839105ee358c18e4f05858a3bfa781c059014907e60fc81fb0d093c0634281fb06c53bfe0f5822a9dfb03943574efb887a110c77cc55b1d4d3bde041848b0f493bd614a80a49de7071c1ac81749de307040644eef83860322776cc61082a31c2775c4a507f13ba61618293182307b413c4adf9dd22b7c1208c109dd3095411d8253159539fe2668e7e9dcf16542d74ee59d9e0324043836298ff0efc2138c7e9c7f38fc1f04ee38c26185c21d4ee1894a1a6a76fc0391dbb11240494edb8a7210a276cc5d104613b5e2fb842a9dab0b1c1c74ed381ae12043574db3809236ca768c5f70c593b3e04482cd01913b3630b860c8db7106426d86db00ed3b2e07080e5161d1b6e36d81049d9311b4052861d096d1abe03286ae9afb06c40b28d7d02553b1e2cf86848e130ae40f3832d04461c241b74ec5855e079414282669d8712442db83e29d83031c75fcd9d04553af60e280f1027d3aee28984a307f13a7e24e8e9e8e4f06ac393812e9d73071c1ac82cd071d3ade1ac8cf29d6b0a7c0524eb386e20bfc1ae4eb18ac6027c0d24b8f983e0ca45c74eaf8b2616b2756c4bf0a52137a6a8c5931aa13aae08a831c9d53047418e4ea7899a1542752c0eb02e93a8e26384ee9d43185434b4e9f875e0fd21ecc5ab0f561eda1e7c3cf00420f6274ec0591d37117c1d483d09d331cc41874e978ab2131c2784e9585f20d8a749c4c709e93a4609e85249d1f13142794e8d898a13c2745c2f7063d3a263da871e9d0f04f419f4e8584e60d8a741c55b086e153a740c55d1cff05bc2a84e7d898e153a73dc2dd019139e632180c89cef048418f4e75822e13c2739c101031939c6392828e9cdf0b841cb4e6d84e61832735c27306b939a63b987989ccf0b843354e6585de0d4a731c1ed04f5398604180811cbf16542ff4e5d8c3a1a5a72dc4c10a813966041848d0f49395e04280c89cab158c06480850341394e2ad85549ca30e9c1f9470383aa1c0c0484e4f80b2028a726c1c31b11392e0208065019a391c0948e498dc61afa723c1870121391634482189c8716743054e41807e100c1f18e3f8ebe01da71ec04d014538ee266854e9c73071407881749c6f187c23d4e358a92328a719c1b7065a34f2718c215042e0bec18e4e2f874e146c6e946c7856e079c3634e2d81a2011422680949c5705d40bc80f90a9d38a606384b49b5b16946d645a78b4e1a12713c5610d2d0ece1d983b10d0934ce04082b91a65329e04082b9069a329a712c49707e9361e14f8d869c47190434d4e21858e0b8a70fc2f7063537760718ddc9c3b0e9c28b8cac9c3701b40e580c89c3300e420a844d00ee385e6b880929c2b185c3084e138c961a6a708c01b1965383e30a8e0d8c6a183a705c04f196538263a4836e9c070b247014e0783b60322702c34d06d9368e0368da29c07196c1724e018cc61a5a6ffc29d0d2d37f615d8d449bf7031c2594df98cca12e26fbc1cf071d37d61a681b302c90dd61ba80c89be70a74308868103e20c7410c4df1858e37be0e78d889bdb186c6544deb839e33226f4c59d0c21379e1cf83e09bcb18dc0644de38c361a5a6f0c0e9027d377e02f83d09b63072c0368db08e071b043814ddd808e0c340814ddb875a0f52664c2d51991376636e86c29baf18543084dd5874e144c6e9c4a307e5374637781669b9f1114259452b8d721b74373852b00ed3736177834e9b9711340494dc98abe13c2385c12b0e16088a6e3c12b19ae005a6e2c65f0971370e2348dc1892e12ca32fc65f0d2d36fe0cd846b014536f61d383d09b7700cc1e94db999a2085a0fbc1f7020536de37186d89b6b141c09847778f4a1dda6d9c4db0209366e22284ae9b23157c34b4d8f894a32da6c6c38f05aa1a6a6c3c46d014935d623586969ae706a46abc6c50e0e07526a5c3a707a5352623480a49a830e9c1ea46c781221b1c133452b820a14ac0954ce183321a5a1d6c3ad07561a12150c057054211c40524cdd8382077a65ec7330e511c3638683e291e301f46a447dd819a352a2e1c0710b851ac624486b08fb3046465e4265810209923ebc2bd1b211f560348d568fa7122c6a047d181c635d23e7c07d1ae51f262ef8ce0825306ac094407980e201e23e3c0711b351f160d58d868f87120c6c647c180fa363a3dfc41f19b901de031807682cb01fc0b2409580fa025204bc07d012d099e040826682cf01fc0b343e580d20f921f1c06907c5024603e80908857020c21543e180d20f821f4c06907d10f9e03483e68447019c111413180ca04c2095c065025504b6032812c825f01940974429810610a2049c07d012509ae040826a885b020c2164269810209a23c9c7d50f251e2e3ea878a8e6f1f5439b47ab8faa1eaa354c7d30d511b763e986dc8f4b1f5c47846a58fae1a923b3c7d70f7d1d3e3eb87668e871d3c3a147318e9e1cc2392c74f0e491c463a787108dff1d3c37f40e78f4a039a3cdc7a50f351e163d287848eeb1e943ba46fd8f4a1bf23dcc7c70f711dce3e387728f5b) (ReplayFast.packedGroup 6 0x100c2598f6d1ece3182631c52f0a5a20dc7b8883c988f01b4035815d1f2201c429a84eb188e316e62d841b080631a262dcc5b081e318a623c0c100e23dec7c984b900de199462384031f293e4e632840318bd3e467bd85331f22100c7c98f7718bd3e4e2078403018201bc25c84b31f2619947bb8f95982e311611e8c449f2701bc6118c63149208f42328e01189d3e46060807118ca3e3e25c8c4780e201bc60c8245188e19946344f7b80e22a3c0358ae5083e3dec0388c67147e009c00c83d507a63e3c27486969bb3061c6ec4f8f8c36218254bc55b152d3e2e21b860a9dfb187c04f847c951f0ff4204806b151e2b8a552c3a508512a3e0138019151e0f5254cc1b11df92a5e05e8023195205da547c409080a01ac7c58aea951b2a3454c8a8b03062a5a546ca8d151e06145524a8d830e06045464f8d841a16c27c5c3fd08121a1c0358ae309d2218434b8f89804e006430d83d29bb3024c6ec81049f0f186c30a843c9f0b0afc1588aef0cb62b627c1c44507ad3e062c985aa9eff0b841cd4f7d8c8a17727bdc409082a316a7bcc55b1e253dde013801907a92c262048407161139061cf8e409eeb0bb410585931d5e3dce3468d2a9ee301c403684c50a413dbe3a983c49edb030425c861b09653dae2ae816f033d3da6038806f0c76176a7b3c4650d2d3d961bb83969ec7157434b4f6185c2085a7afc23d046e2f927aec2f70681311e038806b15ca08f46234f1581823c527adc06f00da0df41a14f59803e08a26cbc6bb0ec210246cb4f578aba06927aac39f07fe0f827a9c021004e00b40198ca109e53d4666983f49e9f12941fa4f4d8b963bfa7a5c45f1e930ea421d4f4781c606140b34f458a92346a7a1c1f504513d06215862b0f421db2098c1b101ca04c279fc06503721b4a79ec4cf076e1a1279dc2b70445180e2508603076e10f279cc7b90f313cde037822b0056032267fc2f502c633fa339c63b0d350c4e1e084e30f061e1c3d687310b5e19cc1894f3587823cce2ca85aa9e630df434f4f2f899a153c74f85249e5b07047674f2b8d2a06840cf805501493ca62f085930b56113c793c7750f5d0f662ca83d90bf53c962ca87a70f6a17ea791c61f013e0a9a74cc059015137a604580891bd130ee5628c1708063062609cc09183617dc6124b918ce22d6c4324b898b2a16b474c87b0902319c45ad88108ce319c440b47e98bee304a3c4c7890a1919c640682f501ce022c04280890ff22e243438737108e3c8c41a8f2510ba098c2138b9116a630ec194808f069e1fa439f85610d2e1ee43384f2596ea2192791c55f0d0e378c4324b89901a039c05c802b04522e22790c3670d392e26416883b0ff200b400d802b10a20f5410b83c117113c7e40381010fd12f4e3d5873c9713081c5f58b8906562f4a78ec2070b613c5632c84b896eb18545ba4df38dae35863c284dc97931e1436b4b738ac611e25b7cb7316de060c58d4baf8d0e1a5a5d0c5ad173f1eb43964b5b810a02241708f18966f0bb41884aaf8c5e1e843694aad840e2aa62ca85ac954f165413185fc8fc3109c29d47378116021c0c6c559031919c6432861b0c2a214441a885d0bf316541318335884e17fa198c31104631cc43c3418d898e1552073c0b7102e35841188029027e2e743f4880d108e0bd40b183510e821e6c07386710d1a14f442a85670d3618ec43240e7902e08c46b080b7005204fc40f87e9101a0bd45ce884702c60d443a086fd0e7e1c8439e87370f56049c0458085003602240438331066a039c0c68b3b03162ccc07e81d107360b5c3f08b2f05221fe46f9885d048617e42d688508fc303f40fe830d0642201a073c817016e00a409f881f101a0bd409382311ac21fa45568b9d108e058c1a8873d0e6e0cd419887410dfa039c0c48347100e03f418e8683010e08ec12087e10736051c55447e181fa021c1c88aa5029634745d084f3173e136c41d40e7902e02dc014813f101a0bd409382311ac21fa45ce884702c60d4439e8737066a0cc4043818701ce0d1c4038241152e0e8e69f832081cf03346b080b7005204fc3f48187102e203417a812704622e74423816306a21cf439b833506621d043cd87810e861f84045807b0112021c0a18b37154e2abc15b81e7068e201c08e883b0982138433b80e70a7a0e8c02281af091634c259bcd610fd2205c40682f5024e08c405b8029027e2e74423816306a21cf439b833504820cc2556c7e9101a0bd45ad8baf06a21cf43a087370f363594043880d005202dc09f8127166e051c5568241066a19c45ce869f108e159c29e4baf805202dc09f8163173a211a5adc085010e2d6c5d78141179108c640f88171e2a211c6b087e902c60d9c34e823110c93c6e042801b011200ac34b8ba79c8a0aa2118c623101a0bd405c8085011200ac68c86350462215442e8597174e3c5c3fc8f198c3a0a9a78bc26306a617f43dc873e974f0224043865705c23c5c1108ba69e2f02e43fc82e504c62dd442e4f15805202dc5ce813e9e171eb42d54e0d840e3aba5cec08b010e3c225bac08b011238325adc085010e2d6a5a0c02b042d2cde0428087166e3c2c5ba818516812cde59b8b9c9e271a2434b4f11897211e2787c08b010e13342aa4d71807201dc6b887c09e1b07741ca4d61902e35840ee881e9ac300a405b813f1a1e))) (q (q (ReplayFast.packedGroup 6 0x1fc22ebc43f087a131c1d484f48437086c3f9807d01021fac41282150fe22d1210dc7eb104a1ef4222821b003e008413d80c70879086e65987eb104a1ef4222821b0066175c21e80c704f9086e3f5882510d61fcc03e827b04360b0c3f88a91168608f45a345d78fd6175c41287f30f7a111403f807d006607b421e84a1105e2cbc1ac86a0905f1fc43f547f38fd620bc31087f30f7a111405280570106020441987f117b520ce22280a500ae013400f886b04f60b0c3f8808317ce2aec11e8bd4906305bc2a9482f8fd6175c3de8445104a029c052801f0042015c21e80c7092a09ec03f80810fe22e8c5f08bdd032216145df47f1841608143f848258c421fce41787bc8c431ef4041807d010218823f1c07f010239922ebc7eb0f7a020c03e80810bae18863f98849041a0a3c391877508a20efc41245d78fd61ef441786211062175c10a8083010201f45a987bd088a2f6c3f186611d6a310c026825115a51f8e040808317b61ef44178445186e01f4040808316a60294026824915a5175e3f587bd105e21ac41886211066175c10a8b328baf01fc03e80831676072443587e30cc2195c1618b6916d609ec2dc802503f6214c6cc84a30bad2cce03e808316961f8c1198b5695b7129c42bc2cf019120ce43587bd088a029400f804d00ae09ec16180831066215c55d823d17cd215e119823715b520ce5ea8c0d04922b1a418c7eb0f7a20bc222807f00fa020424f843d087e00cc01083b7075e152c41880a5166520c603f807d10d609ec16780a5167a2ce459885bd0bba214a310c7bd105e1114310482f810601f430e87bb909639843dd88298eea11441df88288fe7215c30e87f290030d641cb47ff841a0a3a3fec16f1f7d1fbe0f582288f7b1ef4417861b10951ef603e80810ffa1fbc30d861710ae1fd4730820d1ce21ef23f7c7fd00fa020441987ef0c2a0834418828f1d1239823fec61d0c3e20ca3fdc2ff06791fae40086150ffe1ff473087bb0eea020c03e861b0ff6114430e87eb01021ef43928fd70b520a3a7ebc61d0fd61ff430a87ff1cc21edc3d58aac9fab0df434e4e0d8bc638327e9c2c5045d1ea612e8eaf0e1f1ea43874fd189b6041a7e7c02f003a08627e6c1eb04593b8e771860c9a5f34bc03b4fcb85f20d7a1f2c39f07c937866f0815e9e77079c79d4fc9899a15c428e4fc78ae23a9a7e2c05b02493e7e1e18ee69537102463e47c995361f223dfca9b160a1efc5834a9b9f3e2a6a7e1c93d078624c27a2c0f91e8933260358cc89f8307b410b4fbf898e1542752c1c91d493ef6068848711e13e9634283ad1f33168401a4f93874e32b27c4c3a1088e10a2678c5c71e9d21ae0f98cf090d3119425d454d81f2153468d44358c2e168c21a860a90cf21ac433820b10d121ae102820710d53e1629489029eef19e433f81f51edb0b141154f6780b2028278ac07f01ca06c46984dff8ac606926e2c55f09e9311633d852496ff06440514b51832205da571c4c109b92aae2a58176953f149429a4a978c6a1a6a381c187019a1c0a549ccd907d12a3e29a84f90f891f8e03e808316a10186622806b16fe01845478ae880c303042598b7f00d637fc6228f15018212e44b887e31526018422b865e8fc711ac0608dc480c32dfc0358c4515ce122404184450fc637fc5718049073e3c540368a9f01c201bc5628971018201847b38f6d09723e143328a9715b22aac06781b10d9937fe0358c4500de2b144b880c11bfe119425c865f1c023e945764f6780fa01bc0358ac5017e018401287690d821a9c7d7842b03c62b442fa8ab904f60a0c1498095019e2b626ffc0c10965312e23484b2988b2dfc204807100de00640128c451f323e4c5218c1d046e08f45f88c4b1eee13a46ff8216988b2dfc20180c100e201bc622802700323e547c48f6707a53e3e036815a9ef706e4283812a96ff01c45bf8f8f1ef631927c7c0c11f1d3eee07e815a9f7311546578e9707a131f663e84150836323a63ecc79084231f27dbc41b14a93ed626c81049f67156c23c4a97952e197a7d8c071003200947228a029f5b061c7d64faf8102079c3534fad819a024a7d5c041030a04127d4c6dd0de5376602080cd1bb1316e32e869a856301f415880cf0da92ace2038ab2988b316c60b8c4509713e9e3c38731062d3e9611f8ad8989b08f46264fa38816105c5794f9980e23e647d1840d081231c27d1cc67083e3192648cc9118f6108c63e4c918832106c6484fa18806103c2068c869f3f1034204840f192d3e7610683171f372e7c2d84f898182119c7c484b49f3301c40358ae515d610145744f9795fe0ffc57c4f95804e00647b8c68707a93c56576840115c531163328c4496ff01c40358ae495372a6c20f842119212a6e6468423191d1f8e0358b7f0fc62a6a5c1c7611a86335c6a2800b02551f8e5bf807100d62b945c187e29567100457a47e39ef62dfc559806b01822ba425c8f7115da199456c80d900de2b1478a8aef0b7a12447c2806d153e06ac03087e3155d3e463d0862e9ee301ac5bf8aeb004e00642008ae309d60f52559c06b15d6053c5594c638cfe1482623c68919511f7603f87dc9707149c6314b818abe3a325bfcf7b018201c46238b83170226bc25c84b30806103c5bf8b8518c3119432f4c47988e053c7bd80c100e2318c5228c6718e2) (ReplayFast.packedGroup 6 0x109c1e185810b1239a429d4f5f9ebe17f27fbc677107620dc481902506ee391c0b4869d0af239e44a04677a096419c481890f122222c42ca890511263e1425f820d1fee425446782ed0d1e19dc84bc731206e0c3a7fbc4bf02de3fdc8088901119e0f0c176868f1be542561c290111f4e1a740b486410af93fde6f6867d02de3fda833d06705f21a2448889031bda241c482890f12023e1427150938d1e0bb436b5091884e421a809d02502de404a847ce891f3d42365cf8ee69cd339a422750878d1e130c8434bc9893215f2359c6b30f4d13865e484e0a103109c840409b813637fa845c4a30d3542261e08df29fff12f47ff508799fa327a2fec5950bf93c06780900884bf1c3c12f49098bfa16542cb89088b7f08842df50858d3a129c34f4ff78ac6421481c900906c60d7c01282cd1fed42162ba842f0aa5420e24f857ca103396c83fcf390bf541f601984d6a0f717847574d03884e113a271c42707862b8c681878302c21ee42718362a0f30eb41e950778a5e3b6283acd010f4d41ce1d983faa0e30f0c571906f9d1216c26b0c3c31ac141b62bc869aa0d70b4c7a15069897e37ca286c68f0a19419e17c816f19d2419608a831ea0c70314259506186ee1fcc811827aa0bf188c827505d82d2129c2be505b8c463c8282cc49f087d415e2678684a0ab34b43ae4fdd85da08147ee4fe3870a3f8a829c3671e1940961bb9024a0a3127c21e504f8ace1a6a826c90f20970ddc78644dd8982109c29783bd0956137422787730f054126260853ca08f02940d15045827a0d126d0c01f1b41410e09e8ba2904b15c441250418a5e234281fc34711a940f645a852f117540de1a388ce9e23021404580bb1e212e8e5d19036a07740bc1ae5039810e00ac8044c4d983e31345755037926e14b448b501386ee391c34e84a70afa02dc80950358382067a819c2c305c940c6043808906c140be1828307006940b6043808503453b4e0418ed2a04b0d840449024a057031c172502986ee0e527bbcf7708f5409e161827aa0270724809502586ee33ec1b09023859e1a72810c57d094e1a7280fc0c70af940761ae86050d093e862138fa09fe3045c7f8501b86e21fea80cc205061d405e2ec85d5202b12941f950138186073c67d4fe385fe3f8c1ae501185fe0e141af500f85fe0e141ae500d806a0c147d24ff5875211021abc60306ae400c7fa43578c061a1c2ac8de306ad36463438d90a017168434250058cfe4012804c36306be0b3413d50078ac2045c27a5005844a1772801c55f175f186c5d750018d020d727ffc72b0f560c547ff85ae862f0c5c7734fff877603f427a4ffd8ab22eba7fdc559098e3fe602f805b09e9399e30e8e6686cb0bfc1b24f3589823b626b0cd611e653b661e08f351ac335843d74943897e250a301c6031db13fde1c480c89feb388c21f4ff3832a0aa27f8c1dd03493fbe11485dc9fdb14bc1e084dc9fd7017c1ea4e5f818e0b8a65ec6790ba5180e65e86950d22186c1abc69f1c461a6c21e8603076a15441ab868489c7098472f43318662138a7f4c4bf0d5519d608086751dcd3f9e00f8d689fcb0bb41874317973e0c5a6bbcd770cdd3f8e43587fa9fc304f428f4fdf8d060d927eec347061d3f6e0d586ae9fb30834047828e9faf0bb418a4faf85fe0dc41af4cc980ae028a65ecfaf19921a7c7d38e4706ce22c443986730202233c48682ed0d1a08841a3832f197a2cda7e8c6230d3519d63d787b10e621e1418a867509c13ebe72389029b9712546e54fad84163aba7d5c49508793e9e1c2869e9f4312ac2274ced878633b27c4c3af093a10f2664c55d02de332276cced90d3e022c1c383891c46032237dc6fb1d593dde221849508f9369604584ef09e20ea46d24f5f8f6e1eac7994f459a0a0d4a7a0c02104313b660138ed89e53133c01a4efd83ae032276cc0c108853a263c287ae9cff0cfc738c1c501e205da723c3770d3d1f2679e844289a3134434247bf8f921efa681c4c11cb6340c26e4e359dda2baa70cc3c114b537860de83969b9712843354dbf9bc205726cbc05b055535f673d82aa9a671e4c3db85fe99ef1a2c6954cef878233ba664c551194f19ec34b4ca5910a04044a04c918f261eda621c1bd01911c9e0328726986f14bc43b4be18a5e247a5edc3c11dcd2f567d384e2977f07cc1658280974f03ac0924ba38a5e14a448d4b6b837a077a4f9cb6b0afe162c4f94b6b93e216145404b69891a3d025abc1b31a652d4e0d98ca6969701247e84b478d222e9a5a2c0d71b2d2d0e1df8f288e1306dc38446b181ae1ac254dc4a915352cf60428cc89677038c7d54b3984823d7a158c06705612cce0338fae9567103c5594b2f9f423242569c0d11b952aee1638ef0955703946be4a918082391a429c0d11c31099615c82648fab0aec3ea47d380d21f4a3e7c0390f9d20c62ae88308ffb15643fe484b89023e22424c1c9155520ce0208fac905f158c77e482985a63b62412c55d1cfd1fd60e181de8253019409447c181961f023f9c2f906b91fc60e48f448fd717147bb47bd822a344a3ddc1c91c691c8e02a8dbe8c0b181467b46218596329210dc21b0c2a212c3f587bd00fa020c04086190fea083414788290e45086e3f58621043601f404187bb0f79086e3f9821b00fa020c30e87eb0fe208545a547f18c3a)) (q (ReplayFast.packedGroup 6 0x45ce072812a9c57071c1ac8e2a9e93127c7a451718a6e05da8b7c1f919e545b61d2848907c545ae01c8076a2d303d409f516782ea457e00e915ea2cb00c400e861707a5458e17a8350a2c307240ba515f80620f4a184c03300620c241d646c98eb21b228aec1f3059608a28adc2c505d1456610a8d9f22af0bdc02d831ca2ab0ea482851538c3a0a928a8c4371ca5453e2ac8fc6a29b18ec2e9514b890212ba870cc77006a043418e50b385ee4384859514985ee344c1be8d65067d0ede33f85510aaa0edc8285147893e10ea763c6891d8d45161308dcc9b97372c31b860aa28707741cc514180be430a682cd050a7944fe72684970a3934e60de80871a7144f60de8174a2770374257422d83ea08b289cc5cb196d44de01d80e30302034c875c16721d601da89ac1b909fe4302899c48f1ea944c624185031ea937be0358deea25f12241d283e0a25b038c0d4816683f709f413c81fb0c1544ae07888488db700ec36d4db5837236d2894c39f07fe136c1e241299066392409451278c6a19a2892c6350c193efe2ac8fbe98b30cb462c512384161ff273ac5611ce944860b18d6ea23f3974271511d8806321288dcc190a0e308288cc61d05c219a2736c6191cd9445e35c8076a22b17445d851139a2608625a2c4831689437630a90dc9c6f027c71b4c038aba300a59ec1cf16792a460668a909d4715647514b83860a0d7223bc065170511d623b869508e944460d590c0a21f105401f80769c7f2d142048cd70f8a004c0028e3e953301fc54c510d85b60322885c59f07e51946328869ca213181468c510780ba0f42882c13f05fa0c72881c69d059e21341b080f702ed440687d869d0d3e0e5487fc39321fb0b2477750fb87020dfc06450f989361a6a87bc60d0c421772869d0d305c943d6042808b08f543ce043808b0aa942ae5978af721562c1a878c30309a143be7f090ed8d060cfa875c6f10d6d43a624a84b28997131c2658d1aa1cf2efc2ea90e58c6618fc14050e3837a346a870c1eb1a2d3b1e17b8ec6a1bf18e4869866a851b098c14642098412357286ec6330c19436e043808906c5430e04590c2a1b3073c1af50d7858609f286ad0410a39434e16182c90c1943461618278a19f098c1a750cd81860b8a569c04515a5432e0f6827ea1930be418e50c7896619aa862c1c71a35430e1d480348e971d343a550c181c204aa85fc2e1055542f62528524a17712c433550b9859a0a02649cc93111542de2fb8266a16b0ed421d43b98d061a041dc50b3827a345c19f90b185a208aa857c4a307e942b617b8684a157100457e50a99c4a3d3c3364943a0a2155242cc859128624e2853c16b0aa142962de8e40a11b00ec03b4b698bee2da27edc0e11fb535261d38c7695b32b648464c99840a3572649c8ab04c62312584cc9316123262572c40708422b9263bc2fb05fa00d2181c301060531c602c8d4898df2254297889a95b3429456c4303860600d2633c49909652bae575866e97630b4c1154aeb8966126c33446b198e231bc60f8c5918ce2bac63b8bb1057e16f40d986b0a14b09241198ac4a147048419050a195da313c11e8c2296e7027c5b9509f827a0d0a84ec1150641426e341833ca0833a4429a4b39a082235256fc8ff0a5e240a56ccc0b16722b6212acadf04b209541218ac2a133186434b5095a12a302c1228ad89c6f158c71b509785920ba284ac23f04ae2b121bad03711610dce1b9837488b3116434b430f9f360c3a817d05906ad300e0b7855497f7228c10688c297bf2f7c5fd85f718050ee61dc902ea1232f645fa85f717dd17ee2ca85faa11b2ae45e8823d17c94206030882aa0c30e1468c504b8786412a82ec8a7041a231a0b4c38902d20d7a825c3c1122540e61e085e71e39404e1c3886b8c861a7242cc4c1098624da426c38720460d72271c4e310a22134485895706ee409434e81690b011ff6846830e89c7138c42c885d0ffa243c1bb90251c8e21ac34e81690af239e44ae47fd89c605bc812890e89c7138c68790130ff921ae1bb90251c8e417434e47fd89c6165443582ff0cfa0bac4888905119e37b448087fd2122241a3fec86b0d0615843fe816f0aaa15d408b856109ea068c22f85d69fef1a147ccc59f1f313fa680580349f3f0f2c27a4f018066085a67dc0db0eed21ae2718d0f10d63c0429b8cfb212a244267dccfb1e02243c45884e30d0e16544888ded120a233c48082ed21213c06780886b99ca0ddc1ae81dd10d53c06271890702de1a1c2638f0099f7138c090831c92133fa43d3486b86b20e5233bc4cf1d8d16063208e7889c7138c825890a89c7138c33b8ff70b02138c786458190d61304412881f121e244434e869f1a32190c311856719f6058429e85810f3219f43dc835d04c22422435c825120e20944238843204a391c34e81690af239e44a844e386ee224c1bb8677104a3fdc2718907070a0ddc458890f119e244410682ed10d62aa484b87b090d70ddc435852f11fd21ae435890107863e7c7448ae290d7177c40d881f0c3618142f1890c8c0b18ec33986691be2199a271c68905f240e4271902506ee391c0b4869d0fe615e4830901d059e181443580250a3239e432990678be617622c4c74f0d7d16062ca8907122237b434e89010c464202271c2f90d1220944878911120e37b4260890109c6) (ReplayFast.packedGroup 6 0x2d6c33849cf8d0e14d205cc061107a2f8461b8fe1061a43540a483230172273c69189c7065227fa86acf1f00c220f45f08c371fc20c3433e814902a646e48e190d5068220248e050d58cf219f4343867b00de348c8df8f051d0e43546f585d2a38709644b451c19e3e1a1c46888db11aa178408088dd11c2470443751bf80e23c1469183f115763a1a8dcca7d141a276c4c080e1025a035c66b86bb168a443c85ed1e714d540b62048a6a9fc30c345418a091a7e09644be4c37907a30dc5f04e9181c206e40954c378d221a2478f88c1186e054c45a85e714fa260412682410812231c5068a1f14d6199c0f59114986f1a248e291cb118d20f641e8c370722241261bc83d00c219f43448c370292051c0df8a7912fa3a441868a0923723f3c10a8101027e0a0c14d833d133a0b143e78f4d0812299a748c689117930de34488bd0cfa0cfc50ac34711ad273e61b8a150656273a05cc67b03820e4405c82c7103603242bc90bd0d3520f607e86930cfa1a2433d883d06ea3a1c68b81c1058e01bc2f781df0b9640b406485791d2135f6344867d06ea345c0378d7d1fc120f641e90df8cb617ca45cc8b913a6274406b8e40986f0ca419389c8907b0e4434e4061a3e220f403090df186d40fe3438689207e22ea86fc0fd0a4e35f47f090df0d0e1a248fa903ca37719f401580890036021486d8b470ce1437e33e837d1d0d3f868e281de9afb1a4c33e86890cf640b40ee8375027a3a1c68b8fe10a420b442518efc907b149c8e1883c986f47c45f0c905111307748e743e58a96330a030c3e523e246ec29386870d1219ec0308ba3207a4714290851f094622224e5c0e1025922e64ea866513952266503866513f5222629380fd0d22056c5248da91a7e32cc2f989fd0036014c51e84db1afa22621f2d1f123761a1c0a38a4907ca48045d143e5a3e2051c4b8803b237629244448a4301ae01dc35a875b117215fc5238687174617bc28d85b307ca28fa45cd1f1028e25c401d88891486035c03b86bd0efa1ad43ad81bf00da46ec2938a3d23da47e409e91bf1172146c2bf8a469173290c33c86910cf628fc28e848323ae44bc2578a41088a414424f90de911347c45f081dd186e47c45f081dd028e25c429386870d12473c09e91bf227e481410a89fd1132222445c520585b60e4c51782d1047a284a5f0cbe124071a1c481520192e21a1c206841f083217bc2f98a3f148628f433283f11a8244e402f8ad897c3136c5f051ed8be629225f0c6870d1240f45f0820b23d9437e86f80c8a3ff082c49d51fd8d0e0f3a793c4531e4e16c28fdc29b042947c629380fd23e2057a44cc2050d0e22628fcc687174547de0698076a3e303f48f8852702b21a1c3448ba3207a04f48fac347167147ce0c38866986f1a1c344903d020230da8f8c9eb237629248f8858b03fa03f434986910d1236a42f981a51486264c0c386650556219a8f8cd3f13f91e363ad878ca3df19942f9489984162262444c207111147b63438689147a27f402f821923d700cc1ea475f8ebe44ba8f4cd2b0b55479e52f91e580be464a8f1c419083e29628f0c6c11065477e23483cea3bb11a472751db8d82024a8ecc6891182040443f51d7a25e0e741d483e1090629ba8eac1b72181474e06b910ea39f1a248e751d18d0e1a2448b88b51047040443b40b98cfa02e486d838e80c301848e18822a39f22f43438937020221ea8e6c5791c4544fe8e291c30cf644fc0644f7797c224ea787c6930cf21a1c3488089003600b4042808b01763c3c30883d51eee12ca8e5c6910cce35dc8e1867b19960324252851ca393014c6a051938d0e350277ecefd019207248c951c78d0e25028e2c67b038606fc28f41578cf604ec28f81c302ad3c7e07e86930d0e1a248168f1f107546fe33e91bea38719ec03680710a4146fe86d80e6a37718fc2ef86911082251441e85e3128e44244a451b98d0e24da31fc5272376177c8dc85e30bce18fa415c2c70d3918fe07e86790d221a2441588b5105a2484492810110ee46fc0eb91c10c7e174c33485d507e2365231fc63f1ab547063488d770cce18f477e51bf8d2606948decda902bd46ee5f091b98d0e24ec34385e7122d44a60249128a36f0bbc87fc26306a516fe34685bea10b070c723501d86ee421434f90ff0d390d6e1ad87bb203943fe87f9028a36b333c2ee4e278d0e389a8d9c20b068e0bb45c451b18bba3d0c19b8684a35f144c6674f4385a23d0a8d6c377072546ae1b3834ea35319142e94dbb803e36ea8d3c6451fa943c68788034a1fb129c87e51a58c8a1a6a418c4371061468e2bd869ea343129c24f8e42a1b3072486c4fa58c8a1752181c3031f49467e26690b49543018c03280691541467634d8df10d39466e34a82a6a333013405246b3898216541e185ab084e1aca8c8c05d09dd1f8626187e0a1bb1864139836106ba1a0407b88490c212e6e2ce90dc966b464459a81851735465e2b084f4a32b18cc72151938d26067a8c8c18716692eb6040807f1759463e1688228a31b06b406d86d4a3170b3c1405189892e0fe28c3d0fb0d3d46161df85aaa307460c4ee8187130d460e0c28181131146066568b3f804232ca59acb3f03022cd28bfc205040e23028bec9570bc6256a8bdc5e712ad209e2fb8826a2f300f403b5177805a0f4a8bac0390121)))) (q (q (q (ReplayFast.packedGroup 6 0xf3c8f682a921ce11e25eac8f11a8e18fc0388efb0c3a2f548f5897497ab0c8c53a88f108460b746a387c7092e3bec8eb8e1b038e47645ea91f11a6a278a53ac65d0d3923c631f8efb23ae19e434382dd05c218741418a5f14fa26048fa83cf232647b432e8063088a115400f801b006e017c4d08a8914ea182c3e382a90196123414081a711e20e0c1608a529df7480420d91d714fa100c53582e123ea106454182dd1492481c77d829b2409481e24b851702720fcc01687c69df7480420d82e10d1229248fa832323ae29f42018a6b05ba187490382a9168e40b46568efb0f8d481e1499205849a2832900d1d70cf219f4170861d240229f44c091f50cba34fc6d4863f0ba60aa45358f0707fe2a0c901c14b0681480634482e1080248041ba8a3f0c7e25c2900c4170802475c33c867d0c3a4804532897714ce197469f8da90296174c1a08f07055148061918d4723ae0b7430e80710c7e25ec32e87c7092e480409c8efb22120fe2900c9830cf20a5414d896d0c1a25a42d491fb12f217dc4aa51fb88b63e228fac68906ea29225a3c03300422d1a8f8c1a7018a0e9c8c983f300be017427c90c104a226a28ecc9d713aa27446ea8c5a97ab0a0c37286c117aa1a1c52f83cf23da11143e089a097ab475c1418bd523e20a6c8f6825114012f5621186e50d821a1c34480cb007202440bf82590bce0944460893b23b22f528f8c0b700e218744ca899b23d7442465c4efb834e13e431f91eb025e3bec4d0841b12bd47ae4b1841b13b53bee02283bb0c7e475c34382830dca1b043158efb077a0efc49d4efb8f8237044bd462b8dd61e8437286c1018a02dc038869305ba1874141844508fa11ec04a87c10cba3a7c1d780ad015e03344c185b30c56259c2fa8e4d037a3bea31fd1d70cf20b7430e82831a7e36a4659804f0552006c010805313ea47ac52c8995136619743e38e25195a04ec2ea863f13a2457452d832302a6392c4f651eb85060b748eb8cb3009e18746d48d3f0552006c01089f5003e19f434482e1082e47ac3338a79222a052c1a08375148547ae65980210036013c6d486790cba1f1c7128cad034e04ec2ea915d0646270c4ce89bb238a275c72589f0938732cc0108cad09f200dc00e804f1b5234fc349867d02a60cfc0d28dc11de611144e189a9049e26ba4e1d18313861b0c04b898b049e264a4e1c6dd0dce43044e389cd1bba270a4facda90cf229f44d089bf0cba1f1c7128cad0276175427c89db22ba01841918a831c96054c4fa51d78c3a12a433391d708260ff420a8a6b130232cc0278a49004226fc05c84f92029475e8eb8da923d647b452f842112e947b602c9192a3d712a47038407084225da8ebc61d0952199c349867d0d0e1a2416e91d7079e473c23c82a90c0e3e541d484a11b320f5400f91e70501439e30386790cfa1a2403884a5074e464c0648f4f003e439c8f3d0d906ad475e52f842112ea34fc500824f1479473e3498687079e017c23c91cb87520f528e3c4a908fa265452a8f890f82112452b4ed185763b428e1c1711f952f5e35784771597004c1f04915922a2fcc611823715d9245648a824504722ae248acbd104a22b12459c8b317ae096455a48b3849a093c5654875922a21d408088b2a1430d8c0e3835ca12b095484a90a0a35311ac633516181ee05d28a6c1631a0d435620483fd15f1117622e85431e9142f600f91eaa0ff19fc8a6503f810a021c2b081a0a05b006c01582189e3f109c83f853a9e37187c6544f198452175274ac6810ba531f604280891e312b362ef840f18f90d960448087070a0d92560cac10bee2b3270cd031186d351e42885e71059285604480871d2922262ce91a8900313342ab47398062134c72991610a9d0d2640082a6862309cc186c0a305510bce2b8869a81ff0bcc07f831081730d2405c80fd0d261a1c186839b120a240c0808873034a1a244448374861b0d2418680b90d0e1ce449b8e19207d1ce61a48101061a02e403080fd0d263c6c50a834710de069439c89e91412281c2c28a0b1b52351a78dc349061a02e403080fd0d261a2470c91cf034a47ec4e78a089c330c8c07e813d02aa34fc6598da913d2281c4e38053131628042268128911304f46d481548e731a248fd43498d1222f405c8f1f11620e541a486891006231c1c088890b021a6a1a4c6870d1222ec46088b5078222f407e8323027a0d240aa87390dc632cc4e5805313a1381e4c0902d14f9351e28a815497c30a546a3488986ee15e478d90fa817322242f98be11e3e02e434886890cd6381c4018e190726076c16a8deb0192129486a4e19817222248e18be09c0f1a1c703883701721a443358f1f2406076c2c04e0781723c7c5f086910cd6040470c87e510e647343218e069c3307740eb881b0b01222605c86910cde386444489109c3302e4348866f00c2472c1868e19150629f45068153130242f48e881dd11fd3866348866f23960c3433d91c723ae054c0a38521141201444928957232638628ebc6910cde0c3412c91d6a3cb106c210840f14b2479453251d7a38e25ec4b4892512ae0f04203897523ca25da85ec409082a42f28e5c689118d470e33e86910d120dd42f785f31a2e172433551c18812280a8dfc4310c1546e628f84a30a41435633d8d669e371a4c3488f1b0ce13f861bb837d186f) (ReplayFast.packedGroup 6 0x12c7e780df0062007401486790d0e199432e85d30f8e069c1ea824d138e28346b18a0081f719f405880e905c21a240118375067e042c0258fcf01a6337412689e8804702c4025801d004600a407d8e7b0266035c06980cb148627ac4c984b1032e028a099c0b101d2273402582e10d123f3c4fe80fb026627ac03980df00620074343815d07aa28f447886b50dc62a3a099c10b03bd03ee06280b101d2273407589e10d123f3c4fe804b004600a401786930cf60b7407d81cf1576291c2a889eb01a6272451e88f102661ad40f186e3142634d41918d68939300c400e8f708267012c011802905ba00bc05880e90d123f3c4fe80eb13c203ec55d89eb01a627340d8807f007a018c06f803111e21ad435d86e30d4a04cc7bd812b0742060c51f84f91482264c1fd8ce3052a2e6a478d179221e0d143328a42826706c466b8d37025615a40b340fb8cfa0cfc11481568163012c039867d0cf602c409980fb037a055245cd1150b96199a058c04b0d123f3c01782dd05c202c409a8375045227f40abc237142502c63448fcf0096055c16e8023005239ec5268a53006200740588a0708fe1a1c33d83d51402105488786bd0efa12bc2238a050a6a127c24e8524816319ec06f86891f9e012c0ab82dd004600a473d8a4d14a600c400e802f0d0e18744ea83d5016223c433384a5153d02c623f82d70cb617bc45c80b10d6a45e411b910f0812285c2e58a54816317bc23f86e30ece08dc4e480b11443128c71140b18b6619e47f783231a7a02c431749c98b6629845108e410b9629b245cc5b31172172c11b89c893ab012c3448fcf02ae0b7401180291cf629345298031003a27545b986b508fe018c34383d514b2094453e865b0bde29fc2d98e4114ca127425185cb14de29ec50d81b9057e3bda5b9c04b006200743439179046e0d1450d83d50bde172c52c840314c9294e06b8a43049a281a526c02300521a1c33d87c71b1214d409b852482af055c025807305c227cc09a815a93e71a241ba8a4482af012c0398023005219ec29391f902ae04dc8dc8e7a93cb2764030404b803a32cc02549d98d0e1a244ec852911752766343852923fd23f628184fd13b118ae4f98a78847308e42dc85bb14d908e651085b71431012e170804b12f619941a282388b5318ac4af42398cca26043448fcf12d20074018868707aa25d42d488fc80970074018868707aa294c4f284a905c2298c09a896300ca0c8c3448fcf12d2037c0118029005e18741418975009629344c0866721fa25fc0dc8d3d0dca1b04716895f052a25b404081e50d4e0e7c11c8977222a25aa526c9750cb6260c2438a63026a258c19185ef0b6629344bb839f07c61d743b086c119ae38b469a895f12ca06445b54a4d826a19f45264aa1974625f2529c2e1003a298c09a80310cfa1a1c8eb83d50bde25d41fe8977149b172c1a049e585c20074531813512c60c8c3448fcf12d2037c018868712ce27948eb83d50bde196c0d58d3d12ea16cc4c186eb07fa34a44bb85cb12d60afc0f1822293cb259c06d82e114c60c8c06f82dd149a03a4075810b12c625940d88d3d0dda1df44f28a5312fd298e3448a6294a7042c52980e901b6008c014867d0d1212bc23f80c9039e0cfc531c37512e1294e018801d0d0e11141eb80a312ea11344af4a4d92ce036c25486891f9e25a400e8031004600a434382dd0c3a2934478865b1306121c5298779095e11141eb8975088e11344bc895f093e3bf40514a53930625840188023005219e433e867b050635343608a9112be0a54306896d0576079413385f712f2127c66680c90a9604cc07d4a4d92ce289e2c2897e93cb1214018801d0d0e1614257844501460f5c4c4844d13d923c601180290cfa19ec66581cd039203ea43acd6d095d18fe30e86670d0e1a247ca83cf1a3a18fc1ea803300620ea47228b73024a464c30e8b73005a00cc2228667068a0b744788e7b08fe18f41158875144e035c257877b0d7245e403b803b135121d63438689130225dc4b0896b0b7621d2478c61d0d2611e414a8b73073a00c40168033088a199c1a2867d05ba0b84850873902f623c44f291d112c1279651389e514d609445014a2799f629f24f2c69f071a32e48fa48f1834e37ac87e81cd154223c44f28e8714fa28b45d68a5301ae120c15c877693cb299453189d3136a27945268a271406035c240803b0572079478a4e87997233ee1288a069973035c24184af0ef6350c35c87c30b6616ec115917913ed23c64bd897712f225b44b989670906020c15c8cfa8c7f1a1c1e78f950d2619f434482dd0c3a007c00d805f013a0aa423c84a10c0e03248f3918a868b475c77d863f068a29f452c8a65081e34744bd434585c23bec31f88f10cf219f430e865d0ba60d1452f8a550816103c52d89751b52052c78c8340868b19e431f865d0ba60b8477d88f10d0e18747ca83cf1a3a12c42348f1921ce02246cc81390cfa1a1c33d83451be241047438cb8a1cf1a1c1548b471fd53c667838f0505513a1e343867b0a422e8c533840f12f932e64c08a6b081a2a0a5eac67d0d0e19ec29a90411e1e37c474348f18d120dd48fa8a3f147a103c68e89708c7f3bec33c868905ba0b8431f865d17aa0dd451e91931972007c78c463f91e2351c31f8efb23ae1a4c34382dd0c3a199c4bd8a5923ca)) (q (ReplayFast.packedGroup 6 0xaa44c5808900fa032c01c816500ee35c43e786b502fe0684503865d00961fd45078a011416112c2498a05092a368c4e381b90f4a0b0415f89ff13ee07040378ece8343042c4c5816501960a0c6b8844d140212a40b2810b1316032c34382830c7e0f3c32d8445141e1f04243887482cb042c4c580cb00fa187415480630d261a1c16b8283068a17bc332865b1132283c20a8409090e28045018fb1079e172c222847913ee1f0424e82bf0d7e36640d387a482170a6c0d08779021610548f68a0082171de40d0810b05360a544fc808100521a1c16e861d056e05fc04c8191032e027c4ef89a902ca196c6a089c91401059601d80e300e212a404280630cce129487e80771cae368c55d8a0b0d6a069c4e389ff090a1b8c37787a502ca0da469e42b78ef201c40d0810b05360a544fc8081010a00a403180230d0e1a2416e861d131226a401d8987003e027402c8a011392129487e91151cae282c4fb8077034e121415b8d26939327e433c860d141e3e242438a050fb70e843ed49878ef201c40d084a902160a6c14a89f90102018c349868705ba18740518445130e283432d8d41141e11cc24382bb093a1ddc0d38e56930f1de403881a10952042c14d80850052008c30e85df130e199c24290fd14151de60d0829b00461a1c3448a0308121de48e889a91313015409247798536280c0118029021606843bc898914020e7c01f840909060a544fc808500c605fc0c8819713be26a4071807716ae1adc4ff8b33038227dc3208d9493131024241829b010a1a1c02c8989140a261c1eb8e4f004e05fc0c8819721fa277c4d48a0b01c600ec29c81b521d5261e3438689088a027c25781250ef626a435c908c8ef3068414d8a030812120c085829513f2283c4c38989140a17dc1d291fd088a1de4257498980b21a1c74d498785360a544fc8a0f0342280c20484830216021401482dd14020e7c3ed8a05130e01bc85289f6930f1a6c478c49f1ddd1f6e22387d50bee1de63bc876908550686085829b052a27e4014867905ba0b5c30e8a071132197402583450c1a283c15d87db140612440d047db85360a544fc80850d2619f433d87da82170a6c14a89f9010a00a434986790cfa19ec16e82d70c3a02b405780d7140e226432e83450c1a283c08581a10fb701c424b87c723f6393455d81bd214228142a78a0b13fe1f6c4ef41a1940219745078a0d14060e7c76185b71f221d8a085c68723bd00a616e82e10052034c06589e91ad62622014c61d021600a40d083450cb617bc478829b1402281c8f691c091e3018c3498687050620bc5008a07141e0f3c20f8409088a11e45048a03235e172c6a08a0b13ee0afc4c580371f7a06bc4f4482f8d2619e41418293239e183452c847d144a298420482bb14aa471c2e58f890d7e285c52b871303ce42da0d0c02902161a1c16e82e1050606845038a591ad60a4c02f899b168e08e67c18d70834300a408580230d0e1a2414181a1047220bc4f689950f9e05fc0c38fc5136520be1498b470d261a1c30e828300be0f5c2228479105e35c44c4482f8d12017c10c81eb03c200943438293168e0f5c2228023050623c47e28d71131e26344c282b7007601dc35a86bd0e261df41338585095e20bc2fa899f0166261c6668537226d23c6141817f0f9e26341208992905f1614257899f08fe072407d42398d0e1a244f48a0113161f3c0bf81871352017409241a180521a1c14d8a0100b23a6c014829b1402016401186870d1228140d08077007626a4092809f079d068624086870d7a1df42578445079d00a608582dd05c20a0c1dd803f047200a414d8a07082a01dc35c86bd0ef606843ea8a0483430a6c03b86b50dde281c14a89f900461a1c34482dd0c3a1d943be85851416127c0d088f1088a20bc04e84af024a212424389a913be283c6d78699069a27fa478c679087e23c4306865b1419068629b854b0342277a478c43b197610fc019839d14062e6c115848307c616ec4fb41a183521a1c3448077226e1ad44d486ef00aa04940bf858b02ce28240728145138d00a614182e105ba042c11c803f0776008c34986870d12187423e80291336262c20a8293168e01dc35e877d0b0a267c38684a70faa266421d85370a96261c0d081a9226e3f144c247d5888e452a386c679134618342439051095e111c4cc402980460a0c0148345082a100c2f7865b140e29fc53285b3052628a45cd82bb02673e240998a6e805300fc3868029140d1c3601f86870d1201dc3e786b702fe061c3608fc51c5a26e211cc03f13d227bc6b58415131200a60148e2c8217199432e86790c3a042c2ea85d300de125c07d80b72211042e33283450cba0b740858f050456283450780331c4a280c2db89208217012c33283450cba0b74170810b1ad60a4c5a38e2503c6297c8fa8a89143e28b45358323073e12443ea85bd0e19078e11c892082670e842258b688217283412289f680971a1c02583ce81f71a2430e8e7b1b3202c6042902d0551012e33283450c3a0a0c222846921ce0a4c6b8898a8053445c361402381f60b74017867d016203a4170868900460dd41a0822b0b660c8c075804b1f9e187401488b9049a1a1c4e389df140e280c69a8483081239043768a010efa366c675402981f60b74017867d016203a4170868900460dd41a0822b0646) (ReplayFast.packedGroup 6 0x97e09c815700520b7417082830296298c0a2833b12e225844b981ad04be25a46b581e312be00dc381425f849e260432d869c845f04e40ab80290cf20b7417086650cba08bc1a285d31e0a052c12f43458a2e46049038a62845f04e40ab81d1045e01bc24b80fb068a34fc22081e2868b01bc24b80fb034e02dc33284a900520b7430e8283068a007c0108229088201340a882a9138627d2220c021195a13e401b81a70052258c0aa812f00aa01742d48dc0868b32cc12fc98112d2093c4b8422f8cca0d1432e815700de00a433c867d0cf60b7430e85d31e3208ac1178085003e0cfc6f88525196626044c1896312ee25fc2db8507123104e60ab81d104be180c220863f0cba1994037867905ba0b844f98a830272351c07d87c70ba63b02301c15700de0b84301863f13e60cec315463f8d0e410c59c462b83a2097c17089f314a229e43158139035a036c07d847f0946129c24f8a671a3a2a14538806914b60b04041844707fa1dda301c1d104be1106705815884bf074412f815c856f0184132c4f923f1078e34481eb0431055e0ab82e1005225ac0f18a1d0cfa1a2450983750682050c11c89aa83c719f43448a1324060dd20abc02905c2055c0f18a63027a273c12fc2e10052298c09e86871541078e0ab868905c2050c0a581e3137626bc1ba813d23f1078e0ab861d05c2050c0a5806d00521a2416e81e306ea04e407d823901761a4c33c86870b02388c5428499093e128c68e847314ce177452d85bd1f86254a11cc6871f0a01820f1ca4503a21a4c16b828313ca27f46b58293034a264c51180cd030e2a4402086c710fe1b0c6aa8f3b0bc6097c55441d78a0604ba0abc157005219f434482e105060d041ba8a63132627347258e0b135d055e014867d05c20d04085cda914c500f62ee85ee805300a412686890d0e008c01e810b024a0a5404280290cfa0b741708283144607944d7815702fe06440eb836313c227940718a450292078c51d82650dea37d20f1c9cd13c2288c33e838f06460d0469a806f1b2a1bac2c0847f1c461e84525849f1da229020abc6890d0e008c01e810b024a26bc14a8a2300520b840ab81658cca0d148e8415783ca02040fe80630506290c52981df16d6069c0e181c113c2291c51d848505721c541324125832e2622085c10b13d6034c014803d052a288c0f2806304a208dc5248a130cca196c0378a431496121c0ab86b522f2443c20481251479055e15d808105061c4c3d28267034e06bc2fb80fb148e127c5204125a3da28fa085c24d0051012e4ec8904807b00a401e824d132500f608580d7009600a401e80770d6e1b041418d711c5a11141268687079e28f2085c04b0c3a00a40fe82a90112008c343868905ba0b84141810b02ae08e40928019004201740f180cb1ae21f3c8b586b502ca3bcc15b8df118b50ade4f7818313cd059622280cb00fa018c34986870d1219ec53a8a4f13de11040d6818302ca279c303884914fe29ec16084930f4908e60bf87cf03c7266c33282511341055e0448687029e05040ab8cdd02fe1f3c4cd899d227e2e8a0abc67d0d120cfc1ba915d02ad042e025861d005207f4154806300460b84141810b1372261432e80cb0f9e45ac4e0817f0d6a078c4d387f50d35078e0bf807d0306269477989b1035a0b043d28e59092626dc42489bc8217012c0148283049a042a099c3af1959042e4c987cf02fe4742025c029068a1994025824d1485012e1a28029081217bc11b824d1426172c51f40298c3a042c0258133095200a41a284150cb620bc2f740298266035c085804b05262d1c344902d00520b7430e81e304720adc4ca910f0d7a1df4257847f090a120c4cf8fb11ddd0ade30e810b00960a4c5a3813303c608e406b86870d12017c10c81eb131a0adc4d184871a8212bc4cb877b0b7a350c35c856b9b261f0a15bc10b00961a2402f821903d6263432d8245134108e634384451bbe111406b8063132a111c88789990d6a1af43be82390cb612844d0843d17363c14122898c84731d6c4c780810cf218344d1870d1f12121c15d899f132e1e941cf856b07c1078e099810b00960a4c5a3868900461a1c14181e3047211343e7817f1f8a47444d9423981ae35c20f1c0d70d0e017c11c41338216012c149861d21ce04ca0d0c0cb1ae104ce344804b205a042c01482dd0266078c0d0899b0cba268c2498491133e3ec472641a18266078c05782e1004600a4025810b05262d1c14181a11ae21f3c222817f056e110432e87f50c0629dc2498a728c0712342258a60888329642258a6e8267012c149810b0d2618741a285ef0cca196c2d98b9b105e266c514847d14fe100c15d813314c9078e085804b005211044cd865d0cf219944d08689205a0b7430187c70ba63c140f1460383821a72220c283019635c4085804b05262d1c344902d00c619e416e861d088a11044cd898f132a199432e8081007e268430689a31f560aec4cc83a100ee1ad43ad87a51d86069c3e3899688831114085804b05262d1c011828303420adc220844b14b2289432e8a61007201dc35a87671da1110634386890f9e05fc7e291d1136d0ade34986870d1219ec0b2817f0f9d068614986790c3a2e6c3068f050cb6197450d824514f9059621e90510882031430181750aa1012e085802900c60b74170861d0506))) (q (q (ReplayFast.packedGroup 6 0xad415d8455163a2c6458b843d06f60e0c8d843e78a0e0f9a3bcca8b0ef21532393c1a7058212443938507165207245878ecb0f8701fc356472788ee1c9c040800f162e0fa42d98f068ef31d9c5958a8b01a6030c0f587ef1e9a3bfc59085b30b922cb42488e41163e017c88947678ece2a2a1fdc5d1094a0fea3bbc1cb027d1d9e12c8b1a8c070b1475f45a99e0a15363018b12867f0b440148b110356384468e8cb31bde2c7c00f8b29073e08ac28385b30ecd093e2d48b1d00522c440d5824f046a091c7088b2b162a2c6468e82d10c0232cc58f833f0646007c1cf822b0b6615345928def1652141c3b3ca93025d15363f58985066e1a1468e8b1f073e0c8c168833f00522c4470881ab00d608e41fe8b2307c61d8466b812f1a7a15342838ecb22b60b8c59481c9093e39ea2d4c029162206ac03483290b522c942418235162a093c1238b2b163234741628cb3163e007c1cf83fd045616cc2e483e3165a1d843b282c119ae4634381c00b1a7916a60eb8223846a2c520ebc02906ce088c0eb82c5072a360a111c24f1655075e1238b18805300a4098cb2b1636093c2d440298e062c840148223165a2c740988b191636054c5938767162a0af41938147161a06dc0eb8e090dd51d9e32d85c90bd51c2e59f86f4844700a4596822302622c62111c2d5072235e2006c1b700ca0cb40068d451aa635540088222801b002c006870a8e2b2c3419d8b1c8e1b173c34247039a7e32cc58980210dea064e0c98b148deb172c76083f48d8f01ac064463f876632b2301c24d163508e611c8603025a2c62315c14b0b162c9a301cd1d163e036c1d284810c060f8c6a1877b0fa9180e2d98d3f19662c6c589801f046a3db458a412d825a16a669f8b1284730ff411c444182962c9a19fc48f08822ca2098c1310b522c52098c029165a0b4c2e48eff162604b61238b1a80530cfc0a38b0d02622c6458d85a9162a054c59384911a3a2c7c1ff8f550ec2350c66b877b00520c8c1948b1d05a2180a014c06b025a04bc76581a7036e06e40438b1d16520b446f780c9164a127c014913a82630cfc2488d1d163e054c59383ff1eaa1d843b18d4319ae34a43bd8b1b02622c5415f85bd0656088c008812c8263347458f813106461802098c131025e2c3c0d380ab0372021c6ca8b29093e126459187d5164918a66ca822f845e2c5219fc33f0a06054c59346039eb232ca300cfe719650e0e783915d00de0b0c19d83830c022c321c1c6eb0f42457478385b303e60b2c1c181cf05d22efc59490e50bea2cb424986288c031804191854d05d218ac0e386028c5736648d08e228a9b0c8c1bd839106e22c442a681ab1d9634f2301cd35161d16a611d8b1a888312242418b23164a022c6f743458c3619a219fc147161909962a58ce284bf2c6c1298a8a8473347458f422f9a7e2c4c0c9c2351635059630d8f2a82af03242c08e2302731264335410b82162bdc2048c8282170ff42018b0281f72cd45b740e58a221a1205cca07140211344c54095920621cc08088b0809704ec0ad40438aba429a014c44d088e2c8a011c2e100520254531867d017225f40118d1723f1008e04a8029017225f4021896705ba008c33289811a8e44fc8fc402380de02e40218029012a259c1708a6300461874025822511720392025c97d12e21a1c3448f191e0a04944b48d7d0095039604a8029017225f44bd8977080a25c402189670c3a0394333863d04ca03ec8e2891a81cb25f44bd8977080a19ec132883d12c20504290891a81730254014897105c2010c4b38a630cfa053c0a4896106820cfc03781c101f6039405c84f9139d039633e8149068201bc24b8bd4812b010c34482e1012a0dd44f580e502a627ca072c2e10d1202541ba804313d6051c4e68e0b135e01ac030850309fe28fc52381c301c90256021809513d6042c0a98a448217382c04a89af008627ac0358061028e010c4f5867d139a0cfc28184ff038228fc52380e5894603ea04ace0b00860b8404a80e5028e269c11c89f081cb02541708e0b00d6008c349867d0c3a05641a0833f068a070407d8da919663b04154801f0882077c0d183591a3615d434d40958646382c02180230cfa18740a9814b138a0d0419f83451b5227a44d386930552069477989dd230634d46db8ddc808700a417080430646298c70582e100860c8c344837503a21a4c4d78095034a0594170868900860c8c1ba89af050602544c9802914c6290c07289cd0296162c4f940e595221b0c37386872222162c27c853513e502561708043064600a4085404383a2097c301815505c200a4301825f12c608bc4bd8a6302ae01bc011867d05ba187419f8043012a3c6411580e5006611fc1fa4095844a22e2021c67d04be0b84014860314c60cfc4b1822f12f6055c03780230c3a25dc24180e51e320894021805b1c89010e0ab82e10052180c531861d1e32257c117897b01b604e4037828312d20aa402185a9039e03ec24f91a112f22efc2248359012a25940c18d7281cb06ac06d86870d12021414a8989032625b44b2808101ca1ab415d89831bd6289a301c157068a1874301915d1b520aa2301c157068a04e412f822f00de19f416e861d067e32cc00f804d045622e415485a9039e03ec8d08385177d16a6343867b2081110631e90e5070603ea1a2c05103c5) (ReplayFast.packedGroup 6 0x4b60968c3905122fa2096c28b050e2f8a060c3a11dad01d623a861f19c6156c23e406d8cfa1a5a01bc4310053185c721400d85f20c7a005c4451b81000e001800d04bd000e0068a8b163200a4595800308ee2c542e585a8800700a40018b2b0cca002c25c40038016000c0368b17011200da036c26100da2c8c590800d15162c94204800b00522cac0018477162a1fac1698d950c26209c596406d8016000c04580379b2a15aa005cb21006e00a459580c708fe04c403681931b062c940058b23093e1a6a005c00d1516102409780031b16350c3bd87d5095e2c7c22283cf09d2158459381df001501b62b5822305c21a54014803708fe031c06080bb1656003454580031e321724596806d164a362424a8b29164604b438a822500ea2c4411c8391162e2c7415d85f70c621d2c1b7412da2ba348c1544075801a2a2c0698e4110d22c7a036c223001a2a2c0968b2900da01d458b4223801a2a2c23b8b150a9a079e8ac8d22826300a40638b2b001a2a2c09882e50cc23c4c58d824d042a2c4a098c00d151604c414e854c8263261434b403782622c540148b2b006e064c59685bd1642079c59286651969079e01b8131162a003454581e705860b8c14983e283cf04bc0148b2b006e064c5968131162a16f459085b31d3e2c8c2468083057e00345458b1703ce088c58f83a7196e0fdc8578e5f16520a0c033857f0e362c9c79f87788447123420a87da8327196c84b403782622c542d98029165600dc32d866505be0b845968b25057e16f4590812f00060e0c0068a8b00c6088c74f84a316462ca40418193163a06ec05a86d50e8e1d341b6862d1da20d2c2fa90d7162d00de0148b2b006e380c41582e4806f00a40988b1505b6093c5928441164200dc59481930d3d11062d980030446128c7e884a51659088e03882230191093e2d980030d962cb42de8b21092e1f1c111c02d07e904c62d9800d0b522a2a014c767001b04c469f8cb316362c4c010800d16421bd4111400d801a093c586400d888218ac592800d165200a42c18b108c5700a43158b108e2b06e40dd87148e070e9c67842d385a6172479b46cb96561b1e32c849b09711ab60358f8e8c53103c761436f858a08a4191836e8adb06bc77b43e5893e0f922a8c0b50f3e15b221ec443087a156c2a8456b962a11de58d823504822c4c69f8a8a87c708dc5894301860240148054383890e12442468b2516422c8c04587c6865b121c1608d44847301d4172422f8592356a036c06d037206bc5868b11029215fc593406d89220aec040822f047216f4036423981020aec2488069025e1b2a117c069025e1b543b287a50d6a10242d9856a83270e442c28b10825b0b141728483093e00dc5918d8b0ec61e8403a8b17057617dc318407585261532033c2bb216d00de2d980371516019c036c5a91629019e2d98483025e01a400185bd165a129c16486530d3217d458e80671b32032458b808703ce2d4c5874067857a01b458681b7065a0dbc3a287470dce1c0c05a4037800600a45888e1104722c8c24f8d950d8e2c5416485bd1659003624c8003025a2c647088628800b11dc1f04003963601d458a8003000a2a2a001c00307062c94097822f164201d458a80c5083e10542108b27163e2cac65b8e511baa16cc2e384f90a2e2ca45968b0d07c60afc0068a99163a071c587400387062c94001848116461214594822f164200dc8d78b26806f0e0c5928003090a2ca40e1800b8b162c42001c0030325001669f82351625000e1c18b25025e01d458a800500fe000c0058b0f038a071c5868b1d1a5e38ca002c075162a00141228b2a800b1ab45888383164a01d458a8005057a2c740e7858516510016062822f1642001459685c7196e2c7c1c18b25025e01d458a8067034e351435c910e800b0e0c592812f045e2c8403a8b1500ce069c06282bf1a8a1ae48878077163e00dc00283a707e635041e984f917021abc3bcc51716191ab61c18b25025e01d458a81a7037e06f40e086ad161904be06b80db025d1c9e0f6829304f508be1178b0d0396073434f43e787fa379a117c383164a120c03a8b15034e08bc58880db07ce141c59481cf03921ab658e8b0f1d960af419687c287cf0e0c592822f1622120c06d8e3f032508be1c18b25090601d458a822f037a070c0e08a8b161e2ca458e80d70a0e1f5a1f1c48f07c62c821c1c38303272a2c69f8b1300ea064a1f1c49309162cb459183af19e10e0e03a8b1507062cac062823d1bf22c621c1c075048a2c521bdc65d09710cfe0fc8280825f2c440148a8a80eb04bc58681cd037e2ca458880750296160c593412f867e04bc03a433f818608a400f8cb300e9075e0e4869e825f04bc2d981310b92172c5968b210922347458f832300522c441bd8b251a7e2c4c19f8b1d03ae2c6a1bdc491073e036c1fe872707c62c743b081c7039e335c7658db5165104be0618ebe80eb030c54580751dfe153203ac76716562a2c03181a70b6617242e58b2d1642124403a8b0d039607140df8b1d161e2c44160807f01a62aba03ac7671656172459685cb164212442e28a8b06f601d459481c3025d0dee54580c3045207ac2a6412f8ef22c4203acb210a0e2cb42d981a7018a2614191812f0dda335c3b28b450fa60f9c1f48b25164601d4201839d001e004c3568b1f0582)) (q (ReplayFast.packedGroup 6 0x178447d877111ee1eac4e28ee711f1288631e812e9233047468985611a1e411c0ee81a51d7a24624dbc2fb1d51260e78387fa905f054c68e84f68fd70e348d14747905e43ec34e45cf89c60d161c28638867737ac142860a866f11243e041299c1604a419b85cf0ce6054c19d814713061744385834518cd173e094833706760fc42e8870b1966006c2e7813b1b2a19a430d8dc08b9f04a419b81590a2619ca19dc3f10ba21c2c035866d058a1804659813d0036013c33985131dde056219bc12914420fca114c5f71891089e0438c428253174411481291faa456a094c229044e01ac58a8129038232cc00d80c90946174434d41299c1608a458a8da91a3a1c2c69f8cb5067605642e883370646173c00787470252313c5b18b85172e2f2c1458e4a82531d1c58b824714722f1c5bd8b9318a626dc3f581288e8f28344db8746962f2d641238b4c962b0e4c48842298ba2367411482d10d390a36392828c801f45ec492400597ae003c00245478a8e127c85a4b13890e0ad43174b0f8a42318c3418b0e9623328427a4b0fa0ae43c21dac08b076a25f226ac68509a713542698034876b0ed47634b0d8082061476e42e787220b9a57ec4e7198d2b6e2378e4e957f088c2508e6c955f25242948940954b022456d4aa186ee0d724e4c35713912a7e6448c3f0bee3202549cc670d352a3e02983d69517133428f4a8580a238c253fc1cb037e0e548664a7b8d3a43f434f4a7783820e441638f5d071d29ce539819c940b06740d2855d218902f68b08a05017a156c39c8c76824f049c7dd4a7599b22692539cf5702f920ae798837d105529c634085d494df11e47b3847289c3040425f83c309c129b68d0857c94c7295c2c98d2a94af17842c9918494a7149c0ac4a5182c634542c39048846308c46844781839205e20c4c73d0e821e0437e879b1a1206242c19048949f19147214a4d803645da521c163098228ee6829162945b32ec85a85209453017c6a0447785de11da513c4cd0ae23f1c71c851e944b457c0ba42bd857a0ae4604431584620c52511cf2f0a2a38e47534a1b8c6a0bca507c67d0d060cfa505c5791dc103ce079877682eb05d42aa4a0581ee05ea15fc56909560afa4ccc53307e6128c80a869a8237043c08d8034860704d418148b9917226624ffc1a9226d101e20390d48e7310cc39c49f58c2a372a302c6051a3127c62448aa487cf120c1f349ef8c3e3de24f6c295206527a62af8f9e93cf16747d249e5819645aa4f0c2e122a5277e27e913293bb060489649d98c2a44924eac61d217d27262ac8e7c938f065c3a54763831e1d8a4e2c615232905f60e2817c93870e1c881452b81c214aa0f9c1f3170518167b4860493830dfc81149bd8d1242b24ddc3a7076213d242bcccf1f2611e2308c60b0c22129442b49b99e8e3ea459d49b7893a3a7c66785110e1a170c2ea436f8a960dba4d8c05b1a21269e22f8e9d1a1e38f24d2c1b122e525fe14391748e3709e438d897f018e17541fa49a380b20ea422f83d285a7152c666410b85a6042c206840507fe2bd2169c2d3134610642088afa934731e420f8af285a70b4c63d49a1823a093a4cfc5710ab23f247c48e7c933b157488f499b8c3a389a4cccf1b09c515263418e470a9233924cbc63b1fa926562ba8e229317262c677498fa0220bfc1c28e7e8b7f164c2df498d893604ba4c5cf0b0f0526261d48f8685a70b4c6464987898e3fec6dc4189820206224c2c5ad173e25921bdc49b06f5260e24b806b058a32cc8c0860100362aec72690ee92ff09fc13c859d018e0fd24bec61321c125e62bb869a92e703242ba8e128ae715cc021496d8cd242547838633177d259e2af84ee92cb0bbc18a496382de40221a6cc09069a30524b0c5930b5524668cc8154922b082c838433d86fa0cf2478c82b0d3d22e630b8ca8916704540af46c9899a3a0a022c045078a1b2404948998a5233b23a3cb7717862d345c58bfd17fe1124094424384861d1a434c4831c7d20f632b8696861f0bbc187482fa1f6468c2c0464f8c9e1a6a415c395072643f434e482780e235220bac17502f607242a740c1891a03023f8c3b307e51fbe1688df68fd711342258c548fb701746ed444388fa156c22184748faf18d47ea47d39b1a1a7a057c75d0d6e0f8405780768f87038c36d479f89163b6a0d1c05b00ae068a077c0ef1e511dee17b8ec71fd11de630e8ffc8ecf03ac0bb476381d606f40bb474b80aa028a121c915048622ca3a3c9151166090411a8abe8e8b185c7c5471b806609e413f82cf08691c5621b8e0e8e1f11ac32f41658c3a059237bc3590fe11bd6017801d042d1b560e78d1887c7186413982a8823f047c1f146cb8786448a31cc6350d3918c630e82e10cdd18b631c8de48b570f0c2d5462b879a3712309d1571c3d16a63878aa88ad7016c028815a8a9b00d4086911288ff0bdc68b447784162e22220c61f05550cf617b8e1f1a260e4c1ca833d00b6084a1f1c21100190e0e24a845b087d0a1604588f0825b04b45ac8b4d050a2d521b7c1c921050b56170839285a7042c20a8afc857f109c73487e084bf0bbc10691b704c61ffc0c28314849f14cc74642398dba0412111c61904e618420c9c4371c2904c61088123063d04be16a8ef0800f121406884490a72059c37b8d370ede1b1421480070125) (ReplayFast.packedGroup 6 0x9bc4b948e38c3618d421b871503f61b5e166863889c3245c00c8925046223fc51388e711c623fc49285b517462bac48f86d706fa0cf468c88b505de1382575c61d05c2247c489891b124612fc6b085df15d5239e47188ff079e24941188b751436239c5d18535164a029c4898823112a21dc0478b64964b18d42598e669633293c2ce91b491c7006447f89250462238c513c571173a47348c348e38462249447f8a230b6a247c36b837d1e191b5e48d892311c6234425f85950f0a0bd434786d6944700645ba8995164d155e7c4855691cf006406380c512e5238e489889912351386489891b124221dc345859309c1203e5118a268b6b239c4718231132a006440791008a7b164c67b8eae8463245c00c88ff124a08c45d191cd105a1d1a118c91d163216d449288ff164a23a411884c1067a247c44a887711a2058c17a8b29124616541318f1706a6188c3a0879b209e14f2594c019067a19c431a843510260c6c18e8119021a438440d81ed13b1204e34082fb0c7233cc4ec4231923e225445a8813041a08c258cc5b5124a23fc30d8b25188e20b448f8895116a083400c861b0ac61a5c623821514122c6429a4b258b6a249459288fe964f43ec31c4b2580322d6c170861b05aa0e0487d858121752c8e21289c4813f3c6c011809f1e4607b458f8b218502462c166869c963f006478d802318fa3c8c33c86350c7227d41378d590d3508c61188964963b053c1cd4b1b999e43da146c28d15512c668e68746851b0a343d84843859a07ec421916e900714ec79c85f88f27383c40189d88b6b16d448946b3803219cc68c81cf0c2a2e6c8d08ece8b6b249447488ff123e16d431d86731a323f541bf85fb123a245c33985670c76130449184270d6614ec2ef879922321ee458c45fb8c2a16744e291a119762c6c21d45b5923a247c58e89170982248c49085950d66177c2fd86230b6a3f5488c88d1112a0bd464885f88bf716542138f1f0bf6159c3db8f3111a20bd43468792963b245c3eb83c309822484468859305ea1a342f291e8963700cc7f74b198bf2225258bc0190c2a18d433387e516ea1a6c6f88638962b00648ce4a0f80324402415c01910551ace21383c30d66417c1ec4861805e41f2421d0b50a8e384a2d5c5ab05ea3dca41bc6810d32183227ac2732002088a054c0a91d32015427a483190620d648a848318c2e10dc34c860e83273a0c418867f0ab610dc0c98e2b0aa5208e48b904b123d206e00c8dac9027208c48b480983be36fa401c5a3228d1f9630a9126865f15c428f42558796259a10fc2250ba902fe1cf83c480e3048473b868309e101be119896a80d73a84271402585ea087c1b4832e8033218440d90811eb6202405f807100de0064012834700d6200c2f786731a3218ec507856706ce0ddc2ee828110261a047548eab063a0c6c41b87e5042e290c170861d1efe28848cd88431ef2271a035c81b00de01ac00c802504aa3d84121498b8782164c4c54aff8b2641a255bc08f05212a8617c8aa09537178c7ba44418ab23a4a04fc09f08812a16055807694ef04848cb86830639298e11d8ab6944318747894a0f80e201bc4dbc59d1ef901b630c806d1d0925b63d387b10e761c94398825e9233131c651488f9c72406c75e481186ee40c480e46ad898645320bdc5751f7d009e356861102f6009c299811d1d52344c4db83211a161a1c10b80211332176440845e58bca254c2f389208bcb17942f1891e9023344c1908fcd150a23c407988712129101e2038b05223a323a356c61102f6009c2998ea90d06047468983211a16204469280f310e2102c27a869506fe0e040ab85f28c2305ec01385331d520bf434189b7023a0c846858211006a27a435689bb075e158440886950d02344c1908d2501e621c41cd81db199218441a8919a90e334fc53b8154902305ec47846ad823a344c19086871d521a0c340802702f61ab42ec8fcd0a66342c69f88f101e6055453b90948bb31a0434185d920d63a52356c5f30bde3dfc16a8a21236105ee08e8d131a162e42013c11d1a260c8468586ad004e039c69f815a804f0474754868309e613c42af8d0b1cea3a5c01389b70d0e05ea205c05f1c610d461668a0e82f70c8417e914100be209c0bd868105d61a0c02f81fd042e0d44447887112690d461dd840b123e21dc48e888f10220d42438ce4f12d920462ef8631001d102e255881110fe252c0b1888f17762edc2058870911f4774447487197722ef421385f30bde27144aa481189560eec2f38f27011a20441a8888f12da2542408c08d111e25b4442435182c616c43d3873b06a20d9c47840279d521a0c08e802709ea156427985331b8a0c840fe82eb1a26342c40888f5119623a447588ef11e6179c1df868f09860afc2d88a6311f21e9c47b8d01138a109464f44079536101c57f4811801e12ec2f988f511d223ac1df84ab1909009e685811d1a262044754832103fa0bf43408683136e1a1c1dd805f104e21c448c802713d223d447488eb0bce12ac793808d111e23ec4b6c2e10c3a18c473382a721ca17ba447c4bb1a3a0b847bf82d50c3a0a9c4c6896d236217ba438c871111d24664098034911f342c47a4871823a0c8402f83bb1a16344c4088ea903fa0bf434189b7111e204c8a0803511d227a448c88eb10e212ac0478f2708a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41e263dc63b0ce60dfc593866c912b2e4c44a462b897211d2091c2fb024618ac5b14b3387120e1c5994c798d3a15e45b94c7785ea43fa636c29b014903a60ae80e90eed319624c90f881d3057c074815c8e3f0be438f4c5f83961a7a62ec57b0d3527860b885550aa61a0c86c455582e21552491c61d1246278238fcb2d05264282350c2110232003232bc2f90e3e43222ecc67d0bb105961c081d902ca0e5c0e486570d41316e3b38ce88ae715cc2b887d298a70e248d14c4f82322d8a624c2f5189d2f5649182a4866304041984afb823a0032579c5271ce92ba630f8d90959b1a1c5ea4ab3959a2acc579841315f52b965728ae9081e3192623c11b049d30e61b388f08c0b351c2ef8604978f0e4c1ca81db14552f0e061901e97770e346c24b598a6a05725a9cd470bbe2c563338b150cd12c46320866690d70e2c435498d8ae238ea4c4c2f71d5125e606182e492473324153491fa23218c44c682d4923b19bc48dc4b10191244e2bb869e91ff351c2ef861d165a19ba474c0330042085a2b9c4cd0ae507ee0fd860e91cf11048b38fbe912b239c342487780b206923dbc6910cdd13de3ff8b528247048c3db43cd8232085a1e5c55f079a13c427783cb02350f362af84c911ce046c1e684f69087176c2ea84a3221520b61528353054d1ffe8c884f08fdb073c06447b7822200d226fc37107290c5625f8101062a137a3a0c2f71a261c7e3ec831a8cab133c5c546498c36311a2ffd15d0ba917e6323864901910d6e17a826318910d4e02b8218851f0ecc2e14231a2be2c420c6c6350c2a210c31c412d8ce62f1c68c406b924a08c434388ff123e04b41bb8d19031a01ac31c90251246314c45a828f11a217948d9428f86ee3cc41ad8fd4831b249447f8655025b04b443b8741112a23a448f88ff124a08c4801891318a622d45dd818d12461f5c2fc88d0831b0bbc047859504c60a3c3bc871f06a61ed40b081630bfe2474212818c8bf3400c47486151ffa24743598c391242246c2c9868d02f715a42618cfe825b1d0444a88e9123e23fc49282310d0e158471390031d42244c4918027116a2eec0bd88d11faa1b44096417b84c61de46e683671a3224842b082f506a6058434685f9123a131c0bd85551312401a2fcc2630b2a17e421387b71ffe34ca3bcc5950e7a1cfc3d587210f7216bc3ff844b0bfd1d06474891f105a23fc49282310d0e1de44cd8979123a400c43b88d112260bd45ac89210b261d0431c8923084e1fb441ec2f5210d1d06474891d10ee058c1b391630e821e6c41e4b598d662f0a41ec82d123a35bc3f6c74712350d6e1ad8eb28cab0ddc16a412d924a3f54321864106fa08c434385611c4e20f432a839703b22cac5ac82151a8e04b43f64bc39cba0b8430e8bc2987318d434384c50c721a6c8b78792978718ec3398d191872399c1bf84bd23522f0a62ac7e50d6617ba58dc6150c6a167458d89c498a708c401388fe989f098c6994c49884e130c0b18f450a81310e4cd806a987f017c473406b8d0e15840354c3982c619cc68c856706ce341a536c6730daa29b25fec6350ccd2fa62b8869e9087210c3c94a0b941614725ebc7a70f6a17f25eac4c51715222632288889797175c0ba4bc7839e407c1c74889886a0fcc4444bc3867e0a9a5afc579019129ee1c88a7a96bb2f0c5af8449088e2d725afcc5d089a2d7a5e1cb6118da112c62f4bbf86fa19c45b946538ca61a825dec5790c9d0c2618483d2977722d410688949773071c81a42318462204447f4bb782ee1d9c37a800c8e8f47343a34bad8b021a725cbc3772042391a4b9c37720620be45508fcb063646b481490c9052607b416181db0ec625cc13d433ba39a032200cc01906752c4600c8b10954b006455242278032089a587c019161d135600c84d489a700642694811803220421dac0190769184600c8610804f006401349b1803226c253dc01914f5046e00c811a860700641814973803225ca4c6c019131925f600c897c91e30064478454d80321532142c019050903be00c80ee972700647cc4b8b80323fda3bdc0190ef518b600c862c8e8f00643a34b85803234ea117c019045d04be00c812e82af00640ab4b838032461a5bdc01920752dde00c910c96e7006487d4b6f803234e25b5c01921c1160600c858096d3006487e43b980320ee25b2c01921850dce00c837296c7006463b4b59803239e25aac01920192d4e00c8da4969b00647964b478032366259cc0191ddd2cd600c8ece966700647724abb80322aea596c0191cf52cae00c8e569653006472a4b2780323932592c0191bd52bae00c8df09457006467c4a278032332a3ecc0190fb1032600c80c8806b006401a48e7803232823c3c63504e61e1a407c6351cda09cc3408e0f06c60dbc34d46058c3a18123c3c7930d351e0e1c490d90d3d16d62d1905689c3187c789425f8bc63582118c917046213842ad892511ce203c118892509c2239c471855b0c3623fc78985b5123e246c4918877116a12fc2ca82ef02023ab43c1877f0f0e1c8439d86ab0e62097c347889511a225e61be82d491cf006447f892509c2186c118855b195643cc4ca8747046213842ad892511fe186c34b8a23013e3c4c2da8ba30a6a247c49188b5112a098c1068a2b21962822407c5710ce6203a471c0190c6a2dd438a88e312f2) (ReplayFast.packedGroup 6 0x3a41b9856f986e1d1a1b9c39b072607040748a1505f20dcc8648cd5029e05042db856f07e212942f7866c8adf148c63184a70ade27d47338c5a8b6f37046338522883b0d040f58b0f01de3d341d9870d2151001e54e8b05152a2ac45468b0101c6001a193c7bf1b7a048609083270846105c20e8af48b4b42ac5978fa3188113462ce84d10caa00d21d1c5ef0976301a090c327024210642088b0482432be420f8c8481e700c41ea40e981d20e8c07940e9822a03a2038c439079e29346dd812100e230fc278441383ba22ca193c3270b4a104c20a8b068b4b2c0c20d8c9681e703cc07444398ac2158c1e740f383ba045407940e9804e03a21ccc5e711410d0e31985ff17350cae3588f7e859f0b3c56242df942a19c2120c10b00d5079e0f385b90b7631aa0f3cc190b6e3092074ca7f01d106865cd85ee81d30684195824103ce387c16f834301d1079e0d0832b0482043408c81e70c2a10e40ed86b107322d04316443983420cac120810d0232079c30a8f7f07360e541cc86370cba18cc1fc85a50872472c60345a581120dcc77444399bae169410b432b83ce1a240d08ea10c2a0cac70f831b0642335434082fd05f6046461b8b6b0c7a076c316860b086a10e42b2463d8c2a3dfc1cd865b21a20e5a195c6891d4218f40ed85350e1e016c08687090bde1854319832b13891c2630a82e10cb60e62195c32b0cd518f630a839b01e63dfc32d805b021a0e667e08396834306842f9800f07310b3e60c8409183909e61678278834317cc00781a0872f1834307808b10350d0e31889d50e462882193cc871906108457b42e59ad2463c1cb429d80ba0f52109c3cf0215079e53f81e715da084c70f829d05bf0c6c17d82410232387c66a8c3716d61a0c34482e50bca17641f68bc71e8604bc538429d9efe03a629a80e88427084c120c0f303b614d438740f381e60e52109c1e715da016c14e81db029e05045d186b1123e0e4c16f82130e4e090456b85e5154601aa120c3930686386451582df0b6618f42ed87c707da199c5b587090c3636840358eed04820c9a48fcaed03ce0a7402d8391123e348484a491f8d620e4410b802b18f51ac65ad891e853b2bb47bf853505390cae22b90e883cf29fc0f3432795ba2b220f3c68903ce387c18d8683064e0e4c5d185351e860caa193c1e719aa2bb470f8c370642046418d82fb16d60bf432d86651ad22e5429a815d03b60e4489e8327174628ac35883ed0bdd1ac65b6810b07521ac4120823515790dc65f6840917e1079e0f3839b0a6a076c1b8870f9a262bc21b8c05b15da079c29a8ba30d120e4c19581eb1a4a0b4485883710502172410b8e670c3a0a9c387892283cf2bb40f38b591a26432418e82fd15aa0e5429a81db15e10c9e0a0832696b32bb41708b59028a050414e4b8f80b636e25accaed171e079c5ac83278722053c5d18343064e23425c7c10d22922e3c5cac7771ac92e3e576866503ce0b8402d8ad705be398c5ac8391029e2e8c71a85ef0b661c241208add985210546174ad18a6a042a144cbd1169e0a246044ac186fe055a114c229047608f45684229958230d41148c5095830904560432b989a0cac11d824115b90cae5648253181d0c9e5c7832718b22e52193c32b064e2e625c7cb8f184d2db65648c2b081230ba578d10502b52bb665c895c95c31c8455b4ad79e020f5256ac77710e12a8e6438b07215610548c48c968e132b545648aa30e122bc253fcd3f15c10b960a78ba305c90e665d1853505cb30b463a429da29203a60748a7f0731068629a8ba3160e31d4606853517462c1c63a8d4f03420b941628c3083432e8c29a8b6d160e1a241418211053a2f3c34b83d5079e11941d384450f7e068254fcad7153e100c5764c31848230ca5e7cba316da2c1c5e78c870d6e1b0471687c1192e111425d4c2d980209345834c0d84a6315a603c40700d52f3e5d18535190e2db458391d313ca325c65a8b2e95c3382c1904a7f82ba29fc6df425984b20904616840918612b3e129824d04822f3a563cf25155103ce18e80f302a92b066d38ae10bee2b3a270c3cf09c211bc8cd4003807600e400147e9980e1fa46064ab395822b1a203cab3080d2c2e02e805f06412b5e5808ad70bee2c2a620cb2f1f2d2bb664a8c8b0bee3102572cae515da31cc2048c689137098c44d4ccb90fe23d446d8a431295319663284b8997345244b98ba3124a23844a4894111f612fc34782f51972255a664c4ab126932e62ca908886a3128c1f983510af920961e0906f19dd15ce4128572865f13341974ca9811202141544ca18abe2682577c533098a259a058c61d011202c2573d18b06721a72568cae715de17dc568411b822e436c08d8c8f860a09c45dfc36321421d9a4a1c4c712863efa5afc05b1f8129de1058fe48fe734948ae87f2910f428c090840b14ed081e1058207110d2c367e48e9f13192bf62bd8b5e82471a0c09149e986ee2efa4bfc0d1161921a6065897e83cf0b840f345a181a621a210fc5a1043d01c62b080708e730eac57e42e7858e0b9a1a8c55b0e710ce61aa835081e70ce4079471b899227a2310c6210e3515362a682188ef71a243bd4c8d8366355a4e1c0c3138514ae01d852a930f1a1c4c34007836a001a188c61906212dee8188b7a99130eb488348e7818a239a640c6890262)) (q (ReplayFast.packedGroup 6 0x221447089490bae25442b48cff0b26256a114c851121630e4114460f8bde2c5a306c1750c2205d430c8ffd0c173aa417585d711ca242c0bd88d711b2237443784c32242164c67e417b920e21cc2eb890d120a164c0bd4175800e05d22ebc5d711ae1a2c46e45d78d1a1a3c4a34229928a252c2b4822886b72654507417582ea244480185fe82eb182c306891106b626542ff82fd0d0615640ba811d0bad0d6e1ad89108c1b182c40989108c17001c75485ff9206224c48588cf121a241447282f50d1a164c4848e0c8be314a449445ed8bde0fc63f28e5f219a38841f8435b8d1206341ad45e990f214a443d45d98712470a1f7c3ef13cd173617c8fcb0ece031486c86528b77241c79a890e8b73138436b843c8b6f0a8c41145a5811e3c9a2a1c901120e243c48684ab084e2d0a21ec635087a18e2292c06b05461492074c0e9126914968be85e916ce14945da8183179a053c0a6854302410cfe19f8954867b131c2ac833d088115e64a3852912791496440887b10f2262c43f432f9436244212cc571099a0cbc3e9869f0a4a071c12c43b78aba05bc1b183b704e213522abc9010786240a2a6c5af1dce164c4ac4543a31216921adc89310e6233c480890511ca241c1ad890e89c31b4410e869c899f183430785a30875075e0bc81c703ad010e2bb8042894b0c4402a83e2887b37dc34d441d8036102a209c5a500d5102e01683d521e9101e2a1869a87e315f438c43ef8c8a46943f7869c865f15c41978c5f0fa5063631a818d0d350fae30b8d90874740243b3827b818609ec850433d867a28921bcceeb2312199a19fc8f504c6228219ecff522aa239c2eb43278766334c8394319927e226c47642df8a6a2022151c2a305be24ea13cc6171c2a09e430542df877a0f0449742a3877e0f0449342598a26155a116c64b20d908a6665893a83e320ec294884081d30f0c4a040e785460aac30c833e803330cc63a823b18ad001e53f80190f7a001a00cc0e90032039c5ad874681cf006400380e903ba009c08a841302aa3ac42f9851709760c9a00cc0190dd2001a00cc2df000e006475540e59b1e1efa00cc01900d616ec18c840b1a461a0407285f304b1039660385ed1c06177200cd09d000f03a40038e1f0c26006410780e516b60cac0f885ee81cb001c70f8019041e039c07482f70c261a240138ddb01ca42cc0f8c2f70d1219dc2a641db9bd21342072c085011602ec3154019867a001e00380190b72285463e867080eb08a43f48c1304a62aca00cc5b7000f001c01380e701d201d407280191d3e32d40ed8321063a0de423a8057045a2d8a0edc5f103e2016c6a081db00d507c62f880e501d20c6c17d837902322dac03583eb0972076e58e81208033039c03a80e5000e03a41f780190642432418e86830d020bf417d837916c6084402b85f300d631941f783f108ea048428b851302aa076c89e843d1df217e43108ee281cb02240428a150ce2466c1d1401981d2001c1f880270032016c6a084b90632016c1f786890fb217cc10b81f100d60394090401981d20fbc00c4075800e009c0738cb5083a01d4190831d1a460de42f9806b04b31734090407581ce009c0038cb5083a01d474f82591a9e016c203441d8036021404584079a8211d212cc0e906360bec08c8b6b045b0fac5074075800e009c07380e90d120fc41f784b90032353c02d8319045a083c2688ddb00e908b618c805b1a9e0fc425c86890dea2b5c5c98b8b08ea1334671861721a50066627831a800f009c2ec85b9004e176425280e90be208b4003805f042201ac20385bb04b1001e11680270bb2129407380e9099e432418e80bd000e006412cc39b197e107200cc0270bb212942f8822d099e039c864831d017a0bec10b861f000e01ac0748681080e23c4270839b06fe2b9c00c841c800f003c7e685f11a9e17fc03580e9080e2b948e58a7b141e15e45848259000d16ee81584b8899f009c11683190bb212942f880e701d21a243ed84cf0fb216ec0358b1d0b4916ee81584b9180d133e3ed84cf1e7a16ec1b9839b1a9e32fc23a422d804e1764252868906361a0c11685f1048517fe65f837b0d35176600d802d0176285461b84b90be60f5460344a5894a16e63a380e8894b03a42ec85b9063a016c25281f103d6419a2ecc31b0b7317cc2ec44a58d120c64077810d17150e8e50a86710c3e3c42073d14901cd0dce2dc8524864f0f3c60340e78bfe0dcc01380e7064e0e8c8648b91063a0de419085f1097603a4319806b042204845b1851707d605540ed8b76864f17fc0738373004e0c9c02d8319074604343198689041e0ecc7a843a3879e0e8a193c5f10c6d039e2ff8373064e0c84864831d1a461a042f985d50bb20b2425285cd02b6057c0738da28b9b432419080e90a2e144c438869e864f009c2ff8373097617cc1e7863700b60c6431e806b01d20dcc25d8689064e039428985cd0d3518f62f98c068c6f0c6c12182fb1ad118ce81588e907e917fe2ff831d0d120dcc34185f3212a3d0c1c945ff804e0dcc25d81190be601ac1cd814f064d16ee0a781410a4116e60a2851c86e70dcc170833d06e616de17082df81d20b7c3a3441d883a0c743418d66883b05040a7852286f32c2c413437381d21a241cd839306e6387c689861305ee11fc09e8379029e107463e915886e7) (ReplayFast.packedGroup 6 0x23a400c8175097a452409c89871746240c487890b1db201aa00cc00d2292097c08a886b18221a240388018822b003417b825f027226544358bbb1e6e003417b868904be04e47458169132a41cc1a08143022905a60068e8b023a14d209cc25f001a452417b868902621bd4474813909ae17b40ba413993120032098ce1f0019045608a811f8bde104a08ac00d0d120bdc745811d0fb503be269877a8137156c6f14019831a0064750407191c617b200cc635080e383a006c07105f23aac00c807105f22854344809b001a13342b890c906e60ecc32b400d803201c417c8a15001a0d748508387067601c40068aa11221003604d801900e20be450a868904e209b400686a1026203bc1d98afd06e50036038809b04da09cc00c82f9142a1a240068211052e04e462991cd14421f2408f83ad022a0f5208fc1950aca246c23a4115994232040ca409b803201c4344809b099a04545c78cd4822b1a2403882f90032026c266857112e605a400688e9023e05d204dc071022a026a0cac5331d1d05a6038811512e60064197809a822b0454038413980e225cc488411599aa2d7c86440e9994639c428f401980e225cc03882f9142a1a2400c80e920ca05bc2ae836303de068c26a84d31806182445c83b712c503a608a80e900e200642ec8d3f05bd047e3398910822b342c038411185c60cf2085c635163103a666a8070803301c417c8689003205a483280e9122237b45108111003203a4488899b0c3a288434480711bda0be4832820f023e1fcc0b48a1506c605b40ca8035054e1c7c2c0810b17260fb42ee411193361874149810b0ce618ec09c857c8217179421c8ba30a6a17bc2db8c8681d301c400c891109c618541f88a6d0bdd006603882f9142a1a24074810b177e244430d9003022209b400c86730c761e0c3ed891b0afa19ac24f829508e90066085807101d2244417c8bbf0222457466a82930bca400c2f78ba30a6a0062088c0e900e2244408582f9177e0964088811484b301c450a863504ee10d4098c10d023200d2088c1ed19a9042e074807105f2285400687f302222444339863b2006404c3c1857d0946246c2ee806b0a6a34fc2cf8feb021504462f28071022203a44889003101e21644878903121641dc035411180e22444006809b03da17b408a40e980e2096417d80e9191e044417e807104b20bec34482f901d2323c5df915d142a043408c803517260ecc833411185f2285434481310222225218ccbd715510bee12c807105f20bec5df8b5f00e20be45df915d142a1a2457d810d02322e4c3428cc700660ecc7be83a285f70964038800d05f63464339863b2026026c2fd8ce685f701c43f9809b03da04542f989e6822b0be408a900884b30964074811d05f60bf62b28a2085f703a412c807105f22efc13986a104da028c08e82f9177e17341ac8525023a0f3a13dd0a102ed0966038891101d204742b28cd505f21a24750809b19d207b408ac27b176d03a6864807081370be41b190a1176d01c6038809b13de01c4074811505f6077412c832085f703a40388649122105d666885a680e303a404d82fd0ae603a417e809b0aba01c4510891080e303a41e182fb122217fc68c86730c7616e43f785351086177c0ba8ba300e216dc18c8c3c85f7221c074412d8c9a192c064409b81d204b4755811503ba0c8417e82fb01363ac410b443d95fa2e0a17eceab022a077419082fd07360e54502805718d904b607489110c9211ac30e899b0a8619cc68c812d039e47341c782c70879150e486890711ca233c480890b1206178c2c984c10b5511ae07489110c92150c23586730ace04b4687890b120e239448089031126243c2608427100511ae0748543122219242b7890b121a241c47288cf1202240c449890f0b2611aa2b7c0e9122219242a18d0f121a241c47288cf1202242c48789050b26109c41e454381d224443248689031911ae26084270d1a312221ec63b218d096604d8e3081d303a412f856f087a15c450d869f0fa6071c12c443d84be10f4339856701d234642bd838f058e11ac1b3890310e623944678a43120d11ae31d91cd1942268434a90c6887b0f0c074843d1942240c485806b0bca14bc2dd443d8786242c2a1806a8787097c21e863907860b345cd425983963be412c43ef8c2a2dc21e1c25f087a18e4163833d8bde1f920fcc1f91641048e1bf865081d303a4091825f0ce6346431d8a21039e0c7c003838e863f187416e82cd17aa0a9c235866a82f71864322817b149d097e0038910845318643228a4f234a1a7424f83810af905ee20386968247001c09180e9122219cc68c863b0b721fbc5cd89031086177c0bac90b174601ac48786131db1048e013817502f603a468c86710ce6073c1c780c70afa261c08e833d0e36048c18f417b804e24420bac00701d205d42dc8b9a82eb03a42f983ee81d3001c467817501d217c412f89ef045205ec472425f878623dc47788f911ea23b447584bf0a52097a2f8c1750c2205d42f88a210ab2182a2f8c1750c222442074c60d0c1e03a4471800711ca233c1e1c5d705ea242c481861f0be20f0c2bc85930bc6184c8f4461f8bae240c2ab890d05ea164c6f98613897e2412074c60d155e23ec2eb81750c1e183447089ef05ea25044ab895b129203a457f460f8c1a183c11488fb10b2))) (q (q (ReplayFast.packedGroup 6 0xb5c0c583ef02c22564812826311ed09661858bfb04b20fb2102c20511450fb645181d91102023c4ad84531e4e1dc42ef87ab162e153217dc2fb069f003446142fb927a076444088a308f62374176834f128e15e417d434f90aa1d1c4ad4259877e2482102c47b1fba23720ecc953114608144ac84e311ee098c00688c303b224c412c90531b9908161a788a3001a230c0ec847b11ba256c58b85df040a3f7439687ad07da254a1a7c6870ac20d3c750895a869f228c0ec8931001a230c4ac84e311ee0d3c1b38e2710aa256c0b28bac869f11ec46e82ed04c60d3c12c895283b311fc23d885503b111fe2b188a312b2138c47b8263001a254c5fd847f09c208544fc447f9bc6256a23dc8551055084e109806a81cb039409044758d722792235c347117911662a5914688af12643f64443810237f21fdc82900660fea21ec43122fe082c445443592f23782218d17f1141104e2048002880f025446883471169000e001807686eb02541ba43f180d2020c2448d44840f081c45782051121091e1238ad887db3abc7e185b087c714642e143cd9e9e389433342239d0a1a0411143c3801a22a21dbc16f1ec60e5633e8362871b178c2c985c086a31464668431b8b8e3baa18ccd0f1702393a18acba7017a0c6a188c6e30eb6141c2478acb1ef50bfe4308cd085fb115c22c42e98382070c34f40c7818e0ba2079c01d01e50b7e60c848f1841025616f809510a10bee102831485bf0254415890a83f72d9423c4095801a02540438807103e3ebc40b820b1a8e07ec432809483f72d6c3fc87d705f621720b9c5b7079e2fda04ac0950223179c035409f8c2a0c4204ac82b1162044441583b710d605cc04a899b013e24040fd8905239a1fac06441fb9206155c44c820b20dd05ce8308172812b20ac1db811103f6243c2ca82df027a2394105898501fa0254299835103290b7e41583b7022207ec487859510e6241416f890711ca082c4c280fd012a110417e915f07290bf62ac8bae85bf2394105912120ea2aa20fdc639071a07ec8e68b2d18a907ee31c838d05fe07ec4718995165a12cc1f741fb8c720e3431a869b0c3a08942be84990bde2ff2088c82b11620edc41582df0b9e21ac449820b11ca0bec48786150c6a18e40fd869b06ce10942b3811112060c6450d8907098214ec3cb879d0f561d0c78e85ad1b9a155c2c882fc86332394177820b120a2c6c25f853d12190446687811085f72ab413187a706321cec3118f211b9904464358b1b02210b7e41583b710e6082c16f83850c723f8a16fc89311ca0bec487863906ce0b7c04a8965130a1ca42c8873b228a276216fc3eb05bd0ede4158910849b17247ea4247848e2b3c5318ab4848f091c11a824d15850ed60b188be8767058c6af43ad9b920f4c27942fb841a0bea1d1cccf10ae11ea1cbccc912490e562ac84c7132a2f2a17fc2ff070a39aa0c6c345031905a609e8fd506fa05a21c7c43103f50dce2fc8ecc86cb36a4659805308f90d4668e815a86870e3448d433d8c6a0fbc31c869b039e246a19dc5e50b3a0d0a188c62d0ccd09e62fc803682db05b41b141d984f2076430b8cf50622283a13cd0290ce2185c8148395073633d465582c707020cf419d802f04f210c4064433d8c2e33d41888b28867743143a286991d050cbe2ba864e864f14d45224321863a26c2108c21114cd0c760198f408623185c09691be860318d431c8c5d1d420c7c1c74193886e088c27a867f03250bf61308ecc85f725b455442f98776065216ac2e105260b545ad861d02460e040ab42f7881a01aa16fc6870c2a3ff40c6410b8c2a2e6c8ae810a852717bc195412785da2cdc093833284fb178c2df427b8ab2250a13bc34714ed02f617c80bc84ab132412a427198f6346212fcaf3174509661068778844b1854536421f86aa20da0c9c8310325085e0a6882e831304040c440bd810e02f2108c40314b5083e86e869e83df0d9441540ef84e60c4407784a5003a008422081ef0d0209ec74241ef84462afc21d41db8c463d7a0d1cb9f1f1905d61df806a8227044c43b4173870a260c80741699a1a427c87691150a4104e62b08ff08263270413e411f977a10f208ac377164104362b88e4681df0c4402c83e280e30724064401982be056c0df813e801b00343de800d003228541c2901119aa43244c7900f0ff605cc0f5811901de3c1a00cc00d22920bdc344825f0032262423f813d239a01c4339863b0cee08942b8810d1a261814510861d0e82046418d83b50aca076c044808518fa2df469f815d00d63fac28984430cca2a7c40c410d88fe19cc09e8e1f022a367c2e2856b0a1e26f2038c00d003242cc70f4019801a0bdc8a4801900e2344c08681190636083c08f881f01dd047e00682f71776097c00c80711a26047408c831b144219cc34485650afa0d4469f849900d6376c568407184be006431d800d10d60bdc5dd8689026223a4038899507e60c0410b801b0191045631d82f7043e0f3418e407184be006409888e90c7619cc00682f717761a242be80bb09460c044be4019801a097c43582f70d120064689861d023a043408c831b1dfe083c1a08327028a050c038811f13de045208fc00d05ee21ac77f834102860514344811f0e720eb40ba41159912047a038c635067a3ba41cb40198bca1a2408a800d05ee) (ReplayFast.packedGroup 6 0x1b9c88840bf817e14940f340bf984212b468e80be895b0ea424e8ccf0a7a32ec2a284ad09663072256c4f9095212142a18b8d095a1614255853b178a2d3c0c88e4e8a8700e428b818f1d1a2a3a29ecccf09f21274222845508be30745a780d1090a14ec5c68d1d031d14ee03e803916f203840dc86af21820ab437282270d8220cc5e240bf958a149466784f900722de401d8ba90a76111422a845f183a063c5a780d1171a061405f80928a7732ec7df83ce8a4b46bc60f841f183a115463341b58a36333a0cbc03916f2061407186b50d6e1bbc360819702cd06ce01c8b79175206145628c1710a643a460e419780722de40c281b50366308460a849f169a2aec0cb451d9bfe39c2288c03916f2061c0668b8d035614442228d57106514465c684eb09e73704633911a89d700e45bc91110dca1b04419844518ce161c610413380722de422d8351169e1b0c36286c100fa0334373870709e62ea4275814b02662e3427c911089e7033401c8b79030e06a40ea44eb80722de427581c90a962f2427c851509db44445c644eb983201a401c8b7918420b7c0d7829d0d9a43041568b8d038a2e12269c03916f206040718c1f09a636cc56284e7182d0d4601c8b79088a116c4198b4e869b2e1424a803916f21bcc6d7835118162d1c163834c86a306a41a844e78752014c7dc44d380722de42c58c1d08ce034c2c187c31842305c7178caf183214dc20689fe894b14dc657446783a200e4529435181b207521a7c9df20aa36ca18ac5391e8d0a7627e8507094a307a147c153158900fe01f91f6848746bc61041e79a3a2b120cbcc0910d2302a0c7cc1d158a107c1678517183d054661282b51815053e65d851c823b27940658e1682332b144f290950486353c5a740ed8eb61b8c1f08013025502fe72489a4817b111422590631bf62e1460d403980d6063c08e80bf029e2f140a28b8d02a22b14069853509f200e460b8a13083613cc61d8c23183a125c28986590cca37041478c21184a302c0768493056a2a645d481e7032e046405e41e78ac6197a0cbcfc5048d063e08e8151124a047401c8c1709e630ec65a8c1c823b00e460b8c1f1c162b14075c41900d500e607580bf00722e8c60f40eb823a03ac23384650307284c34b40eb82a203ac092c2cf00d5047605f83ce807303ac60c84f9023a05445628039029e05145e28b8d0b42307425d91cd096500e608e84f901d6306405f8ac5024a307401c814f178900e65628469169e115460d850f081e308c24483a500720fa42d985ee80732b140658039088a01743ae86c10f82024c141817f03062b5c18a8ba8824b047427c80eb183204945e285a1069d04960a7811d89f204740758c19017e307c2928ac5081a063c0f38c1d0906162c5e2829d0eca1af44f2857f169e30840cb81250386001c0ef429d81d6306405f83e1073a0a720f3c46908aa2d3c0ae8c1a831f03ac60c80bf220e0ea460d815d169e271c5e285831842162c6338c1c823b02fc07940eb80ba350405fc4d31832079c1d384ed09ce047460e8e0b158a035c05f8c1f0a222e3429d8a130b1615fc5e28c21094642bc1f984f901d62ea44d28cd70d7627948bc8b4f17a202141a88c4681d70174043818f01d62d5475241e79c162b1408e8c1d017e307c2698c190a222e3460b8ea323a61ad4371858b03ce2f1427c84ea8a77104420f8c17158a149602e8cb28a2302fc60f811d183a134c60c85110a3315fc61045119c5e3a8c66f44eb934a1d8c5d444d3817e307c08e8c1d080a01aa0f3c58b0afe2f1461084a3198502fe05f84450a66079a05fc11d183a13ac60b84f309b214cc0a88ac5007e474c35b8753017e0f1460c83a109a513ce20a81511589079e2758c17023a307426c84f3183205446678ac51836105401f91d3088e0e840f344f389d6305c08e8c1d09b20ff41cf811702a21d2c5628b4f007e474c22681e79ede1ada08ec11d03ce305c6e084f302a213d661d806a89e730642798c1e84ab1e3429841e7823a37042768a13029b12ec259849b0cbe308c2ed81e703b1047608e814d183209542338d908943090c332824684ab284c4b38683098a18fa0a6c11d04aa307c0a68c1712ce131427a414d823a307c0a6814305ee2b120aec40d0a1d05360a6811d1a3a05720a6c11d183e12842348455169e306c0a68141158a2e3420685030a1f1d7c4f244a1983e305c4b38ea3098a33143b1814118422ea45c684ff14ea277a08ec44509d6305c0a88ac509b204740a78533178a128420d8c3b1846125c65684b90cca0c7412344f5995a3064279c3ff00d51286069803f00ee1ad435b86e30ea602fc1e28c19073a004c24b83f309f2145c3e28b8c8543284c34b8059054211c475a824685930b242508da2864340b419044d781a221d404944d582922e32022c44d00890a3e288828e89a7333c60d44cd98461c0c34d44c9835612960a58b8c891f0e9c14e447f850611ee1438fc11811114e20c8423081a305c611870318310fb634c8c14869f05145c642fb8a2a2e32149c9bf0d2d0a4648d8fb2851b0bbc1068aa904c60a343d382d70e7646ac1c9406d82de01b212ccca5118d0816260907683b324344ad829305f6256c0ec9003126107661a789530616228c0ec8881011e256c5fd825909520814396872f0e421bf47ec82910b1a)) (q (ReplayFast.packedGroup 6 0x119c0e680f90dba134a07cc705069902fe60f808b00722de407c8ac5019602fc60c840d13ca06ec5d481850f86065c02284a5182d06ee07c8ac5183e02fc60c840d13ca1aec3c784250376308401c8b790a9606f46578cc5182e13e412ac4db0a6106f621281bb1842152c05f81c3093e01140bf8ca32256336a05fc42501f206ec6108ac5183e00e405f8ba90a96337c0ad40bf875e032c01c8b79030a1f0c27880bf182d03e660f803916f2284c12a83af1a3a305c26d839d195a32c416482fd028e13e45c680f917522cec6db89a481f3338c2ce808b037a2dbc07c837304ea438a1cec25500722de4509804502fe06145d481bd028e333c07c8849151605da07cce9f199e022c017801d01f203dc28f84d104c9095601c8255182e139c1ce42559832307c0a38b8d07fe306401c8b7909b6140c12a8f550166430437687910a61095626d8254882744d466c89de873b307c01c8b79183a01140bf81851752051c28c854b093e1eec66d4303884a06ea17ec03916f2307c1648455182e136c66782fd1516308401c8b79183e305c26d8b81122e10642c184cd15890bf629b803916f2146c2a58b8d175206c44dc42e788b60b2624e84b28517034c0668ac5047336a45a741ed81960a3a0ddcc1f183606ec2bf8c1c837712542598a1305f9063e3af8076818f02341448bd10516302c1618283008a284c0c780c705c6001c433418f85062f441458c0b011a1422092c14b0a21031e21c8e008027079c022803916f2010408e89e50f9e111435a86b70eb634b40638c0b00be00e45bc8125184a352c60c8629073a004c7da8dde824b126c32e84b6818f0a0c02f847a808b011460584d7158a08e4209805f00722de409280e3175203845c680c708fe1f3a063cac500be021c60e8a13059e107c0c783a71452307c1fb8ebd09ca0c0a022c4d700722de409280e1171a08e402280c7050606ec167818f074e40ac1f941bb89ae031c1418ac50472104c02f803916f204940718ba9010e03845c6800901be011460e80d1008204744f2844508921ae460d83a916ca11640f68c21181212142c28bc505920b9c6128c150376110a209c4d7008a091c29280c7958a00e45bc812501c22e340718ba90472011460e808d0f9e0b3c20f818f074e307c1f98ebd0292031c80d8a73111d049611c8045183a00e45bc8041024a307c20983a9095a135c562811d13ca1f3c22286b71a5a041426c8ddf0a4b0a0c04682470a1340cc14444d79a3a08e2266c147178912b620280bf1831104e092823900722de40208c1d09ae307a092c239183a00e45bc804108262b140928c1b0892047416784211baa1332092c4130472001466781248827149c11c83bb183a00e45bc8153178a052c5c684131832120c2568c1b000a022c60e80d10b0a308424f836f17521424255806a8a13019401c8b790082024c3ee8c8d055a1fb460a44ad89060194068804100fa11241d280931bb21b0c35f86dd0dce1aa43a7810322220bc421585050a12166c6f944138472054c5e28c1d1baa151211ccc1d182e214c562806b0822307c0a9858d1789011660e80d100722de402084ad183e104c60b841109b62b4c02286c3002608e2209c4ad183e307401c8b790082104c26bcc1b0892120426b841f03cd104e2568c1f183a146420984ad007214940da81588a4b104c05f83a703ce13c6045803916f201044f2811d088a32ec22c8537032e2ea2209c4ad183e3074068803916f201040468c19080a120c26b84450892306c04583a90b162f14292845d08b2151c7a48ba909e214dc2a18ac5032e104a2a1c3a9151d149660e8519183d148e0a38b8c895b3074068803916f20104256852309f2150c60c8525182e054c0028bc50296306c5c68449222239240494525890614922a1c0d100722de402085130a2e30845c683e101c21b943608d2d15a6024c0828c17088a13640298dbc8a4712b460e80d100722de402085231832333c60d844901261afc3a7854302a637545e285458b0a30822a1cccf1836307460b884b0a6e14f4610858502a62f1229ecebb09461b542be4523983a00e45bc80410906148c60b8525889a0ff426b45239a3a12b660e803916f201045628853182e12b44f2811d0d6a111422486ef1836022c0028ccf1832148c610836f1e922ea429b89dd032e2f12291c585062213545e244ad983a2b144298c1701a20b3c05f8dd51836308476f86c30dce0f84254c3a7133214d21f0c03916f213e428b8e91171900161d484f900722de400280bf235e145c6108b8d037243043728cd70d821aec4f28ac500a6054c5e285331f0620ca002c005183a0f4622a90e8800b0f44562853300090f4606884a91832120c01c8b7900820ea427c80770d6a1af43ad877d07c2004c1e88b8d0a2a30842c28bc509f20ea460c84a901a200e45bc804100ee1af43be84830d6a1d6c1f0801309aa0f465a28cd7090626947bd8ba91842366c22c40059d3a2d3c06884a90752306424184f900a60f4422284ad183e00140a3812f8b162f12002c4f91832022c01c8b8d0a46318c0ac849f050a0ab40028a99036e2ea460a854b05a62d340978ee2895b00e45bc815302962f145c68833035603b435f44a9875212a427c8c1900722de420282cf183e014c4d381530a660f445a78bc5029611144198b8d0d86) (ReplayFast.packedGroup 6 0x73c07c8499166a30240e8800318360aec0098aeb010e02145d4819d01f62d3c3ef844b0fb9004e0018c1b181217dc60b8c0b1a7e2f44762871d0ede373c060401183ce30840e780f909322cd460480ab183e000c60d808300722de40698011081a114c60c8c251f2638bc15d84f91fb62e32008c0d300722de401d8c21039e03e424c8b35181247dc35b86c100222d3c0c3809110d20a0c1448c0b00260b1c6bf8c2280231adc69686b50e261ae4069803916f200ec03181cf09322cd460483670006306c0428c7123ba2c9422b8aeb050605fc6128c13055a302c033844304d23b1400881a903ed03e605581bc81a3307c01c8411080a305c60c80bf9c5e0562055cc21015601ac06880bf04720b3a068c06b1842000c60d80ab18321224034808300722de424c84b3097211140688c17187610042648c230cca19646058c2501b20ad436686c1106608e2068cc21093212cc25c806b015630642328469169e04945098ac5081e197c61140bf80722de40c38044817b36a456240b3829614445a740ab8a26128c1f980210072001460e8dd5182e32cc04ecac5002b105403540058a26128c25984b907e614f42ad89bb0a69000e00a80030156090a001c09d169e000c5e2803916f2061c0228005182e012400a90e9088a04cc5628c3b023902ae0018bc5013a2d3c01c8b79030e011424a8015199e0f8437286c106a212ca052c0650143018c5c6814b1589027604e846308c2060a04ec003178a43a460e809d093e151204ed0e9183a000c5e28005182e005401c8b79014a027427c85130a2a30645c6848307fa379c66c9110813b028404e8ac523320a0c71e817f009a43a460e848300d202940018bc501b600e45bc836f1752067c03f80e3035215742be843f039e30545ab8c090c0e3bd46128c0b05820b6204ed0e9183a120c0028c17073e01a404e80a50ace000c5e280db00722de4024842523a6390435a875b0dde0f9c345836f175201fc07181a903021f440b38daf0d4a327426182ef0b3233f2052c003178a43a42a28c1c813b001460b83fd0141000e0018b4f013a125422d84b2813b307404e80a1002a13542418015013a02ac0028c17014a2b148e986b50dc61ae406b80631ef630841b7828517520ab403f81b11a8902ae01c8b7901c21352052c153002902760028c17002a027435a91d3051d027627c8005182e00543ad86e307ce306428983e11841000e00a8153013a13e4046807d000a305c00a803916f22b1406580a5030a2ea4001849d075e144c28b822718422e3415683e101c206e466b86af0d76124c6c08c2519e2308a001cac509f2001460b801500722de460c8c3b00061ad43ad86e31bce02cc16f90c105f5029656280cb00722de40028c17009201140528c3b017a0472052c045013a00e45bc8005182e012400a8dc10a26111461080931c920f8204ec005002a054c04e8ccf1875027601c8015000a2de404e8ba9030a054c5628c170092047422281b2813b01f400a803916f205245c680e107ca30840dc809d16de0ab46678c1905be141c0f686ae813b00540a48b8d07ca308401c8b7901c2001460b8c1d013a02866678c18813b0ff424180799ef6141c37687651bcd001600a803916f2268c5a78005199e30641e88c1d008a03440c38185178a2ea40a98ac5059e000c35a8149171a0c441f28c20802b065c01c8b79017e2d3c60f80a5088a116c22f8c1d182e005456291d30d6e1d4c8948c19036a056a00ac0a5017e2d3c22f8c1708b630742228c1f00722de400a8c1922521d443ad91310b1613345c64015814a02fc5a78015013a01e200ac03916f202fc5a780a508be305c22d8c1d08c6111400a8ba901c6284c05580a102fe03e46708bc4815700e45bc8c1f09b60124208804d00ae2b145e891d30d6e1d4c69683c904162d2a052c49f00722de400a8ba901c602fc5a78c1f025e305c09680a7014a46640bf8021158a36cc3e1843b0db202ac29b8dd0825b00e45bc812f182e012424f80151752038c03f80bf169e307c141812d0042013402b843b20a22b145e885370bea018c20c89ff178a0a14156826f1812079413387170d721aa48e9839f183a0b9c60c412d825e305c24f803916f200545d480e3017e2d3c60f80a302fe36cc36c86ef01f22f140cc81bb087e14dc0b380ab03621b6c09640f980722de460f80151752038c6d986dd0b16307407c81cd08cd06ee5099098825f02fc5a78a131e06117484c9154825b2e3407bc1471589005605f8b4f011600e40dd8c21093e152c0e480c9002a05fc4248179005e007401880f72192028c05082d31cd6118c13682c7105900560968c1d183e02fc5a781bb1842127c2a58f4b182e104401c8b7909b601240e4808b01920b245c680e11b661b6437087130eb61d648988c191976099422283c5002a09ac3c08191025d09ae2fa82ad069609d41358c08859302fc5a781bb184244ac0c88bc5025a06f660e858b183d06ee0968c1d0afe307a096c0bf169e04b40cbc303184104b622d808b0a96072422c8383006200842d18d1b014a04b473640bf983e00e45bc808d017e2f140c38303008a308424a81971752152c0e48caf170a305c26d81bb171a03846ec8445145a0dba0ddc54b092a14740be843f04ea1e4c7144197817e2f141818c2100722de40c38045183e)))) (q (q (q (ReplayFast.packedGroup 6 0x4e0638029002200240d78003183600e45bc809118320a2c1f880130dce00fa048c0c70052000c60d8009091606bc0418a130156145c1f08b8d19ae019405280b4802700a401c8b790022305c0248009035e000c60d828b07e2350c35c80b28017004c06380290006306c0088c17074200e45bc80490012122c0d780ad169e002c60c828b07e202446a186b90ed210a41de80b380ee44bc0608ac48017000c60d848b142602ac1f086e50ed2002c21440ad8742112c4198589085102ae6568021092e3b246ba8dc0812300a40018c1b0012122c0d7808300d20a2c366401380722de40088c17009200240018c1b00262ea407181810a7202b40824013818e00a40018c1b0022305c1d0803916f20124004848b035e020c00984bb0972111424b8c1900d20a2c6a286e70eaa0f1401fcc3b02960a7427640138022305c0018c1b00722de400980c5038a2e340708091169e029401c8b7901c200a40018c1b0012122c0d7856701061abc27c8507183219cc1fc4013818e00a401c8b790022305c02480031836002424581af010602ac009803f169e02940598ac500c6351435c86e700ee30ec1f08534814b034c05e403f818e00a40088c170006306c004848b035e020c01c8b79019a112c052803e8027305c0018c1b00722de4220891902ee371400e80df0146004a055c087016605fc063802900722de40088c170092000c60d8009091606bc0418ac500c6034c0558d45083630ec36e86e718460f846e081090cca32b471b830b1a3e091a059c0c71b5202ca063c0c7183d02b67d489dc805302b427c8029158a03048c08c1881830a74004402980e602b427c8011182e000c509806b083630ec611849707f202fc2e384b5184a00a43f882c10576305419c8c08815b02b401c8b790022305c0248003183603045c680d1158a036406d8c191876063a06dc2ad092e145c65683f900d600b420d8e1b184630542e382c1184903660e8803902bd03460608b8d055a004460b803916f203440718ba9010e07143e38c1900d60ffc06d40d181822e340688c0b01b2302415d837b184903660608b8d01a2302c1568011182e002401c8b7901120dec61282c1182a072c3e38c1901b20d3c06dc14b183d036601c8b7902fe061c5f08b4e81a30acc15782b5182a302461280891b61030601c8b792222030456284eb0471030666b86bb015a00e45bc8011182e012403980771b0230ec6118497097202fe332865902a100460e88039002234740aa401180d6284c68e8ac500222ea405f8c23018e307c06085371ce205f445c84bb0872197a063c583001103060358d1d158a02fc61180111752034c03180031836002424581af03a2020c70e8c19018e0f7c06086cd0da61da43d089f1088a12ec32c862f1849031e0358d1d158a02fc61180111752074406080031836347456280d300c6002424581af01061542060c0f1038a021c01c82ad0192126c61282b505820aec6058c15181219941ac8ef313da29ca05fc423081e307c70e8c1880232b14069803916f200440018c1b001206bc29c89dd0dde1c040ea40ab8006306c004848b00722de4031803b01a601dc35a875b0e9e15b415680c90936125c6128c19074a44bc8b685690c4e10b2008c03916f205fc0c391dd169d00260e88c210156000c60d8009091230642408c1d091a30940088c1f00722de405f8c1709b6030428d8cad1ea6245a060c03903a20562009c091169d004660f8039017e305c20b8c230636146c0ac4009815630840e880090022034460e4011802630940558c1f0012114c562801100cf347460b4011802630940558c1f0012114c5628c2107fe105c60c8c231b520c6c5a784f90a3613ac5c64009802630940088c15035a02ac60f8c210006306c041803916f20024562803b01a647dc07c86bb05660af43838c0b154a019c0e48b4f0b162ea414a8c1d03021f0c6388c168013004c6128011182a02ac61081d10072036400480c7057a03ec55240098156307c61081d10006306c01c8b7900ca00240348b8d1832036c60e80bf182e136c22380c081b701a460c8065171a146c60f803916f238bc6568c171ea6136c41040d9984202ac0e8803901b6033406c8c1d169e302c042822f01f707340ac40c7802230540d680031836020c3d287010472019e0d6803916f2061c0ea4013802230540d680031836020c01c8b790582004c60b8067169e010406680c703ce03e603180f8818f00e45bc8067169e061c0668013182e004460a82c1035a02ac60f8c210006306c04180c7158a018c2068d45183214ac7178b8c818f019c5a7803916f2061c0668013182e004460a82c1035a02ac61081d10006306c04181591c5e306403486cd0d8234fc0638a9081f3349c8fb40678026305c0558c1f1842162c60e84991895004e0088c15058206b40558c1f0006306c041803916f2136c0098ac500ce002404882388183000c60d83a100722de402483c50ea21d5c3a786df0852041429b817f030239c45d4409188963762033c0031836020c0558c1f002230540d682c100262b1401c8b791b522d3c066844b007f4784366401380c610640698d27007d004605581d10072057c01c8b790156307c0088c1709b630840018c1b0026309459e8b25169e021c2258dd901c62ea2009c03916f2004460b80491842) (ReplayFast.packedGroup 6 0x2de4070806509b6000c60d83a10092020c225800b078e004400b86df0416041a008c00318360e84225803916f2136c024800b04020f1a005c03916f2038403284db0006306c1d0804901061d443ab86a50dbe07fc083400180122f14000814700122f140008c19158a002c2068149183d002e01c8b790076004c008817f0016000c60d8c19074a01a40048bc50106284c287912f015e2d3c3b28d2d03221af45d4908d01c603543538103181607fc6708bd100ae361a009c01300122f140008147059d004e0048bc5183a000400980d701ed004e0018c1b0016306489787650d7a00245e2800100722de484680f68023002c0008c1900122f140018c1b00722de40088c1d028e2b14167803b01ae063a008c00b00122f1400080031836306401c8b79028e2b140a48c1f02ba10345a7912f23ba1d8460b878f04a9002e0048bc5000206fc60c803909f200440098c1f09fa30840ef800b183a331474b81f10bd220ac0048bc5037e000c01c8b7922d204fc75e801d1752394c0c280a3169d002e60c8013183e00040048bc50022051c562840d00722de401d81bf09f6140427c800318360e9403480830016035c60b80770a521ad435b875b0d8234b48b68019027e3af406f8ba90d4a041c4bf859905e22d3c35587cb1c9e1ca439a812711aa45a46e440199832004c60f800100122f140088147158a103401c8b790076035c03b86b50d6e1b043a7800b182e284c09a8019169e393c56d84710d2d00660048bc5000206fc60c8003183600e45bc897f08922ea48b889f0802700245e28149000100460048bc5000205240088ac502fe13e460c8039183e103427e8c21006a007400c8013213600fa009c01b00122f140098031169e307402c800b182d00d660c8c1f09fa30840088ac509f2306460f840d00122f1400081bf007e45a400080f500722de401d817f00122f140018c1b18320e9403480832136004c5a78085032200c45d48c1d01c6035c0058077182e1ad41d586a503c200d201fc25f183d00c61c58b26802700245e28003183630641d28489008a279424c8cc50d6a2d3429b86990e9e304c216401180122f140a38001983200245e28b8d002200042818153183d00060088b8d183200046108009178a00e45bc8153183e104c03340019832000c60d8b8d0002004c372876913e214dc37587490d821bc40048bc5038600fc5528c0900821a6460a8047175205dc3c0801d00622dea023c2b903623812020c17f0082011c5d4404182fe00245e2803916f2021c0c88b69169e302c02080cf0125011e0048bc503862a94604803916f203846fa83ec807f30640018c1b074a12245c68001007e0fa400986e50ed210ac2fa86eb0e9234b4360801100722de4070806900122f140418a13184a304c3138d3f17a2011c35381e100f22ea40d880a1012205fc0818aab04060d2c04b827f009a2d3a050c115182a0db41a5828105860e4a048c0090fea2f1203cc0690006306c041803916f203841d280470d4e07840048bc5038612243b4842b0bea27c429b8079182a06dc04881df00722de40238d2d0d8200245e2817f0322040c5a78203012d02461b6834b03ba05e203cc3592171004e0018c1b18322e3400083a50912004401c8b7901c201a40048bc50106284c86089cb1ef626948ea81a7064630845d48c151a7e2f44023801308561dac35481e103ca302437b8eb9169a0b341ac8eb7072215d40bc80e7009b0a646704013810e2c940018a130bea004a01fc03916f203840018c1b074a1224509875d0ec21da466b842b1ef626948ea85f518422ea460a8087164a004e60986f706b207e2008cb8d1832000c60d803916f22b1401d8011007e004c897403f802213d401c8b79158a00ec0008b8d01c2000c60d8c19074a12240348083059e103c61186c7184a00a461081b91ef6371c37286ed03c21da43b2842b07d217d460986270d5e03540658c0b169e0a5481340299426319c6308cbe802313d45628001171a000c60d8c19091200245e284f90a0e308400882cf07be103c65f8cc5184614dc36380bf13e230947c8876c802300e45bc803b0006306c60c84890022307406b80770d7a1df42574011983200245e2800318363314633853708d227c45a784750ed5002e0018c1b23a6035c35e877d0fa9000601c8b79171a03840018c1b183212242228001183a002c60b844b169e004461d807918ce3082009c7610eca335c35e8a852181004601c8b7901c2000c60d848900122f140268e3d16fe054c0bf8ba9183e06c41ff85031b6603b436c400b971a000460e84451832002c5a781e7019600e45bc80e10006306c24480830976319c2798c210a1e06e420786af017e308a005cb8d000230742228009178a284c8ee819902990006222803916f203840018c1b18320e940348009178a020c2248447169e305c02c8e4f1e062dfc0bf8199175206c400580d701ba2b146058153052a0a6c60f8c0917a2140c00081e51b8d002e0d8803916f2038460c8009178a000c60d800b0dca1b9c37883f102ce0ab429c8c2103862cac2538c25056a0aec60582951811002e0d8803916f230640048bc52182140c60f815305410026004800b0b0a3072005c0c70052004460b80090006306c01c8b790016004c5a780cd089620cc36186bf0ad21b9c2b691110141)) (q (ReplayFast.packedGroup 6 0x20623580a280ff048c19780c880e31264038407d8bc63eb203dc8b710da023c445404391762b8c45f4027804e2072015cb1f0f0d009e03d807f010601f40218845004e20e472d87970f3a1cac37f802b102a00341bb882b100a202c73987e71fba1fdc0ee8e6f10c500ae041807f0086211401388391cb61e743a187e3001a2012013c043108a01fc041807d004e201410d8e270fce00ac0c586f91a021cec29f87e30ace391c40a402b80862114013821b1c4e1a1c03f8083010207440558541193e14fc25e883f0ace160c299802b1c8e1a7c0eb916f175502ae01388050f2e1e7439587430fc620541bb84df10163f744318e6f0fed010e0068805008620543f1873f0f72213c730885b1446218a021c00d06ee1524086883f019e1f9c0b78e81008602ac1b040cf900a01fc03e821b1ffa20e408086fb1ce503362e48bb0814318d48e68a1b0c72317459a84ce8023004405080ca8023032c04a80110d0e00ac180891080571a1c0658619001a1a5c002801b0055004606583eb0196186471385330d0e131406580ef19a200442ac914f09ee2632008c0cb04e61864116820f099e0e2434c80e90022088a065cd0f0196034440f80cb0a6603341e5899f0a661314067813b13862bf450580c8819f14cc26280cf0a3d034672383770ae240c4067c9c315f9033629984c5003e00bc0198305075a046c56685591619032e299800d012a13143438ae903f2032c06682a9019e043c19040cf8d0e00340ca805f061103362998ae90e960c640ca40cb801a025426286870d2a1ffc18484ee818f18748e68b2d055503161da88aa818735ec155404586ea07645ae88b7008a234a015c02b0d2a086465440a18c32389a002c0a1170600143268afc818326bc34b40bf83d60d4a05ed15d1fa60a92059c5e30f5102be0d085f2815b40441c2900f1f4e0724055caa50d39029634a8ff28147025446b40a18176192c002409da39a1fac43580c8812f164c13b820b0bc62e82033c067101d00de01b888881272dd43a340918616101a03cc0bb04f101de30a8bfc80db025481b40378c8e00da034c33b001d019e8e686350c72317418f8b2d067901961b88ab880af18742ef8b1111fd0136408891080972a9c82d90ce809302541a388e0808f0efc2f3820b1f3609da022c3470442000201fc981007329ac2018a5e805322fc45e8029116d00d600688c680531f844624019812a23141a388de802f005c30d855b1e26085430d80190e2a00a42ad8f1306ae10cc16983950d2d00a600c80350ab600e401f80c302e200a422b8552806b186c2ad8034808310f44fe403f8072404c48d403b887a2fca01cc0190e2a186c00b84e30ab629ba01ac01b0e6e102a014c1711fbe155200cc019086e156c30d80291e26005c34b902500630dd410389fc8053152c34b868906ad006630d855b0d2e19ec2ad85550cfa022400c884d1235006633d8c03002e156c30d8a6e802f186c2ad8017003227844f786970162008c01482a504da2a9448d866a8053006430d855b0d2e27bc05889e1002e00a41368297052100a6011867d0162186c1ae8b250cd612c45994019802e186c2ad854b085e1a5c33e90d906be2cd41b14017802e156c30d8ca70a9d005e0c989ef06ad005604a83c2802721ac30d866b06861a72008d19f029d002e2ae806c801317cc4c08a0d049228e2002cc790d35000e0e48a268003002c56280010006306c041803916f2001460b801109f2004c610848b0012106c20c84151846307c60e8517092e2e3425c80e1037202fc33286af01aa302a004c013184200440028c1700722de40058ac5000200245e28a13002a0f8466b86bb23a642344f28c1d01aa2d3c24b8dc1181611b425c8ce10cca046200ac005182e00040018c1b002a11142238dc1183900560088039000a2de460b8c1f09b6002c0ad81370096000c60d80131842122c1d08ac5007600245e283c50ea21d643a786bd08521e7c4f2853717522d445a740138022002c00080390a36144c0ad401180d6004c60e800100220fcc1d88005182e002c56280390832307c6e08dc50a69004e0028c1700160272008c005182e002c5628001092e005460e400580020e9c00284f907e640548458000800b00e45bc800b158a018c0008009178a000c60d8083000a1c0c612848d0022307406b8013002e375428b8c21171a0f8407081b90dca1b9c769832d08861b0415682b5182a3024605839105c60a0c14a8337169d005e0088c1d183e14640058013000200e428d815a8027004460e800100162b14035841f0952307a008c0011b8200047c98497007211140098b8d1c3a004451484b900161282009c0011b862d3c24b8003183600143818c25091a004c0148c208027002c56280cb00722de401d81b90a7643045d486e5030a476a002c00b158a00040018c1b00722de46118013183a125c7c98017171a370c5a780cb0032108c60f80051b823084222848b03720f8429d86e517521bc418a401980722de40708c231a8e002c56289e50d6a1b8c09591d5037230546108aeb2129005e0008c231a8e002c0048bc5037e38bc00b86a3045e425200bc001092e308c6a3800b00122f1455d90948027308c0058ac5084201aa005c009178a054c68e800a80232e04259400b80122f142918c1f182e34fc5e882390072) (ReplayFast.packedGroup 6 0x10f2018c01f0d221a240f580308047470450340098012008c2e5801514910026011800900be1724703806a80bf19e42f985d28047002400f86930d221a2405c8a350186017c05f8a3108fa008c4c840c3803e02e44b7825113f5017e02f81e28173095c004897b0d261a44344824b12d2078c05f805f08fa257c4ba8023889a24d2004c00f0046007c00440618be6260202ec2331355014e24b86930d2201ac0878e51232613e402e80610525008e0108022807f007c122823f12dd00c64168214804701ac2f9803f0be601ac00f8689092e003c4c08a39021e043418e83f507e613e42898517150e276c01185d1047a287a011c1b9003e28e406a80630d2619e43488a890baa0ad424980f500f60a4c66b90c08043017c00f86870d221a2410a831d1c8a0f5c23480c2803f007c079806b001e008c1cc401f803e437c01080fb02062602010c0fb006219e401080b9202e2cfc4c04021803e03ec0188eeb0bde29ac4c08da906f6014a00fc0fb006203dc2f785e513022a24659801f00423db41fb8a1f14d616f40ec40f7820202e607d868923de17cc0118215020a1a2410a8d1d1b5203dc05c4103812a1802080c0fb0cf21a242ea8cbd020226040078023042a0412080ccb3004204a207dc101006203ec8f7868700d63e4c0878535021903ee0188101199e1a4c34880fb020e0e8a07dc0fb006201cc0358687079e14d409040fb8062040434986870d221a242f98023042a03ec1d183cf0173040c21e80b8820703cc44b410180d600c434381150206299420f81008207045403586890812103c53e85f300460854081411580d600c434391ef022a29ac2068535150504568f7800f0bca197465e4109947a11a44c9403980e6042401c40f38d120a0c10a80f2821f108c20c8a5e821b296c20d8a82807f00fc084c1091f6e25da084c401081e25d2083d1ed08e5041621e896881f71a2407d8103887a281a07dc06b00621a1c2048415083e03ec080c53514cd03ee018868723da14d452d40f381e60a0c01886870d122e8c21e8a0881e700c44e7405380d61a4c343869114fa26041fe8a5f079e03cc85e805303f503e634385b681eb016c0f140e7802a16a412d404186521432018c01501ea04f401880f50cfa0d02018c0e7008203d41268030808329240208023001d03de349869106c903d601891bb01ce010416d811e80831a2410a8040806300c4011891081cf03d407385ea81eb03d4073917d149103d607386890091039e07380f523761d1a07ac02300631a2410a803081cf19f468b8603058a08ac00f80330d0e1a4403585e507aa17bc52f8981079a100c535402b841622c2005c00b0055034e30b864b071d0346596861d02ad03162c9859712a902f63128a98816b240c29489048077085401d40ab96e61a72053cfe51aba2322001c0710005004e33286590025028e11088a8813f14bc49c4091802a1f32013c0271a6101ee01380b480db3f3405e40158086003400a88c6803b00743bb8154802b003402188b1012a034c1bb8c3706b60052021c06d061600540368095068e2384406835a802b03bc00a807b0102130c021856901de0d1c43680d306ee0d9c07a80a280870054021807b068e077404888bb0272045c8de4091880e020429680e71182179c05588c680f7010c00a834700f621b4687903d1176101c07788c1013e179c1e082051506321c46283cf087236aa03dc015068e101c03d80a715de23041dd85e700220244445873d0f563c72053c0ef002a0d1c45d84c1080e23047f6877f0e760246069837706ce028c062916280f705fc0218015068e101c041807b11760ef4069838106ee40f40bc80c5079e2eca03dc4c50d0e0054041817f068e0254069838106ee00441b38f4302f2028c062888b00f6029c5989163047608d4570873e802b0054040809511c202544068746802b101c2968015012a236c10584070bce2034021840709f203bc2b48091193630045e1831d01a634fc6e984570f7d02462f980f70bdd010e06883470122010c2ef80ef012a17cc2f788db01ee14cc46a84c120ee024c46f40f7812a0d1c46d80f705aa223207bc347012a034c1bb822511960a3446f40e78bbe17cc4608f7f087a2092068c4070086034429a85f301ce12ac80188b681cf17cc2f7880701a60ddc1bf82d5044a19cc10a843d1926138422b8bdc81a314cc021809f8bbe03bc4608407100e22ec10280051189010e29380490656101c04f88c11116179c055853311760f0481c8e89008502ae00a832b087a08540778081098615a434780d103b2034c1bb82250262324c5f1409f80920cac04a8347080e236c2f3880d087a085404f853301ce05ca04fc095101a0cac21e821501de02042b48c051786034c1c0837708ae027c465813111be02ac5f140e781a60e041bf91cd1456039a07ac0c5147503be0778007019d03be04a88cd068e003445640ed85d20e0473740e9a0f603a41df892a81d33b9c83d894c81cf186c48e40e38daa19ca070d08f1131037e8428f6481bb190c16e866881b72314105895481b315d42bb8a2a81af15d459c40d3801a01240068375012a386447840d1868e222c4608e0d0bc635443d383250f11033e04a88d9068e22fa055cc9304c60cfc8d9888c8147025446583471155020e04a88b7068e234a024c049118d))) (q (q (ReplayFast.packedGroup 6 0x13c04e80b5001a0b7416a81df1886002c010807b0162006406491cd12062404482820b01c102d600682d51161027616a81c1009e003476a861d03be266c011805f0026033434c8b5311620b5440f89031202027405a891500f5033616a8e23103e2cb2055c5570cea240a027c1c105aa077c63e861d009e0a9c16681568033003406d801900f6243c46280cd110621744ae80cf11f2357439687290f5a1cec03e81d9132e346431d88df06ce458c0b18013065e02aa067c811121d033648780cd03ba21744ae861d05c239bc0768ac0819b033c49f88a5019a413447c800d118a326439687ad00f640e403540cf819e24cc00688c512ba01ec06e8fd511be011c03540dd90ba389c0b28580819f158c030895c819b003400c40c3898e004a060c63516ea2c5205fc6c9002502e60b088010025027e220801280bb158c02e40918a9e004a03dc90b12ae01ec3eb88db013e228400688c10122024c4a2409185da005480c87290e6613e4347810b03b202441b3863880f701ec04fc61d013e048c2f780dc813f2144170861d01da055a04dc37706c100be017823080f701ec19f800d09c210c410a801517b1023626e806a80bf187402f407b9022242a000c001013501c600083e280df000417f406980024262031c00102f501860008de280bf00047b1405d800236aa02cc0011339015600085b480a70004660404f8002338201fc0011cb900f600081f48073000434b40338ab6004a018c0011ff236e2011c0011e35007e2ef80688027003406780131296003410588be8027008c00688bf003e24b44a5806b077e241c4a882e1002623cc177830f0ffa177c3f2894e8027241c00f892d129601ac1df8023001a22fc009861d05c2266c49c809f09560c4c07e81dd0bce3c9c04683490339008e4838001004623644a880ef001a22fc4a5889f041a007c40888f31aba1cb40c6899700d61eb4074402380d62544077800d117e252c44f820d1fca1cb43b987ad05da007c49683bf0956295c3fe844f03b22c8c4a74021800237b200fc951000237b4009c9070026211c415401380260034010887d11b2252c49c82ed00d6027c1e0801e8043004c46c894b0046253c1f58020804704448d9402180d6011c496401f819e0cc2009c00d117d0026008880e8003005403580210012000451f83ff1a3a28f2000c00900d6004c51e8d3f003e28bc4fe80090042105c524870b04660002010c0091a7e00246d48cb3009e0054348801f055600243498689148a27f4060899302a627ac0d291f28027002434391c88013004c03580b9081a149c0318009003e1a1c348867b1746008c29080210f6e19ac38191e28043004c03580b90846149c3438ba30cf6018c20680230a42014c24c82b70832007c01089b3135a28a489c805d00f50086009806b0172108c031840d0046106400a85270d0e2e8c33d8521056e3ddc344903d1f3a31bc01091931479008e15b86871746146c4da803f15bd008600f869100aa365a009c0b900c6007c34380210946004c0118a3714b60e9c02f8cb6804700c4031401380c600840358415004603e4018841b1506002432c806300621a1c3488693083a128c00940318d0e144c29a402380c6002400f86910f6e19ac53c851306350086035868700420a8c34383cf003e28c41298a3c804301ac01080230806005451f402380d602fc01c86870d221a4c20e80630012007c0378a3114aa035432c853514c213e428a82b50922274454c89e300e2092411e8a01142e0b2c0184021807a008c00f8a33049200845014023803e28cc34386910d2600243db866b004611e402c83d50066033411e8a1880471a1c00f8a3300d60ea47f58249004500f6030806b081e007c01e8a3904920084506403d8012018c34386910d2610740358409081e030c29a86790cb21a7457e82d10079030e53c8a83001219640318499002702ac00989f2817f084420c840d14a9017e7f5805e80f7282415b89a880bf095c124805f0b962832031c015017e27ac523807b0172018400480c300d606bc00f8a2f01aa018c34986870d2214d40a2851702763c3c0608a3f080628f41e78455088a042448d8a4110660ab477b86be818701ac05f801501721a1c5228419081a28f451f848f02bd02fe03080b900f6005400f8687029229140358419081a108c51e8a3f00a6125c5149139048d01ee00a80bf00c201ac05c80eb0836002406184f9003e27345178a490372196452582b50926018c00f8a2f01aa01ec66b86930d220924860823d13fa030407a800081d702fc62280b9003e1a1c00a8a2f147a0e9c7f5824913f9030e00a8a46817f02fc06189cf1501030e05f8a47017201840618a691f2603ac52e40c391fa030a05fc0b900c202fc07980f705ee274a07bcf9301d62742079c0bf139e275a05fc0b900c2002400f8691017e13fc2838095139e28dc533823d143a0fec3678668817f1a1c5d180be81871a2404040bf8d1202043438326817300544b8406f94aa2964204897480c3002400f86910cd618ec00f80090bde1eda01fc01f02820e6a004c009007e018412b823d00dd00fe00f8009142200fc2f98a3880c325ac01f806080df17cc50f405f80be01bc4b4823d13ed01be124806e80bf007c4b789fb046e2842004c01f0d221a2400485eb22fa3c1c0188a0d054a) (ReplayFast.packedGroup 6 0xac01482eb00060d8400c8261004500c601680170c3a0004056806d0c6201dc0068c43200640bc71e8d1d008900960008024805b0004408800d06ea179401d402b805243642c040298d361a7c1c48580804b0394035402383b201ec06285d710b232442fe4017804602dc00b86630cba2c5200bc7e50046037c00c802500d600040ec807b0bc2005c0099003009d00968318023a026008c48d85811525008e04380890136207a010c00d016100761068d5d0e5a1ca43dc873b00370bbc025400b8ae2004a004c00d00f6002421e82d50055002603d800103b2002439687ad0bca3aba004c07b000207642c9800d0012006400580a3115222ac00a85e30d1a0bd42d68d5111621e9c04987330f6622f419985050719002e03d801504ee002a004c00103b200242f180152366002e6ae88ca801300040ec8593001a028c45488ab002a178c34682f5016616b40738d51116203543d382d50e661cec3d9888b004a0ccc13e838d18ee141405e4001801a18ec3398d1900020024005837706fa01ac00d807b042a10f400e85df0042024c1798019002641642ca8aa90f4e1ebc3d887b50eea1cc401183bf084e0cd45f3845119260a1c023888c804722dc04180a68043003431d80091a32002c7f080e30246006c10a843d06ee2c6c2708019003a177c000806b0ce60e6c142807f2122004c0108083057e020200ec0091a32002c7f082710735006e16a800b800218ec004800b0c3a19ac63386728017207c0068375042a002421e8be50c762fd403d80011a3219cc2d9806b001601cc6d48b4900360fbc335866d17e2006434a85df090e2c4c554874d0f621c4412e82b1003a347410b82a317d500761ba8da916922f040d481ab174a2e1c078801d120221242248bee803b36a40a181a4803737ec6f7400b801a0dd421e8001042a0024339863b18ce01ac33680650b96091a004cd19058e0b5c07186730c7601ac005800905e6035c06c8575165a006c58d83450215006e000800d00f60dd421e801912020efc77387b10e4a1cc44588893062e357455b80fd11ca3dac43940098016038c3398009145600742be4009800219cc004861520b2198430e86951a32002c575806b0c7600348e684a3108641fc01e80230026006400d8900804734641be8a7b05c9006e03d83bf084e137415f84ab126e22f444e8031041a2fe2004c0131a3219cc0058aeb00d600042b3863b001a199c2ef807b001247348d0801900423ccc3d387af1a021dd40148fa10002038c006801a8043003403d806b0002038c1df88b70037020c23b88eb172e2402004c00b00f619cc0718a2b001215f2005c06b0002006c016808b01762dd4259800b0026006441a807b07a612ac63f400b800202ec259802d173a0fcc0438b7504f6006c65985350425000668c800b058e01ac30d80e3001a008416a86051b220004009807b0162032403c804f0031008668c800b058e186c339863b001a3644010837713d2034c10e91cd093e006429a8ba3042a10f45ef40219a323884005401d801201ea005c00b0c36346407186730c7619ac2588b3500f60004153857d13d20022005c61b1a32038c31d80851b52002c335891b08b60b4416689c500ea0062005c61b010a36a468c80e30ce62bac1638afd0192128c6c880610a6a11bc120400980d6244400688b1103e00740fe820d1126004448183c100420064011869f0ce61a6c1b3800903b2188c47285e11f020f643d384250e76002c05c8d5e8047187401c91cd0af62cb406382a523520984335805703b5008630e8039239a18d454b8c5d165a031c8d483ee803b24448e6801d004218540608639152e087c1a2805500e202bc2f7915d136d008600c800d06ea244400e9013116201ac2f391b31712233c1758385208a34640f9822a803b0034458891111ca007400c8615018218e41b380210e7a373413080ae8043003439583751ab90076472801d00260034458891100d6165401081d91a320d9c005873d0e561eac4b28bdb0b5e03f417c89028017003445888e505de0ecc86788731126008c0054021801a22c4177806b0bc20dd45c4401d801a22c4488806b14360bcc2b88be90032188c31d801d06ce0764472907b0bc21e9c563873b084a357c0b08f08803b006400688b100b2005c4e480ab10e5002e4728901001a22c4488861d1336017c481800b0d662a5c060863903b201ec3c985df06ce09844b08bd31b99002e488899b1206017c0098901011a0062004c00b05aa18740108051001200641c2899b01962ba4480805b05520c3471e874b0039016e30e8ffd0026109c16a807b03fa05d477387a71a02327c48240098012014603380a10c3a008402882a5055232a4033800b007e0e241c28581165a1a6c8e6899520b2128c2b2809d014a02640cd813f06c6055468e83b880a3003403380210016187401f8389070e0e1405880b500a215944ca8b2d17a9014630e809d076e04fc037821900b601440aa40b58162473406840a18c3a0284407409d860e05b2033c00d004601ec03580b1013a0064033803e813b02c400b801305aa0e241c3891b00ae013e102890280430b541398019009e005c0098ae900f6240c260806b004241da027c2d5120201ac139801900f616541aa8261004246143d387b516660cd44ca80128043179c03d400b8382)) (q (ReplayFast.packedGroup 5 0x6400380050012157c029843d00f6000400784e1042a17cc5f18c93005623ea005c0050012000400580110be600da005c007001200048be80050abe014c21e8035002a076403d85930b5a1ec439880971aba23840f788fa8013000400188110016221447d800512822194001800d118e00240198163031230e46af4009800a250447d800b110a003412c807b114e231c82e89650e5a1ca439787b91a021cec37e878500363ab4528801900122522005c8fb000a158c03d800d00a6231c453805d0032012400e4009801602fa002c009008a00040068935118e2504177801f001a0024000800509f2000c46380131282005c0ec84bf10ca20ac4708a9b00f50016001800110ca25240028045001a000446382ef126a00244a0801f8032008403d40138002007a004c0010022252400180090272008c08b809f0ac207740cf80131c4e044c75a914306fe030c59589a30062010a011c0090ac2045c00181dd033e40fc09c8e27008a0d2c000802301320a7c8a18bb9005e00e2011c561022e07740cf81611ade1e643b98023099600e41cb900722ca0eec0238934801300240128003098615a402282ef00020e5c01d805110ca217c89081630d5a20ac3cb879d0f361e54470872b0f161d0c3d1868f21260dac1b480411cca163c28581e901fe074c014803f007a009a012c009000200b4012807b126a05d403d806900320114177800d0002012c02487fc8097082c03d40258002009449a8051011e013a012c0c3005a02a4000800d00920092023cd0300310116023800111f500ce0198052802301140258001001a00441cb404b80ae157c4d080118abe093c07e8aef0776012c000801100f6015401a81a3114d015e03d8d0f002201440278001126a05d401a8935041a169202ac07b20ba231c7eb88e080a30004442404f8002229a025c0010a6605a4488401f803e000a012c39709762d8200fc8a700f6204447d80250e5a1eb403e81d9234e0e5c00f80070be612ec21e821517fd011e4088002808b00040074043805a024201fc3db00d500f61ee806a807714b403540398a6e346a009c16b002500c62ba8012805b1564009402b802a11da014c0150411009600a8c988047071c21a402180861b2a00bc06304510026000803480072444000c003000217ba001c003012a0022001c017005a187401086670cde19045968389122600b401080170c3a199c320866f165a314c01f80010046009400184e906f2301a001c017005a008430e86670c8219bc5968c53015a0e243118d7700ee00040014023805a008400b861d0cce19043378b2d18a602b41c486231aee01dc00080310007) (ReplayFast.packedGroup 0 0xc000804d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29381 : (runProg 6 (evenMask 217) (s29381,get4 s29381 0) p29381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h48 h64 h72 h76 h84 h92 h94 h100 h112 h114 h123 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u56 := (R u64 (R u62 (R u48 Z3278 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29381 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4303 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z868 20),Z6370,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1821,Z7562,Z1821,Z1821⟩,Z2755⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5049 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,Z6690,Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z7806,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z459,(R (R (R Z5606 u32 32) u60 60) u124 124),Z459,Z459⟩,⟨(R u121 Z1276 121),Z6872,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2197,Z3469⟩,⟨⟨Z653,Z6022,Z653,Z653⟩,⟨(R u127 Z1589 127),(R Z7130 u92 92),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u64 (R u48 Z2460 48) 64),Z3710⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4473 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),Z6446,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1837,(R Z7594 u92 92),Z1837,Z1837⟩,(R Z2821 u114 114)⟩,⟨⟨(R Z294 u72 72),(R (R (R Z5301 u60 60) u114 114) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1121,Z6757,Z1121,Z1121⟩,(R u71 Z2019 71),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z485,(R (R (R Z5700 u60 60) u100 100) u124 124),Z485,Z485⟩,⟨(R (R Z1340 u92 92) u94 94),Z6894,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R Z2239 u123 123),Z3531⟩,⟨⟨(R Z702 u94 94),Z6094,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),Z7303,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2548 121),Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4616 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z978 20),(R Z6546 u92 92),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1922,Z7671,Z1922,Z1922⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5406 u60 60) u114 114) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z6806,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2089 57),Z3373⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5786 u56 56) u60 60) u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1391 u92 92) u123 123),Z6937,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R (R Z2320 u46 46) u61 61),Z3595⟩,⟨⟨(R u71 Z739 71),Z6166,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,(R Z7401 u92 92),Z1726,Z1726⟩,Z2637,Z3823⟩⟩,⟨⟨⟨Z88,(R (R (R Z4722 u56 56) u60 60) u124 124),Z88,Z88⟩,⟨Z1023,Z6626,Z1023,Z1023⟩,⟨Z1959,(R Z7744 u92 92),Z1959,Z1959⟩,Z2917⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5506 u56 56) u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,Z6838,Z1223,Z1223⟩,(R (R Z2161 u46 46) u58 58),Z3420⟩,⟨⟨Z599,Z5958,Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6996 u92 92),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 Z2393 126),Z3647⟩,⟨⟨Z811,(R Z6254 u92 92),Z811,Z811⟩,⟨Z1787,Z7509,Z1787,Z1787⟩,Z2669,(R (R Z3966 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4362 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z878 20),Z6386,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1825,(R Z7568 u92 92),Z1825,Z1825⟩,Z2764⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5198,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z6710,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z7817,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z466 u12 12),(R (R Z5638 u32 32) u114 114),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1282,Z6881,Z1282,Z1282⟩,Z2209,Z3501⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6042,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),Z7207,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u64 (R u48 Z2471 48) 64),Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4503 u56 56) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z6474,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,Z7608,Z1893,Z1893⟩,(R (R Z2846 u56 56) u63 63)⟩,⟨⟨Z298,(R (R Z5325 u60 60) u124 124),Z298,Z298⟩,⟨(R Z1127 u94 94),Z6768,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2030,Z3321⟩,⟨⟨(R Z514 u12 12),(R (R Z5723 u60 60) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1347,Z6898,Z1347,Z1347⟩,(R u48 Z2243 48),Z3563⟩,⟨⟨(R u7 Z707 7),Z6114,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z7322 u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2576,Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4679 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z982 20),(R Z6562 u92 92),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1928,(R Z7691 u92 92),Z1928,Z1928⟩,Z2864⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z5420,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u71 Z1165 71),Z6814,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2117 121),Z3380⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5814 u56 56) u60 60) u124 124),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),(R Z6949 u92 92),(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,Z2334,Z3611⟩,⟨⟨(R u71 Z746 71),Z6182,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1738,(R Z7444 u92 92),Z1738,Z1738⟩,Z2646,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4931 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,Z6642,Z1047,Z1047⟩,⟨Z1963,(R Z7752 u92 92),Z1963,Z1963⟩,(R Z2926 u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5530 u60 60) u100 100) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z6843 u92 92),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,Z2173,Z3427⟩,⟨⟨Z628,Z5974,Z628,Z628⟩,⟨Z1564,Z7025,Z1564,Z1564⟩,(R u48 Z2402 48),Z3663⟩,⟨⟨(R u1 Z830 1),Z6294,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1791,Z7520,Z1791,Z1791⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R Z4116 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4412 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z6406,Z907,Z907⟩,⟨Z1829,Z7586,Z1829,Z1829⟩,(R Z2770 u125 125)⟩,⟨⟨Z268,(R (R Z5241 u32 32) u114 114),Z268,Z268⟩,⟨(R (R Z1102 u30 30) u54 54),Z6717,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z7828,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3204 126)⟩,⟨⟨Z476,(R (R (R (R Z5650 u32 32) u56 56) u60 60) u124 124),Z476,Z476⟩,⟨(R (R Z1311 u30 30) u58 58),Z6886,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2217,Z3515⟩,⟨⟨Z680,Z6058,Z680,Z680⟩,⟨Z1640,Z7232,Z1640,Z1640⟩,Z2507,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4539,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z6502,Z969,Z969⟩,⟨Z1900,Z7625,Z1900,Z1900⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5350 u32 32) u60 60) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z6777,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2059,Z3328⟩,⟨⟨Z519,(R (R Z5745 u60 60) u124 124),Z519,Z519⟩,⟨Z1364,Z6919,Z1364,Z1364⟩,(R (R Z2266 u12 12) u60 60),Z3570⟩,⟨⟨(R u7 Z716 7),Z6134,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z7358 u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2586 u54 54) u58 58),Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4688 u60 60) u114 114) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z986 20),Z6586,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7696 u92 92),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5452 u60 60) u100 100) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z6819 u92 92),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2125 121),Z3386⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5835 u56 56) u60 60) u124 124),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6965,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2344 u125 125),Z3632⟩,⟨⟨Z758,Z6202,Z758,Z758⟩,⟨(R Z1760 u100 100),(R Z7491 u92 92),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2658,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4977 u60 60) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,Z6658,Z1054,Z1054⟩,⟨Z1969,(R Z7759 u92 92),Z1969,Z1969⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z424 65),Z5562,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z6852,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2185,Z3443⟩,⟨⟨Z641,(R Z5990 u92 92),Z641,Z641⟩,⟨Z1580,Z7059,Z1580,Z1580⟩,(R u127 Z2439 127),Z3674⟩,⟨⟨(R u65 Z847 65),Z6334,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1808,(R Z7526 u92 92),Z1808,Z1808⟩,(R (R (R Z2717 u84 84) u100 100) u124 124),(R Z4231 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4456 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u114 114),Z6422,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1833,(R Z7590 u92 92),Z1833,Z1833⟩,(R u126 Z2807 126)⟩,⟨⟨Z290,(R Z5271 u114 114),Z290,Z290⟩,⟨Z1112,Z6733,Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z7846,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z480 76),(R Z5675 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1322,Z6890,Z1322,Z1322⟩,Z2226,Z3522⟩,⟨⟨Z693,Z6078,Z693,Z693⟩,⟨(R (R Z1657 u92 92) u128 128),Z7261,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,(R u57 Z2522 57),Z3738⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4583 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z974 20),Z6526,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1914,Z7641,Z1914,Z1914⟩,Z2855⟩,⟨⟨(R u71 Z325 71),(R Z5376 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z6796 u92 92),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2081 u72 72) u100 100) u112 112),Z3353⟩,⟨⟨(R u76 Z525 76),(R (R Z5766 u60 60) u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1379,Z6925,Z1379,Z1379⟩,Z2310,Z3581⟩,⟨⟨(R u7 Z723 7),Z6150,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,Z7383,Z1706,Z1706⟩,Z2620,Z3806⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4714 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z990 20),Z6610,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1953,(R Z7737 u92 92),Z1953,Z1953⟩,Z2910⟩,⟨⟨(R u7 Z342 7),(R (R Z5486 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z6829 u92 92),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,Z2136,Z3412⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5864 u60 60) u124 124),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1487,Z6990,Z1487,Z1487⟩,(R u126 Z2380 126),Z3641⟩,⟨⟨Z787,Z6222,Z787,Z787⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7502 u92 92),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R Z2663 u123 123),Z3868⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z5019 u60 60) u124 124),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1070,Z6674,Z1070,Z1070⟩,⟨Z1974,Z7798,Z1974,Z1974⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5582 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),Z6861,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2189,Z3451⟩,⟨⟨Z649,Z6006,Z649,Z649⟩,⟨Z1584,(R Z7097 u92 92),Z1584,Z1584⟩,(R u127 Z2444 127),Z3690⟩,⟨⟨(R u65 Z854 65),Z6354,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u100 100),Z7552,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2738,(R (R Z4248 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4306 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z869,Z6374,Z869,Z869⟩,⟨Z1822,Z7563,Z1822,Z1822⟩,Z2757⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5052 u60 60) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z6694,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z7808,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5615 u32 32) u60 60) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1277 121),Z6874,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2198,Z3470⟩,⟨⟨Z654,Z6026,Z654,Z654⟩,⟨Z1591,(R Z7132 u92 92),Z1591,Z1591⟩,(R u48 Z2461 48),Z3712⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4478 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R Z6454 u92 92),Z943,Z943⟩,⟨Z1838,(R Z7595 u92 92),Z1838,Z1838⟩,Z2825⟩,⟨⟨(R Z295 u72 72),(R (R Z5305 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1123 u94 94),Z6760,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u71 Z2021 71),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z486,(R (R (R Z5703 u60 60) u100 100) u124 124),Z486,Z486⟩,⟨Z1341,Z6895,Z1341,Z1341⟩,(R Z2240 u123 123),Z3533⟩,⟨⟨(R Z703 u94 94),Z6098,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1669 1),Z7308,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u121 Z2550 121),Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4642 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z979 20),(R Z6550 u92 92),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1923,Z7676,Z1923,Z1923⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 Z330 71),(R (R Z5410 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z6807,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2095 57),Z3375⟩,⟨⟨(R u76 Z574 76),(R (R Z5794 u60 60) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1392 u92 92) u123 123),Z6946,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2323,Z3596⟩,⟨⟨(R u71 Z740 71),Z6170,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,Z7409,Z1729,Z1729⟩,Z2642,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4723 u56 56) u60 60) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z6630,Z1032,Z1032⟩,⟨Z1960,(R Z7746 u92 92),Z1960,Z1960⟩,Z2920⟩,⟨⟨(R u1 Z392 1),(R (R Z5509 u32 32) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z6840 u92 92),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,(R (R Z2162 u46 46) u58 58),Z3422⟩,⟨⟨Z609,Z5962,Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6999 u92 92),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 Z2394 126),Z3649⟩,⟨⟨(R u1 Z814 1),Z6262,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z7510,Z1788,Z1788⟩,(R u20 Z2670 20),(R (R Z3967 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4363 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z879 20),Z6390,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1826,(R Z7578 u92 92),Z1826,Z1826⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5206 u60 60) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,Z6713,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z7821,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z467 76),(R (R (R (R Z5641 u32 32) u60 60) u114 114) u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1288,Z6883,Z1288,Z1288⟩,Z2210,Z3503⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6046,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1597 127),Z7213,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u48 Z2472 48),Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4506 u60 60) u100 100) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z6478,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,Z7614,Z1894,Z1894⟩,(R Z2848 u56 56)⟩,⟨⟨(R u7 Z304 7),(R (R Z5338 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),(R Z6769 u92 92),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u48 Z2041 48),Z3323⟩,⟨⟨(R Z515 u12 12),Z5727,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1349,Z6899,Z1349,Z1349⟩,Z2244,Z3566⟩,⟨⟨(R u7 Z710 7),Z6118,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z7339,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2581 u54 54) u58 58),Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4683 u56 56) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z983 20),(R Z6566 u92 92),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1931,(R Z7692 u92 92),Z1931,Z1931⟩,(R u127 Z2865 127)⟩,⟨⟨(R u7 Z335 7),(R (R Z5429 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z6816,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2119 121),Z3382⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5826 u60 60) u114 114) u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1447,Z6953,Z1447,Z1447⟩,Z2336,Z3612⟩,⟨⟨(R u71 Z748 71),Z6190,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R Z7451 u92 92),Z1743,Z1743⟩,Z2649,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4946 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,Z6646,Z1049,Z1049⟩,⟨Z1965,(R Z7753 u92 92),Z1965,Z1965⟩,(R Z2928 u128 128)⟩,⟨⟨(R u65 Z418 65),(R (R Z5540 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R Z6844 u92 92),Z1235,Z1235⟩,Z2177,Z3428⟩,⟨⟨Z629,Z5978,Z629,Z629⟩,⟨Z1565,Z7026,Z1565,Z1565⟩,(R u48 Z2408 48),Z3665⟩,⟨⟨(R u65 Z840 65),(R Z6310 u92 92),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1802,(R Z7523 u92 92),Z1802,Z1802⟩,(R (R (R Z2714 u84 84) u114 114) u124 124),Z4191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4414 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z911 u84 84),(R Z6410 u92 92),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1830,Z7587,Z1830,Z1830⟩,(R Z2771 u125 125)⟩,⟨⟨Z269,(R (R (R Z5245 u32 32) u60 60) u124 124),Z269,Z269⟩,⟨Z1103,(R Z6721 u92 92),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z7830,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5661 u60 60) u100 100) u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1312 u58 58),Z6887,(R Z1312 u58 58),(R Z1312 u58 58)⟩,Z2220,Z3517⟩,⟨⟨Z683,(R Z6062 u92 92),Z683,Z683⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7246,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u57 Z2509 57),Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4543 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z971 20),Z6506,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1902,Z7628,Z1902,Z1902⟩,Z2852⟩,⟨⟨(R u7 Z315 7),(R Z5358 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z6783 u92 92),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2078 u72 72) u100 100) u112 112),Z3341⟩,⟨⟨(R u76 Z520 76),(R (R Z5748 u60 60) u124 124),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1365,Z6920,Z1365,Z1365⟩,(R u76 Z2272 76),Z3572⟩,⟨⟨(R u7 Z719 7),Z6138,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z7373,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2613,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4703 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z987 20),Z6594,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7710,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2874⟩,⟨⟨(R u7 Z339 7),(R (R Z5462 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z6823,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2126 121),Z3388⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5855 u60 60) u114 114) u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6976,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2345 u125 125),Z3633⟩,⟨⟨(R u48 Z773 48),Z6206,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7493,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R Z2660 u123 123),Z3854⟩⟩,⟨⟨⟨Z141,(R (R (R Z4989 u32 32) u60 60) u124 124),Z141,Z141⟩,⟨Z1058,Z6662,Z1058,Z1058⟩,⟨Z1971,(R Z7761 u92 92),Z1971,Z1971⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5564 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),Z6856,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2186,Z3445⟩,⟨⟨Z644,Z5994,Z644,Z644⟩,⟨Z1581,(R Z7072 u92 92),Z1581,Z1581⟩,Z2440,Z3675⟩,⟨⟨(R u65 Z849 65),Z6338,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u100 100),(R Z7529 u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124),Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4462 u32 32) u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u114 114),Z6430,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1834,(R Z7591 u92 92),Z1834,Z1834⟩,(R u126 Z2812 126)⟩,⟨⟨Z291,(R (R Z5275 u60 60) u124 124),Z291,Z291⟩,⟨Z1114,(R Z6738 u92 92),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z7849,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5678 u60 60) u100 100) u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z6891 u92 92),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2233,Z3524⟩,⟨⟨Z696,Z6082,Z696,Z696⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z7297 u92 92),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u57 Z2525 57),Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4584 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z975 20),(R Z6534 u92 92),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1919,(R Z7646 u92 92),Z1919,Z1919⟩,(R u127 Z2856 127)⟩,⟨⟨(R u71 Z326 71),(R (R Z5380 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),Z6800,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2082 u72 72) u100 100) u112 112),Z3355⟩,⟨⟨(R u76 Z526 76),(R (R (R Z5777 u60 60) u114 114) u124 124),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1384,Z6926,Z1384,Z1384⟩,(R (R Z2316 u46 46) u61 61),Z3589⟩,⟨⟨(R u7 Z725 7),Z6154,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z7388,Z1712,Z1712⟩,Z2623,Z3808⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4715 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z992 20),Z6614,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1954,(R Z7741 u92 92),Z1954,Z1954⟩,Z2911⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5497 u60 60) u114 114) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,Z6833,Z1210,Z1210⟩,Z2151,Z3413⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R (R Z5866 u56 56) u60 60) u124 124),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1490,(R Z6992 u92 92),Z1490,Z1490⟩,(R u126 Z2382 126),Z3642⟩,⟨⟨(R u76 Z790 76),Z6226,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1767,Z7506,Z1767,Z1767⟩,(R Z2664 u123 123),Z3875⟩⟩,⟨⟨⟨Z194,(R (R Z5027 u60 60) u124 124),Z194,Z194⟩,⟨Z1072,Z6678,Z1072,Z1072⟩,⟨Z1975,Z7799,Z1975,Z1975⟩,(R u121 Z2952 121)⟩,⟨⟨Z436,(R (R (R Z5584 u56 56) u60 60) u124 124),Z436,Z436⟩,⟨(R u121 Z1270 121),Z6864,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2191,Z3454⟩,⟨⟨Z650,Z6010,Z650,Z650⟩,⟨Z1585,Z7126,Z1585,Z1585⟩,(R u127 Z2446 127),Z3691⟩,⟨⟨(R u65 Z856 65),Z6358,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,Z7553,Z1817,Z1817⟩,(R (R Z2740 u54 54) u61 61),Z4271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4307 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z875 20),Z6378,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1823,Z7564,Z1823,Z1823⟩,Z2758⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5054 u56 56) u60 60) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z6698,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z7810,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5623 u32 32) u60 60) u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),Z6876,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2204,Z3471⟩,⟨⟨Z657,Z6030,Z657,Z657⟩,⟨(R u127 Z1592 127),(R Z7135 u92 92),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u48 Z2463 48),Z3713⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4499 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z6462,Z958,Z958⟩,⟨Z1871,(R Z7596 u92 92),Z1871,Z1871⟩,Z2837⟩,⟨⟨(R Z296 u72 72),(R (R Z5308 u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1124 u94 94),Z6764,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u71 Z2022 71),Z3317⟩,⟨⟨Z491,(R (R (R (R Z5705 u56 56) u60 60) u100 100) u124 124),Z491,Z491⟩,⟨Z1344,Z6896,Z1344,Z1344⟩,(R Z2241 u123 123),Z3534⟩,⟨⟨(R Z704 u94 94),Z6106,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1672 1),(R Z7310 u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2551 121),Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4643 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z980 20),(R Z6554 u92 92),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1924,(R Z7689 u92 92),Z1924,Z1924⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z331 71),(R (R Z5413 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z6808 u92 92),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2112 121),Z3376⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5805 u60 60) u114 114) u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1393 u123 123),Z6947,(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2330,Z3609⟩,⟨⟨(R u71 Z742 71),Z6174,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R Z7413 u92 92),Z1734,Z1734⟩,Z2643,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4724 u56 56) u60 60) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z6634,Z1044,Z1044⟩,⟨Z1961,(R Z7749 u92 92),Z1961,Z1961⟩,Z2923⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5519 u32 32) u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z6841 u92 92),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,Z2164,Z3424⟩,⟨⟨Z620,Z5966,Z620,Z620⟩,⟨(R Z1499 u125 125),Z7012,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2396 u112 112),Z3651⟩,⟨⟨(R u1 Z817 1),Z6266,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,(R Z7512 u92 92),Z1789,Z1789⟩,(R u20 Z2676 20),(R (R Z4114 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4364 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,Z6394,Z882,Z882⟩,⟨Z1827,Z7582,Z1827,Z1827⟩,(R Z2767 u125 125)⟩,⟨⟨Z247,(R (R Z5220 u60 60) u124 124),Z247,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),Z6715,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z7823,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5645 u32 32) u60 60) u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1302,Z6884,Z1302,Z1302⟩,Z2212,Z3505⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6050,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1598 127),(R Z7217 u92 92),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u64 (R u48 Z2474 48) 64),Z3725⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4508 u60 60) u100 100) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z6486,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z7616,Z1897,Z1897⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨(R u7 Z305 7),(R Z5344 u32 32),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,Z6770,Z1129,Z1129⟩,(R u48 Z2048 48),Z3324⟩,⟨⟨(R Z517 u12 12),(R (R Z5730 u60 60) u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1358,Z6900,Z1358,Z1358⟩,(R u48 Z2247 48),Z3568⟩,⟨⟨(R u7 Z713 7),Z6126,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z7341,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2582 u54 54) u58 58),Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4686 u60 60) u114 114) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z984 20),Z6574,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1937,(R Z7693 u92 92),Z1937,Z1937⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z336 7),(R Z5435 u32 32),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z6817,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2121 121),Z3384⟩,⟨⟨(R u76 Z583 76),Z5828,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1461,Z6957,Z1461,Z1461⟩,Z2339,Z3613⟩,⟨⟨(R u71 Z749 71),(R Z6194 u92 92),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,Z7466,Z1756,Z1756⟩,Z2651,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4950 u60 60) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,Z6650,Z1051,Z1051⟩,⟨Z1966,(R Z7754 u92 92),Z1966,Z1966⟩,(R Z2929 u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z5549 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z6846 u92 92),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2180,Z3430⟩,⟨⟨Z631,Z5982,Z631,Z631⟩,⟨(R (R Z1577 u32 32) u63 63),Z7032,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,(R Z2427 u63 63),Z3668⟩,⟨⟨(R u65 Z843 65),Z6318,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,(R Z7524 u92 92),Z1803,Z1803⟩,(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4415 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u114 114),Z6414,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1831,(R Z7588 u92 92),Z1831,Z1831⟩,(R u126 Z2800 126)⟩,⟨⟨Z270,(R (R (R Z5256 u60 60) u100 100) u124 124),Z270,Z270⟩,⟨Z1105,Z6729,Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z7832,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z478 76),(R Z5667 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6888,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2222,Z3519⟩,⟨⟨Z687,Z6070,Z687,Z687⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z7253 u92 92),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R u57 Z2512 57),Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4548 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z972 20),Z6514,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1903,(R Z7633 u92 92),Z1903,Z1903⟩,(R u127 Z2853 127)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5361 u60 60) u100 100) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z6793,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2079 u72 72) u100 100),Z3351⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5750 u56 56) u60 60) u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1367,(R Z6922 u92 92),Z1367,Z1367⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3574⟩,⟨⟨(R u7 Z720 7),Z6142,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z7375,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2618,Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4704 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z988 20),Z6602,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1951,Z7718,Z1951,Z1951⟩,Z2905⟩,⟨⟨(R u7 Z340 7),(R (R Z5471 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z6825,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2128 121),Z3390⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R (R Z5858 u60 60) u114 114) u124 124),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1484,Z6980,Z1484,Z1484⟩,(R Z2346 u125 125),Z3635⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z6214,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R Z1762 u100 100) u114 114),Z7495,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R Z2661 u123 123),Z3861⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4997 u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1064,Z6666,Z1064,Z1064⟩,⟨Z1972,(R Z7764 u92 92),Z1972,Z1972⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5575 u60 60) u114 114) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z6858,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2187,Z3446⟩,⟨⟨Z646,Z5998,Z646,Z646⟩,⟨Z1582,Z7073,Z1582,Z1582⟩,(R u127 Z2441 127),Z3677⟩,⟨⟨(R u65 Z851 65),Z6342,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),(R Z7530 u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2719,(R Z4243 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4463 u32 32) u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u114 114),Z6434,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1835,(R Z7592 u92 92),Z1835,Z1835⟩,(R u126 Z2813 126)⟩,⟨⟨Z292,(R (R Z5283 u60 60) u124 124),Z292,Z292⟩,⟨Z1115,Z6746,Z1115,Z1115⟩,(R u71 Z2016 71),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z482 76),(R (R (R Z5685 u60 60) u100 100) u124 124),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6892,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R Z2236 u123 123),Z3525⟩,⟨⟨(R Z699 u94 94),Z6086,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1659,Z7298,Z1659,Z1659⟩,(R u121 Z2544 121),Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4614 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z976 20),(R Z6538 u92 92),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1920,Z7663,Z1920,Z1920⟩,Z2857⟩,⟨⟨(R u71 Z327 71),(R (R Z5388 u60 60) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),Z6802,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2083,Z3359⟩,⟨⟨(R u76 Z529 76),(R (R Z5781 u60 60) u124 124),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1389 u92 92) u123 123),Z6931,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R (R Z2318 u46 46) u61 61),Z3593⟩,⟨⟨(R u71 Z733 71),Z6158,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,Z7390,Z1723,Z1723⟩,Z2632,Z3809⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4716 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z994 20),Z6618,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1955,(R Z7742 u92 92),Z1955,Z1955⟩,Z2914⟩,⟨⟨(R u7 Z344 7),(R (R Z5501 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,Z6835,Z1212,Z1212⟩,(R (R Z2157 u46 46) u58 58),Z3415⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R (R Z5869 u56 56) u60 60) u124 124),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6993 u92 92),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u126 Z2384 126),Z3644⟩,⟨⟨(R u76 Z796 76),Z6234,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1770,Z7507,Z1770,Z1770⟩,(R Z2665 u123 123),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5034 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,Z6682,Z1073,Z1073⟩,⟨Z1976,Z7801,Z1976,Z1976⟩,(R u121 Z2953 121)⟩,⟨⟨Z440,(R (R (R Z5592 u32 32) u100 100) u114 114),Z440,Z440⟩,⟨(R u121 Z1271 121),Z6865,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2194,Z3456⟩,⟨⟨Z651,Z6014,Z651,Z651⟩,⟨(R u127 Z1586 127),(R Z7128 u92 92),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2449 u112 112),Z3696⟩,⟨⟨Z864,(R Z6362 u92 92),Z864,Z864⟩,⟨Z1819,Z7555,Z1819,Z1819⟩,(R (R Z2741 u54 54) u61 61),(R Z4291 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4308 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z877 20),Z6382,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1824,Z7567,Z1824,Z1824⟩,Z2761⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5195 u32 32),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,Z6702,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z7813,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5630 u32 32) u60 60) u124 124),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1280 121),Z6879,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2207,Z3472⟩,⟨⟨Z663,Z6038,Z663,Z663⟩,⟨(R u127 Z1594 127),(R Z7205 u92 92),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u64 (R u48 Z2464 48) 64),Z3715⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4500 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,Z6466,Z961,Z961⟩,⟨Z1879,Z7601,Z1879,Z1879⟩,Z2838⟩,⟨⟨(R Z297 u72 72),(R (R (R Z5310 u56 56) u60 60) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1126 u94 94),Z6767,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u71 Z2023 71),Z3319⟩,⟨⟨Z493,(R (R Z5715 u60 60) u124 124),Z493,Z493⟩,⟨Z1346,Z6897,Z1346,Z1346⟩,Z2242,Z3550⟩,⟨⟨Z705,Z6110,Z705,Z705⟩,⟨(R u65 Z1689 65),Z7320,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2556 u114 114),Z3775⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4644 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z981 20),(R Z6558 u92 92),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1925,(R Z7690 u92 92),Z1925,Z1925⟩,Z2863⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5415 u56 56) u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z6812,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2115 121),Z3378⟩,⟨⟨(R u76 Z577 76),(R (R Z5809 u60 60) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u20 Z1396 20),Z6948,(R u20 Z1396 20),(R u20 Z1396 20)⟩,Z2332,Z3610⟩,⟨⟨(R u71 Z745 71),Z6178,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1737,Z7442,Z1737,Z1737⟩,Z2645,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,Z6638,Z1046,Z1046⟩,⟨Z1962,(R Z7750 u92 92),Z1962,Z1962⟩,(R Z2925 u128 128)⟩,⟨⟨Z410,(R (R Z5529 u56 56) u100 100),Z410,Z410⟩,⟨(R Z1232 u72 72),(R Z6842 u92 92),(R Z1232 u72 72),(R Z1232 u72 72)⟩,Z2171,Z3425⟩,⟨⟨Z621,Z5970,Z621,Z621⟩,⟨Z1553,Z7014,Z1553,Z1553⟩,Z2401,Z3661⟩,⟨⟨(R u1 Z823 1),Z6274,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,Z7516,Z1790,Z1790⟩,(R u20 Z2682 20),(R (R Z4115 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4376 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z895,Z6398,Z895,Z895⟩,⟨Z1828,Z7584,Z1828,Z1828⟩,(R Z2769 u125 125)⟩,⟨⟨Z267,(R (R Z5233 u60 60) u124 124),Z267,Z267⟩,⟨(R (R Z1101 u30 30) u54 54),Z6716,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z7825,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5648 u32 32) u60 60) u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6885,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2216,Z3509⟩,⟨⟨Z679,Z6054,Z679,Z679⟩,⟨Z1600,Z7223,Z1600,Z1600⟩,(R u48 (R Z2476 u46 46) 48),Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4531 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z6494 u92 92),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,Z7623,Z1899,Z1899⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨(R u7 Z306 7),(R (R Z5346 u32 32) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z6773,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2053 u56 56),Z3326⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5741 u60 60) u114 114) u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1363,Z6918,Z1363,Z1363⟩,(R u48 Z2253 48),Z3569⟩,⟨⟨(R u7 Z714 7),(R Z6130 u92 92),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z7353 u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2585 u54 54) u58 58),Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4687 u60 60) u114 114) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z985 20),Z6582,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7695 u92 92),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5441 u32 32) u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z6818,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2123 121),Z3385⟩,⟨⟨(R u76 Z585 76),(R (R Z5833 u60 60) u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6961 u92 92),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2342 u125 125),Z3620⟩,⟨⟨(R u71 Z751 71),Z6198,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7490,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2655,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4964 u60 60) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,Z6654,Z1053,Z1053⟩,⟨Z1968,(R Z7755 u92 92),Z1968,Z1968⟩,(R Z2930 u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z5557 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z6847 u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2183,Z3441⟩,⟨⟨Z635,Z5986,Z635,Z635⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z7058 u92 92),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,Z2438,Z3670⟩,⟨⟨(R u65 Z845 65),Z6330,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R Z7525 u92 92),Z1805,Z1805⟩,(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4416 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z6418,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1832,(R Z7589 u92 92),Z1832,Z1832⟩,(R u126 Z2806 126)⟩,⟨⟨Z272,(R (R Z5266 u60 60) u124 124),Z272,Z272⟩,⟨Z1108,Z6732,Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z7844,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5670 u60 60) u100 100) u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6889,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2224,Z3521⟩,⟨⟨Z689,Z6074,Z689,Z689⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7255 u92 92),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u57 Z2518 57),Z3737⟩⟩,⟨⟨⟨Z35,(R (R Z4582 u60 60) u124 124),Z35,Z35⟩,⟨(R u20 Z973 20),Z6518,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1905,Z7637,Z1905,Z1905⟩,Z2854⟩,⟨⟨(R u71 Z324 71),(R (R Z5371 u60 60) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z6795,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2080 u72 72) u112 112),Z3352⟩,⟨⟨(R u76 Z523 76),(R (R Z5759 u60 60) u124 124),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1378,Z6923,Z1378,Z1378⟩,Z2295,Z3575⟩,⟨⟨(R u7 Z722 7),Z6146,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z7378,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2619,Z3805⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4711 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z989 20),Z6606,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1952,Z7728,Z1952,Z1952⟩,Z2908⟩,⟨⟨(R u7 Z341 7),(R (R Z5479 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z6827,Z1182,Z1182⟩,Z2131,Z3408⟩,⟨⟨(R u76 Z594 76),(R (R (R (R Z5860 u56 56) u60 60) u114 114) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1485,Z6986,Z1485,Z1485⟩,(R Z2347 u125 125),Z3637⟩,⟨⟨(R u76 Z785 76),Z6218,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1763 u114 114),Z7499,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2662,Z3866⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5000 u60 60) u100 100) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1067,Z6670,Z1067,Z1067⟩,⟨Z1973,(R Z7765 u92 92),Z1973,Z1973⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z430 65),(R (R Z5579 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),Z6859,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2188,Z3449⟩,⟨⟨Z647,Z6002,Z647,Z647⟩,⟨(R u127 Z1583 127),Z7093,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u127 Z2443 127),Z3689⟩,⟨⟨(R u65 Z853 65),Z6350,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u100 100),Z7544,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2735,(R (R Z4247 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4464 u32 32) u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),Z6442,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1836,(R Z7593 u92 92),Z1836,Z1836⟩,(R u126 Z2818 126)⟩,⟨⟨Z293,(R (R Z5290 u60 60) u124 124),Z293,Z293⟩,⟨Z1118,(R Z6754 u92 92),Z1118,Z1118⟩,(R u71 Z2018 71),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z483,(R (R (R (R Z5696 u60 60) u100 100) u114 114) u124 124),Z483,Z483⟩,⟨(R Z1339 u94 94),Z6893,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2238 u123 123),Z3527⟩,⟨⟨(R Z701 u94 94),Z6090,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1663 1),Z7299,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2547 121),Z3754⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4615 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z977 20),(R Z6542 u92 92),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1921,Z7665,Z1921,Z1921⟩,Z2858⟩,⟨⟨(R u71 Z328 71),(R (R Z5395 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z6804,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2086 57),Z3372⟩,⟨⟨Z545,(R (R Z5784 u60 60) u124 124),Z545,Z545⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z6936 u92 92),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R (R Z2319 u46 46) u61 61),Z3594⟩,⟨⟨(R u71 Z736 71),Z6162,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1724,Z7399,Z1724,Z1724⟩,Z2635,Z3818⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4721 u56 56) u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z996 20),Z6622,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1957,(R Z7743 u92 92),Z1957,Z1957⟩,Z2916⟩,⟨⟨Z387,(R (R Z5504 u60 60) u124 124),Z387,Z387⟩,⟨Z1217,Z6837,Z1217,Z1217⟩,(R (R Z2159 u46 46) u58 58),Z3417⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5954,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6995 u92 92),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 Z2391 126),Z3645⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z6238,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1773,Z7508,Z1773,Z1773⟩,Z2666,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5045 u60 60) u114 114) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,Z6686,Z1074,Z1074⟩,⟨Z1977,Z7803,Z1977,Z1977⟩,(R u121 Z2961 121)⟩,⟨⟨Z446,(R (R (R (R Z5596 u32 32) u60 60) u100 100) u124 124),Z446,Z446⟩,⟨(R u121 Z1274 121),Z6867,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2196,Z3458⟩,⟨⟨Z652,Z6018,Z652,Z652⟩,⟨(R u127 Z1588 127),(R Z7129 u92 92),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u48 Z2459 48),Z3707⟩,⟨⟨(R u20 Z866 20),Z6366,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1820,Z7559,Z1820,Z1820⟩,(R (R Z2744 u54 54) u61 61),Z4299⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29381 ok29381)
