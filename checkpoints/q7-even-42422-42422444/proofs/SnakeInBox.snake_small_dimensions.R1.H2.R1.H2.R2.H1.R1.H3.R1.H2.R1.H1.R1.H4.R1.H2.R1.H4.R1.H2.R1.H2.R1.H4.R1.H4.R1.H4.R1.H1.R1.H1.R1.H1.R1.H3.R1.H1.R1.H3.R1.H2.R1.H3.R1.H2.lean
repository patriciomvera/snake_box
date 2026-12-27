import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s24164 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008892084880637976) (lf 90117) (lf 90117)) (node (lf 11879669901) (lf 1080969471201902644) (lf 11879669901) (lf 11879669901)) (node (lf 66526963769429) (lf 84671522357256) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211569) (lf 12349423658) (lf 3211569) (lf 3211569))) (node (node (lf 10537246853) (lf 123151745466392) (lf 10537246853) (lf 10537246853)) (node (lf 7010591510958326464662) (lf 9371900852629469298742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401054597152) (lf 6272613637970259607564) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3441009) (lf 122059750096976) (lf 3441009) (lf 3441009))) (node (node (lf 47832447000599) (lf 954848888547278876) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161584323) (lf 1053958868151468108) (lf 14161584323) (lf 14161584323)) (node (lf 110621361578709332299202606) (lf 891813891221798932) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 981870486713761803)) (node (node (lf 14966579351) (lf 105558888153128) (lf 14966579351) (lf 14966579351)) (node (lf 16040730831) (lf 1144040757645852758) (lf 16040730831) (lf 16040730831)) (node (lf 16577781943) (lf 7674566195271317061658) (lf 16577781943) (lf 16577781943)) (lf 1053947873035026443))) (node (node (node (lf 7158066364012550996100) (lf 139646432772120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 1053958868151468084) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 7969741112153366380552) (lf 1794139) (lf 1794139)) (node (lf 3211591) (lf 936856486981271620) (lf 3211591) (lf 3211591))) (node (node (lf 1695903) (lf 1144040757645852696) (lf 1695903) (lf 1695903)) (node (lf 12013887643) (lf 8855491097756464660534) (lf 12013887643) (lf 12013887643)) (node (lf 1859779) (lf 936849886958714892) (lf 1859779) (lf 1859779)) (lf 3187075)) (node (node (lf 48929945329673) (lf 981870486714236956) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217821735768159698950) (lf 1144037459110920268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9372026984762366017742) (lf 108861583835156) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 123151745089543)) (node (node (lf 123708011454621) (lf 1008922871206674472) (lf 123708011454621) (lf 123708011454621)) (node (lf 131956429430990) (lf 9150639022727563657306) (lf 131956429430990) (lf 131956429430990)) (node (lf 140204310388959) (lf 7674638256163890004000) (lf 140204310388959) (lf 140204310388959)) (lf 1008922871206674443))) (node (node (node (lf 13221798021) (lf 100061329932312) (lf 13221798021) (lf 13221798021)) (node (lf 16174686383) (lf 1144034160575987764) (lf 16174686383) (lf 16174686383)) (node (lf 1794261) (lf 7674728314962298044424) (lf 1794261) (lf 1794261)) (node (lf 3359063) (lf 15973417070) (lf 3359063) (lf 3359063))) (node (node (lf 10805715081) (lf 864776894657495068) (lf 10805715081) (lf 10805715081)) (node (lf 12953575599) (lf 8634031095177303195712) (lf 12953575599) (lf 12953575599)) (node (lf 13208400242012121219142) (lf 8781650055176219508748) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 100059182202887)) (node (node (lf 1286173) (lf 9371954881531346681884) (lf 1286173) (lf 1286173)) (node (lf 1477229061658427460) (lf 1144030862041071700) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 132507124760752) (lf 7969714098252183502870) (lf 132507124760752) (lf 132507124760752)) (lf 123154631229492)) (node (node (lf 15235080355) (lf 1035951066443415592) (lf 15235080355) (lf 15235080355)) (node (lf 981901281160872082) (lf 9150639029324633423974) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3547567) (lf 828753601907441700) (lf 3547567) (lf 3547567)) (lf 1035947767908483083))) (node (node (node (lf 9664798854) (lf 5771984920) (lf 9664798854) (lf 9664798854)) (node (lf 11437260579116744491030) (lf 7822284278442500816950) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202833862815) (lf 130851011411976) (lf 140202833862815) (lf 140202833862815)) (node (lf 3490145) (lf 7674755370644922777670) (lf 3490145) (lf 3490145))) (node (node (lf 1220629) (lf 8264961085922410414108) (lf 1220629) (lf 1220629)) (node (lf 4362592289) (lf 9371927879724791709760) (lf 4362592289) (lf 4362592289)) (node (lf 13355938164155175485482) (lf 7674566191972782178324) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 131950455947288)) (node (node (lf 720662262378037388) (lf 123151745187880) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1495239061920104516) (lf 9371999948313946046548) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023543) (lf 107762206408726) (lf 2023543) (lf 2023543)) (lf 1008906378532012043)) (node (node (lf 1035927981061849222) (lf 954863182198259764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215151174) (lf 7305577260705321746440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 972878685722574886) (lf 3293463) (lf 3293463)) (lf 1117019159478976523)))) (node (node (node (node (lf 286739) (lf 1116978477548142616) (lf 286739) (lf 286739)) (node (lf 11812552868) (lf 5771984948) (lf 11812552868) (lf 11812552868)) (node (lf 66526426865689) (lf 7305631303900850290696) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522869) (lf 936849889374634032) (lf 3522869) (lf 3522869))) (node (node (lf 81605370723245044590002182) (lf 139646433148952) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651826838) (lf 1116992771199778870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025179345) (lf 7674566187574735667212) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359091) (lf 130856782774366) (lf 3359091) (lf 3359091))) (node (node (lf 86871553228934) (lf 1053928081825824796) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235342531) (lf 126450683002956) (lf 15235342531) (lf 15235342531)) (node (lf 132507192090799) (lf 12349243412) (lf 132507192090799) (lf 132507192090799)) (lf 1080949679992307723)) (node (node (lf 53328528793625) (lf 1116998268757737512) (lf 53328528793625) (lf 53328528793625)) (node (lf 14966972615) (lf 1117024657037197398) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161176) (lf 7453232287984164061210) (lf 206716307161176) (lf 206716307161176)) (lf 1144019866924613643))) (node (node (node (lf 2483101701) (lf 116553870114840) (lf 2483101701) (lf 2483101701)) (node (lf 12819226795) (lf 119852807929908) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224275482) (lf 828759097586614280) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195211) (lf 972886383511928902) (lf 3195211) (lf 3195211))) (node (node (lf 2214731789) (lf 864776894657396764) (lf 2214731789) (lf 2214731789)) (node (lf 11946770586) (lf 9372026953419035902006) (lf 11946770586) (lf 11946770586)) (node (lf 15504007331) (lf 7453340366678639755276) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 10330573015638421454856) (lf 1116978477548617756) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 126457663250566) (lf 1080992560946430028) (lf 126457663250566) (lf 126457663250566)) (node (lf 9372026984762097385646) (lf 111060607123476) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 128649974317067)) (node (node (lf 1008911880453079196) (lf 1117009263874179112) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1080987069898670224) (lf 9372063002007264231514) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140204243271902) (lf 999900283084193824) (lf 140204243271902) (lf 140204243271902)) (lf 1144030862041055243))) (node (node (node (lf 319495) (lf 1116992771199516696) (lf 319495) (lf 319495)) (node (lf 1080969475564880016) (lf 1117015860944044084) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1745053) (lf 7674737322161552801800) (lf 1745053) (lf 1745053)) (node (lf 3539287) (lf 7969885260326791331908) (lf 3539287) (lf 3539287))) (node (node (lf 14027071633) (lf 981870486713958428) (lf 14027071633) (lf 14027071633)) (node (lf 140200686117039) (lf 981890277923536960) (lf 140200686117039) (lf 140200686117039)) (node (lf 1108016365720846534) (lf 828744804740546580) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 105557411430411)) (node (node (lf 1946378261) (lf 8855491083462813499420) (lf 1946378261) (lf 1946378261)) (node (lf 1663051) (lf 9150566961834990714964) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 7305658333195195957270) (lf 974899) (lf 974899)) (lf 128649974415371)) (node (node (lf 1315073083908046852) (lf 1144037459110920232) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1531272257522515988) (lf 9372026982006338224234) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293449) (lf 828759099465662500) (lf 3293449) (lf 3293449)) (lf 1117012563684425818))) (node (node (node (lf 221195) (lf 131948912148504) (lf 221195) (lf 221195)) (node (lf 11437512784544503480342) (lf 954863182198439990) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1144037465621479582) (lf 7674512144379207122956) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3408231) (lf 114362497499206) (lf 3408231) (lf 3408231))) (node (node (lf 29138736029701) (lf 9150404801462079504412) (lf 29138736029701) (lf 29138736029701)) (node (lf 106115691389089) (lf 9150593972437638709312) (lf 106115691389089) (lf 106115691389089)) (node (lf 130857656139946) (lf 6493992585651732906004) (lf 130857656139946) (lf 130857656139946)) (lf 85764591550471)) (node (node (lf 6375612447) (lf 136347495333928) (lf 6375612447) (lf 6375612447)) (node (lf 1495239061920055308) (lf 1035947767908483158) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147447) (lf 108861718052886) (lf 8121147447) (lf 8121147447)) (lf 1080963973643681803)) (node (node (lf 22542605918217) (lf 1035927976698888244) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777753) (lf 8191020976244990836744) (lf 1777753) (lf 1777753)) (node (lf 3490073) (lf 7674728331454972461094) (lf 3490073) (lf 3490073)) (lf 1117021359777448042)))) (node (node (node (node (lf 1335429) (lf 5100601368) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 128649974612020) (lf 3288719403) (lf 3288719403)) (node (lf 8120901657) (lf 87970057289736) (lf 8120901657) (lf 8120901657)) (node (lf 3522871) (lf 114361021104176) (lf 3522871) (lf 3522871))) (node (node (lf 1433745) (lf 1117012562409111576) (lf 1433745) (lf 1433745)) (node (lf 136352328261814) (lf 9150566945342316298294) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272225) (lf 7010528436916257636364) (lf 15101272225) (lf 15101272225)) (lf 3252619)) (node (node (lf 18143619768341) (lf 954848888681562140) (lf 18143619768341) (lf 18143619768341)) (node (lf 5704884293) (lf 1008926169741606988) (lf 5704884293) (lf 5704884293)) (node (lf 140203907735727) (lf 8781505944386189901844) (lf 140203907735727) (lf 140203907735727)) (lf 3489988615)) (node (node (lf 53330676293661) (lf 123151745384488) (lf 53330676293661) (lf 53330676293661)) (node (lf 62128917192783) (lf 8634085152666482901082) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712122552) (lf 7453277323980437848090) (lf 16712122552) (lf 16712122552)) (lf 128649974611979))) (node (node (node (lf 9463472261) (lf 126450682724376) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 131948912230452) (lf 16040583343) (lf 16040583343)) (node (lf 14967070875) (lf 891813890416492552) (lf 14967070875) (lf 14967070875)) (node (lf 3457357) (lf 972888582535184458) (lf 3457357) (lf 3457357))) (node (node (lf 3288473609) (lf 981870486713860124) (lf 3288473609) (lf 3288473609)) (node (lf 434205) (lf 1008911876090331200) (lf 434205) (lf 434205)) (node (lf 1851588) (lf 7674755338759085572108) (lf 1851588) (lf 1851588)) (lf 3506559)) (node (node (lf 85232590831888008332066826) (lf 8634058096983858167836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294601) (lf 1144046255204073548) (lf 4765294601) (lf 4765294601)) (node (lf 202317723713584) (lf 8191327227616722354196) (lf 202317723713584) (lf 202317723713584)) (lf 105562176487476)) (node (node (lf 2886000675) (lf 126450683002920) (lf 2886000675) (lf 2886000675)) (node (lf 6107603027) (lf 9371981940512506298464) (lf 6107603027) (lf 6107603027)) (node (lf 1148553160883421374) (lf 7674737335355692335136) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 126452897726550))) (node (node (node (lf 1368199) (lf 105558888153112) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 1117019159478976564) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701915) (lf 7674755336560062316552) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473755) (lf 111063828348996) (lf 3473755) (lf 3473755))) (node (node (lf 10403094675) (lf 1080949679992504348) (lf 10403094675) (lf 10403094675)) (node (lf 17114325175) (lf 1080969471202082880) (lf 17114325175) (lf 17114325175)) (node (lf 1108016365720617126) (lf 7305604288900155785236) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 9060401176)) (node (node (lf 1946329101) (lf 9372026939125384740892) (lf 1946329101) (lf 1946329101)) (node (lf 981897982089117834) (lf 9150593983432754987092) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1666396739890462770) (lf 7674638250666331865110) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 136348770959412)) (node (node (lf 56628540153895) (lf 1080992560946429992) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311307530437) (lf 5534689829625983565832) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162383) (lf 12349374500) (lf 3162383) (lf 3162383)) (lf 1035951066443415563))) (node (node (node (lf 1269899) (lf 981901273039798296) (lf 1269899) (lf 1269899)) (node (lf 105015777091751) (lf 1116992771199696950) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 82472767504396) (lf 1843297) (lf 1843297)) (node (lf 3391851) (lf 122059079008326) (lf 3391851) (lf 3391851))) (node (node (lf 85771907383428) (lf 864776896133988380) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115624272032) (lf 8855491103254022799424) (lf 106115624272032) (lf 106115624272032)) (node (lf 62129856929895) (lf 7674593213570546450452) (lf 62129856929895) (lf 62129856929895)) (lf 85765396856843)) (node (node (lf 10805829787) (lf 100061329932328) (lf 10805829787) (lf 10805829787)) (node (lf 7449747535) (lf 1144034160575987798) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 8191291199919214952470) (lf 7986798679) (lf 7986798679)) (lf 105562176667712)) (node (node (lf 1333091880732508168) (lf 1144014369366392884) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 48934106603545) (lf 6124994647185017716744) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178785) (lf 108862791794726) (lf 3178785) (lf 3178785)) (lf 85764591550488)))) (node (node (node (node (lf 1597579) (lf 123151745089560) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 116554004594740) (lf 4228243499) (lf 4228243499)) (node (lf 136354476007636) (lf 828753600028393480) (lf 136354476007636) (lf 136354476007636)) (node (lf 3350935) (lf 936853188446388286) (lf 3350935) (lf 3350935))) (node (node (lf 1695883) (lf 1080987063388209176) (lf 1695883) (lf 1695883)) (node (lf 16644571321) (lf 8855446061760190873654) (lf 16644571321) (lf 16644571321)) (node (lf 1859683) (lf 8781415867995595816972) (lf 1859683) (lf 1859683)) (lf 3449251)) (node (node (lf 48930482233367) (lf 8634031075386093895708) (lf 48930482233367) (lf 48930482233367)) (node (lf 116561454579844) (lf 1117012562409111628) (lf 116561454579844) (lf 116561454579844)) (node (lf 140203773485263) (lf 7969876226739257507860) (lf 140203773485263) (lf 140203773485263)) (lf 100064618266664)) (node (node (lf 87046200935750735069642768) (lf 136347495530536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7584096337) (lf 8855473103149164445786) (lf 7584096337) (lf 7584096337)) (node (lf 69826438225983) (lf 7969930273233320935450) (lf 69826438225983) (lf 69826438225983)) (lf 116554004594699))) (node (node (node (lf 11074117765) (lf 139646432870424) (lf 11074117765) (lf 11074117765)) (node (lf 62125695639569) (lf 1035947767908483124) (lf 62125695639569) (lf 62125695639569)) (node (lf 122610245001371) (lf 12349145096) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424597) (lf 13960151120) (lf 3424597) (lf 3424597))) (node (node (lf 9731940489) (lf 1080949679992406044) (lf 9731940489) (lf 9731940489)) (node (lf 69823216672799) (lf 954868679890862144) (lf 69823216672799) (lf 69823216672799)) (node (lf 1605796) (lf 7969930265536739541004) (lf 1605796) (lf 1605796)) (lf 2684551175)) (node (node (lf 10671579283) (lf 8486511165991677591580) (lf 10671579283) (lf 10671579283)) (node (lf 5973352517) (lf 1035944469373567060) (lf 5973352517) (lf 5973352517)) (node (lf 132507191877809) (lf 130851816718356) (lf 132507191877809) (lf 132507191877809)) (lf 5771788299)) (node (node (lf 12013838499) (lf 1035947767908483112) (lf 12013838499) (lf 12013838499)) (node (lf 14295916739) (lf 9150666047623862812768) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 7969930276531855818784) (lf 3318163) (lf 3318163)) (lf 131948912230411))) (node (node (node (lf 2751668233) (lf 1080969471201902616) (lf 2751668233) (lf 2751668233)) (node (lf 3557072917) (lf 1144042956669141044) (lf 3557072917) (lf 3557072917)) (node (lf 69825364451415) (lf 114358336749576) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375457) (lf 8191327254005001420868) (lf 3375457) (lf 3375457))) (node (node (lf 12013723795) (lf 819740899189112860) (lf 12013723795) (lf 12013723795)) (node (lf 140200551833759) (lf 8486484164185122619456) (lf 140200551833759) (lf 140200551833759)) (node (lf 1630363545429098570) (lf 6493974571253223391252) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 123154362794008)) (node (node (lf 10537361557) (lf 5100699688) (lf 10537361557) (lf 10537361557)) (node (lf 44535388921925) (lf 9150621005030519259220) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 999900282413105174) (lf 1859795) (lf 1859795)) (lf 100064618528822)) (node (node (lf 100617059360931) (lf 1144046255204073512) (lf 100617059360931) (lf 100617059360931)) (node (lf 14295802005) (lf 6124985639985762959368) (lf 14295802005) (lf 14295802005)) (node (lf 3293455) (lf 7969786164642314584102) (lf 3293455) (lf 3293455)) (lf 1117015860944044043))) (node (node (node (lf 9887580933094851559428) (lf 1080980466318344216) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135802102669479) (lf 8265096208204882935862) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457315920) (lf 7453178237092054122508) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3285391) (lf 122059347443786) (lf 3285391) (lf 3285391))) (node (node (lf 954848892909928580) (lf 8633941003393546321948) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033746499) (lf 9372062987713613070400) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574823) (lf 7969786154746709934100) (lf 69826572574823) (lf 69826572574823)) (lf 864776894657298443)) (node (node (lf 10671579287) (lf 1053942375476805672) (lf 10671579287) (lf 10671579287)) (node (lf 7449862223) (lf 1117015860944044118) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 6272613645666841002010) (lf 16712130791) (lf 16712130791)) (lf 981890277923356683)) (node (node (lf 1433771) (lf 981890277923356724) (lf 1433771) (lf 1433771)) (node (lf 8120901719) (lf 7969669054559328321544) (lf 8120901719) (lf 8120901719)) (node (lf 3309863) (lf 8191327237512327004198) (lf 3309863) (lf 3309863)) (lf 85767007469592))))) (node (node (node (node (node (lf 155653) (lf 1035913683047514136) (lf 155653) (lf 155653)) (node (lf 11476967565) (lf 1116998268757737524) (lf 11476967565) (lf 11476967565)) (node (lf 53332287332377) (lf 6125039683181291503624) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244337) (lf 107763548586026) (lf 3244337) (lf 3244337))) (node (node (lf 702640716170477700) (lf 126450683002904) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653869361651925158) (lf 981884780365398070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321433) (lf 7231844329804901122060) (lf 15101321433) (lf 15101321433)) (node (lf 3457393) (lf 130855843250256) (lf 3457393) (lf 3457393))) (node (node (lf 84022336846697872777953286) (lf 981870486714155036) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 1080980466318344268) (lf 15235326147) (lf 15235326147)) (node (lf 132507192090855) (lf 936849887495585812) (lf 132507192090855) (lf 132507192090855)) (lf 1008892084880637963)) (node (node (lf 14966841503) (lf 981890277923356712) (lf 14966841503) (lf 14966841503)) (node (lf 13893198023) (lf 1080992560946430038) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 7969714100451206758426) (lf 2039929) (lf 2039929)) (lf 1080969471201902603))) (node (node (node (lf 1089541) (lf 100059182432280) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 1080980466318344244) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 8191102041038283653128) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408201) (lf 972885284000301124) (lf 3408201) (lf 3408201))) (node (node (lf 1695919) (lf 1117021358502264856) (lf 1695919) (lf 1695919)) (node (lf 12752142506) (lf 9150639002936354357302) (lf 12752142506) (lf 12752142506)) (node (lf 1859747) (lf 972878683977744396) (lf 1859747) (lf 1859747)) (lf 3219847)) (node (node (lf 48930482233353) (lf 1008892084881113116) (lf 48930482233353) (lf 48930482233353)) (node (lf 113263053914246) (lf 1080990361923141708) (lf 113263053914246) (lf 113263053914246)) (node (lf 9372026984762366017710) (lf 7674755343157132083220) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 123154362794024)) (node (node (lf 123708011454609) (lf 1035944469373550632) (lf 123708011454609) (lf 123708011454609)) (node (lf 123159329751184) (lf 9371999951612480929882) (lf 123159329751184) (lf 123159329751184)) (node (lf 140204310388927) (lf 7969786161343779700768) (lf 140204310388927) (lf 140204310388927)) (lf 1008922874092453972))) (node (node (node (lf 1105927) (lf 981884780365135896) (lf 1105927) (lf 1105927)) (node (lf 12953460881) (lf 1035951066443415604) (lf 12953460881) (lf 12953460881)) (node (lf 1794205) (lf 7969876220142187741192) (lf 1794205) (lf 1794205)) (node (lf 3408215) (lf 108864402407486) (lf 3408215) (lf 3408215))) (node (node (lf 11879456905) (lf 85767007666204) (lf 11879456905) (lf 11879456905)) (node (lf 12953575583) (lf 8855392024062220468288) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219110) (lf 5903633724897170210836) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 100064618266648)) (node (node (lf 18143888236565) (lf 8855473069064303984668) (lf 18143888236565) (lf 18143888236565)) (node (lf 1477229060987322376) (lf 8265123246295321624660) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16174940336) (lf 87970996813846) (lf 16174940336) (lf 16174940336)) (lf 126450682724363)) (node (node (lf 8338730055520019054755) (lf 1053965465221333032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1744981) (lf 9150666050922397696102) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 7674593222366639472676) (lf 3383707) (lf 3383707)) (lf 1053962166686400523))) (node (node (node (lf 9664798852) (lf 123151745384472) (lf 9664798852) (lf 9664798852)) (node (lf 11437512784544503578662) (lf 8043645207327418089526) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202699612319) (lf 7231790286609372577804) (lf 140202699612319) (lf 140202699612319)) (node (lf 3514795) (lf 111063962566726) (lf 3514795) (lf 3514795))) (node (node (lf 29138736029715) (lf 8486322014807327686684) (lf 29138736029715) (lf 29138736029715)) (node (lf 35738356162593) (lf 8486511185782886891584) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407411962059) (lf 7969714097152671875092) (lf 131407411962059) (lf 131407411962059)) (lf 136348502523928)) (node (node (lf 1302559) (lf 126450682724392) (lf 1302559) (lf 1302559)) (node (lf 12248998395249496195084) (lf 9150666041026793046100) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523817079) (lf 7674737329858134196246) (lf 8523817079) (lf 8523817079)) (lf 1035927976698888203)) (node (node (lf 1035927981531652230) (lf 100061329932340) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 103367511432038939215151126) (lf 7453151213295266594824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326231) (lf 999900283486847014) (lf 3326231) (lf 3326231)) (lf 1144040757645852683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144000075715018776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11812552844) (lf 119852807847988) (lf 11812552844) (lf 11812552844)) (node (lf 8120967257) (lf 7453205256490795139080) (lf 8120967257) (lf 8120967257)) (node (lf 3359031) (lf 972878686393663536) (lf 3359031) (lf 3359031))) (node (node (lf 1187979) (lf 1008926169741606936) (lf 1187979) (lf 1187979)) (node (lf 9076653868811560468630) (lf 8486484158687564480566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025179297) (lf 7969714092754625363980) (lf 123710025179297) (lf 123710025179297)) (lf 3391859)) (node (node (lf 100065692762246) (lf 1080949679992700956) (lf 100065692762246) (lf 100065692762246)) (node (lf 14161633475) (lf 128649974693964) (lf 14161633475) (lf 14161633475)) (node (lf 140203907735783) (lf 1071957876316946452) (lf 140203907735783) (lf 140203907735783)) (lf 1116978477548142603)) (node (node (lf 35736342732825) (lf 1144019866924613672) (lf 35736342732825) (lf 35736342732825)) (node (lf 16040714439) (lf 1144046255204073558) (lf 16040714439) (lf 16040714439)) (node (lf 25233924184) (lf 7453250302382673575962) (lf 25233924184) (lf 25233924184)) (lf 119852807847947))) (node (node (node (lf 1409392645) (lf 5771788312) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 123151745466420) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224209946) (lf 7969786148149640167432) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375437) (lf 999907981276201030) (lf 3375437) (lf 3375437))) (node (node (lf 3288473613) (lf 85767007567900) (lf 3288473613) (lf 3288473613)) (node (lf 104465551409306) (lf 954868679756578880) (lf 104465551409306) (lf 104465551409306)) (node (lf 15772442819) (lf 107761535320076) (lf 15772442819) (lf 15772442819)) (lf 3408255)) (node (node (lf 10330573015638421438472) (lf 1144000075715493916) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1035941177349128326) (lf 1117021358502264908) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9372022478413690945710) (lf 8781559987581718446100) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 131950724382760)) (node (node (lf 8265006124671624773776) (lf 1144030862041055272) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 131956429430928) (lf 8634112177562782056544) (lf 131956429430928) (lf 131956429430928)) (node (lf 140204243271870) (lf 12349341728) (lf 140204243271870) (lf 140204243271870)) (lf 119852807929867))) (node (node (node (lf 581639) (lf 1144014369366392856) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 1144037459110920244) (lf 1466419) (lf 1466419)) (node (lf 123159933780124) (lf 7969885227341442498568) (lf 123159933780124) (lf 123159933780124)) (node (lf 3359067) (lf 8191246189211708604484) (lf 3359067) (lf 3359067))) (node (node (lf 14027202705) (lf 1008892084880834588) (lf 14027202705) (lf 14027202705)) (node (lf 140200686117023) (lf 1008911876090413120) (lf 140200686117023) (lf 140200686117023)) (node (lf 1108016365720846502) (lf 7969669061156398088212) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9060319256)) (node (node (lf 18143888187405) (lf 9150638988642703196188) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829979623499) (lf 8486511196778003169364) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 8191102048734865047574) (lf 811091) (lf 811091)) (lf 128652189450292)) (node (node (lf 1351843) (lf 1053968763756265512) (lf 1351843) (lf 1351843)) (node (lf 1531270608053633044) (lf 9372063010803357253738) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 7969786163542802956324) (lf 3178765) (lf 3178765)) (lf 1144034160575987719))) (node (node (node (lf 352267) (lf 136347495530520) (lf 352267) (lf 352267)) (node (lf 105015777091763) (lf 1008906378532192310) (lf 105015777091763) (lf 105015777091763)) (node (lf 9371954918371161129118) (lf 7969660049559096819724) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424615) (lf 8781587036667273412678) (lf 3424615) (lf 3424615))) (node (node (lf 46732801155093) (lf 9371765730346996776988) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288670369) (lf 9371954901322555981888) (lf 106115288670369) (lf 106115288670369)) (node (lf 130857655943338) (lf 7969732111551181389844) (lf 130857655943338) (lf 130857655943338)) (lf 85764591550475)) (node (node (lf 4228112407) (lf 139646432870440) (lf 4228112407) (lf 4228112407)) (node (lf 1695823) (lf 1053962166686400598) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 7969903249436533407766) (lf 8523800679) (lf 8523800679)) (lf 1144014369366392839)) (node (node (lf 26940786663433) (lf 1053942375476805684) (lf 26940786663433) (lf 26940786663433)) (node (lf 53332287348821) (lf 81372987424776) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522841) (lf 7969876236634862157862) (lf 3522841) (lf 3522841)) (lf 1144042956669141003)))) (node (node (node (node (lf 1597573) (lf 116553870016536) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 131948912148532) (lf 3288719399) (lf 3288719399)) (node (lf 136904298930389) (lf 828752500516749320) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162431) (lf 130853695766576) (lf 3162431) (lf 3162431))) (node (node (lf 1695889) (lf 1144034160575987736) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 9371927874227233570870) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101206689) (lf 7453250294686092181516) (lf 15101206689) (lf 15101206689)) (lf 3375481)) (node (node (lf 13745439023113) (lf 8043735265026314502172) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412128261) (lf 1035947767908483148) (lf 46734412128261) (lf 46734412128261)) (node (lf 140203773485287) (lf 7305793440084505690132) (lf 140203773485287) (lf 140203773485287)) (lf 9060122664)) (node (node (lf 53328528744465) (lf 126450682921000) (lf 53328528744465) (lf 53328528744465)) (node (lf 6510223437) (lf 8855446081551400173658) (lf 6510223437) (lf 6510223437)) (node (lf 136905708208312) (lf 936849887898239002) (lf 136905708208312) (lf 136905708208312)) (lf 131948912148491))) (node (node (node (lf 10000343173) (lf 128649974415384) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 136347495612468) (lf 1450033) (lf 1450033)) (node (lf 14698569931) (lf 936849886690279432) (lf 14698569931) (lf 14698569931)) (node (lf 3490125) (lf 13557497930) (lf 3490125) (lf 3490125))) (node (node (lf 5435957257) (lf 1008892084880736284) (lf 5435957257) (lf 5435957257)) (node (lf 1564735) (lf 1080969471202000960) (lf 1564735) (lf 1564735)) (node (lf 1851556) (lf 8191264172823892541452) (lf 1851556) (lf 1851556)) (lf 9059893259)) (node (node (lf 10671595675) (lf 8855419025868775440412) (lf 10671595675) (lf 10671595675)) (node (lf 5973352519) (lf 1144050653250650188) (lf 5973352519) (lf 5973352519)) (node (lf 1657386792661942320) (lf 118757188632596) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 105557411659787)) (node (node (lf 6644097059) (lf 128649974693928) (lf 6644097059) (lf 6644097059)) (node (lf 5704933443) (lf 8855491120846208843872) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 8191246169420499304480) (lf 3227907) (lf 3227907)) (lf 126450683002891))) (node (node (node (lf 1630343) (lf 981890277923356696) (lf 1630343) (lf 1630343)) (node (lf 12282388627) (lf 1144040757645852724) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701911) (lf 111059801817096) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490139) (lf 7969930296323065118788) (lf 3490139) (lf 3490139))) (node (node (lf 12013707411) (lf 1116978477548339228) (lf 12013707411) (lf 12013707411)) (node (lf 17114325167) (lf 1116998268757917760) (lf 17114325167) (lf 17114325167)) (node (lf 1925227) (lf 7674539170375017906196) (lf 1925227) (lf 1925227)) (lf 5771558923)) (node (node (lf 10477894764999764770828) (lf 9372062967922403770396) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1053955576127045770) (lf 9371954912317672259668) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023651) (lf 7969786155846221561878) (lf 2023651) (lf 2023651)) (lf 139646432870411)) (node (node (lf 56628003266595) (lf 1117021358502264872) (lf 56628003266595) (lf 56628003266595)) (node (lf 14564368581) (lf 5682263782215928414216) (lf 14564368581) (lf 14564368581)) (node (lf 3211535) (lf 122056797306916) (lf 3211535) (lf 3211535)) (lf 1053965465221333003))) (node (node (node (lf 1400971) (lf 1008922871206674456) (lf 1400971) (lf 1400971)) (node (lf 105015777091735) (lf 1144014369366573110) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690018337) (lf 6272586616372495335436) (lf 53332690018337) (lf 53332690018337)) (node (lf 3441003) (lf 130855172161606) (lf 3441003) (lf 3441003))) (node (node (lf 954848892909928580) (lf 8043645193033766928412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115624206496) (lf 9150639008433912496192) (lf 106115624206496) (lf 106115624206496)) (node (lf 69826572574827) (lf 7969741118750436147220) (lf 69826572574827) (lf 69826572574827)) (lf 85771235524636)) (node (node (lf 10805829783) (lf 981884780365135912) (lf 10805829783) (lf 10805829783)) (node (lf 5302214727) (lf 1035951066443415638) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 114359276273686) (lf 7986798647) (lf 7986798647)) (lf 105558888153099)) (node (node (lf 1333091880732491784) (lf 105558217064500) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6510288983) (lf 6493929528659879837704) (lf 6510288983) (lf 6510288983)) (node (lf 3211553) (lf 111061815083046) (lf 3211553) (lf 3211553)) (lf 85765396856856)))) (node (node (node (node (lf 1335443) (lf 126450682626072) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 981901273039798324) (lf 4228243495) (lf 4228243495)) (node (lf 16644776148) (lf 7231871349203642138632) (lf 16644776148) (lf 16644776148)) (node (lf 3506497) (lf 972881985465417790) (lf 3506497) (lf 3506497))) (node (node (lf 1302663) (lf 1117015860944044056) (lf 1302663) (lf 1302663)) (node (lf 12819259563) (lf 9150593966940080570422) (lf 12819259563) (lf 12819259563)) (node (lf 7181492323) (lf 7453277316283856453644) (lf 7181492323) (lf 7181492323)) (lf 3473785)) (node (node (lf 48929945346057) (lf 8855392004271011168284) (lf 48929945346057) (lf 48929945346057)) (node (lf 1630279) (lf 1144034160575987788) (lf 1630279) (lf 1630279)) (node (lf 140203773485231) (lf 107762072190996) (lf 140203773485231) (lf 140203773485231)) (lf 105562176487464)) (node (node (lf 106113677910173) (lf 139646433067048) (lf 106113677910173) (lf 106113677910173)) (node (lf 62128917192721) (lf 9150621008329054142554) (lf 62128917192721) (lf 62128917192721)) (node (lf 1720444884563640414) (lf 114359544709146) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 981901273039798283))) (node (node (node (lf 13221601413) (lf 864791188308672536) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132681310224) (lf 1053962166686400564) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120410684874907) (lf 8191210127429340741640) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473749) (lf 999917876880851032) (lf 3473749) (lf 3473749))) (node (node (lf 10805715085) (lf 1116978477548240924) (lf 10805715085) (lf 10805715085)) (node (lf 11732417495893667069982) (lf 8043735284817523802176) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1892455) (lf 114358605185036) (lf 1892455) (lf 1892455)) (lf 9060024344)) (node (node (lf 14698143899) (lf 8634085118581622439964) (lf 14698143899) (lf 14698143899)) (node (lf 5436383241) (lf 1053958868151484500) (lf 5436383241) (lf 5436383241)) (node (lf 16175186128) (lf 6125039690877872898070) (lf 16175186128) (lf 16175186128)) (lf 119852807651339)) (node (node (lf 15235063971) (lf 1080983764853276712) (lf 15235063971) (lf 15235063971)) (node (lf 14295916691) (lf 9372026976508780085344) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 114359947362336) (lf 3449251) (lf 3449251)) (lf 136347495612427))) (node (node (node (lf 79790579942186610048679940) (lf 1116998268757737496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1387137825643986964) (lf 1117024657037197364) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105785658228184424395685918) (lf 8191327221019652587528) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3408225) (lf 118760409858116) (lf 3408225) (lf 3408225))) (node (node (lf 14161207443) (lf 7822239228152575868956) (lf 14161207443) (lf 14161207443)) (node (lf 9371810785588483047582) (lf 8634058116775067467840) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1630363545429098538) (lf 828750302298767380) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 123151744958475)) (node (node (lf 10537361549) (lf 116553870114856) (lf 10537361549) (lf 10537361549)) (node (lf 44535388921869) (lf 9371981933915436531796) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 1071957876451164182) (lf 1859763) (lf 1859763)) (lf 981884780365135879)) (node (node (lf 127005875298467) (lf 1144050653250650152) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232775720983) (lf 6493920521460625080328) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 96768163708966) (lf 3162391) (lf 3162391)) (lf 1144037459110920203))) (node (node (node (lf 9887797105876965343236) (lf 1117009263874179096) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015642841255) (lf 8634031089679745056822) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401457315872) (lf 7674539165976971395084) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309935) (lf 130855440597066) (lf 3309935) (lf 3309935))) (node (node (lf 116558702747780) (lf 8855301932278463594524) (lf 116558702747780) (lf 116558702747780)) (node (lf 6644392003) (lf 981901273039798348) (lf 6644392003) (lf 6644392003)) (node (lf 69826572574799) (lf 96766955749396) (lf 69826572574799) (lf 69826572574799)) (lf 85767007469579)) (node (node (lf 12819095707) (lf 1080963973643681832) (lf 12819095707) (lf 12819095707)) (node (lf 14027448523) (lf 1053968763756265558) (lf 14027448523) (lf 14027448523)) (node (lf 16712130743) (lf 7231844337501482516506) (lf 16712130743) (lf 16712130743)) (lf 1008911876090232843)) (node (node (lf 1400995) (lf 1008911876090232884) (lf 1400995) (lf 1400995)) (node (lf 5973401625) (lf 8191029983444245594120) (lf 5973401625) (lf 5973401625)) (node (lf 3457321) (lf 122056931524646) (lf 3457321) (lf 3457321)) (lf 954848888546885656))))) (node (node (node (node (node (lf 286725) (lf 1053928081825431576) (lf 286725) (lf 286725)) (node (lf 11879620749) (lf 1144019866924613684) (lf 11879620749) (lf 11879620749)) (node (lf 8120901717) (lf 6493974564656153624584) (lf 8120901717) (lf 8120901717)) (node (lf 3375413) (lf 108863060230186) (lf 3375413) (lf 3375413))) (node (node (lf 139275) (lf 128649974693912) (lf 139275) (lf 139275)) (node (lf 9076653869361651925142) (lf 1008906378532274230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321425) (lf 7305631306099873546252) (lf 15101321425) (lf 15101321425)) (node (lf 3482023) (lf 122060286967896) (lf 3482023) (lf 3482023))) (node (node (lf 84023517438318590189256710) (lf 1008892084881031196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624729795) (lf 1144030862041055308) (lf 13624729795) (lf 13624729795)) (node (lf 140203907735787) (lf 972878684514615316) (lf 140203907735787) (lf 140203907735787)) (lf 1035913683047514123)) (node (node (lf 1318945) (lf 1008911876090232872) (lf 1318945) (lf 1318945)) (node (lf 14966972619) (lf 1117021358502264918) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161176) (lf 87971265249306) (lf 206716307161176) (lf 206716307161176)) (lf 1116998268757737483))) (node (node (node (lf 872488965) (lf 105557411659800) (lf 872488965) (lf 872488965)) (node (lf 16040468655) (lf 1117009263874179124) (lf 16040468655) (lf 16040468655)) (node (lf 50033349713947) (lf 91268592222216) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457353) (lf 13154844740) (lf 3457353) (lf 3457353))) (node (node (lf 7600842271574581133446) (lf 85765396955164) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12752142490) (lf 9371999931821271629878) (lf 12752142490) (lf 12752142490)) (node (lf 15772475619) (lf 999900281742016524) (lf 15772475619) (lf 15772475619)) (lf 3416479)) (node (node (lf 10330573015638421454868) (lf 1035913683047989276) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1035941177349128326) (lf 1117019159478976588) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8855513644349823500462) (lf 7969903248337021779988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 126452897726504)) (node (node (lf 864779649745649808) (lf 1053958868151468072) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 131955422773392) (lf 9150666044325327929434) (lf 131955422773392) (lf 131955422773392)) (node (lf 140204310257855) (lf 96767761055776) (lf 140204310257855) (lf 140204310257855)) (lf 1035944469373550603))) (node (node (node (lf 73735) (lf 1008906378532012056) (lf 73735) (lf 73735)) (node (lf 16174817457) (lf 1053965465221333044) (lf 16174817457) (lf 16174817457)) (node (lf 1843413) (lf 8191237149027105013768) (lf 1843413) (lf 1843413)) (node (lf 3424599) (lf 118760007204926) (lf 3424599) (lf 3424599))) (node (node (lf 14026940553) (lf 954848888547082268) (lf 14026940553) (lf 14026940553)) (node (lf 17114341567) (lf 9150539929242110165056) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526567) (lf 6124994653782087483412) (lf 131407143526567) (lf 131407143526567)) (lf 105557411430407)) (node (node (lf 18143888236557) (lf 9150620974244193681436) (lf 18143888236557) (lf 18143888236557)) (node (lf 1477229061658427400) (lf 8486484175180238897236) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 974947) (lf 7969732112650693017622) (lf 974947) (lf 974947)) (lf 128649974415367)) (node (node (lf 1351717) (lf 1080987063388209192) (lf 1351717) (lf 1351717)) (node (lf 46734814781461) (lf 9372063008604333998182) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178761) (lf 7969741127546529169444) (lf 3178761) (lf 3178761)) (lf 1080983764853276683))) (node (node (node (lf 1138699) (lf 126450682920984) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578646) (lf 8633941017687197483062) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1144037465621479630) (lf 7305577262904345001996) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3539297) (lf 7969930297422576746566) (lf 3539297) (lf 3539297))) (node (node (lf 29139004497941) (lf 8633895967397272535068) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362477601) (lf 8634085138372831739968) (lf 4362477601) (lf 4362477601)) (node (lf 131407411765419) (lf 87970862596116) (lf 131407411765419) (lf 131407411765419)) (lf 136347495104523)) (node (node (lf 2214846487) (lf 128649974415400) (lf 2214846487) (lf 2214846487)) (node (lf 1495239061920104460) (lf 9372026969911710318676) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147495) (lf 7969885235038023893014) (lf 8121147495) (lf 8121147495)) (lf 1053942375476805639)) (node (node (lf 8486322024707295297670) (lf 981884780365135924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103367511405016791359471638) (lf 7674512142180183867400) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3408153) (lf 12349390886) (lf 3408153) (lf 3408153)) (lf 1080992560946429963)))) (node (node (node (node (lf 1106053) (lf 3489988632) (lf 1106053) (lf 1106053)) (node (lf 11409850508) (lf 123151745384500) (lf 11409850508) (lf 11409850508)) (node (lf 6510288921) (lf 7969714090555602108424) (lf 6510288921) (lf 6510288921)) (node (lf 3408183) (lf 12349472816) (lf 3408183) (lf 3408183))) (node (node (lf 1187975) (lf 1035947767908483096) (lf 1187975) (lf 1187975)) (node (lf 136902151184567) (lf 8634058111277509328950) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025113761) (lf 87970325725196) (lf 123710025113761) (lf 123710025113761)) (lf 3424627)) (node (node (lf 100066162565254) (lf 1116978477548535836) (lf 100066162565254) (lf 100066162565254)) (node (lf 15235375299) (lf 136347495612492) (lf 15235375299) (lf 15235375299)) (node (lf 132507192058063) (lf 7453340371076686266388) (lf 132507192058063) (lf 132507192058063)) (lf 1116978478823964700)) (node (node (lf 53328528777241) (lf 116553870311464) (lf 53328528777241) (lf 53328528777241)) (node (lf 16040845519) (lf 1144050653250650198) (lf 16040845519) (lf 16040845519)) (node (lf 136905775325369) (lf 7674611231267590848538) (lf 136905775325369) (lf 136905775325369)) (lf 126452897726540))) (node (node (node (lf 2483134469) (lf 119852807651352) (lf 2483134469) (lf 2483134469)) (node (lf 12819226791) (lf 126450683002932) (lf 12819226791) (lf 12819226791)) (node (lf 1558295504352788506) (lf 96766150443016) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391821) (lf 13289062470) (lf 3391821) (lf 3391821))) (node (node (lf 5435957261) (lf 954848888546983964) (lf 5435957261) (lf 5435957261)) (node (lf 532533) (lf 105558888251456) (lf 532533) (lf 532533)) (node (lf 15772442787) (lf 8191246158425383026700) (lf 15772442787) (lf 15772442787)) (lf 3441023)) (node (node (lf 1269787) (lf 8265123215508996046876) (lf 1269787) (lf 1269787)) (node (lf 5436399685) (lf 1144042956669141068) (lf 5436399685) (lf 5436399685)) (node (lf 1974385) (lf 7969930269934786052116) (lf 1974385) (lf 1974385)) (lf 139646432772103)) (node (node (lf 1008911880453079184) (lf 119852807929896) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1728595) (lf 8855473106447699329120) (lf 1728595) (lf 1728595)) (node (lf 140204243140798) (lf 104464342564896) (lf 140204243140798) (lf 140204243140798)) (lf 123154362794070))) (node (node (node (lf 1122439) (lf 105558217064472) (lf 1122439) (lf 1122439)) (node (lf 3691421747) (lf 1053968763756265524) (lf 3691421747) (lf 3691421747)) (node (lf 1826911) (lf 8191246156226359771144) (lf 1826911) (lf 1826911)) (node (lf 3391835) (lf 108864805060676) (lf 3391835) (lf 3391835))) (node (node (lf 1543675923) (lf 1035913683047710748) (lf 1543675923) (lf 1543675923)) (node (lf 12819292335) (lf 1035933474257289280) (lf 12819292335) (lf 12819292335)) (node (lf 1071983720075411622) (lf 82473304375316) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 5100470283)) (node (node (lf 2214830101) (lf 9371999917527620468764) (lf 2214830101) (lf 2214830101)) (node (lf 99740291233317385788735498) (lf 8634085149367948017748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 91269531746326) (lf 811059) (lf 811059)) (lf 131948911951883)) (node (node (lf 1351813) (lf 1080990361923141672) (lf 1351813) (lf 1351813)) (node (lf 1531272257522401300) (lf 9372063014101892137072) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195149) (lf 96768029491236) (lf 3195149) (lf 3195149)) (lf 1144034160575987723))) (node (node (node (lf 614411) (lf 139646433067032) (lf 614411) (lf 614411)) (node (lf 101717107957927) (lf 1053942375476985910) (lf 101717107957927) (lf 101717107957927)) (node (lf 1144037465621381278) (lf 81373255860236) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3457383) (lf 8191327255104513048646) (lf 3457383) (lf 3457383))) (node (node (lf 46732801187861) (lf 864776895462899740) (lf 46732801187861) (lf 46732801187861)) (node (lf 869299194036617376) (lf 8855473088855513284672) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 129207784521898) (lf 6494001592850987663380) (lf 129207784521898) (lf 129207784521898)) (lf 85765396856839)) (node (node (lf 6375596055) (lf 100060658843688) (lf 6375596055) (lf 6375596055)) (node (lf 5436465227) (lf 1080983764853276758) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 111060741341206) (lf 8523800663) (lf 8523800663)) (lf 1144014369366392843)) (node (node (lf 26940786647049) (lf 1080963973643681844) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973401685) (lf 5903633718300100444168) (lf 5973401685) (lf 5973401685)) (node (lf 3195163) (lf 7674737338654227218470) (lf 3195163) (lf 3195163)) (lf 1117024658312331376)))) (node (node (node (node (lf 1204359) (lf 5771690008) (lf 1204359) (lf 1204359)) (node (lf 4228259887) (lf 136347495530548) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007636) (lf 7969732104954111623176) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277119) (lf 882809992917844030) (lf 3277119) (lf 3277119))) (node (node (lf 1302667) (lf 1035951066443415576) (lf 1302667) (lf 1302667)) (node (lf 16644513974) (lf 8486511180285328752694) (lf 16644513974) (lf 16644513974)) (node (lf 123709622460577) (lf 7674611223571009454092) (lf 123709622460577) (lf 123709622460577)) (lf 3408249)) (node (node (lf 48929945346069) (lf 8265096193911231774748) (lf 48929945346069) (lf 48929945346069)) (node (lf 14295802051) (lf 1053962166686400588) (lf 14295802051) (lf 14295802051)) (node (lf 131407411994831) (lf 7453367392674450538516) (lf 131407411994831) (lf 131407411994831)) (lf 3489988619)) (node (node (lf 53330676293657) (lf 128649974612008) (lf 53330676293657) (lf 53330676293657)) (node (lf 7583965261) (lf 9150593986731289870426) (lf 7583965261) (lf 7583965261)) (node (lf 16711876792) (lf 999900282681540634) (lf 16711876792) (lf 16711876792)) (lf 136348770959436))) (node (node (node (lf 11074084997) (lf 131948911951896) (lf 11074084997) (lf 11074084997)) (node (lf 62125695688745) (lf 139646433148980) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698504347) (lf 972878683709308936) (lf 14698504347) (lf 14698504347)) (node (lf 3375445) (lf 972891881070067792) (lf 3375445) (lf 3375445))) (node (node (lf 3288604689) (lf 1035913683047612444) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956087) (lf 1116998268757835840) (lf 69823350956087) (lf 69823350956087)) (node (lf 15168209060) (lf 111060070252556) (lf 15168209060) (lf 15168209060)) (lf 85770966892568)) (node (node (lf 10537361555) (lf 9150566931048665137180) (lf 10537361555) (lf 10537361555)) (node (lf 5436399625) (lf 981901273039814740) (lf 5436399625) (lf 5436399625)) (node (lf 1657386792661942320) (lf 8781623037976501747732) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 5100699659)) (node (node (lf 11208532131) (lf 131948912230440) (lf 11208532131) (lf 11208532131)) (node (lf 5704933395) (lf 9150639026026098540640) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 108862389141536) (lf 3260675) (lf 3260675)) (lf 126453166162006))) (node (node (node (lf 2751537157) (lf 1008911876090232856) (lf 2751537157) (lf 2751537157)) (node (lf 1466531) (lf 1080992560946430004) (lf 1466531) (lf 1466531)) (node (lf 69825498701903) (lf 7969930263337716285448) (lf 69825498701903) (lf 69825498701903)) (node (lf 3318163) (lf 8191291225207982391364) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 1144000075715215388) (lf 14161191059) (lf 14161191059)) (node (lf 17114325151) (lf 1144019866924793920) (lf 17114325151) (lf 17114325151)) (node (lf 61030076801067) (lf 7969687075554907602964) (lf 61030076801067) (lf 61030076801067)) (lf 119855827861528)) (node (node (lf 88521223397517) (lf 100059182432296) (lf 88521223397517) (lf 88521223397517)) (node (lf 1053962173398212746) (lf 8634112170965712289876) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023635) (lf 855785094336987158) (lf 2023635) (lf 2023635)) (lf 864791193073483830)) (node (node (lf 88858040197222780681601030) (lf 1144042956669141032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564368533) (lf 5903624711100845686792) (lf 14564368533) (lf 14564368533)) (node (lf 3244303) (lf 130852890460196) (lf 3244303) (lf 3244303)) (lf 1080987063388209163))) (node (node (node (lf 1663115) (lf 1035944469373550616) (lf 1663115) (lf 1663115)) (node (lf 135802505339063) (lf 954863182332723254) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332689952801) (lf 7231817308207136849932) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457387) (lf 114362765934666) (lf 3457387) (lf 3457387))) (node (node (lf 116558702747794) (lf 8265006121918684200988) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115221553312) (lf 9150666030031676768320) (lf 106115221553312) (lf 106115221553312)) (node (lf 62129856929871) (lf 91269397528596) (lf 62129856929871) (lf 62129856929871)) (lf 819740897712504843)) (node (node (lf 12819112095) (lf 1008906378532012072) (lf 12819112095) (lf 12819112095)) (node (lf 6375989323) (lf 1053965465221333078) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 118757322850326) (lf 7986667575) (lf 7986667575)) (lf 105562445103168)) (node (node (lf 1400875) (lf 954868679756480564) (lf 1400875) (lf 1400875)) (node (lf 66526963769431) (lf 828744803935240200) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 7969930279830390702118) (lf 3244321) (lf 3244321)) (lf 819740897712504856)))) (node (node (node (node (lf 1597587) (lf 131948911853592) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 1008922871206674484) (lf 7449600047) (lf 7449600047)) (node (lf 16644833497) (lf 7305658325498614562824) (lf 16644833497) (lf 16644833497)) (node (lf 3522881) (lf 12752191550) (lf 3522881) (lf 3522881))) (node (node (lf 1695879) (lf 1144037459110920216) (lf 1695879) (lf 1695879)) (node (lf 12819259547) (lf 9371954895824997842998) (lf 12819259547) (lf 12819259547)) (node (lf 1892579) (lf 882806691430170636) (lf 1892579) (lf 1892579)) (lf 3506553)) (node (node (lf 18143619751945) (lf 9150539909450900865052) (lf 18143619751945) (lf 18143619751945)) (node (lf 6912860231) (lf 1035951066443415628) (lf 6912860231) (lf 6912860231)) (node (lf 140203773452495) (lf 7674737328758622568468) (lf 140203773452495) (lf 140203773452495)) (lf 5100601351)) (node (node (lf 123708011454623) (lf 116554004594728) (lf 123708011454623) (lf 123708011454623)) (node (lf 132506252353743) (lf 9371981937213971415130) (lf 132506252353743) (lf 132506252353743)) (node (lf 1720444884563640382) (lf 91270202834976) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1008922871206674439))) (node (node (node (lf 11074183301) (lf 100060658843672) (lf 11074183301) (lf 11074183301)) (node (lf 11216124835161333678096) (lf 1080983764853276724) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 999919527894007962) (lf 104462731952136) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490133) (lf 14497022040) (lf 3490133) (lf 3490133))) (node (node (lf 11879456909) (lf 1144000075715117084) (lf 11879456909) (lf 11879456909)) (node (lf 11732696719620923834398) (lf 8265096213702441074752) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 56631493189671) (lf 118756651761676) (lf 56631493189671) (lf 56631493189671)) (lf 9060122648)) (node (node (lf 14698111123) (lf 8855446047466539712540) (lf 14698111123) (lf 14698111123)) (node (lf 5973254153) (lf 1080980466318360660) (lf 5973254153) (lf 5973254153)) (node (lf 16175186096) (lf 6493974572352735019030) (lf 16175186096) (lf 16175186096)) (lf 123151745187847)) (node (node (lf 11476983971) (lf 1117012562409111592) (lf 11476983971) (lf 11476983971)) (node (lf 14698569923) (lf 9372063005305799114848) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 118757993938976) (lf 3482023) (lf 3482023)) (lf 139646433148939))) (node (node (node (lf 79174032212100) (lf 1144019866924613656) (lf 79174032212100) (lf 79174032212100)) (node (lf 1499191) (lf 1144046255204073524) (lf 1499191) (lf 1499191)) (node (lf 140202833862875) (lf 118756383326216) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440993) (lf 122058944790596) (lf 3440993) (lf 3440993))) (node (node (lf 12013756563) (lf 819740899860201500) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 8855419045659984740416) (lf 1581121) (lf 1581121)) (node (lf 1630363545428901930) (lf 7231844334202947633172) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 123154631229464)) (node (node (lf 10805813397) (lf 5771788328) (lf 10805813397) (lf 10805813397)) (node (lf 42336231399437) (lf 8855491114249139077204) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7969849206241004863510) (lf 1728691) (lf 1728691)) (lf 981884780365135883)) (node (node (lf 819750800901554310) (lf 864791188308672564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48934106488855) (lf 828743704423596040) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 882806693175001126) (lf 3227927) (lf 3227927)) (lf 1053968763756265483))) (node (node (node (lf 9731940485) (lf 1144030862041055256) (lf 9731940485) (lf 9731940485)) (node (lf 105015642841239) (lf 8855392018564662329398) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401457250336) (lf 7969687071156861091852) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375473) (lf 118761215164496) (lf 3375473) (lf 3375473))) (node (node (lf 1237015) (lf 9150449837458353291292) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 1008922871206674508) (lf 13356277955) (lf 13356277955)) (node (lf 69826572574767) (lf 855785094202769428) (lf 69826572574767) (lf 69826572574767)) (lf 954848888546885643)) (node (node (lf 14966579355) (lf 1144014369366392872) (lf 14966579355) (lf 14966579355)) (node (lf 14027448519) (lf 1080990361923141718) (lf 14027448519) (lf 14027448519)) (node (lf 17114783975) (lf 7305631313796454940698) (lf 17114783975) (lf 17114783975)) (lf 1035933476472012864)) (node (node (lf 1925291) (lf 1035933474257109044) (lf 1925291) (lf 1925291)) (node (lf 66526426882073) (lf 82472499068936) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309867) (lf 130853024677926) (lf 3309867) (lf 3309867)) (lf 85767678558232))))) (node (node (node (node (node (lf 286731) (lf 1080949679992307736) (lf 286731) (lf 286731)) (node (lf 96768433094796) (lf 116553870311476) (lf 96768433094796) (lf 96768433094796)) (node (lf 5973385241) (lf 828750301493461000) (lf 5973385241) (lf 5973385241)) (node (lf 3391797) (lf 111062083518506) (lf 3391797) (lf 3391797))) (node (node (lf 385035) (lf 136347495612440) (lf 385035) (lf 385035)) (node (lf 9076626847213796245654) (lf 1035927976699150390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321377) (lf 7453205258689818394636) (lf 15101321377) (lf 15101321377)) (node (lf 3506545) (lf 130856380121176) (lf 3506545) (lf 3506545))) (node (node (lf 819742003734659206) (lf 1035913683047907356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 119852807929932) (lf 14161600707) (lf 14161600707)) (node (lf 132507192090831) (lf 999900282278887444) (lf 132507192090831) (lf 132507192090831)) (lf 1053928081825431563)) (node (node (lf 53328528793629) (lf 1080969471201902632) (lf 53328528793629) (lf 53328528793629)) (node (lf 16040714443) (lf 1144042956669141078) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 7453223280784909303834) (lf 25233924214) (lf 25233924214)) (lf 1144019866924613639))) (node (node (node (lf 1409359877) (lf 5100699672) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 1144030862041055284) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275530) (lf 93467615510536) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490121) (lf 936857586492899398) (lf 3490121) (lf 3490121))) (node (node (lf 1140957193) (lf 819740897712603164) (lf 1140957193) (lf 1140957193)) (node (lf 12752076954) (lf 9150666024534118629430) (lf 12752076954) (lf 12752076954)) (node (lf 15504007363) (lf 12349177868) (lf 15504007363) (lf 15504007363)) (lf 3359103)) (node (node (lf 10330573011789929414664) (lf 1080949679992782876) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 126457193447558) (lf 1144040757645852748) (lf 126457193447558) (lf 126457193447558)) (node (lf 9372026984762365821102) (lf 8191264177221939052564) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 128649974317063)) (node (node (lf 1008894837821505680) (lf 1080980466318344232) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1080987069898670224) (lf 9372026973210245202010) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203773386943) (lf 972878685319921696) (lf 140203773386943) (lf 140203773386943)) (lf 1117009263874179083))) (node (node (node (lf 188423) (lf 1080963973643681816) (lf 188423) (lf 188423)) (node (lf 16174686353) (lf 1080987063388209204) (lf 16174686353) (lf 16174686353)) (node (lf 1843357) (lf 107761266884616) (lf 1843357) (lf 1843357)) (node (lf 3490135) (lf 7674737355146901635140) (lf 3490135) (lf 3490135))) (node (node (lf 11879587985) (lf 85767678754844) (lf 11879587985) (lf 11879587985)) (node (lf 140200686117047) (lf 9371900858127027437632) (lf 140200686117047) (lf 140200686117047)) (node (lf 135805726941351) (lf 6493929535256949604372) (lf 135805726941351) (lf 135805726941351)) (lf 105562176487448)) (node (node (lf 15944730714125) (lf 9371981903129110954012) (lf 15944730714125) (lf 15944730714125)) (node (lf 1477229061658411016) (lf 8855419056655101018196) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 974931) (lf 90170020102166) (lf 974931) (lf 974931)) (lf 128651921014836)) (node (node (lf 29139809902627) (lf 1117015860944044072) (lf 29139809902627) (lf 29139809902627)) (node (lf 1531272257522516036) (lf 9150666053121420951658) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227913) (lf 91270471270436) (lf 3227913) (lf 3227913)) (lf 1117012562409111563))) (node (node (node (lf 106507) (lf 128649974611992) (lf 106507) (lf 106507)) (node (lf 11437512780695877238806) (lf 9150449851752004452406) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708908190) (lf 7453151215494289850380) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359079) (lf 8191291226307494019142) (lf 3359079) (lf 3359079))) (node (node (lf 46731190542357) (lf 8855256896282189807644) (lf 46731190542357) (lf 46731190542357)) (node (lf 1441187619047604256) (lf 8855446067257749012544) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130857656139978) (lf 6125057704176870785044) (lf 130857656139978) (lf 130857656139978)) (lf 139647037456408)) (node (node (lf 4228128799) (lf 131948911951912) (lf 4228128799) (lf 4228128799)) (node (lf 1495237412451287052) (lf 1008926169741606998) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147479) (lf 8191246163922941165590) (lf 8121147479) (lf 8121147479)) (lf 1053942375476805643)) (node (node (lf 26940786663461) (lf 1008906378532012084) (lf 26940786663461) (lf 26940786663461)) (node (lf 103367511432038939215052822) (lf 7969660047360073564168) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3473689) (lf 7305793449980110340134) (lf 3473689) (lf 3473689)) (lf 1117021358502264839)))) (node (node (node (node (lf 1204357) (lf 105557411561496) (lf 1204357) (lf 1204357)) (node (lf 11812503692) (lf 126450682921012) (lf 11812503692) (lf 11812503692)) (node (lf 66526963769369) (lf 8191075019440519381000) (lf 66526963769369) (lf 66526963769369)) (node (lf 3424567) (lf 108863462883376) (lf 3424567) (lf 3424567))) (node (node (lf 1302673) (lf 1080983764853276696) (lf 1302673) (lf 1302673)) (node (lf 12886417590) (lf 8855419040162426601526) (lf 12886417590) (lf 12886417590)) (node (lf 15101272273) (lf 8191102043237306908684) (lf 15101272273) (lf 15101272273)) (lf 3506547)) (node (node (lf 819742003734659206) (lf 1144000075715411996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1613893) (lf 139646433149004) (lf 1613893) (lf 1613893)) (node (lf 140203907735759) (lf 104463537258516) (lf 140203907735759) (lf 140203907735759)) (lf 1144000075715018763)) (node (node (lf 53328528777233) (lf 5771984936) (lf 53328528777233) (lf 53328528777233)) (node (lf 1712209) (lf 8486511200076538052698) (lf 1712209) (lf 1712209)) (node (lf 16712122584) (lf 8191120065332397817882) (lf 16712122584) (lf 16712122584)) (lf 126450682920971))) (node (node (node (lf 4630618117) (lf 123151745187864) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 128649974693940) (lf 16040452263) (lf 16040452263)) (node (lf 12765570287405265141786) (lf 855785093397463048) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440973) (lf 936859785516154954) (lf 3440973) (lf 3440973))) (node (node (lf 2214731785) (lf 85767678656540) (lf 2214731785) (lf 2214731785)) (node (lf 532509) (lf 981890277923455040) (lf 532509) (lf 532509)) (node (lf 15235326117) (lf 108861046964236) (lf 15235326117) (lf 15235326117)) (lf 3473791)) (node (node (lf 50029859676187) (lf 8486484144393913319452) (lf 50029859676187) (lf 50029859676187)) (node (lf 5973270597) (lf 1117024657037197388) (lf 5973270597) (lf 5973270597)) (node (lf 202317723713616) (lf 114359142055956) (lf 202317723713616) (lf 202317723713616)) (lf 100059182432267)) (node (node (lf 1008911880453062800) (lf 123151745466408) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5839167571) (lf 9150621011627589025888) (lf 5839167571) (lf 5839167571)) (node (lf 140203706269886) (lf 107762877497376) (lf 140203706269886) (lf 140203706269886)) (lf 123151745466379))) (node (node (node (lf 1237127) (lf 954868679756480536) (lf 1237127) (lf 1237127)) (node (lf 1499315) (lf 1080990361923141684) (lf 1499315) (lf 1499315)) (node (lf 53332690034775) (lf 108860778528776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440987) (lf 7674755369545411149892) (lf 3440987) (lf 3440987))) (node (node (lf 10134659219) (lf 1053928081825628188) (lf 10134659219) (lf 10134659219)) (node (lf 12819292319) (lf 1053947873035206720) (lf 12819292319) (lf 12819292319)) (node (lf 1108012517094375590) (lf 7231817312605183361044) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 116553869885451)) (node (node (lf 2214830093) (lf 9150666010240467468316) (lf 2214830093) (lf 2214830093)) (node (lf 129207314768067) (lf 8855446078252865290324) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 7231916392896497319958) (lf 679987) (lf 679987)) (lf 136347495333899)) (node (node (lf 1368103) (lf 1144040757645852712) (lf 1368103) (lf 1368103)) (node (lf 14564368595) (lf 7453115184498247565320) (lf 14564368595) (lf 14564368595)) (node (lf 3244301) (lf 882806693040783396) (lf 3244301) (lf 3244301)) (lf 1035951068658057312))) (node (node (node (lf 1155211) (lf 116554004594712) (lf 1155211) (lf 1155211)) (node (lf 101717107957911) (lf 1080963973643862070) (lf 101717107957911) (lf 101717107957911)) (node (lf 1144036915530023070) (lf 7969669056758351577100) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3359083) (lf 118760544075846) (lf 3359083) (lf 3359083))) (node (node (lf 46732801122309) (lf 7822284264148849655836) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115624272048) (lf 9150620994035402981440) (lf 106115624272048) (lf 106115624272048)) (node (lf 1957999) (lf 7231871355800711905300) (lf 1957999) (lf 1957999)) (lf 85770967089180)) (node (node (lf 6375858207) (lf 954863182198259752) (lf 6375858207) (lf 6375858207)) (node (lf 6376005711) (lf 1117012562409111638) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 7969930271034297679894) (lf 8523800631) (lf 8523800631)) (lf 954868679756480523)) (node (node (lf 1333088032240467976) (lf 1116992771199516724) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 66526426882133) (lf 6051207670890045292552) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440925) (lf 7969885243834116915238) (lf 3440925) (lf 3440925)) (lf 1144046255204073483)))) (node (node (node (node (lf 1597575) (lf 119852807553048) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 139646433067060) (lf 7449485359) (lf 7449485359)) (node (lf 15034163412) (lf 90169080578056) (lf 15034163412) (lf 15034163412)) (node (lf 3309887) (lf 891817192172601406) (lf 3309887) (lf 3309887))) (node (node (lf 1433739) (lf 1053965465221333016) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 8634085132875273601078) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976446263456) (lf 8191120057635816423436) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424633)) (node (node (lf 18143619768329) (lf 8486457122796149047324) (lf 18143619768329) (lf 18143619768329)) (node (lf 14295801989) (lf 1080983764853276748) (lf 14295801989) (lf 14295801989)) (node (lf 131407411994799) (lf 7674728321559367811092) (lf 131407411994799) (lf 131407411994799)) (lf 9328558120)) (node (node (lf 87045020344130017658339344) (lf 131948912148520) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 62128917192781) (lf 9371954915616207143002) (lf 62128917192781) (lf 62128917192781)) (node (lf 2089087) (lf 107762474844186) (lf 2089087) (lf 2089087)) (lf 139646433067019))) (node (node (node (lf 13221568645) (lf 136347495333912) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446953) (lf 1008926169741606964) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610245066907) (lf 999900281473581064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391829) (lf 999913478834339920) (lf 3391829) (lf 3391829))) (node (node (lf 5436219409) (lf 1053928081825529884) (lf 5436219409) (lf 5436219409)) (node (lf 69823216672815) (lf 1144019866924712000) (lf 69823216672815) (lf 69823216672815)) (node (lf 15168209060) (lf 8781559983183671934988) (lf 15168209060) (lf 15168209060)) (lf 85763786211339)) (node (node (lf 14698127515) (lf 9371927859933582409756) (lf 14698127515) (lf 14698127515)) (node (lf 5973270537) (lf 1008922871206690900) (lf 5973270537) (lf 5973270537)) (node (lf 202317723467824) (lf 122055723565076) (lf 202317723467824) (lf 202317723467824)) (lf 116553870114827)) (node (node (lf 11476967587) (lf 136347495612456) (lf 11476967587) (lf 11476967587)) (node (lf 6107619411) (lf 9371999954911015813216) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 111061412429856) (lf 3293443) (lf 3293443)) (lf 128649974693899))) (node (node (node (lf 1677860873) (lf 1053947873035026456) (lf 1677860873) (lf 1677860873)) (node (lf 1466515) (lf 1117021358502264884) (lf 1466515) (lf 1466515)) (node (lf 69825498701855) (lf 8191291192222633558024) (lf 69825498701855) (lf 69825498701855)) (node (lf 3342687) (lf 114362363281476) (lf 3342687) (lf 3342687))) (node (node (lf 10403111059) (lf 7084369465202851627036) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833775) (lf 8265123235300205346880) (lf 140200551833775) (lf 140200551833775)) (node (lf 61030076604459) (lf 84672327663636) (lf 61030076604459) (lf 61030076604459)) (lf 119852807421963)) (node (node (lf 10805813403) (lf 105557411659816) (lf 10805813403) (lf 10805813403)) (node (lf 1053962173196812426) (lf 8855473099850629562452) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023603) (lf 972878684648833046) (lf 2023603) (lf 2023603)) (lf 100060658843655)) (node (node (lf 88859811084653856798556166) (lf 1117024657037197352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311307415701) (lf 6051198663690790535176) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 828759099599880230) (lf 3260687) (lf 3260687)) (lf 1117015861950873696))) (node (node (node (lf 1155085) (lf 1053958868151468056) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 8043735279319965663286) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287299617) (lf 7305604284502109274124) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506539) (lf 118760812511306) (lf 3506539) (lf 3506539))) (node (node (lf 116558232961156) (lf 8486367050803601473564) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 9372026958916594040896) (lf 1597507) (lf 1597507)) (node (lf 62129856929839) (lf 8781397857995132813332) (lf 62129856929839) (lf 62129856929839)) (lf 864776899422322716)) (node (node (lf 14966595743) (lf 1035927976698888232) (lf 14966595743) (lf 14966595743)) (node (lf 6375989319) (lf 1080987063388209238) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 122055857782806) (lf 17114800375) (lf 17114800375)) (lf 981890277923356679)) (node (node (lf 1342097980609806346) (lf 105558888153140) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 53332287348761) (lf 7305586267904576503816) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227941) (lf 114360350015526) (lf 3227941) (lf 3227941)) (lf 864776894657298456)))) (node (node (node (node (lf 1597603) (lf 136347495235608) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 1035944469373550644) (lf 11879702699) (lf 11879702699)) (node (lf 136354476007636) (lf 7674593206973476683784) (lf 136354476007636) (lf 136354476007636)) (node (lf 3547567) (lf 909834889216999492) (lf 3547567) (lf 3547567))) (node (node (lf 1433759) (lf 1053968763756265496) (lf 1433759) (lf 1433759)) (node (lf 12819194011) (lf 9150620988537844842550) (lf 12819194011) (lf 12819194011)) (node (lf 1925347) (lf 909828289194442764) (lf 1925347) (lf 1925347)) (lf 3539321)) (node (node (lf 48930482233365) (lf 9371900838335818137628) (lf 48930482233365) (lf 48930482233365)) (node (lf 6912925767) (lf 1117015860944044108) (lf 6912925767) (lf 6912925767)) (node (lf 140203773452463) (lf 7969885233938512265236) (lf 140203773452463) (lf 140203773452463)) (lf 9060401192)) (node (node (lf 106113677893777) (lf 981901273039798312) (lf 106113677893777) (lf 106113677893777)) (node (lf 132506252353681) (lf 8855491117547673960538) (lf 132506252353681) (lf 132506252353681)) (node (lf 1720444884563509310) (lf 7231916398394055458848) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1008922873824018516))) (node (node (node (lf 13221666949) (lf 954863182198259736) (lf 13221666949) (lf 13221666949)) (node (lf 12953460911) (lf 1117012562409111604) (lf 12953460911) (lf 12953460911)) (node (lf 1843419) (lf 7305793433487435923464) (lf 1843419) (lf 1843419)) (node (lf 3539285) (lf 14899675230) (lf 3539285) (lf 3539285))) (node (node (lf 14026940557) (lf 819740897712701468) (lf 14026940557) (lf 14026940557)) (node (lf 12953575607) (lf 8486457142587358347328) (lf 12953575607) (lf 12953575607)) (node (lf 61029808136231) (lf 122055186694156) (lf 61029808136231) (lf 61029808136231)) (lf 9328558104)) (node (node (lf 8043492070650799079562) (lf 9150593952646429409308) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5973352457) (lf 1117009263874195540) (lf 5973352457) (lf 5973352457)) (node (lf 132507124760752) (lf 828750302432985110) (lf 132507124760752) (lf 132507124760752)) (lf 123151745187851)) (node (node (lf 12013854883) (lf 1144034160575987752) (lf 12013854883) (lf 12013854883)) (node (lf 14698569875) (lf 8855491124144743727206) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 122056528871456) (lf 3514795) (lf 3514795)) (lf 1008926169741606923))) (node (node (node (lf 9195012228) (lf 116553870311448) (lf 9195012228) (lf 9195012228)) (node (lf 34638307581975) (lf 1144050653250650164) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862863) (lf 122054918258696) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473761) (lf 130855037943876) (lf 3473761) (lf 3473761))) (node (node (lf 14161240211) (lf 8043600157037493141532) (lf 14161240211) (lf 14161240211)) (node (lf 4362592305) (lf 9150566950839874437184) (lf 4362592305) (lf 4362592305)) (node (lf 1630361895557480490) (lf 7305631310497920057364) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126452897726488)) (node (node (lf 10805813389) (lf 119852807651368) (lf 10805813389) (lf 10805813389)) (node (lf 44535388872717) (lf 9150639019429028773972) (lf 44535388872717) (lf 44535388872717)) (node (lf 135255098540210) (lf 7969876227838769135638) (lf 135255098540210) (lf 135255098540210)) (lf 1008906381149601846)) (node (node (lf 1035923583015338118) (lf 100060658843700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232641372183) (lf 7231790284410349322248) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 936849888703545382) (lf 3277079) (lf 3277079)) (lf 1080990361923141643))) (node (node (node (lf 10537279629) (lf 119852807929880) (lf 10537279629) (lf 10537279629)) (node (lf 135802505322647) (lf 9150539923744552026166) (lf 135802505322647) (lf 135802505322647)) (node (lf 12986944728738332016672) (lf 84671790792716) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408241) (lf 8781623070961850581072) (lf 3408241) (lf 3408241))) (node (node (lf 47830433718291) (lf 9371810766343270563868) (lf 47830433718291) (lf 47830433718291)) (node (lf 13624713411) (lf 1035944469373550668) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324327) (lf 882806691967041556) (lf 69826438324327) (lf 69826438324327)) (lf 85767678558219)) (node (node (lf 12819095703) (lf 954868679756480552) (lf 12819095703) (lf 12819095703)) (node (lf 14966989007) (lf 1117019159478976598) (lf 14966989007) (lf 14966989007)) (node (lf 17114783927) (lf 7453205266386399789082) (lf 17114783927) (lf 17114783927)) (lf 1035933474257109003)) (node (node (lf 11879669925) (lf 1053947873035026484) (lf 11879669925) (lf 11879669925)) (node (lf 6510288981) (lf 828747002958528520) (lf 6510288981) (lf 6510288981)) (node (lf 3178801) (lf 999900283755282474) (lf 3178801) (lf 3178801)) (lf 981870486713761816))))))
set_option maxRecDepth 524288 in
private def p24164 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d6e0a580789eb308541718f578bb2302e2eb82ba805f02ac1ae802f00f52f3e5e78c0b014e321a5e7c0af01522f3a018c03101053d561128539070214927a9c4371d293d4603c827f0331177e0618062895b0bf42ef44ab895a12aa7a7c05d02c106960ba81a49e9b0c24183855e9e970c0c18c4f4986fa0caa7a3c6630c9e109a7a2c50f0b513d0e1d884269e8317141b780289e7f0bf47504f3d801e3aaa2f8c5db0be13cee24f84b09e7314142754f37818e124c1d14f15849e0aa2787c2c301492dae111818316d53ad60c18eb49d7714a429385f3894a13b22e6c507014909fe2e685f284fb09fc13e855e9d6b08c475a46a987120ca2352c49f09d91a8678a81988bbf0e2419145b5820a177c2da469985fa0c62348c2310a511a3e1c583248d1b191c2a846898192069a181c3030602157a342c66108f100b6055802d0c0119ee06483a285130ec418883c685030a042ab82888c03019c300407b80ce01ea081c165020519d619f8eba80b7011402d413180d204c203cc06700f10c86025832083af01240eb4105808e0412335c39706c10d36036834c8cc71a6434646458d3219aa316c6990c89183e34c860e8c3f1a9431645b38d2216ca2fbc6910bed00a635080288c3b187c30e46098c3e18222f5c61f0bd5198633186608ca7198c32946478cc6191a31ec6630c7918ce33186328c4f198c313466f8d0a19d2336c6850cd918c634286308c4b1a1431245b78d5216da333c6a90cdd195e35486668c33186432b46558caa19ea2a8c68f0aa116de3448550801716dc00545b58b6a002a2d9c5b300153a860298ea086a301d41a841dd80a207721a9c07506a50d5e03a835683cb01440f241e180a207820efc05103bd078e02881e2821b013c086410f809e043a085c04f0215042602781089d2b01c474a413f80e204fa193c053064d0ca602983289d7315e42c74e8f860a3ae230bc0511d1d12ae255802080bf02c402f408380de020a195c0530655175e32a8616820703340888102835f08ac29540898bae022202ec031009a017201ac035035d3ab601a8eac96d7032c2f6c37f014901ee2f6807a8d47030c030c04d00c1018e01b80628c532e8c5c8845316d5188631086a30c513c26039821f01490d5603a83548d17091c052467981123c3c08245f9939a274427f89d88bc3014411080a48ba30dfc237400384be000a2e4c093049107561eb841e8053174404440098d4a1a2c2a84005808a07a4014805a8007011400186550bf2075400480051e11000e02285c90bc2000a30ac6790c2917f632a85fc9e6b08942954f33809e06040844f13819e041a2f6cf130111173e0da85ec8b8f171c2e74f31876e113c2144f0180a23c02797c3b1078d07de03581f69e5b3cac4198a2101ce233a795cf2b01ca03ac48c4f2b90ee03b440245fb8d0a17ea794c3b108123be22dfc5bf0c793c061108f009e4f158c2c34f258d561936352864c9e470eac2c446978d321a5a2ecc5d901113c8632386630d6118de35286369e3f15b4229859e8d4f1aa43538ef09e3b0e040524107809e05fc0834f1b806a184a78cc04d018a018278ac5f50b8f1a442e3405f809207ac78a4033809a00cc02f4f17819212540d64f15804e016a2e6c6a30b993c4e2e886a10b9517562ea80888007016c00181029e2300d4755460180f208ec2e686a30c01177634885dc9e1f177434885d48bb71a842ed4f0580b6022478285c48bdb08b4028827103b9174e04485ed0d46174a2f8c5f103313c3605a8f0b832e022478285f09e13040c02d85db0d4217122dcc5b90bf13c1e35586718d4a19c2083c273020d17fe11d80890bfe3c1635085d09e0701441168f01836a0772341c6af0a6216f62de86829dff158c2e1859c80bb02e402e4e9b8ac63a6a77ec50b0b55184620583991d8917062e086109df706fc0e0855e9df30f2477bc63d0b1216fe2df869c8b87170c3534ef5831a11ea779c5650b093bc62b1859e8c0f1a9430345c38b861a4c2c44eef8ae20c7c1f04eed8af60a342c94eeb8ac61622774c2370a613b9e23d83af0cba3b9631c83c89dc715bc2cf460b8d52182a770c4790c6e1a9432d4edf87620f22735c4f9063e39aa76ec10104c93b6e12681d104c51a3634685508c731a6431c4ed98aee16aa2f4c5bf0bd13b5e02c83fb17f13b5631a864b8d52192a2ddc5bb0c1e0992769c3e11da318d4320c6a90c813b3e2ba83f71d9b04041f14ecb8aa63b26209858e9d8f166c29786a70d5219f2762c5851d8711e41d5c6970d3219721d0c3a101260eaa760c3ed1d7f0ebc1e34ebd801e007418c4ea7858a0a92309c04d00bd0af61828ea6847b085411e82bd0bfe1a843094ebb8666313a191c0530645177e33c85de8377026404e8020837306e40dd855e9d73014c1c183229d6f14ec2a182251d6b0e340524eb382ee119a0d7c0c11d5506a60d7808f03513ac62bb85929d5f0dfc1d44ead809a030c02e4eab809a0172754c2250a513a9e03a838306a13a960bb8487034d3a8e03a82ff1d4511a61be832580a60bf4192446588d202842324ea386f60d42750c37d06453a7e1a584dc9d3b0d2c2164e9b8b0e167474cc6931d2f1aa43534e9581be04fa749c40b0b153a462b4858887770ee41dd80209d1f06f411381e49d1b113c745c3b7084d2c7e1ca8399163d) (q (ReplayFast.packedGroup 6 0x45c6df4c3b809e35da391c04f009a2fec12f8c3a8dbf1c8c0ca871a8d8f37ec73884bf1d111b0e0298e2a88ff0ea41f486d90dce1b7c37086c30d8e16442ab86d108fe0acc805447f8db2026c04682a505e204b40c281a708fe04dc32d86d50c9a3cc2363c6c30db20ea437383e90d8e0ad4805c6851dc51b862bd85908dbf1b641d486e707d2163437086c32016400436f856b20131a142cf46e18dce1b842b790010dbe11e432c8e970b3613bc80846e18ade0974029805108f2196474b859b09de134436f900909f21b82809c59b0d0b1a14358500b80a2013c805501189f214f43704c2d83ce30b2805c2b320151d563af81950ea93fee7fd8ece8ccb1eb40ca87708753401c1f4804f07520a3433290050d7635ca389c28d0d75199680383e907520a3404e808d0cca1c4a807c04d1b3b016462c47138aee01443619005200237dc0e886de8753027404687130752367480786d903221ad41d18053002e003430e8e690662395c2248318a01f013402c900518b1367604e808d0d8e199602c83a30c3b013462c43a9813602340d6809d009a36ec1d486650c3a403c3634665a0221b6230ecdbb08fe199430e8d9ca0230134807c05918213676028804d1822367480781eb05ce14e41598ed88e271c6c1568712a01f01440268da59b4a3042806c2c505e5402e127828aa0130914147471980b2301a35dc6bb0e3e040438c50078aee1642802c09d200702341d14dc983d607a46e4500180a601447ffc49d099d3ff61d78eef08f23fee32086589ff30ebc7fb8ed11d9d3fde0758f5e9feb3aac00881dc9fe7093c1524ff182f204227f7c0370c253fb61c5832a9b4b36940f58d9c9fd7028404981ac9fd30bfc1a84fe78afe16aa7f2cefb03b93f8e186855e9fc3157c271c38709c60c341a94fdf8cde19427eec109051535ae1fe810118de35bc1ad8d6a9fb7142c7ecc57d0b513f5e2bf82c70b593f562288fd50a96151c26c8f070b353f5622885451fa51dfe25984b100821dfa7e9c451084d3f46278849b09b117ce03a80730be53f3e303825a9dfb15f477e4fcd872a14ba7e5c5790b213f261c983111c413f1e74b859c9f8b154431e83c69f8718f42a84fc180de01cc105465580de01cc122820a8a03140432a85d89f7f10fc0d34fbd869613627ddc34b084d3ee62018ede9dbb15d476e4fb7875e0fc41e44fb58aea04041f880e707c63b441e44fb38696137a7d8c5bd0a5d3ebe03a80731e7116ee2dd86ac8d3f16242e0869e9f5b11442144c7b8296050c63d4c8b828e322a7d5c227037a077a190c22106413ea622786218c9a196c23d434d80d608442ec4321836a077a17cc37305f20c84310834c88ef032c1d3402980da0dd4014447388e611dc62b4fa78ad616727d2c17501493e8e063817701493e861c583288057329c0158d088d4f1a9c34942298452029403882a898c70d6c1ac8c629f3f1f8426d4f9d8a623e6e2de869a9e4b18e433942699e4a10a2130c2610a9209a22e3c33f0676357a01ec03d01ed01e62e38078891b12341d1422980e608a40524f99845a077233cc0470cf13e5e0208020894f129c1c1c5810abd043e0bc80d7021d0c161c183049f2b136c15981f50545151632986b10ca219bc27984d90a8a166a7c9c2bf1f23093c1514f8f9d2e166a7b5c31f1cd13d7e1d783eb079103ee1d780fa8fc70fac3e8c4531e3e11ec3e0c6610d6103ee1f58f1f079218e435640f581f6003c07a47a589e616723c7c4b1061e0f1a319c0bf074d0c16182832a8c5f18cc3f1806900da019c7b587d10c5e1e94220878f1f1e1f023bfc2ff06311d8e2c787058aa612ca317c62f0fa21d8c21f84470c9e1e3c3e087050c720c441d88f5f079518be036806707fe3e443bf87050f1e0e4c18883630c5e18e47af83cc9f2301b403386510c621e3c1c9831106c53e3e1c98f790ca218c41b24f8d88a211ea7c5c459085d3e261d78637078d199e3338f829f0f156425984b100820c0418c4f8583fa0aa27c1c4f309b93e0624f84e69eff068417846678cce18aa7bec63708a63dee32d84789ef311442154ee580d201b42f683b11dca193a7bbc19509013dd625184a1004118ce31987d11ed7111c7b54f7380da01ac26e468b84821a2a7b8c51101491f760368067072a0d923b1c06900da10fc22287628eff01a4036844908861d8e3e085ed0f491d0e12282f28cef07f427446338e8619dc319806d00ce1f7c3c747438efe1f743b1806d00d6137427787430b553dbe24f84b29ecb07f415147438e860ab47b2477f80d201b4033877f0e0a112422187a50f821e3c2f686510c621f7e1c983648eff1f7c157877e8fbf1d8c16285ab0a0a1f7c7b78f6b9ed61c127b7c06900da112422187a50f821e3c2f68f671edb18c43284f6b85621d0a7b4c2450a7d3d9e03680670f653d96162877e9ec30b142d685ab054608ac1c685248fc31a5c33947b3872e0d923b1c7b30aee1f841fa857f0ec601b47b0877f1d221a543268e8d0f82110c15787049ec31ecc2bb87e107ea15842ab80691ec21f047b1cf311ebb3d743274f618f663a9c09b84410e0a1e941d785890d2a18dc1e48f5f81da1d0a7aec6970b113d6e16285aa8bdb0ec4216427f85fa0c8a0cbc19704fe01e22edc03b0105172e0bb80c90bd9040e015804701523d6c08185db0b95) (ReplayFast.packedGroup 6 0x542a4805307b21a8435ace4d067639a204dc053013a026c79b87b081370bac2488724802b00540298db4802b026c2248549002a0cec0298017001a0c64726461d80a6013c6b44015802a014c734409b81361524079811d0d69026e07981410296014c30e8cae802b027404683a30a9203cc08e84470d6a026c0a0801500a603cc36c871b087e04fa36cc1410c3b023400680828c33005c006816b888a0c62079c0f3200a18640b58053009a313c0aecc47065a3162079c15d02d6186400a800d091e111422380f3009a1c4c5f243d59f3614ba0b5c15d02d6123c04e900302d7187419d816b02ba014c68e8015001a0f5407b46a1892a4012313c49d0961187630c816b00a639320b5c335066205ac30c815d013a02340278e571ac20e8c1ef84951b5e045c368461982ba05ac04e808d009e005c006861906320f5c30e8335199a34bc1ef83a3092a1b4408b8ce48c3b013400b800d06320f5c5f5461980a63484350815c8bc713e415a8fa688b7189c1a041d58bc6186422d415d802e0054006815d088e111418c861d01f20752332c5670b11187600a800d01f2014c026861d17c20cf4689461d866e0cbc5ef415da00a05720eac053009a2f9c68f83311a3105760b580530c3a19940ae847303a9057604d808d02ba069a332c015001a111c22280f28c3b014c30e86651a3e0cfc68e4665866e0cd4696461d80a601343be8be089a30cfc7134473809a1b8c36c43d99c9a0cf473741d58f621134029804f009a3024625847317ee0f6c3d6416b8cca0754268861d02d60cd4198833707b239642428e528dc70cdc19a8e7c82d7134430e80530f62075424280531ce1000e0b580028c3b1344029804d0c3a313c02686d998ba01341998c588d4f1a9c793461d83aa121430e46d58aee163a35dc5130b550f6600b800d07b20c6230ec04d18bd13460ea804d09a218742448c5e8c3b199426886bb0c3a0cb402686a1188d1876268861c8d7b04dc7f946bb89a215260268053189d13461f481d50cca014c028804f09a20cec1988e8908261aec7338ded1ac6122c6d880af022e059437186d10ace161434a86930c0e3a5c320854907c20edc36a845d0dce167c10d800303d2096c35e46bb80a6122473844d18cca075426884891d120f5c72b8053066a3932350c3d71d11134674483d71cb90016350800483ab1aec0ea86d9066a134236cc04d0db2317236fc017001a0c620eac1d507521f5c02987710f3e101436f8e6e8ee319941ea8053009a1dc436c8c4a8ee31f3c04e808d00a61b64724833b0ee11f3e0ea83a90fae1f3c33246d983aa0ea436c47cf8f9e0fe43d647cf813a02341d18017001a0c641eb8053009a312c3d8ce69067e39ba332c66500a63482332c09d011a199419a83371a6634bc69b848907451b6636c84110fad1e362db869287bb0f74368477d97ce0ccc5f241d588e207523aac49d09651b2e6168c2483ab075480286ca8c4f189c34e46cb809a1b2c62c44d1813a023419b875483ab1b2c0ea84d08ee30e8c73244d180a6401473441d58d960274046833103aa0e8c72b41d5866e0ea426881d5013a02343658755874639f2268c6cb013a02341d18d2e899b13442a984cc8e4b026c04681ac8e371c6c6be814719091c6e0a5814318ed1b2e38d833f0d960ea4029841d1cdd15262a7854907c11c8e2b1859a8e370ea438d840b081a1b8a38dc0530d96013435d8c4a8dbf0ea420f46cb866a0ccc1d4804d18ba107c0268333066a317419683d3188d1aee1d4841c8ccb01345f543a981361aec04686cb035a0ea404e805300a2013c61d872308da1c6c3be86650e3e04043aa86df099e13442ad85a705151c7e027804d17f91c6e029804f066a35a408b8db48dbf026c04681ad00a61c6c3b8871f0e4a1b7c18f8db48ee3026c04681ad00b21df40ca86650ee21f3a3bec04d18211dc6029804d0f191c6e029804d0e361dc43be80590f1b0c7c62746bb8d761b2e36c86cb07511d7e12282f48eb30c7c68046cb87261b2a389c0530e260cd419d8d128e27014c0268be1065a2f7a35dc6bb0d8715ec14685908d771ec41d4804f009a1b0c389833517fa1aec2c69001009a1c4c0288335184a1d7c1c9878d03a20c7c3ac471380a601346278053009e01643898d689877014c0268c2b1ce11b0e1d4804d0b221c8c3618c2b866a317a607c0eb07991ec63d883a9181e014c0268c5b066a39b2611c1e703d230aa607c7230b1d2fee0f5812119d1164e5f9811517b50ea62c987230752163a3d8c7b107f610343d647b18db20fcc368475f8ebe07443e74723813a026c6b8459387523a1461d83a90b261c8c08d83f30db11c8e029804f009a316c5fd83dd1899164e1d48593009a1eb43d88c2318b61c8c3b886d1013602340268195035a303a391c04f009a2fec14686d10eb2046439182e9181d308e36880590e3d1ec60278051009a37e46118d4b02361b422c9c3a92022013c02980511c7638ac6ac8de307ba164c2bc857b0f621d640e8871ea023027404d85931ae315dc236447f986a04645fa43a9875235c423f500f82222fd2805d00b022e0474664500b99b6044c69f4e89802a003407b4d71813a026c236447f88fe026c046804f20163a240d6828d200a35c480786ba9d1311fc0268e89200a315a744ce891875402e8028e369d13))) (q (ReplayFast.packedGroup 6 0x2774748869506220d9a7f0c8f50ddf0ab4465454d856227ea219c2b1140503ee12782a3056603ea0ddc443087e06ec2199045118a1bdc8008fdb207e07d41a48fe10a9a1bba827c2ad0fed1bbe45f88cb0dde23327f0c2b1207e3f6c0fa8349055e40544fd89dd0ddf126c20086ee837707ec0dd4919923228820ddc1bb1fc207fc259830d09c60d4c826c37b0a7506ee0dd8755003a07fc68c83528a9b1534825c2ad11ed153624d85650a9a2fda0ddc49d096612c40e682ff03760d4a824c8c3055e27ca823d01906a534661bd8d18a08b0b142d684352087155c753504186f60d4a1b3c61f0c6e0d9a7f0c5430a7a0dec0d744338aee1f3c2d4829b08663f8281fc2d1207b15fc2d64ee788a63b9a1b3c3cd02a20d9a253c24f094d1ad635a85aca077093c16782a2a0730aa4151817b027d40de15886fca06b03b4772503387f21612801c459084d40068019000a063028416d502f832220127bdc64d1ef540b61568adc8a9b10042a6502b873214ba814c0eb204f093412d502581d63ca22a6c54d09bd2b7e1568adea0470ab456d50218ade0ad42ce501f803a004c07b501d85a24072006c49b0aca003280ec57f0b61406e7ef842ca0330c3480bc2ff09613b5e50d8ed714413d762b184011eba360a80ac8cd055e27f261dcc3b0d5940460bc900581ae04fa7afc54f07913b567468ed51ebd139616284e4a0070ac415688fca003234c1578a0291f723ec63e4ff58562246a7f8c12d1fab0afc7f94fbf8562253a7dac2b112953e2e34a85869daf3b5c5134e598d2e162a63bce5918ed3d4e159812d05491eb624e87ac9ea304b4159866304960a927a0c6710cfe14ba79bc2b1126d3bfe2b584f90b353b5e511877d14393a267448b5c9d47032c12447ad8af2132237bc7ad0ded39b61588e6c91f70ac415688fa9d1313e45aa4e6d855a23ca72cc2b1055a23fa721c4f309fe2eb271dc1011dad37e627984ff16ad37b622884531669378e07680eb101536c627984ff149d360e1d88fd287c30f1c1f0832d08f135f62bb8f449ae30ec42f68ed5078d358e07680eb0fed357e5da84511741356615888d69a970abc4654d1d81ce3ca268cc3870a7d344e77b83cc995712041d5858a96b713c45ad4c8b863e1302642c4f31dfd31f646882af14011bbe3778e9081f727ec46089f701f605343f14c7791aa0abc5024c5b839a12da61dc6971e4d30b64a780ed16c5302627c8fa697ef0ac415688f497cb0ac448a4be181d603b44004919856224625efc7e11f05231646282b1055a23ba462c8c5055e27d237bc8cf055e27fa300c6f70c011f5e0ca87f289cb16bc2d6857d09c91f3e2bb85ac8f6319bc7e846f785620ab437b47ad855a0ac447c47318456149a377c7e109bd180637782af0e6102a60548f50815702ac300479f8ab60a92239c38f08e5026e0b8809a8f1b08847fa477d89e63f523b8c3af1f6917161db8f8a837f06fc2e2409d82fa02721a6c17d06991c9606b8ff08e3f0ad4771471382fa3d4a373c49b09bd1b8e1c6822b01491b7e1cb84788db30a7c17946d180da1edc74687c28d6b155c15146b38ce61a5c2c346a18b22132c264822d04e20e2413f84b50ceb06d40ee461d849e0a0a30cc0eb1f6d183e2aa858e8bfb15f47ad45f5858e3f9a2eec22103c5171613681e08b8706d40f0454d8fc216222a4c55b099d148e29b8f9b0b1513961c3822b09ca1492290ce331c82135c70043dd87ba322c6c1448d8ae2159c2b68bc488e70cd435a43d98b02127426440b981860922053c0a718b219d462e40a78dc61ec202dc02500b500c605c803080f3158c239405b814e01e402d40f38182018204ec385087211aa04dc1571f7e04fa046c5210146148a02fc1fd0411013627c859d0d5a183c32282630a9a130a021c3f107ee0ff45a8402980c2184c0498013064500363c68586800700a40068003009e1c7c19b83311abe0cd40218d6e805300a40068003009a0cd4027809d011a0e8c6b9404d801a1c7a014c48f001a1c7c001800d009e0cd46b9400d800600a4198833507b2395c02f86a1013a02341d180f30052044c001833107b2017c0668471091236bc057800d013500a6079800300be0f640148111009905761968c56809b01340ae838f091900a602f80030a9200a420e454987b2017c001804d02ba1b4424483df18bd12360268c590d423042014c029075111ce2e1859a87b3017c1e986de869b10e409f41f782ca02d433c419983ee17f41a641978152065a04dc165019a026c2ee85f50332052c655400d88e20594057808d001a010c04d85dd0bea06640a080828137005472e405f800611cc001809b01e6017c0898029090a0f621eec14b028631f21ecc003066e0cc430c8e588137027404683a308e6000a02fc0f300be000c08a83dc80bf013462e40538cc2186a028c5550aba0a2a021c09d011a18641d1402987be1b4200ac16d07be0412001c0531c5a00542a480530136383c00183d9002a03cc2a4861d022602c404e808d00a6014402187b10d6637c4731821300be171424680291ce11ace00b800d1d46110418c402982da00a2001c0f30a920054350809b0c3a044c359800305d21c94245811300a601440218df11cd2383c73882130166017c0b68f408007187402980511be239a47078e43042602cc0f5800287b3) (q (ReplayFast.packedGroup 6 0x3bc21f1cf2107c545261d88ef18d2a1a4c3268e971de210a28a3c215016e17fa56fcadf147d3d8e1fa8f62a28b142c7ed853d16d614ea108c44d09de16c20ccc211033139562ba81011ca9450e84280a4a28307d426f4e559caa10a27e3cfc70cf944fe2b683b708b209a42cf513d8f9e449c23350f5851e401a721ce4321ea2eea89dc2ad157944e612685750cc518861fb86211d1944de2a3842896db11442298b6ca26b2e9c7988b8aa2671144229887ea2630ab4576512f9b6244b62788a52a257126c2b984f12253074426151279db20e343e74e559caa0f8a892c38508cd448e2f691219fbe13621e0c01f07810d861a583609fc30edc2278fe11e61447e7a6832aa23b0e541b04fe5845e3f9276ac34b1da9446e1cb8a089ec7159c7b1511981420e8a88bc47506c91a8624e86a08d6715943598fd0a22b08dc291511388ce16ba888d0fd08f13fee7fd8478a21f15f42d5510d9caa3a3246bc65b0d56235a885c5310cfe440c33e5109870a0d52883c4f320f9441609690d6a20719c474b8f949daf281c50d8a2106963b5a7bec3ff1efa3b02880c31107260ffc770cee11e5d235e2b6845311ad43fe2298efe9d8f13cc1cc8ec6a1fb198434350fb882e1b525a0c3b7089e3b3a587cf31161e435c5a050f984e20a8a87bc34b1fa13f3e7e786aa8caf195c33e50f589e22ec2879c09308d943c6279856f0b3543be1c28352a1db0c4476050eb89de16a27dcc0eb1f7143a624e84b484cb093413250e7843e0bca854c427215210b2872d0df078d43861d8834b07fe0c441c990e0a1c705a40cb50b9869642e474e50e1878e0d8486fc6310c75437622b8196a1b7158c22890da9def10141888ef71e5d436e1c98ec4a1b33db41b04d838696360a86bc3b11d3943561cb90d389e614ba868c011003e0c62867c3111ae143362878466955f0c445574383893a0e0a7aec34b1eb93eb61d88fac9f3f3e7c2c3404d8ade0132865c3ff1535098e126856904c543262058abca18f159452950c5a18629241ff8a24a187102c2028a1ca183101453c4b79a13e0a8a021cb7907fe102c43d8043167d2de6860840516f1430659b83f916a12de61f68b789ef73cc42278f7aa17f0d5485ec385070e23d285dc3b71d9d42e621390a9825a42a285bc49b09e2136a85ac40d07e620aa859d0b31482113c51a50b388a6114451450b1872a0f52839c34b20e542be857882f07fa28aa857c40f215b0fd441550ab854a0a9c039909ea153113482150a780e201cc15350a5871a3aca851c41107f22202850c09308cd427e12a82570041427625181c2a087410c848509b858a0bc2430c88506962182844c34b211142662bb9090a12f08ac2d5509588ce424e1c685aaa1230b142d6508f85fe0d4a846c4f30e45422e1a5877ca113113c7bd8e8ca10f0f547754f95893613fc7ca8fa6a10b067c179508389f23b1a7eec2bf049e3f72840c49909b141fe22c8722a0fb3e74793507b89f214ba83cc4cf09960e2e1c58322a0ef0e641ea8f26a0eb0f542c45073876e11642a28426a0e311642cd5003876e400a837c12d20db093c16882a4a0d707d4834c24f05a20a8a773c3eb1dcd3f86327862d1d9d399e17f83569cab18b432744e589ca3f82552c5630ad22a9262bce551cce0cc462b506789de14f2832c2210a79418e1588944a0c311642288b78802f005c80c8356a0bf0c34258505d872611e26efcddf03d630ca82dc55b0545005e2208016a0b3093c16682a29ea719cc32284c28d5b114432786ad1ef23bc67a98ef09e0f13fc1b38f071f4d415e127857b0abd3b0e7618eea8557093c155505586ce3c1c8285053875e2dba46bc59b11ae11e2828c4ff0ad6166a00bc01706ae0c343bf504d855a2ba2822c0131d553f8e07388388f1b030c3c64fe1858a1ad27e4c1f51f253cd6229859a9bff195c34945b7849a15cc2db4c8b893613fc64546479e6a150a1f0c6610c8e18f42b683af08a60f826eec499038a12ca6bec4170b1d10ee21d855e91ff08ac15148f58aee16a246bc38f09de14ea2a6c30b1fc513561a9838720990d9e24d84ff09b106ee18c84b681f700e4041401780ea110c0dd8dff01f610d415382a90ab6093c1b384d51afa0d4c00b868b014a414410544d59bfe414c16d43678142405c1a940fb81f6110c0dd9053118903ee22180fb208a0d9c37b4433846608221b3c44301f610fc822903f1fb60d9c21988fd118223d447b88d70802126c2b2824d0b121a5400483af11e110ce0dd84431bfe03ec35a82d5087e0d9c822903f00ea0a4421a82a90aae3d141a9801705fe1a2c052820b017e0ab44658fc911850d9e07d81bb208a40fc7ed84431bfe0abc0f184350552155c7a2835305fe0ac414889f313fa27744ab81d10622377207dc0fb088606ec8298367087e3f821b3c43f055e03ec22181bb20a6153207dc4430376414c37b81bb0886414c23880fb06ce23fc47e88c10ac610042c486931d2e10cc46b8291049a13544784dff8122028c12083530416004c04144d59d2e158c1d784530b6e1c8c26a8dfea0a70914104820b0072020c828c0bf0a8510ce12782a305663c7c478436786ce0ab4469436788020ab446a85630b121a4c74b8433117e0ad41b34433849e0a8c15983679e3e231a07dc1bb08860abc21982b108020d2450289f301f6) (ReplayFast.packedGroup 6 0x48246e6889aa413482436a4fa3893a000c36e91451132482c42a823310c60e541d08fa30cfe187c40c91b509621d5418780411fde0da462c882f056201dc0f58801041637dc22482c522de06f47c384a6a41708dc40c52098c4e481e1e984169f47000c36e91450742218c44c83950a5e13bc7d186a19db21a8447a4fa39136428c20e8e7c9bb70e5429b4dcda146148a6e3c38d1f45060e0be8182982f15f428984ca8d97371c3658c169b8f371c0f581e91b99371e6e381ed1bb5481647a8b6b1db1480e2288722a26f159c2278ec487c70ebc2b68f1f08a60fac1f14ed3887e111c09f4df39d7e0ebc7694d7b876e3eea671c4f309b510ee21d82a8869b15a42c340dd83fa0a9c151855b01ba0d342764cdf80e608ac78e4cdd811a14941c685ac99ab0df41944cd188a23a5c32591370b35320e6f98e63097e39ea63acc75028e050c6414c7598ea052c6bd4c6599a23192635cc6b19aa05146714ccf999e051466e4cd199be05146684cd799ca31b40a28cd69b0b052c0a38d849f373e6c29b447f88fe048c08b8d5684f3078c0ef82791df503c600d80f0a40334bc19a8d20a3ff1c947ea8cc69a6f34dc1ef8d20a3fb108409f51fb866e35a2847c37b211d47e67848f930529331e0c0810c97e7331c5f98bdaa3ef01ac0348c72927324e4401819511ed47d6417882b08a620e2113c0c102e606b20dec1bd044e077279ec10d0216023c79e468389f2302411b868286e30de41b88478808f011c024826688ab13ec22a859aa3e7033c08551f1845e078a0bfc17f021947be31b8618a3db3afc2df8664a3d7039c1e6507d9d360dd483e51e98f4a0dd615983749eaf05bc1b78f56a28f0dbc0b79146898319b4357445b88b616120ccc4f30ac6126c7938e9b18761a5434d816f0ce219b42de84c1009606628f3c0b706de17fa8d0c4f323420bcc119907c9e833d0426c5195808246527c4c3ef1f11013e02790ab01ae0082771c4bf1c5916ee2b785bb1dc5479677d81e086a70dec04180130072017c1a94cc7823a045c66351e3893e13a28f0c50509d1386e31b862284bf378412f8e1aa3bf129433b51dd8692139a8edc10101d6332a8ecc3311cad452622891489f373e6c2c351d78226044460851d5849e3d9283dc2450a793e267758f890d290dd611982ee836319dc0fe905a833313e42b28fd10936136c83d907d06ea130c0d880b70331041608881049eb3059c7ac4005815e00125fdc1e917f51a862bc86a0820b059408251d3848608fc05251d18aee16a411887cea39f3af406a51cd888a472e22380f4a2ab15f428f85aa94cb45545325145a28a3bf28e4c03f0631471e0a183591b713c760648f1ca38b16ac1158fdf054e037409f4f718a1e3dc27d1c2251f45470e0d182f28c8f191c29d51c19f260afc0ff82f2a37f00ec01f8160a37b027c0508526a37709d42af51b989420c5425851b7897212cc250831897e704740888bf2898f131c2af50cb87620f2a860d0c1219546d625181cb09654676224919ca367034401e519d888e107c8ce82992363010c71e4deda0c237b45ca51af855a28928d6c17502c106ee25181baa2df008409a90aa891b12348b751ab943a3cbc51b500f88162582805d00b180e403c5ee51a9863e2e328d3c95b062225628d2c07100e60aa28cac0752329060e0c182a4a3470dfc236421f843e08942745119811e44628d0c2b31d35467e7978ad6a33b111c8cc819f048a37028cdd0e110d53f3e1268fcea33309143af82f3057e0a528cbc0410961465617f80209a330bfc68c8350a327000c05241bb8022007c0dd5191a316338c5f381171995463e4d081d1169504160668104a31b0914107518b981a2fe408e8d40981b04440898c0ca3133f5414a5187850e0a0c0bf8108a183102c860517b87260c441b4514d811e453284bc22d03bd414e118852a9b93425c8298b489b8345ec2a14c198b02460c2af4c139832304c6e48dc0a147102c851518581b6157a615ce7118563a028c1c251230530a604880930a55306660c8c28a307094c010518186fe0e8a8bfcbfd07be313a8bec22f03bd45ee1d183810a7945e60ca9177872612026f6c45316dd2cde6f68b36a2eb38d47148335186930660f681e7183144ce2bd828e9c1b30e470681eb1bc926261568988a193432415690c4a197432c53f50c9a1922b141ff8ae8a19310148644b43905a11644154b37966e11645a1488ba266222c22c88809baf224c444c44f111130a66eb8dc91851035601f80f681a7034c06a855ea2e7094c1414e2b863e38aa8b8c9c703a22eba8b7c5651701431e2c38f27218d45b61568986a2d7110c24f901783fa13a42768387202e0d427e7cfcf0b3945a65018a5b046e25a261dcc3b0e45458e2d1855e9e1f2b841568a40967f0b047874851a2c60fbc8b1840910a1221e59f8407110d459e2088828a2cb1014208886e967710141fc8b3aa2c70fe455c4b3f967e0fec43d488787da221a8b0c5630ad22aa28afc091011e0b6a8aec2fd064d3b3622c8ecca2b73cbc4dc51598202355a8abc22305b5455615689eaa2a713cc7ce8eea9d9b0edc76651518aae453e14785909dd313cc7744e55876e3952134c56d08b20edc134859aa29b024c237514b85aa04cc152509787620edc59f4fdf85a6425c1514f2189b23f7c2154ef188b2)))) (q (q (ReplayFast.packedGroup 6 0xd146adc31b0f5919064198447119e111451080f501ce101c699454f8ac6161c222843f0d2a288451d8637081231aa1eac5952266163a130c4050511026e04d834314aa098452b841311ea28842778a2f052628448768fb10c7509861308293868629541ca8a1084c3098481f89ea84c30d0c52a809b07d2098427783d51d21098604d83e90b5e3f645268ef30d26182c3208833145e0acc2b4825d0b0604040bf82611dba153c1f284bf058a0a4c6ad4d6b87023e92391c3fd22b1026e223809b092e1bdc16285af24b23d54179409b90661114510843f14760ec422388cf01ce026c85f835514ae496c2048a4d0aca3be204dc4470e4635ac041800f0136410c37b4d6b888e233c249843f142240fc4f582af13fe4244821819d0aee40145178d6b14ad1c8e22381a30ded0d0e8e383431dee1b5452b434386862884209921c868720cc1f48723238e3f6c5268a11062228bc876831f0c7618944b280590685471e8e38832a43b3bdc52b51c794b2471c22388cf0e46111421f8a2101ea28ec0738407243a123c924521d9a6211645174f8f8bd6192277bd21d1f1e1c8c5088fdb149a1594222843f14423bdc51d51c7888e1bda7c7cf8f20cf11145104f8f9f1e0c445084f8f94b2158c2c1919d119e162434a8637079a039c41947239f1e295c508844514420c44391846120cd1c8e508844514420c447c78a570e4628ec22e906794b23e2451747238e96471c1ce87470d1628442228a21062249bc7c78a57089a3cbc31a8e9724e229648338722a4e3471c3a5839d0e8e1a2c1cf8f710a7949be7c78a57243b104441951c79f1e295c2268445088e10fc24184871442233c5088a3b076228bc1f7926f0d2a18dc3268ebf243a3a2c8e384289f1f11343a3874b145e49c42448413144249dc8a2853b14b213bc7c786351d820c3c3134f8f8ada3e3a93bca2f24e2104c51083af07d211345268eef0c8649d631b90ed142149c693886d514b149c675c8597090a49c2939c1d11be149c629d838d0c8d49be3328a2e9897312c7325263a4c6185c151526d81da0f32935d26b178613fc5e3526b89e613e45e04bcd978a2f342788bca8987126c27f84c29f8f3f1c297516587f24592934c0c70359499e0de926583c608b415140f7858a144c76c403f807e0f5c75e80f6a4c708b40f25261882616526e3c2c50d03371c84846458d021914894525f87ea199292ec3af0ace3be292dc57d08be14742d44dc785e20bbc6e385aa9fc73f8c92d80e701da20c292dc87501ca287a92cc57d0b593c1602281eb04263c1281cc1fd243245ac81c5257835e414c1515255831a45da7a6cf4d064d494e1cc8393162d17862f08a2aa4a337b45de524f83fa0832926c3970a5d0c3618683569bab37f46ea81e918c1449e1629126a4973f547c982bf01ae3eac14545038a06477a924c2450a85173628485cc9e6f467479b45478a8e0f22923c0591871491607380eb1195490e92180e701d62342921c91b01ca288a310c44f0c4149060d380c705dd48fe2278b8aa47b2e4c5b68ba6a24b05f4892523ba2fa13a27a9c36709363d4a91cc24505dd312e729833b189548de3928284a1b30d2c2a2842a99870d2c86c8d7a88ff11fc6614ef1876e3bc291ac1350552080c0b0523383fa13b2918c55b0aa60a0a7d2c2311f4946b607a900a8bab02d42ea417b82f646b2917c08d0a520e1c2764efb9df6077a2eac2170ba948b624f84b699bf000c66f522b88420d5a263c0d90549131626284c6a30b03648c24f9786063e5a914c0a51ee23d141bf853e9ca748a462183351ca548a6196833118a934fe2028411081621ca691c7fb100210044044cc39b4e301c08d8d3e95d72b1c575840115f1048e08d81210246330a68bcde310f931a61db842698c7318c68b4c6798ce348c1ae8c6898cf0d7c1ac8c66a44f117c7a252259f560c841064dd19ba237940f48c38a4470aa40bd82a2a417124c33d4fe39006245c07588cc8a0f0ea428384852415378e6f18fe311a948869109223032a06344545223930a062c45952219032203c0c887f099f733ec5f581eb19e9482e1bf911908d9141e29d920b0b1e155c28383a9244210fc0c1846ea443482c2c785570a76141c1d4818308d9482e24183a908ca3ebe220841689930cd41968c4687531b547d78505241623d429d844d09120ea200cc49d0a1615f400c84c8a43f0e5c240521d875e0fbc1e44c6b8762039c1e443dd87ba31aa890c58323391e561a58794884f0d2c89084268033026400c8322a273155c2ad84c89d773aec2754c65822633f2055c02501551c6e38d8c648a93155c2a44f1580e601c478a45a78b4e429a26cc3b7069644e433984d8a43704f40fd8b78827b008409e90aa8db31b641055219893e00740fe82570cee1a941548387027a0d4290bc07300ea1a9262dc31718b548561069213817a020a908c2a10abd483e411911b907e03b43fa45e1a23628c2265c5e10995450e09b8fd4a037474c8a14dd783fa3e4a48ec91d01d6234a437c82b0ffa03b4437488b9116375c44e4f219e420d2c74f854b20353c861a58f20a41b129427451298ae644a2905c505240b14ec902853ca17b47c42ee853ca08f42f48234f9f893613c47cf520982ee05c48214fa383ea10ca6e6c2c505dd1b7643180030dba451444c83951f46) (q (ReplayFast.packedGroup 6 0x155c2ae84cf1fca44e2239c4730992313a65dcfab0c393226663817f0f9d250685e81d11849195e89586570a6106d60f084a3036a12ca0a2c941028e0514670494198da050c644492d925a248c22c8940994b42cc6468a3698fb36ec65d81031a5d31e6653814b1b551bce72d8e6f065a39f2348c06700da31e2300cda9194a05146ca402f82ca00ba2a3c55f077f0efc1de80208a7f10044d3450995860ab4511436d87de10044d7435386da0222118c6370a8d04f62b28f9e814b127c05281fd23c21a42052c1fd014a488c12a8257046248cc3008d6b232a12c2052c2310cee0d4c6ad8d99246607f4379860105b6029415182a704ae095409f834f027a01f40e6924e86a7142434842319ab607f42ad82a32446361416d8c7d046209042758cab06a614fa6ccd233070e19da6adc1fd049e0a8c1598c77093e19dc6ad84ef1d3640026c2c52d0d23127c91988c103fa31f424f8c1709de229411b85310cfa1a4474b851318ee408445f824f207616047c2838308763a52348cd6b182e0e1c24f80750c021a441a790169ad7017c927922d017a176a348cc17093e07f40e681cb213e2de40108f850d22037c8b14a2f8cee28bc9194d5ba46607f482b857b049e40ec21d8e951f0923b682482ad11d9345e8bf8c5e98cb31946174cab83fa082a371c0730dc532365258459145531fe16282a298973a4474c90208fc33bcc3f090b698933ccc1454c419cbe380c26b8e5082db05a40b68d4294eb39047718de49093490c40380ed1069210653a8c4110920fbc4204c4187e210245444a75907e29d41fe8a7e987f460c8dd4bcda4d62f3260bc1fd23c530361f68ec11c360d022cfc56b08a2167a5e8cbd1081a101c50e4bd1905e0ffc4144a59842e0dc42ff4a57872e14da52ac4011dbd29366c28c8d028631fa522c5650b0d02b6056807a94770c3c25b4a2f870e0d42510c11917a1287e0ef8fab0442081a508cde31a2e247c0728a268d07256c5118683143d03e600e801301f101ee1ad836d00f52476508891d01ce03945124a1190f62024076883693ff13e4926493b99ca475c6a148ed856223b20b1c16315ca24ec0c5889693d70ab404d49659bda2ea2467c399072a2c42064c0c91ad5130e2b584c287c30fb41f0425384a6492a443c56d1e690d4e05f83529067129460b4771848a0822319c37b0c6512362c1848c8e97019c8fb4749817e176a3a3c2d323891d1605a8f588cbf15b4766465d822a3032246c563091919668b288868c8302ec2ed443988724492280c16f0b321402285c50b1ca60cdc199832f1881142e2858641067a0ce462446419c8e0cfc61f450b989639221f3c5530ab63d320f8c22d03c5058e0b1818d032a23e20b1d02f10ad03fe1728caa813703fc4ff86f7013607c452284431422112451d8a2106223cbc31b865b22ee0654419413188a6402207fc09b148a28bc098816314aa142c52c80ff14ae026c5228a2f08a615b430840ff945e142c52c856d0136291422980ff02c62954508839707ce27ac14683a11c6d0f9e2858a59145e058c52a809b148a114c508839708f2196474b90ff149a15b479a84ef0cba18b441981011ab60f9a285ca110c821134285909914ad190604d8a4502c629541cb81f108f2197c2de850b14ae15dc92684ef1eb5174e2ae8555212210dc753450b8a1628bc2b3809b148a0fd40b18a5514220e5c2c2869d0cc211e422682c50b5d142e5178567013629141fa816314aa13bc1cc907488f70bcc119854e88530e64240432183be0c8425184b285eb142c2fa4163813629141228a2f02c60bd43a19239030a10a4842819b1066174c23d865d0d2e18b43328a57051a110c4f590bb1475174e04d8a450e8e1d2c226845314b23dc42d7442981360bd491c8a2f148a233c214844d08a629643e7845d9fae0a52214c09b05ea48e43a18185145e058c522847b0cba1a5c316866514ae0a344f588330ee23b3c51083b7088228ea17aca2f02c6026c52282b305ea233c1628a5908a63c7c35886611dea20ca17ac2f5088628ea17aca2f02c6026c522844f05ea11e41c7924885eb28bc1db809b148a113c159865d0cb218b474b8f1f14b20b1c4f58ecf106507c604d8a45081a20ca0edc5790f5a3ffc3aa822f0ce906060e881f082c7026c522813187ee20ca07fc09b145e119452c883301fe2954098809b148a0fdc0ed8a5882630bd42208a2081ff28bc04d8a4501fe184452b40ff813611947d7809b148a0e64296883307ee11942108a590e8a1d24214846d011e058c0bb818102fa46f47578db91ade366473f8193031a03fc09884fb09fa174a214c09b148a0e641c6838906fe39ac3d68a4c85eb026c522883313fe065477380e70886233a0edd07b249213bc1c790128387093c2af414983b6070a04dc44708ba27ac37b814914ae20cc223809b051a3bb42458413085203d480586a305e911765178447119e026c22688330ee2419a214c4470dee47fc04d4343a0220a920a4d06701360d0c52c845d147628bc1db8567089a0fbc2c486950c6e193476f84290292111c467454f9f3a161a149c059068d026e04d8a590526295c1a1c833088e153c46742938c8228bc2098a21052649d433f4293868629543208a2f082628841f488330526026c52c896524ea188a4b2c52f09de13e4526896500b2) (ReplayFast.packedGroup 6 0x13d42408ec502d23c2a2f0c1730302474a0b9c44702e516fe2b480eb1a26409c18781c5097105ce22485bf11e606044c085690b0a1a743308723222a160c20c81730bc11c8e3918960930315a42c2869d0cc2291c8bc8a1291e716fc22481810b0628044ab829713f6107c1cc80591c6a3c6461a45bf855a11242df8583052e10640b98ab901d634140198059186916fe4c2897f0b7e26023fbc2ad12cd089e15682268e47065490f895883031c8c0c08583052e1fdc1568445044e23b615682af0b06106c4fe88c68fef15a42c286950c6e1fdc4608825088a27d4635843f13f11fde22288c50562358c76f843f11e506060d48583052e060415687d71b5506060c08f1b0b060a5c8bf87f711d92fde6b188c491db06a446089fb104a063438c47f78562491c3fb41818ad2161434e866103020ab415787f3055e23b48bc88ca84c70ab411ec2af114906062b4858522fe1d54296869d0cc2060446089fb104a49544f941818ad2161434e86610d3619b42fd82b111da40545fb87f703a2130c82e917700b2098c0b48193047a0602902c7f7056220928ffc2ad0fad1c8e22387229e9f1a8c70547238b060a5c224841f1c79089e15787f282e7160c14b872302e6043c8f982271e9d451e15782ad117d2aee2799153190a42348a3852e95572aac1a58aba9093212492188789e0b0e541b44ce187323382576cf9515d9131e085810f02fe131a4fec1731e7a1c8a0b9c723021a47cc0b990a491ef27f415888f693ef27dc15888f09bc70b3c6f1401980323be2348c0690d2102c60588f049ea713fc7a94747813e1d1a190c221064147e612b9234809f429c0274f1fa14e3c7a5bcd0a716f11f5e15787d7119547de202841110f135d60898d74a3db102c20886dc84530b541698228a3c70b540c19258a3b30b1464f51d390b20ab441a51c789e6221a625c4f318954716086817f02e60bc25c5cb8b076e2e9a8e1c2c524b146ee15888aca32b0ac440348e78562239a2e5c5cb05e5412e52384011445405680a82b12095461634581ff24452a1e2b28a869f770ec47dd450186f21402779d1191de52a1e2b38569150d3e5e1228f96a15742ac104469f841e02048db40bb8176082a131c69f04c53dfe14a8f7e8e9308143a440fb817e03ea8c1cf2f147943262c190c8a2ff255c8b7c2b111510f4625783d0a2cf478c352851906a143367d590cca2c73bd48e14fff893a3ffc17e9078a2b3093c7a542d785ae14447f35113862a444a8a2c24f1f2944e6509809b069628f23c7c6370f1d3d7e2c486950c6e181c7af825aa26f0c042535133a2da259a29fc53f1389433686681dea24b259c83ac2b111710db61b69074a227127418b8c18a1ff09bc7a550f39f5648ea1eec72507b943ae4c282ad12c141960ef917d20c94336110820887a30f442af50bb856222d2855c0fb04151d263a48540a14b30d4682811d1b4d427e78d8fef0971032683d9249019248e27d2c57f05b23e9284cc37f0a75425604790f2a10b22f4158896a98330eec60c5075933a0fd44d042cd859a0b3c8c9498b92d60ab44c5506787f2104440a4b6b96d614ea82dc4850a75412639282a4a00b093c802503b8ac61144762502fa2ce406e1f784091055405e7eb838d0be9404e3928ff286870d0c1455005a46e0a927f2c24f1fca0a927fbc24f20da0b447f2c72505153f761c68f348a3f147c28e919287bb033c1ee4fb188a60fd403c4f578562026a712c41d1c79388614a8e3c8b7714bc10a80b71ead145e08084590b75145628a85172325387e16290911d661d0a6f1c24f02fa0a92650c24f08920a8c15284411f5640441454c9f99ba16aa64ec44d24b10d7e0b9810c86bb38b471c832d1c49067e0998ef48337067c0cd8eb30006378a1adc35d06be0d6c1ac8c9c86bf387c1af8c9e86bb3284717835d1c413ebe23085250b5d3e9623085ac9f3f16b485285aa81ff03fc29b4f9d8412083405e82489f2f110c16290a705e642140cd8ee7222616bc1bf8f688dc70b1484a90908b7f3fdc2df925e8007000c37145478006151a1dfc003077d133e00184ce987f000c61f40c980060322340c0030d01173600185cc9eeb000c7cb4f71800646527acc0031f493ce600192289e6b000c80d4f1f8006486a60cc00318313c760018f749e13000c8fc4ef98006451277bc00324092de60018b789deb000c8e94ef380063c72773c0031ee13b3e001916e967f000c59f4ecd8006460a75bc003213d3ad600190aa9d5f000c7844229800608a2345c0030d15172e00185ca9d33000c75a4b6b80062daa748c0031d6d008600180208777000c1dd44398a0a19dc0fe855b0aa63ce415484390b5139fe2bf82d1207e1af486685aa9cd719c43344e5f826e41b272ec4ab0ced34de69b8ccc9ca709cc0bf4e51872e38ba723c44d1fb10f0600d83c08d7715f435d4d979cba39442118d969c0707f482d92329bc704dc15344ab800612aa6e3c51323bd33b6858858499d346140844c378dbe493422690ea980f0fd489b4bdb980e30dc23a8c32809b074402641e999da2f6c0f48ce897df2fc40f38bee9b5310841a84d958aca13c42a7405380a60b9a6c2c3ef23d9097e12f8d569ab70f5c06a4ce189e214ba2aec1ed184105e606b810f02f23f72267c2c5214e371a239c47318b2476473444c98ab6))) (q (ReplayFast.packedGroup 6 0x35641bbc3950527301c7cd40b194b234cc2c18dad1b4e15a42c3869d0cc21a6c2de8625088a296469982dd09720c3c05888d111861bc43768c0505261b12058c4b9062e30cc0de830f088a0e846d385690b0e1a74330869b0c4a29646e28a130e6a0e64308845b09020d1c0b48377031a015429180b103da370a6e2cda70ad236ee25c830f0b0e1a5430f83ab07261c8a6d3c44514b234cc2c18da71b5b46343b8824500ba06f4609c2951825369e5068a471aeb0e546b7c523180f08cc107820900ba06f43654a5994b235d42208a591ade369c4588393180e22ba6d3c2b114b135d615888aa9adf11146b1c2b1116529662228d3305ba403c4b087110e2a22944aa89590b1615a41c9869d1d8a19842269177030a061c0c78a5912ce1dc4220874312be0a7c81d904312d529662c5869d0cc20e4c2918a5919d935862028a229ab3102c5234d57881628326aac393121534f623091929a6735ac07f4d1582fa464a689cf2f24da257a66cc8b11e5e22b2667cfab03b23e72666c33309b629ec5aa91291349328e7d590f898eb1014797486b9e3a151a16cc57f013e0b6464f451b811e42821b9c891069621aa109c399103900be7058e291b4e388c7188de11946355c109804b06e600ba28cc51b0a32464a346c5750d1930de32d867f186d31ae5a683971601319e4ce89a5131a35ec4cf4c6589e20d2c7a042c985924552631c4f106960e5c7a049238696312a489c92312220edc4894c4b9fa239ac89543fd869a37fc89541818302103c1fe492387620ebc490468d8d1a2d021fec3fd1245309e6138a890ae22a7a613c5730aea2dfa53fc3eb14fd07060f081bd038247824d4c36d138e26dc1f589a88597027c05082cb1f5d14d61cc847921fa14d2292d1d10a4930161cc839512090a162bf82851e6616b217fd16705fe1a925f9cc75199e31b23d8c63b06961ec25b6cf2f1605044e5f98cd9180a044c69e485b984e216c0ca893e95f748045f548fd95fa40ec57d485b90b6309c47e42db8546488c16d41e5814607920c8c191101124ee49d8b6d17d5311e61e8dad023a343a622cfa11883335429d4bbb9e223ab41cf854296c3107c0218e4496b7028c81846f3a26a2eea199c3331bf23a22294c091012614a2199cb6516b62d82197c6f3065e395c1998e4c865f0ce41978e68986b390c5db4c33a42a0822618c4d50879309e0c6818b15d1064644d819110b525966f6925112ca113c5c64c2398ca355260fc41f236127f641e81d110c926664fe8998983b34cc6ba8c5c9837108c6294c159b760cd46da493b9276047408b8ccc981b029c34c833e95b72b6c5fe4bff83a2200a5ebcc6718c634525bbcbd703ce2f6219fcb77067e0cf419c8c58867f311c19f8e5697eb2fd41c98399132d2fd64e28991872a26422e3cd6f0b8e2fe25bbce5b1cfa0cec62e4b6da3ae2ff256dcd730676358244cc4f313351346268917490c72b6c44c839510c50326064875e95b70e4c1cc886894cb30741978c1a93fb27f460f833d1bd127f619f8339183527766f78deb065a37d2275d22f09d10576622815d189912ae27484eb00ea12aa2aec55d184630540f58dca8abb37642ae8dc48d13124c34440c98caa03224cccc211bd60cec6fa4981930230824c2cf011e060bba4c0cdeb066237ba0d3c091013e069a26bc4d718820cc44c044d798a6309c26b8c60930339cc73184d71c0924e62798fc689a3134461983331861134619b84d091df30e471c83351c5923b647688ee91f71aa47d088f491f305fc66385ac91ef26641a589bc91e725bc080899c91e30e4c59748ef96ee2eec22c923c91db2db491f923c901f444429b4801844a1492391c14f06d10a1e84b82868e330e54377c31118191916322924c8757102c8bb83ab1d251b762028cec8d8b0e5c926921f0dbe14dc1b8821702d23c32037c07300de08322eac49b09fe44a22d9cac31566098456e43f589e63f32113c5b30ba9060640083f50ff903fe11380ff030105ce15786ee81ff03fc0b98227088e0ab4856882e8bc30ab450e4227882203fa0b9c0ff0892214207fc0ff14ca03fc0b989eb10ad05ce113817301fe3d5c47c422781fe27aa0b9c0ff01360ab407f809b0ad21124560902508862b6a07fc0ff02e620ec156882282e7089c0b980ff228d089e0b980ff1ab227720b9c0ff02e6089c15689de844f05cc223858b0d3a198407f82ad22f2279a0b9c0ff08922774530858b01d61a541188f290886298a07fc17301fe0606113920482e7060407f81730b060a5c476417381fe05cc0c084450b060a5c0d485e10b0603d41318237083e3d3c85245e1835215a42c2869b0cda098c89582af0bc2127462d861323fe1c622f0c1a9127236aa2dfc2ad114906060b980ff0ad2161434e85e90d3619b42c181810ad2161434e85e90d2a181c2c1829722fe03d42df82b113ea039c02c812b17ba053c02e8c6c8b7f23bc2df88c083030a5c8bf912b11ee127462d8613030201644fb8101024e04a45fa8143021e2ffa0c0c05911e204042638bf482e7060447d80ff82e617843628c4b0ad2161434d866d01fe44ac88a84470e460e6436e889c8e4722541cb886481ff15a42c2869b0b7a111c40c839901fd1b1622381730d921b1440785e1028215a42c2869d0cc21a6c2de8855073214dc29782350472) (q (ReplayFast.packedGroup 6 0x1dc25c431393860e5c4ca40778a5a161c34d85bd0d2a187c187831300ee2fd4297836911322652189c52d0b0e1a6c2de820f04662fd429b42278ad200340c38197052603fc0d785870d2a19341138f97134e27444cb89bb076242e2113c00d030e065c14981af0b064674113425987262eca113c9a713a227644cb89bb1eba27120e3c15f2019061e0c384490019061e00684471a7e0a4c07f814d06ee12dc2ad8553093a3d841bb84b7093a126420285690b0a1a6c33686950ce20a4c0a68187199a0ccc0fa84330a9d061e2b485850d2a061c1268377096e1264004849d035e0a4c0068405088e0ec427b81c7162a0ff458941c7876a0ecc2b4824d0b0a1a4c30580470d3a198434d85bd0d2a18dc30f86070b06096418983c504b6071c90f8a57249a1b7c7b3816906e2089a27bcb9107fa2e3a12cc3cd04b20a546e74377880a003414980ff0ad2111c27b85d506ee2c0457e83fd058a184464e8afe8bab0c3c0d785690b0a1a5431b8ebf1e5e2c1c2b48377080913de20281af001a0a4c2b4844709ee0ddc5828afd073223f227bc30f0b0a1a543388637078e3cbc2a58377162a2c6c8a98fa319c51016006829301fe061c0d78447029a15a42c28695049a13dc18784b70932156c2a9849d00123d842b485850d3619b42ea83b116ca101458145d5974e2e7c2ea8b9889ef15a42c286950c9a18dc27b86b316ba2d3c5a3834b1d1a2cf2359cc0f1e5e223a27bcb6d162d13d686e8368880b2d3c86d8b46852745ac00641af888600320cbc4470019061e00684491ede026c0a6800d0ad2111c22190c3030e284c1fe8755141d061e2c286950c6e12e402a830f052605468c18a22829b448400640b1870206ba02aca1d141a0c448d5400d801a02c402a81bb1a664634018814d0eaa34cc0a888ac829b0ac40a64151848a061a0a6c00d016201540dd8d33029a256a02ac151016201540068755037607846998583048a463401882b11826229a0a8c055001a255405881bb029a34ca02ac5691a6602c400681bb00aa054486185850d2a187c8c680770062065c4ac917b12c1065e1228755030f07842c18c1282a301540a888c30ad2406c2c286950c6e30ca0a8c0550ad2406c2c286950c6e05444ac83110ee10546699800d016206ec0a6c75503c2160c122918d0062304a02ac0b100aa15a400687550376078469982dd080a161434a869d0c3e18dc33082b1029a22ac45983110726303c1e6917720ba0da407790e2829b09148c680b580ba1b2a02ac4051a6602c400685690b0a1a5415886370eaa06ec0f08583087e09148c6805d182622ac1888cd8801b02d447380b1016a00347fa8a22801b15a405880b5001a284c6b0858506221a5431b88490799003605a800d0562234412685690b0e1a5431b843f12660ec40048499096e0c3c20283c6801b15a400682b1016a291c6dd8a12801b02d47b78d3305ba252449e88d1117210041268055128600341d7892680ab2344485893d093a12dc1878054816b3dbc05880b5029a05440cb82b113be026c158843f13ca0ec41a581870d6627a20cbc8e511b210fc46f83b10696061c35988e2830f127425b830f080a439488e414d816a02c40a6815194b227820a6c14d016a0ac44f389df080225541cb86ec829b02d446c88e1114e10041cb8d6e816b053415880b1016a15a40c340b5829a15a42c38695056202d434d866d0c6e3dbc0a888ab121244ac483849d087e12dc481830f18e905460a685690b0e1a541588d33016a19347b780b102a222dc0cb88bd087e22c448990b88853409440241978b06063e279829520f902d62b4814d016a0ac40588187915a0ddc48040b5829a15a42c382b10d3619b47b780b5115624248958755120d02d60a685690b0e0ac412686930c16011c34e86610d3616f469982dd02a21bac0cb8401249a295c90f86df0d8a0de410b80b5031217fa0a8c56906ed05362b485870d3616f47b78d3305ba026c6038905030e0ff40a688c3119623341cb924d21aa100476284ef1c8e23520a6cf6f013634cc16e85690b0e301c482818707fa161c7b780b11a660b740c38583218a344c24e8a3b0d3a198434a86370c3e0f340a681511e0a10a4506418781361a74330869b0b7a1c4438a88a5032e2564200924d14ae487c27a84f7031e061c2ff4905920a12e2619c3111aad24166038569061e24146194d579d82231a482c30f0b0e02c434a863706ee101421f89049a270ddc5074c339b0a2572603c0b10ad2256c1bb8a0691cf239c4f64a598562236a482ca071e5e282a3b8c43f1a25065e6b189608163160c69980b10ee206f48c6805d14b2091460940b1816211140cb890508160ac44704905832e02c42228c0708162412603c19701622964222840b180d0a4e1cb8292980f15a41bb8c06832f065c2c5869b0c4a12e418b8c33037a0c3c22283a1016229646ab8d590562242a6acc399068e148c0f681eb1b85355e0588197088a24161588904832f34cc25c830f0162296422282dd032e01546ba8a98832f12e418780b114b234cc16e8d5700ab162c34e86610d36189434a861f07560e4c82e834706d205a402a80590562065a6abc4450162301c2b4837714b1301e158893c8163111405889df117e279c1d5818d10451bb66b789ec8163111452c8d330b0615a40588dad1aae) (ReplayFast.packedGroup 6 0x1a54338864d08a20d2c3538fd31ef20acc2a5812d22820a9a117c49d0af241e433a80a3045e0c8c3d644ad8aee449c848822b0c4e12b40ed422b858a0dc42d59091151e2004048822b05e6082c0af8ea4953b17244004a8f86e2327a03bc28d00ed0dc68b58370951b03fc835813c9503093c6518fe494fb46d42bd90651fc929ee0fa8f9094431604889915893d3073478f45cd80ea27a480c8a2106ae0d4404980a10b9929b60e681cb00412956147857b053128ee60a8c10944310d451d84b3144228ee80c8559093e43bc6184a21a03212c40208eb4941f27a429d84e3070e12c421f8fe88b7f16fc45449e9937a0dec79d8fe9093e11043bf49df9c1e313c0f58df0937b4104847905e84f308bc13c84c504da13224d7d1e32379249e5cd8a9103a226f232ecfed1e9214ea0cfc2c5033e0dc21e0c2b111d106ee7c2855b246506e634a86930c9a3a5c0dd40899f5602248794175878206e2090c17502ee1f3a08dc12117f6046c662409f813e249a091d191024626bc32e811f17d926be0918a2117a9250e4a18d510672353a4a1c1191b420ce46cf4927811e09222e4c0a30b9124865ff87f4922701740308247041d243e67d8c1d022a04845fe454d8a9a0d42485c975020226ba111c2231db124260f891f11db1241e194832701264112482c6a91f4216a20c3c57f058e061c7eb48ff9092284427c8fe291fb159c8194757958a2ba45778ad30eae2be20a4c1fb02911c6e3fc82b1104d149629288f4828b2fcc38d832d028a36040a28c7b19a523c684b917d1db1239e7d59097054505760ae8c5691cb4904178440588a21012471c1cd062e12e20aec15d066a0cec72548e198fa35ca46cc4a3039612da1ddc55918b60eea05dc0bb2155109e22784268e330c7c38c48d596fe2d648768b249197071491648c3893e13aa44cc56d20a21304645486b9da23b7a402c4530ee11f061f3915d09611dc623c87c11dfd17362e6853a850b3ea479842518fe20ac4406401b80360944142476b8a9a0d5a3b2d01708ce3f5a3adc407181d0fb61f6875a82cf093c2ea81668eb70ebc2b88fc48eaf0ffc2b5831f08a637ca382d04d14911bb657782ad14a11ace8d78ac48d3f2bd41568a5a8c3b0e4c7be44f78afe13da2edcb1f11e22ee22eac24f05a23d922d9d1a91789153e8fa882f0dbe209a0a8c57f02a114ae6d8809a8a4712ac27683871eb1140604f80a10a5513de168861c89530b148a58fdf21223f742d5419f833e32aa246c69d0cc21a6c2de86950c3e3d9c36243759dd61a4c74b85630f4a0dd48a9443389de477a0ddd20303763f4a0a1ca551f5a050c7c6440588a6248209fc01d027d0526254814883370e340cd43c58116458a10ec21d0a0104c62b68130876b15ac7a943b39fae17d42bf82c71bae3e4c1278fd503f21c4c66e8377898a3f921b8c1fd01ba1ad21b4c2951b99067e0fe8e03054e06c41c3819e86270ac448742ef89f23f32149c29505dd089e0f1822d05dd06be3aa800c82a30b4480240b3849e0e0a03dcaf115da2bda006c00d016601ec2c18299035d053628d800281670534224807b044e432425c8f6f0e0a160c113807b0b161a6c2de86950c6e0034127814d233a110c1878f4b0102083c1198151016614c429182ad06660e648cf415182a20ab42d94253999e4332113c447029906ee27791dc82cf0b447f388ff193d05360068167029a15fc1688ca0835f15fc1688cbb20d1059e0a6800d1ad6059c0bcc57f05a241a40fc8c9e82cf00340a681bb05ae077c2bf824f05a241b481f843106850536246807b001a35ac2c386950d2619c474b86f718ee451480a40b3813636548838a5280f701ec0bc8447214501ee006814d00f605e42c18243202e15fc7ea81331e12133a03dc1790892160c0bc919d001a3dbc0a684b9088e0c3c119824f057e3e4c7ea9143040204b4733807b07060eb42c586950c6e19341e380b30a4631ac1ca9153160902ce5ae8b031d3a2d1a03dc3a1097243441218063011a433425991b72462008c175841f16c2317465e8e871b7a39dc73e821d008a02cc0b3807a82f31d540a6800d02f2090c25c85db062e12cc106855300e6094c78e4179829a00340d792250966156c2a982bf1faa05e414541c78afe327a0a6c00d029a1274104820f096e3f0401d81c7062a07ec60c41c7a26e0c620a4c251029105360e38449029907667f7915d014d071e34f814d801a053410741af8972065e01d91b6829b1c140a64187a2e63ccc140414d9f2607ec1298f15057e093c866834310d600ec25c408983b213aa03bc2c70afe1a02006c00d089200347b7814d00ee03fc16281c7047e1c143aa8c9e80ef01dc0cb8583218201dc7b78197029a003407f8443030e0b740a0858b0d2a1a6c349869d0c6e19c42de8e970cc206bc1139107211a32142798233042a05bc7b9852f04120aec05b836f03ea18547c180890eae0d2c3ad4227953a2a044f88a730eda1dac5498fb90d8906be04d876514f61d9c5368aa5151a2a5c81286c4830f29f45508a6f15322aa47ae8a8e80ef0034224800d030e065c14980ff035e15a41138077058a071c119854f09de16ac2a98a3b0625071e0e3820e8627161c34d85bd0d2a193431b85370a9e0c4c27784f10b5e16ac226836d0afa456c6334077844e061c0cb82930ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f8c6938be31a1a34ac022821c820b0f7c082402b804a12c42a9858f091e00aa10cc84d055a209a07dc31f154900ae3138c45006e11ca012c4ed004a111c01580fb1eae08641588a1484330d2c20d402b89da00ac29d839d088e08621cece6709c50dce40482b1106d00ae2238445004a0dcc276802b073a117402c88f688bb01644e9441b856228fa1cec025123a03d42768373005600dc1cf849317d2123c5f3812308de40442118bd286e713b44de8219804a111448e865901ea106c69240fb929624d41a5890c80570dcc4514025806e0e7c2498471035e111c8cc8299187236ac71f804502d20e745078e1d1c6600ac07d80251a1202b622280f4804b329c0128dab18f20474054402b9c7e124c6d581690a8638e422281ff040a03d47008ca700560864056439d8926111c8cc829908ba0acc1ce853b088a13bc07a8e9b142234221cec1af09da124c8cc8299137a0e740ff8539088a123c2908b3b1c790e760d784ed088e03ec1ce8493233203fc22e81cd0a7a414c3138581088a082c14d8f4a88bb13b41cf8493090a11743af4485a07e03fa237c891080e2d2222fd197096505ae4a5892911a624d448684d911d100de5dd84b30972128401b816a8687093c1a1439f88de12142d3845f0d1614f42a1839f1dcd1216276808f0142118424286470eaa073422284831e2230322d3d14d0ba23a42237d05b013202542d3846e8bbf0a8c15382571da5124e24884870926177c29d43db9a2e47ec19b83db1ce129ee25084b689db13b424f84b1087e346491944ed89da127c222877e89db3dbc24f81ff09d91f2616182f289870a443e442ab859a0aaa260d0510982130a53cc0ff20011f263e48de4943b068c0ce82c924b6464a4f6c51523bd26be8b5809a9343039c07289e0922b0a543f4414f934228f40a78a23122a026c8b588d1135e29742b18a1c935f245404d8f6f12ce072c24f85831b8e175452790f313da07446f2829106e30b141b84915829e245482584d30b161a5432689af148e288c4d08a3d0762284c89c8f5d215229724d7c14f122a412c269858b0d2a193407f824f148e268451e8a2322922974509910520d924564d78a01088e24524d7c44711a2134c4d09139135e29742b1814f144628f450ecd1d106926be0a78a23134228f41d890a91462193c1f78e589343268421f8a469343053c5118a130802162c34a863721da28c2391c31107261c8c8bb4365893e48cc0e581cd24320d3c01041b9876206e20a7c445148e284c20584490b161a5430f83ab072623440a783650692110489c81fd0d49245615788d090e713cc84347e983a237923d1c49d096209fc0ed47a18d8601023cec2b314f517e611b880c8bc304849348f170a8516ee18f89288997132c2fc447b943a44ec1c6c47b14f226841c6918f10e6016446c81e1099f427c612438d871a0106313875503b6010434c447b8d860e365a88afd0b7629e450e838d16a615a42c3869b056216f448a916b169a46741fa8b4e871b28741c6916b17c90e362dd8b5101fe2d3450e838d0aae15f463f8b4b03ea04f45a78f9717c90e362dd8b5101fe4244267838d086246221c6c5bb16a203fc16285ab09de42441c68a790ad2387c759847b169d16ee2dd85e1157916ee5a88dd70b760afc7ea8a1d05622bb448a45bb969a0b7412e879d0f422d3c3d18b531e4e441c279869b18763a6c2de85ba8f471e8c2fa82c7202e15fc50e82b1122a093c7ef91d9135e3cd232bc4f1046e195a3e4ca9f02a91e5603a829101fe38cc3e487950fd12bbe6fb8e83097e39a254fcee31c81132e27c84f31395075604882250995005606683df03aa005254ec38d2325218629d8507200e0e347e586468be3218443f4105829617c40824a518afe31243e748d9a1a223624a2c57b1af9239614a88e48d97375454e86ca91ab22b44ad80e510251bb64b484eb856222ea272c849123a3f8c09e8f2c843f087c85541558dda29440aa906285070b14122924920f60e0459f9053017e32aa0aad19d14a2055483140dd83fa06c470180dd09ca0e1c294823f9d5242aa0aac945050607e411f82a709d6055410544eb928a0a0c11f82f28507251446a828317823d940fe855b09d50a0e46a8a9f05062f145e18baf0efa110c5cd4283928a0a0c7bf48d5953e110c5cd8b7f076e42a432786390892235254fc9450692380c2218bc117360d2c592494597860a0c54f82b305820b145e2856f15de2f0493587a50d5e16f45818945088e40ac5d74b0385622942577c1fd11850a0e52890631bae3f54141857f14a22bbc5e18b7f178a04b45e091431736116486c8b2495df46748314aed82ae1d0a141cf9303f607e412782bf15da077c1414aed857e2a02142c3f705091a3e2b684f320e1138e27184b08bbf125c2ef81af006a111434780411819214681782ad10a11a3e24b85df035e00d419f45df8bbe2bb424b80351d721a3c19f4aed888e492480045df8eaa150c25c85df0d1f1a3c0534adb87f63bba342c4530d0a221a423c845107a0e5c4234aa584ba04045524aa9920e45741938cd5003a042c2e34aa5954a241c8ae832719aa00740858ada954b35a41af91f31e7a36d4690811d189d109e1f883eb105d03c61db8426802300440784aa188421192547c43108c91eb61a484ef0d4f3e0404d46759e4e) (q (ReplayFast.packedGroup 6 0xd2c00a8a430e8215e42c88eb907d20f0c18880551ae218ec09686310cde0d841c7853b0a8613bc286824709ba0a3c0fa82aa802b12ec4fd81c11496005452490c70d263a5c1da89e7204213bc60b80fe876b12ec00a81c11492431c34a867114960fb404d83b5073e3a6a1f6c49b09fe136c3ce8e9a802b070452584bb13f6005452383ed0bc630244f383b5049e026c7ca86710cfe0b7c13c43ed8d5e16f400a8a470382292c1778a0c876b0acc8ea401587da15ec2c783e90382292c20d809b084e0ed42218a0d00aa28dc1a58014884f292c2208a2b194a226220dc24f23aa3e14159812d08361104515913f146d106e8b583b487db12ec4f38961217a07441478de4876b27ec02587d703520ed20e0c1c107da291c3a0841b0a0a3bda20dc09b141a07041f68a4713f6258436a90470bc2012c84f805918a630443eb834b088628da1dac47b01ea491467241c187da291c4fd8a490aca106c23d85870d2a07040b98443084e0ec451b41c1949212ec07f81c10769109e2218a37141a26bc326906f1d39106e4fd844902e50fb64fd8a0d072a0fb41fcd16b02e50fb604d849b09e23d041a58a370886352a1f3c57702cd0f862bc8fff09690f6e02c84ce876b279c4b082910fd10ea6525862723720c3c23d8f8914550e7e2778c16873b1d0477c8a470afa25847e68ddb09de08dc7ad89fa86d347b42c54367889211ea18ec9fb02e6283487a903f20da17541688e5f20d23f9c226812d013628dc0fa84ef1e410c6e389921086330d947b74273927609cc62342f78b92027c0658ea31d5e416216bc05917d50a1e1178754844f17741134279a25e14c2137c28f1f95092e14c8286843b2fdc46041d39b6a36bc1988c10830f13cc342403b947e00ec519417f8a32397201dc03b142905b68868b40820b0ac440440db8ffa0146158804b809620d435f80af1df220c402880db053246d483284f702fd036e02886bf015e012c41a8ef910620414924824505ae0b1c2e58fd680a302bc0258835000a0ea40c386bf1dee13bc04d8ef91062126c413882f105603c4125404b815e14b402588370aee0144764816d0742218c41588fb1ed620c2028c051009620dc296882703a620c406d882f072e20a441380af07420c4472b8df721a223c20e9c04b02da20da028c04b106e05b40e7804b106e20c4028827881b702bc36a841310521c644154051815e15dc168824f00a20a2c392879e80a3415c168824f00a2036c528417f901a2454411404b904e012c414882b205e199434a863721d902be0e9883502fe02bc025883682ff05fc81780af106d05fe10e80af82fe209c0e98835015e20e210ec8371072158c41381d3106a0e54676887309de01120e9c1d3043a00140c3421d83a620e48ce821d0fe5074e413826f03a509e641181d1101909be41c90b5072609bc41b882b02da1a14098883109de0acc27f85cd0d4d09be2b18f2320ba1144125421d906e0014414821d105e3bac41386950d3a187c3308722830f43ec0c3883884971104416421d8816074e002882e830f061c414882b084e165c8fa882f082e0f8434e81d31dd620da0e9c3e10d62221c2778eb910623ff41c7853a830f20a441584270ada165c8fa882f106a0e643088771106e05fe418816d8af205b476487a1104a0abc22387f282db189c9038eb88037061c00d917c820f0a640a84105904612ec41b81af0b86245440640af872a15ac17790830cfe1a1c30f8661015e10fc5a140af905e1144416844308821fcc4148bd10e45012e413882b0ace160c1ca88fd07f21a6c67685bd09de14dc11985f9104a012c2fa8368809720ac47e869d0cc20fe4222854e808b305c04d403b9af6026a01bc48d0b1500ae1af817f05e5009e350925b0aee3b24803862704fe3ffc7c38278800b10fc0024025967e0b3407f40159e4a0d9a002c0450636001422f84ed0056399c1878025006e0e7c249847100764734222831905ee041c08280271276005468b831f066a227c446886519860d2c1ef8d6c804f3af408586e10af643fa00ac04b127617c444188850da639e46db8c531ada0c740b48027015e033433c8015076a074c2da41059d7a399c6948d090b1a3d2c0b2893b02090596137810a820f00ac0128037000a117c01d91cd088a3af4022831b09da399c1cf84930b1e111c2bd810b024602a469481059a6e17c2054cfe3063e21ba022c00508be13b40158e67004a00dc1cf8493007631148e68e631b6a313c6908445023a3af42f880450b1e39bc2bd810b07b50116276802b1cce0094002845f006e00ec6228e63092636d48e68d21189e04742f884451c5a0c3c2c68f4b0496111c7f18f2d0e36126c1a583ed10e100ee7e58eb90af2104c7ff8f4b04da0102011c48f11dd001601580250aa63b2c2c88ebd000a1c940838ff302150016022802b004a3b2c2ad85531e9600ec01184a1239212741f384af094600dc1cf849309da11c449d85f11a2e34dc0548dbf197e35dc6e9814b02ca00148328dfa815305b408283df195e36d40a580a8820b31c46a18d47029600148328d4c808b00942a9859100563b2c2ad8f4b00763af425091c9093a0f9c2768e67006e0e7c249852d08e22f3c0228d291cf236dc7318cb5127635b40b68104808b00ec5e781090e4a041c08591bf0d221f3c13b85011906) (ReplayFast.packedGroup 6 0x3fbc02e80610066184c4838f19011e068c0078ed302890cbe516841102330cfc1978eb91106016408c84491612220c5168b3901d6101c1888be7239e310a08dc11b0ab90cbe2c78579065d0cfe25d8485065f0cbc22383a0865f029c7f78907065d029e053915d067d128e1d08c5889270acc026448589760d9a237c617037e499222ec101086b0c7c1fd8aa91aca47cc68f4427856222ba19ec2b111b90cde1d084d083cb2604532833d066e379a00fc3270652007c0f244258886104220dc04b0562200a1d4c3b707511046158892487fb03ac44143f98562256a1fbc0e7009504c61fb813087df29547644181a2ca111485782b1089206020a6c57f20da0b44834903f02fa05342d541ed889e24da0f4cfe102da1094346411b83d2046c1f7811517dd07a60f48b7703da07ac67343ef8236164a111c22504450fb611482a287c324ec01b43c583a229aa1dac9431b46354c0888cf8843f127c27488c30a52087a1d4c3f71ff50e7600b844322110db67218baa8473127416486c3047212d41f090d103b903be025839d075203bc158904e81df3c9c34e8661035e07141b6861f0ac6160c23882dd08820ac43fc87fb1a463d7c077905d07260eac18884f48753012c15887f90cea1ffa1cec583233a0e742799076873b0e744478443232a012a1cec4511e4e1a4c74b908d0cea21a21b6c5631f150da615887fa8457449c1154367800a05ca128c237220d084e46a80e701d6229201bc04b006e0ac422387f0806f00dc1288416806f094440980371032084c03b88150b1e1b541d783eb0aa620843c788d6842700dc75c852d1032084c1288813102a0fac01b881b100a208447d83a1063e399201bc03704a3012c15884490fe100de40f881906da20441288077103e1ae402582b1055a00da128d19d04a10d4e2298e7085070ac44ab407792ce41d4899835305061cac2bb80770952156c12b8449007a035425b43538506259c395835312f6093c2bf82ad0952261a1a9c9d7050601dc4b3825d055a261c0d782c5052607fc0ac82a68507276403b80e112ce45ac4e882ad130e0d4c4bd824d0ade0d9c0e290270c0a192c8b589d1132e0a0c4e28443089226ec6c189a686cf45ac4e88283132e27143aa8443089227344dd89a7093611441d8834b1e8d0d4e4cb8283138a450c36189bb0cea275a03bc0770892449203bc96722da259c03b89d70506269c15888b90a7e0d4c4bd858b0d2a19348a18fd51bae26ec09689d121ae265a1a9c9a7050601dc4eb853f136a15a42c486950c6e43b44cb4077934e26d414189c500ee27641a9899680ef1fdc4c389b5134e0a0c4e283ff12ce1cac2bb807712f6207447c841723b509962b482648633485c18c4353862218720b2c40d22f1036606c816486a32a1c6134347829e296a18ec3ef24b9066e0d0819a855709b46514287811e0f12141c9670562111c45c428187623f0c8654239845e46e402042358c4e0a1c18a8040816307fc29e80b10a8507c624f923324323dc20ead171153503260648173a0f649241c086550cf60a0c3a140c9a492032431382951e7e076a044c0150112291c04f8129052a0322094c09f149204a45218565105e25840448a47002a104402c85850d3617ec312817309de3da42fa838f14960d1c1a284ff061e12fc04d88cb03dd05ce00a8089148e027c52481731ed217d4525919d1d360acc88c86890e8505ce00a8089148e027c0b941c189363ef20b9d2490702482c8cc4129813e292400a8089148e1d0417a8a4b1e4e1a5431b86270eaa0c3c0e5911302e5027e04f882e82333c6c48940fd85d207c46018c21023e04645ec8f1317e103de0f88de4813f022452380152492258402c8f19002a02245238961013e290c361894113cd027e00a8089148e3f2c83d850d051a1e8a044c015013e026c0448a43046a03dc52581d513ce15bc04f809b0112290c25281c10d5e477c0fe923309de16742cd82b3054e10d465240898976070435785e7013e026c29680150e82127c11c8a4912c20aac1468eed00ee0fa4525808909f23e9c15982f10502061407e804b00b204a2155c4bb036a25844f381d107b6012a11cc1c10d36291211ac09f0136292424f87411b8e3dbc9198d9906ca0ea41a841d5813e026c6eb80148383283404f809b0b7a0e7c7e6409f813e097400a82dd0e7a1cfc0e0849d0b021b0c4b08a491f263f540fa81d506363f5c52584f3220e3a6c61d8f27047208d40b786950d360aec33885bd0c2a3e0c1a9852e83ab027c00a824f1faa07043618a490b021d042548137149628dc2798c8d1875070604f801503821b0c52441c19486027c00a8fc90279027e4b08a0d013e29244f383fd14860d3434d85bd07ea0e74525417388f628ac8618ebe813f027c4b080411486027c46c8a0d08f6279c62581d103c20d2c51b8443009603d49228cf4813f28342208a37072a0d2c0b9830f013d05ce4f386271486312c4b0409f802a110451b8a2b076e0d2c1b08cc30c56323432590a8802b00545218055148e05cc04d89fb12c208dc0e08a4b220e29242bc849d09e628343a0839507423844741809f0b92075429341c1863a00545218055148e28344fd8a4906d2258434d82370b7a376a0b9c3f913f5015600a8a430a0601544fd919d02e501564fd817308860d9c04d8a0d146e))) (q (ReplayFast.packedGroup 6 0x1dec156809e81fb0194034806b01fa3e140dd81fd0ab6095c31984ab1b1a0a9c2918e991af211d46c740fd80da03f43c5877d0f21048e034806d0faa1e0c3f787c51ef2114432986b10e3e1da41278ff305520acc101859f0eaa18ba08fc2ad0e99046e034806d00ce1fbc3e687bd0f663db4798410b81d21e2207ec06d00ce1ecc07e862b0c961b42074c2ad0ea503966478cc1097e32b2028c051088e0144072800b07d203a4085804b0de2039c21f8ee50e75042e00583e9087e042c35b90350dad042e0758ee505621c02074c05101ca002c20990370e6d039607280e90e150396223805180a2039408586e501ca014408587c70e9e046c3d3811f031a1124385411f80a2039408587c700da18843dd411b81d6100c772410b8216046c08f81230d9e112415886b68247046c08f82b102461e6422486fe8247002c036816d082e1b0c22486f4823f01a4036804b0e720edc2278f3102da193c397862d051a2b6c7e5862e8237046c39a800b07d201b403490ce823701b403485ed0c9e18e400583e91ae23ee418886cc82171eac39d86d702161e6c15884490e01042e00583e900da019c07586190c7618fc31885eb0d861d740808ff9024a445c3c540e580a21f643df87af00160fa403486c302161d842bb9091089a0392085c7db0d861d843d7800b07d201a422c80e59caa1b6a028c10b01ca014422186b681cb002c1f4806900ce046c22180e5023e063407381530bde18e48f582b106221cd208fc06d00ce1bc437d80eb07260c441e690df06c50396072809e8237110439b82b108861bf2087c1d1021b084c01b410b81d2110c38540fd80da019c03586670f6503a6158874e81cb0ac438140e39ec63a34096834903750306297821108f101d615786f080e701cc03a809701323aea055cbad03a22a6202bcb79027e0a9a016c91d19b500ae42d8190802305dc54e400b8ec63c6c2c78579001605cc008401f925a114c0f640118742029a005c445088e3bb4005810d06be331c04780a1092e00141d2400b9d7203d400580111dda00ac0148e8f0652007c8ae832719aa024c009808300ae00b4025899903a2446c060402d81ea00b471d811480af03d47f1802d083500ae07a800b002200ac7f1841b213e00b602c83fb17cd00ae00580111dda00b41c7802b01c60c7c86880ab03c249ca015c595005a3c6407a800b1dda048c17580570b8600aa02bc59501ea00b478c800b1dda015a071c5951e320e3c00580111dda0c7c05581d108de0792055c83d0dde20fa016c1d90059015e23780fc805b142c07980610d4610fc24b82f3058a4532015c9df19f6243c054400b802200dc1fd802b01c60384005803700223bb4016810f056204044af8089031a2d047c78124805b1114055402b801600b401580ab0882002c0168595006e004416e811b0202042c66582e905d603946ae8d530e221c544af821501e62fe402b80e9028e04bc63785ff0c820dac222867b0b8d03a67f080e882373bb4005810f85622552085cccb01ca35040c680e9888a027a005c02d006e004477688a70016038475c845d1169038e22080aa801700b44528eed114e0934008803701561104458810b01d2038c00584451165002e08085750dd61ba45a081e902da192417d85c11dba099c10d81b3001616e40eb84bb097a2a92085c441116200dc45381011996331c2228d31089e22ca055c037005a084c07a80111dda046c0558955114a0404665810b021a0d7c08f40ab9dda1654008802d0236043c01b821301ea186431a860b0562229c080824d1dba332c15980aa80573bb4085835f00560f7208fc3dd001e023c041411b806e00b400883f1021f0fe4456402d806e00441fd84491d7200dc0088eed021e00b44aa896312b604041888aa9063e39246b28ebd021500b608f8443005a046c4cf8eed12de09340088037028a0acc1628517135505162ca8eed05e602ac351918a805b165408d8eed006e23cc16e82e905d60d7c016411f9dda3ae408d89a3002200dc479843482373bb40088eb9023e00dc075811b049a25dc21a8011006e043c7768eb9023e046c12680eb088e110c8b5890b12e63b544bc411f8ae215d44bb411b81d6186431f860904b6071431e83af0aa21264259410f9d7200dc0088eed12b225b44c9898d01d61172055c10f01b20a92016c1411aba354c10a802d1a8a00d45fc815f015631ba016c215028200b40af8c6e8233069c0f140118022257401b8119133a3bb44b8898f023626cc8b5842682373ae44d88573049a126c075831105020ac44d68443115d04662248011084e2572008ceb9002103f609182eb023500ae08580fd0055045690789a111b603ac45f40fd801e484a06dc2b1124103065eb89fc8023046400880da815b0ac43fe4011865e04647768059002202b40e880fd1fde01844838f3d1e32024406081e313ba047c08a8d3a81fb165477680fd037e308408f811518060d7c5f840ad93c6039446e401180b20cbc08c8eed015a051416b801103c230940e8833d13c505163518fef00c200cc78d8f3d1e32024406081e3076a05140e881e7150a1034675414599e233cc19c8cee815b046419f88c7028a0cbc2ca8eed067e278c0e8805901fa02b45ec81bf8c2e06fc15140ad823202b219fc05902320ac484f80ad17ce101c2228910828b) (q (ReplayFast.packedGroup 6 0x7d43f0810b174d04765498a41137e224c02c858101fa2ea4074858b0d3617ec08d81c503e607bc0e7811d1e6e2e9a08ec23715c20afc7f2411b81fa06bc5d440fd9e1e03f4082c6c3046903f607e8893173a26fc0e8825d036a0f6a07eca930d863c3a074c89307f62dc202dc11d0296016a062c02900c203147f7835c81cb15f42bb81550afe155c14892670fd1038e2bb8fbe813f15fc2bb809d852a00d601a857d0afe0bc40d082270aee02740aa80870fd21bb204ec0350afa15fc178835f044e15dc24880870302097a043c1a10922111442080f5022a341201ac2f1247215dc2be8553096612c460f803507a60c54193833680eb0604712406d82aa249c0ea844f00d72a243f489b680cf0dfc68a40039f4a17d41638fd7202e3e4c143800280cb253c4a584f312a500b61cb8186802b005402582b10892202200ac87b06e6005444d802d1146110c8cd8890802b0054025402d809645ac082402b858a067c0fe86b5036201fc153817d0a31005615884471011001e14c80f5035200ac016400180d6019c2ea8001002a1a54032800680d701ac00080150d2a0d34793876c80d7000400a8695148a18bc6e3806680cb3c9c0744015826e01943268067000e0b740008445002a01d4221873901c61cea034c3192071019607e8007055a1934033806506ca0272033c06713d6001a033c00100ce19cc34b808080cf01a40038067013e03a2033c0870c5e0394000800705ba03fc2c0806d00ce01ac3aa824f02361dac70382031969046e24e845f0c4e1d54000800705ba03fc2c0806500da01ac12783030a8e13540db8e0681cb047c003408780da01ac37340698002001c16e80ff05a201a431780870d2a19c4000806b01ca04f408d40e581ca01b403586e70fc90396000800705ba03fc002903d1fce378c2778e7f0dee01b403580e480d3021c34a8001000e0b7407f813f20da000400382dd01fe093c1c183ad0c9a01a40368145089a10dc2178122828b000400382dd207a03fa09fc001000e0b7416880fe826f0ab4003408781020002003c001000e02060c0858a800f021c04086950c9a187c00381370193001406441378e9a01b403382b10e12111c3c987df0fa9001e034806d1faa042c3a682b10e12111c09b81330faa1f143b280070855042e7ea82bf15da09143a181710d12150a072c49b09c10276034806d01c9020634a8087013a042c04083710237193430f806d00ce04fc3e1843f023504fe034806d085a0edc3db40818d2a187c04087dd0e69020604086950216187c0368067027e111c8b5811b82361f4a09fc4ef0d3616f4158852f072a1bea097c08d024b07f410f408181021a5408581250089020634a810b0d3619b424c849f093a1d9c317808122521ca2092c125088e04ba092c6950c3e01b403381250f6604fa097c2b1025d04fe33b8790825f305c3834125982e1f4a085c67100da01ac7c184df216e3dcc2a5862f09de17f43a9864d00d201b421687cd0562110c38740e58e6e17b439d409d810e1a5407286950c9a042c6eb81250fa610fc04e41259bae187c036806702371ecc3c8410b8a5a01941278f931faa0afc6eb87eb0bea15fc7eb8fdf19ba1274254831a81cb19c4326800100ca01a4036806b027a027c7b9862f09de17d43a9824f1f260afc0fd838307761ea415885ed0e1e1af43e64087810e039204fc00100da01ac5ef8f26810f042c04f8783000201b4035811b0d2a1a4c3388e97024a1e247c1878123aa0acc74d8c09010d049608d86950c9a042c04f878300020194034806d049e17548348e5f0f022a340fd87790c5e17b43b783bb0705046e00085870ace1dca085c733000203fc8b582b10df1027e002809e81fb06bc000409f8ef603f434a864d013e1be4034806d08921dbc2f684430ef103f63648001081e162a04ec06900da1f0c2e287b680a341b4218903e80030004028809d01cb1be404fc2b10e65027600082ad00e9021e219862e800300043a7805100020ab43c2400180a2111c00040858af62a02040c4f909e21faa003c7ef08a61ee2000c443010200048b590be8003020400384430002019c0358085010e05ec04e874b192e0a7404f83550a9a32ac2bd9156813f00040338c6d00d60dec7f58c95190211d4224847b0db603ac04f409d853e07f40b08feb06a9021e00084430102021415e8067000e31b48b5830d06ae0d54224830b070e3fac085905702c2021c150876b0af218bc30b80e511162cdc0758ca4810f019c0358c99192e1664648408580d2019c0359109013a07f463940818002019c221806d00d6324c348829f026632a489e80811fd6321c0858085151e32ca042c06d00ce166465b8381196211d4170877a81030004033806d0d2201ac649829f195204cc0fe844300ca11ac0408cb30d16042c0ab8c9b190e0b8c3bc84510ef50206033806d00d6324c398846b196e32cc2cc811a800f001c00081590d21001e221916b06ae112480f400181fa056c03f8081010a001c000808700ca01a4036806b20da049422190bf1b16080c100815f1b0e1d546c88d7f0c2e36240f381c90bee180c172823a824b3e140fe8257054e0b540bf40fd82b603f4224808100d201b4035916b073a362c10191b682470ab439d40fd888603f408dc7db02361e5a07ec15b0886048c03f808101fa) (ReplayFast.packedGroup 6 0xc9c0278f1f051625941488e2b00d500962a98005089235f48ce4017805e0324002802516b6005c2248945233901460748bb7176207045904017802e00bc064802516b6014400280a1012606b4051849d0aa6156c2ac91b51df6019c14c824b230e404400782a91d5602c46e892211b55019e24e8553000a163c4a283d30972073405880931d56154c2c7849d000a028406481ad0942251432e83d308e6074c1c084d702c501462ad849d0aa615648da80c9000a110421e8725128a092a012c55b093a154c88f849d005e156c92b91a50aa6032429e824706420b34012914f098500be8da80c9000a04dc02880ff0356019c24c855b0aa6128424e91a524c606ec26a820109de06dc2d682d504521a2c32e85431de602fc107820b095e29b414f802f089243d40b582910c0201b46f2402f800a112c0e18161019e072414c841d005d06de002818308cd019e0d580c900a203fc002806705aa06dc2d281bb08cd06de064805101fe06ac03382d508be12c42598137236a00147ed81b70b5208447aa8fc11e7202fc105829b0abe0eec7a542119fb612c400280c900a203fc0d584b300ce06dc0dd82d50a861a2c87a8794836f06dc2d184690a75019e25884b3026e03240028efd00ce16bc2d6850f064a06da033d0a70966001428d8067054e07fc6e0406780ce05f474842018a7a16ac5b585a88357014422180c921ea29e20b8cf11035605c20fbc6931d2e1a54338901518ee3e5437b40c9821603220f9c40b07fe2d2207ec49f03fa1dfc352401b80362b341568a2c803707dc51681f3003628b4212916b0895006e0fb8b7316f603f400d8b81040211045b483671612422c5be420196722dcc5bd8a2d16120ac4492844321c22da20fbc1f7145903f651680fd16e607de1588447124903f607e8a2d03e70ac4224892481fb28b40aa8b39080203f41a881af038a0ff47af40fd8f6a0204158869b124a16f4584810b1bae03f45be8b7b21aa2e0200dc01b039212b20f7c05107cd07b615681cf92fe073c561884f00b207b423d8399213e128a0f6c84f12fe27d4223909f01ea2fdc16b40c1893e03020bbc0b706de05da0f4cc0b02ed079e1d08df683b3075c07f41cf83b2079c87a81e714c225fc0e78abf052206d43f441e780a207620f2c6711d2e45120eccac7000a11ec0ec8453157107660eb8ac1158e073c55f88c520aa110c55541d7a2d623120e7c005039e140c56041cf89a6073c56281b301fd073e20b8eb88393401c1b3828e80d70a4403541c387d21b5414889a91bca05540ea81d114fe2a220dfc31514f506ee28790991e8906de2be857702aa15fc14885c314ea37942d0806d1c7d06ce24e819d8b02093c2af811f1e2a06461dd8149839605220c6cfd501be3b4c0ce86d8823f160424e824f1f0e157a060c1fd1b3248cc21d854c80330634222801880ab0ee4253401981021a74330818d003201540a790af011211048598089073211e202ac0c1003206340d78581000a189c02a90af1ffe110485984651d0a38fc13683d08183063424e80c1029e46d48dc845f0caa3062060c18d088a02241cc90af01021a743308479031a022400c844121650066040869b0b7a00642fa82f509de053c29780c107320222060c445031900660608019029d03062c0811f011242bc060411f8b020644223852d023d069e78d8fef096d06360d38019029e069c0c6808921861604060c0810d3a198434d85bd05a20e6406041a78102063486180890d2a18dc0d38627061e127422f858103663ec4277869907b106ce04086950c6e28641e383ad03850636002814f031a02043498e970d2a193431b843f034e06dc50481b3141506de04086950c6e063421f81a7000a053c3498e970c9a06dc50c8a29205e0a220dbc1b321da286a0d9c45920fe1a3c3d68e8a834f28d451390ed142d067e11b8a04831b00140a780810d3616f40c682d1221e13bc2988233088e047c1798fc11439047e21f811e831b496c21f8581031a1aea0c8c6bb24b610fc0c6c5131f0220cc13d854c830f156c259400180022aea0c2c0010d8905fe00091e682f700040fb417980021d120bbc0010bb105ce00085fe82e3402c00a416d88fe00540c08e3c80a30014028814c80d701ac0aa415fa41a05520a9c22d04420bb20a5c1d10981051e18f8ac8820303a401380e902020f9c87a80e8820303a400584130202012c514823914720c7c00d8aa513c90406005841301d2040443f8239111a23ec18f801b111a205c421890924e50406005841301d2002c11c88fb0202006c53b897315162a0c0758059063e049e62780331a41040607488fb07d215dc12e88f9121204044d68b3516d2016407581d119ea00cc61241018aea04040a380eb075e47bc2f28643024e0f9402c831f1371051e4cf8b4503a20c7c6a441458826002a09fc3fb081a2d9a09ed023013504de28882410a79048e8168a3c823f03fc2bf8fa505a2093c8368fe706863a542628178823b03ac7af411b8cb619fc23e81850a6608cc80640fd8afe093c25440bb83ea02ea015c2c50056371c06e401b858e17d4146801a81d326fc07e8ba901d2162c3e5811d04ba15a408d8a41055a0ac449b919d088e2e9c58d8b970742184424683ab089a01640c28f1b052a2f6a08ec11d173a2a4c07e8ba901d23c3c6eb8f931746)))) (q (q (ReplayFast.packedGroup 6 0x127c25882ad0136127c077857b0abe12cc7c3857b0abe0f4430741018b2e0404077c0ef233a0062077c0ef02da04f40b080ef02e2048a0b0c1610032038c074417182c203bc0b680ff01021a4c74b869b0b7a1a54338825d0ac6441c84687a521a605c4128824f1f2a06cc4dc4171842a05bc3bb82bb0bae05da066c5630b0e1a4c74b84550d3a1984305869b0b7a1a5430383990816409c8158f9b0c22120427e859908a60994066811102f503be00c844702c2015c074816d1e4e1a6c2de80ef019205c45888b1524a6434a0b8c16100ae03a40b68f270d3616f4077817107ea2e420b8c16100ae03a40b68f270d3616f4077839721aa18a40c08ec282db45ac00c40ef803245ac0b080c9147a00640d781c500ae03a42b18b9f088e2e4c2248b4708023d7c07580ee82c73c9c3498e970d3616f42b187a5220e434c87882b9056e05fa0b0c01922d6001c5d28ba102c22c642238b95072e434c33e8e97238e2dba0b0c01915be111c5ca916b000e2e940748449058a000c00481f305e616ac848823309de113429a415f89de13e40af401982c20ac415789f9019228f40b18a3f00ae03a42b185870d3616f400c809b182e13bc7e68a0a8033058415882af13f2058c51f805701d2032451e8019031d058e0648a3d0d8605ac11a89e5095a257c04d808d147206d407484f302d905864648e6d02c2058c49a88df002e12b449980e9116205ac49884f3046a023449781b502db07446fe416b802e12b411a811682c7058446f8569002e24cc0b18931182e13bc48190b10b0d058e0b0801712662324736805701d2237c2b485870d3616f41fa890282c323247368dd70d8624c449a805701d2006604086931d2e1a54338824f1f2a006415881b3125d006600c8a38816f02dc0c98480829b11ec5f08088826f0c541174121811a37f208bd16b0249041e0e88cf481cb0fbc93040e3889202fa05dd10709e6468474f82330175033e1b4804a81830abc14140bf801203040038011017e059a060c0cf0012095406040cf893e3dbc0f884b0817f371c08f8010813b015c2c18106801302fc2bf80090023015c07f4009801200442bb8005068e111c0714009802215dc004809b088e3ed2004c577002210fc6e4857d02aa15fc2b0800913de28fc50a892312d1002624d843f0012111c1e04011802202742bf80ff017f155c034409f8006403201ac003213500462bb8011006a02fc1a340358022154c2ab803501363d942d18676806b15dc4b4857d02aa15fc4f78657013e280a008c5770afe004454d8035138d00462bb857f01ca033c2bb857d02aa00442bf85610aae01a42218dc9022e2e144e98b2b17420e5c2278f7b101e04b411b8ea715e5045e278849b022e00261268663001219cc3348fd1225623da08bca89152203c453840e5878200d427540cf8aee033c5b180d7800e141460b40cf8aee15f40aa80110afe15842ab80bf00ee2a9c5c4824d075e033c5e3849b0cc600242a886730c1a18f476d83c9056630b4151844303ea2e947d98b2e819f15dc2bf8aa70fda01dc2be8155036a1fa40158290817f10e40034035813e0392008c5770085000e16290a7019e10fc0d081a3000642442d587470021000e06780bf058a000c01a40d1849e0dda067c0bf058a033c7eb80352121033e1629209019e17d4834819b19be49241d940cf817e0b14067819b0b5600d601a8292819f0b1490488e4817f15dc848800b0916048487d84410dc5021e6ef8e0880db05542ed83a115dd015e043809d035e073422380c900da0b14853802b012a0bcc16581ff00ad021e04e84871fae06bc2c18295130a12440c091c5010e0b1412f409d817e160c162809d058a01b48488f9f0dc60bcc0be82a703fe06ba05fc06d029902c616c8764813f0b1404f403585d600d204cd0930b59025692d82c9058a470c85382871a7901d6231813b208501b616290a70ba6160c04f806d0b560a541278a81098a3fda036c09f0d0101ae2c18e2080cf31346b381171b65007e00f892d080a24aa027c00b07a900be224802e802f005c017c0fd000d005e8dc80070882127c5174007800a00bc00b804f212a001c0c191a31d21001e00b8005005e119484a80c9009e156c1278257096603fc1478a6d088646048dc8861000d013e04a809908d9005e01780c9000a005c25984b1009e019c7ff85570af2160403582fd06460e2c75080a30a8207fc16d406b852203fc8d284cd09de14348c28e3f018a38b44b28e0d18720cd422089a9138e276c34289b680cf005c259802f01920014033806b00da46e403a80b122a20a8a03ac291183d01b622f84b301622de2035c0c900ce00bc5ad905322be2d6c00283a30a75019e00b84b1005e0324002824f00ce01b48dc83010606415c13e8275233a10540d3806a80db0b3c1278f1508be12c425980c9000a29b403682a9026a037c06b80d120ae30fc05f807502e102fe1238c290e92082a036c0b1096501ae0d4816c80cf093c00b84b3005e02c4151404fa36a013c0f0824f11cd013e22f84b1236a06747cc81bd05462de417e84c8804b0ac46524017804a156c00b82a303f2127425085530ab200bc0648efb00ce013c53e914e80cf032407f834313d206ba027c0c9064e46d40028155009e073425c830f062e1d5c20a8043055e16ec737404f82aa) (q (ReplayFast.packedGroup 6 0x3e4c0fa80c3018a015c16e80810d263a5c34d85bd05621c444b5809b12b600dc2048000818b015c03b80bd01021a6c2de86950ce218dc45e88b7115a338c8698f830a9622ac1ac810d0795030e0fa805700ee02f404086950ce2030c45e88b708823e0c00c834b1155030e22280b9056204a205ec44721d61c8404086931d2e1a6c2de82dd00ae27242b180bd1386032403b908d0f4a441c869816f042a05fa05ecdd7017302e4061808912b2001403b89550ad2015c4b5871105ba034c4ad80bd02c6026a061c2b10172015c16e80c900ee030c223916b0e4225d44e481631385030e05c80c900ee015c16e88bd0dd2229c2b180d3115622b405e8163116d02f624f867709de1b7205cc0ff0172255c158916b115102e607f916b04c502d6220801880db04f41e8406b802e0e82028cc3500a100e65e5913f1709003601c800d0a12003412786c316c6020408f80570d2a1a4c5ab910316c9003678a8031001a01b47c982bf0d863f5422281f5025a46e453689e902721d94035406d888a1104127803100de239c036824f006201bc4738f150776119447680b50af6415c7a684af07423c6c0ae40b591da119404683470f821b1c898406d8afe0b44224834280d70064476806b165e2f34790406b91da006412780810d2a1a4c34b864d1d2e1bcc035905106962c8a035c01911da1bcc35690511759003605a80311f263eac22286c3057e06fc19388e31e3e0034035806c816b00c4037824f00ee239c05c80b5041d02e605e81f9037e00c475185c901720cac06181ef0882111423288ed1855030e0df80310b920cac400824f00de239c0d7844500d902f682c8f9c80df093c037403980722d72037c1cb03f642747c98252807300c401c81ef179211145df8b83063e093c2bd8f4d165215c45d983a104b2114c1f98e2720120acc042403997062f1c1a38081049e0ab457882b100ae0afc4a48bc90d7a0312018cf15049e06441c14027855a02da011c6d500623c6c247802311f6496c13f8626804712442238031004e00e41028203090642ac04985770b5a104c018843f002e11cc0118f4b05fe173c2a48524804f009c20980f5006210fc2bb817511e211cc2578a3b15f63f8c037893b07c202a49398d69020632ba037c57719123e94674403180621d5447d40318daa00c40378413017a032c06380c30486091c047847321a23af46ad8755088e287c08483e115f621247f18f6f0d9613c4796406f8062088c037800b002e0922037c0310aee120c2d6806f244e449c2e4406f80de088c16a91928063083c01882091d723ac400585771f563fdc1474031888a111c2478755006215dc482819708e502de00b80b722d627da05bc9f7155a2b442238acb072e2b3c05b8775019a006c24d8c6501ab110c00c40cd893a1d5431391b508be288409b869903b502de569803d13ee06cc00d80810d263a5c34a86710b0645ac14c8acf02a2451456a40b18dbe493452b8379042e02da035c0b1011900f606981af002e160c06a80e9052a051c066803d02c201ac20f82b10b060a54223813f0fea12ec2e187e8827f0ac405f8447100e202c2c585630d2a187c31b8375027e1fe20b0cf1b248d00f601e80e8819b03a401e858301a6005c07481af1e360a5406a81c5248e02fc43c887d107e033406784470719051e069916481d3419c06981af002e03a403b80bf038a162c34a8607028e05842b18037023a26320b0ca73160a40a44364147838a162c34a86070d3616f431b861f017e00dc0a3897d205226aa0a3cfcd09de158c1fa82ef027e305c4d2413f872a0c4413090ed01f60be422d412383720062074c01701a603542c183470b161a4c74b80bf052a25544b5895b0ad203a404d91e9220d03a62c5869b0b7a1a5430f80e909de3e041a4895901f70c4488e40e99f9a256206ac0d3017e06bc0e280ff01d2162c06a8693006e3a5c07d895512d6255c1cf902081f7162c34a81d901d603be1188f5e81d3034c42840d581aa06bc07f8583052e162c34d85bd01d2016460b84ef1f9a0862074cf1b187103560d78583002e034c05f80ff038a0d1c8b091f701aa04740eb40d5855a2162012cc051aaa24f200fc025003d034e2c1844503020a5471240c59de2006205bc6df243e02dc0b48172807b160c14a804b018a491a00cc0ef003200f413780e90032214c01e8a6315b203ec564401981aa0064077800b0892105a01ec0ef0d8603a401e8ad913f2260c429805901aa2b5c2068123039e005c56e839901a6188c0a3834481ab111c00c40d381d218dc557875a807b03bc0748123039e260c24e89f90af6214c02c80eb034e2fac069803d01aa43a2091c0e901de005c56e89830af63b241d088cf10a6040602c909f18b103a607780e905ba09bc1568a29009603a44f280fb147103a600b82ad01d204a451e895f046e0e6429b86870cc2012c09f8f7681d30594156812312be28f4127810101d205843138a3882cb0ab451e895f046e0b74077830f02da282c6ed86870cc203940948165009505b609182ad147a05c407484f302da28e424e80ef1436257c11b80190a6219fc31b9057075a111c09483ff078d05c6077810121f505b61568a3d0246257c11b824f09e214c433f8671216e07d40b0906901d1058611b84f1221504f618a83171d99048e12782ad0136) (ReplayFast.packedGroup 6 0x12ec06b8166817701bc06b834700560034278849b088a040c04480f1016901be037811f01d2005c1a380bb093a00ac0068161017e02cc0a481650032117c1df4165a0e6040a0b0c02b001a0d1c074856f0206058421f907300310586081808908a63b1a05dc14f01d201bc29684f9022e003401e80bb011210fc2228019018202f205dc14f093601bc27c8645017602fc33f81e50cf9030624d856b03820d2c1d8867322463d44783402b805605841a3402b823e14b48b581231bae00ac05f806f007a03040b1c52d029e124c06e40c183fa14b408f916b024600ac03780011bae02fc2b7831900321294919834901821aac2cd845902050306296811f018201bc015916b0245030632683190032400c081404980920abc0604161805e032409140b98172034a0afc2ad0139057615880c681730ab4074400d801a27ac05c40018002057a0aac001131101960008064802b000400a403b800200ea0a8c00103a9053e0008154828f00042d9414380021a7a0a0c0010d6504fe0008704827b00042ed41398002247209bc001179904a60009168824b000483041238002400208fc0010ea10476000870c821700045c44103800228ca07fc00115d103ee0008af481df000453840e980022852071c0011619034e0008ab4819b000459740cb800222ea063c00112190316000893e818700044a740c18002280a05fc00113dd02f60008a248173000457940b18002299a04ec00115f102060008b3280f700045c6407980022ef2037c00114bd015e0008aa680a300044a940498002234a01ec00112d100e60008928803f0004474400d80022cac01e8019003e111c5da800d1796357c01c801500922f1c1cb83a917090126017801e8073000404d8fb500022a8c00a8fd5025a0afc2238aed176a000401e8019178e0b740068bcb0fce2e1401c828504d2064c0c484fb09fa07a201ec443003f00047ab894a80230a5401a400d8002026c7da84470002110c00c809b176a2cac2248b5f00120ab45799091089a4402003c45108f50006003916b0001001e003800100de005c0924007836600f2000c001036601e2000c04908920124220807b002201e4040869d0cc21a5433880490786001c02b8001019200340c0809d00a2007c36f407b803201e40038057019202e203cc0d3009300f402b8007002200042c1825d01021a6c34e85bd0bd202c403d8f93057e07d40d9808d1f5601e407a84e508f60ccc6888cf70092003406785310a5e103c0f5839102f204aa03cc0071f2601ec0588057002206bc2c181f509ca020434a81c50b060c7407a808d030210640778d35146a01e4463407b8022015c058807b000d02ee92690d5225901ee04086950ce219348a18fd50366006409680b900f6014205cc24f01021a4c74b869b0b7a1a543388ef1003645145c18b0b13fe2dd2058c10b000d01ee7988b0f170d001e003801100ae000403d80b101fe06cc63b86f703324052058c4490886006407f80810d3616f4058808901363b5c0d9824f2292067c13c40b1888603fc04082ad039e00640a081b3049e02e48a480b115c902e60e7801901fe020434e86610d3616f434a86710c6e160c028809d15d61e1c7dc818481631a4c74b86950ce245247ca8ae280f7004407f80810d263a5c34a8671029e0ab40d9824f00f5015e21f8057000a00442c180190162111c22280b9017a0d1c4f8809b0176289a05ec0570022001422382b112a22534475891f01770d2c1a686950c3e03ea05cc313142d02c600c8057000a0044000858301021a5433881b3013a02c41a3809b21ee294a058c01901021a54338864d055a02c457b8bc917163fc474e40b18562111c4a690f7128d027604086950ce22cb45988b271b2a42dc11b81f51f262ada03cc2b10a55015e2238563000a015c21f8019088a01e404e809b056210a204ec057000a111c21f8019088a01e42b1809d056240944038005088e015c21f8019088a01e42b1809d204a0ac42c1819909e641f414a81b310050276002844700ae10fc00c844500f2158c2c18347033213cc83e8295009606cc68e88cc80f33c9c34a86710b06246403c82b1068e02ec50340799e4e1a54338891b0176240202bc0ff088e3c9c008824f036607da008c09d00210006000916b00ae4214037c0bf0baa034a000c057000e01e4069824f006201bc473800113aa15fc16880e308820d0a000c07901a6020434d85bd0062001c03b8057000233844b189cf0562038c45a4079800e01dc02b8001017e01e44b5872d08020ac42c5869b0d3a266c15685bd0cc202c4246407980ae02fc4d540578002015c22980790632001c03b840b073221cc4d9405780f20c6479386931d2e001c03b80570b2e30ec84684cb134a00c406940798ac6000400c845100f2001c308807680f300642288c1709de102c03c4057800210047758057093e0c64091405780ae06bc0e2800108023bac34e86610d3616f42b1800700ee02e4393809b132a047415681848173158c00084011dd61a4c74b800700ee115434d85bd21aa423486987a5220e1c7422b839b05be08540b94057835e00042008eeb0d3616f415880570e2e256400c8365000e026c86a807680af1004775869d0cc21a5432686370285000605e80b9000200146b181288003000406080bd0b7d000603b80b91bae))) (q (q (ReplayFast.packedGroup 6 0xcb4697403d8002007402680f50016105c002804b009e33fc01e805917ba00a478c8d01065a340a027c001003a013407a800b082e00140258fef17ba3f2c02c896322ba1d644ae404d800200740058447082d01265ee83351a0100f68d3801d8002002c1e9801c8077415c000401d803a3c6c25c401d800205140358473003a46e4191401d816a112405084731d1e0e2401791fd003a189c19340399cd20cc462c402f81e2365c19d802e80630e644c8402b9f96000200fd15d19aa385419d8e18801b0034444889c801b116400640199142114444a401190961144422400d88a22202004c04f0001000e18f845900cd000602680110002111403780030192002400691df09de00c41588056801b01bc06480310562016a004c011019201240a787c1074204f47348147063e042c27c803b022e0232000c02b0002000c09c40018022013400480030562007c00680c5023a018c296805b00a207f400080390486032c0b191df0a2a0b0c01e82a7041a04b400c81c519a21814813403980c6003402d800300a207f4000804d0012007c2b7852d0416017c01e81c505663f3a006c01100c6000c1588051018e01d407e800d20e600e2032c3111d7d018e02680c90061010e1f8886b0cbd00c61a382b10006030a010cebf1c360c7c1a04011809a0044004c6c300063f5415f80090b0200c4021802121223d6c38980d080871d5400440318062002636180c9057e3e4c0fc8dd7038e04dc00681f51faa04b4021804900f23c8400440438d86032415f8f9303f2375c0e38137011a01d401d4021809a3e4c0ff820303f6000c7ea8f150b0204e407a81cd093a02cc18d818d01be010c20c8d31004201e404a405b80060134064806500af01440628039073202fa01ec1fd0362380c1c382a700e6015c01e80190106004c6d4403d83fa06c47018387007a08fa02bc1fd0546095c1538e03011e01f48fe80bb1d6d01360018122805f366c74084231ce900260718081019a09a2001d16b005e00ac001800901aa0134224815f0056047c0068141069601e40a185451f75013606a8003005e00248b5800d0056047c07282ad013a41cc05b40098892111c001802f22d6002425d8137011a00ee1d0813d1d050056228814a800f0d2c060800720a900260a78009088e00bc1d0813d052a010c20f8e348013111c0178fd502b605640ab86d9002a470412190e900c60e8409e8043083e31546dc8cb91a5a016402d40038076112406a80090006424201dc0d5000640fc1488057005e0354001803b088e00ac8b5800d00e2024c05085c9041201fc0a78617009901fe28f8fd880e3015c0388087041d01c606a800300ae01c48b580bd005e00ec223807f074e464c099813d01d238ba043c02f01aa45ac05e84470056003423b80b9055a0d2c07d8e5101fd01c604881f905a608241f682250aae16c202bc0d5088e00bc8b5800d0056015c05181f920b202f40434057839600bc06a80030076111c015916b001a015c04980bd00e212742be8087049e41b409a8f750961021e14882ad01a603fc1a580fb072e0e84717407183960354001802b029e077c81f829102aa1fa415680b080af072c01780d5000600ec223916b001a00ac02b814f03be40fc026c29102aa01343f480ee80af111c02b824f203a452c28f405784920a440aa81dd074204f47888086809b0a446f2814f02a2126c3f48c6300ad00ee038808b012e3f048218248800700bc06e8003061e1134223802b22d60034224811f0696050c0a08f430ca204fc318866a80071124162809f0006002485380991dea00ec026818681bb00bc8b580f908920b1404f80030012429c04c80dd1dea200402690e881f345ac08184470056003401780b902360d2c049838906fe03e40a790e91e2204f46288e4f0662398208dd16b001a02e41a58103088e00bc08d807f074e04f472783110892050208dc0b922d6040c223802f0532046a08fc2ad01a5046e1d0835a81f3113407c84f1055a03ea07cc49b18d2009a026c2c302fa1f240ff82a6809303e42228009212203e42228009090e11841b8804d009103e608b8447000a04dc046844500ea00ac69c800d01f248ac73d834b02b9037600485aa809b0b0487385de800b111c2228005027212440054005800a111c22281390d86045408688490046284408d8fe311fe074402682b305e603742ee81208237111422381050271040e1c280bc819b0334279808081e3317c60d8c0081d338dc2118d9281cb0d1c1588447018502fe1f9868480f705140724079824a01e4227807a817b10841aa40198276006205dc34f003102561de801880eb10fc00c404981ae476201ec5f313d900ee8d284a8805700f40a7802b00920222015c06f01ae0d1c01e814f007613bc074802b001a0e5c03a810307e6422405a407580ea18dc05d407580de035c1a3857d1eb604a433f8dda809301bc2238095024500ee037803d029e00ec0448447012a012201dc06f007a053c2be80e90056035c1a3811f072e02f400182c52122403404c844d1dea046c03a864d007502f603780d7068e03a41cb803d029e1274015800d025214cc33f861f0c6e02f400c8361061e12c205ec0e9088202ee08190ed017900f6074803d00de02ec00480d7068e00ac00684f1093603c405f89230c8a006421f808881e3) (ReplayFast.packedGroup 6 0x43c07b403b8116008422380f5000246b46118095016d00660458021088e004c08a8fe30032043c6f2401980ba185c78d878d040d004e0458021088e03d4009808b0042111c07a800319fa000404a80b701460ca46808cc90092402c71c80af0912341c1ef80188007022c010844701ea0004001801317ba017c000808b0042111c00180f51992004c68080491c72122424a8d0720160f7c00c80ae8007284408a82b5013a000c1fb807c80730e5c50b403180620e8471c40238046105c0588e39014a021c71c8d2f00720c9c18483070076001201cc033007200fc72b40239a5e008c01091ca804738e40528086803b007411e80428007000c10e40018046000203dc07b000102160428000816f000c0d240b19d720002056c00305ed02960018a548147000c5ad409f91f6000204ec00317ed026600180a4812f141c00040958006457a049c8f50001024636a80008117165400040878b1e0002041c58d000102062bd800080ff000c05b407d8006073a03cc003156101ce00189f280e3000c559406f800606a2033c0031099018e001885880b7000c42a40518006215a026c00310b9011e0018a008087000c4ab40378006281201ac00315e100a6001883a804f000c57340218826000200ec003055a45ba00cc003004d005600181ec8023000c34181ce80171b8400040078006262a002c28f0007032401482b1000a000c026880700b2007442480f5213e2faa002c0570007000401a8003051a05aa001c01100060074002852d01aa01c40058333002a26344d289a3000e26aa00ac00b0022001403880d50032000c00e847b00422c0457f80151609002e000800b006a01c4296858d0455008600280370006007423d8397004100660008003003a001423d8035051a29a41cb896f004200da008c011003a000c02889008023000c00e8029003200448dd40198002000c00e8035051a29640144011800200d41468071003205ac00e807101ea000c0148f2b16aa3e1c008401980060074002847b00520ac448b849b003100de001801d019e000401a801d0006217c146883f006e04140b580d510ea248c43b4021800a14b41d08100800b000c00e802110be0e5400080050016007422380f5091e34ba010c001000a002c001801d088e427c07a848f05ae34bc1ca898c802300040058035051a163425d91e5020d000e000852d006a0a34014801d0006001407680eb006e01c40da8011029a1fe4490839703cd006627886448023000c01480eb01c203540088019061e008200cc001006a0a3441e807110ca15cc014824d0762002c1f48fc5093605ac4334011800203541d88071006a00a400180eb006e001407680e1051a002c1f482dd00220934010830f1e5e18ec31a86370b7a192c305865b02d600642b98923008e061444b4021806a46d425c84b1039a156c25091a51e3a3b3c17491f88023000401a8029000603ac002852d051a211c1888001005203ac01a8005051a2114005858d07d23cbc7708637186e0042001c0010a5a00a400583e905620084001805b01aa0ec42238edf0c7618d431f866f0c12019c0388063072e0e8402140638002192c2968035051a05ac031806e80e30414000406f800200d4146816b00522a545d590270696071485484b306da4202031c001006a0a3403190f7152d019e000800b07d23b7c31f86090c6a0ec401a828d00ce29ac08280631639019e296847107420e64021405b803a03d4020d09f05ad000e020800300b622ac000802901aa3ee41d881050c6a18fc03389928007000400583e90006111c06a83b11dbe041431a863f1382019e3048062800700040058035051a22cc082802300ea124424184c7116a22f4457909f0f82000a02dc0410a5a0074238839700b6035407a83a11a5d016e0148fb9076218ec31a863f0c6218248138063038a12e43aa8f6f061e0d844e54041800200d41468029114e111c8b580d5020a25d44b689791f721ec44bb40218002016c010803500160a341f4801d22d603541d88edf0c7618d431f86370b7a192c304865b00ce010400cc00100160fa44328895113e1b7c1a590a90031019e000803500520ac4146800b07d20b7403186c1108a061441e40638052409c6ee85b680b7000401a8029006e0ac4146801d01ea0414237892119e9008600080290562002c1f484470ffa1fe41888395020a008440140439b3a00cc697403580021b0c015804d003a00d47f1810d000a045402187e8806b016c01a804d003a03d4015802900262f7402f8d01063e42ea021c02b009a0464021405fa2ba335467f833b1a0500d60008035003a013407a802b0052002c20b800500262f7402c80ac80b70004026801d01ea00ac014801317ba0164361822701b63792009cfef1e3201843098cff1a06024c009832d0656340201ac04d005600a485d803500af005c03b4035809a007408680f5005600d4014852d056222f409784f91a15014615880288087054c0f1403d949a335a00dc56b0ada006a014c001003a002c0258417000a013407a80291fde0b5c000801d001600f41468417000a008c021804a8053000401e828d003a002c20b80050046012c014804392ba256c4b58955008601d2014c0010016007402680f5082e001468d800100960164005801d009a03d420b800517d600a478c8d21009f)) (q (ReplayFast.packedGroup 5 0x3c02a4013801a039c009809b088e0262009c0090ada003400987a5088e2122009c3f10d561abc31b85bd00ca25645098ee900e50036011801f002600340008019004a093c021802100363f947a6809b0a5602341598e73127200ac19a8c608047002400f8013001a0004003801914a600dc11b8117013602342788d391c2603d40568447004600e4044401f8366006200ec3e9010d004e004801f0032007401d8013001a011c511807700b2101c013812b0bd2186c1738233213e3692013c00d008e062c0ca88d1088e022200fc00900260034511800114ba003c527856b003e167435586371f6e28c200ec00900323fcc009801d00861d548d98d0e803b00947f280188027009400c82b31fca002415980130032093c1518ff3001a011c01e8043001e1d540ff91b302260b8c6724013803200947f280431e361d52006c00d088e002407a80410039003600482ad00260032010c24f00d100361d080228013002401380b30031002603d80090d46002478d805d041d002605a8021006200247a68cd51d1e4574354832904ae00bc050844923f9002601080b5001201ac23983d700022a84615800d127600fc0249048804301ac053400988920024010806e804f15541e780868027004c03c8395004d00ce0ca80531eed00ae0198035120e348200fc4ff09de011415684f900ae13fc27c84bb09de007c015806300a2017c29d402b803e12ec48380250032016400f84bb0d52317c2cc8c3d00563d3200fc01f00fa13e400b804700c603ac02c8127063e01fa01acfef00663c640278d1a803f13e425d84ef003e018c620807f063e13e427f801f001201fc010806300a2016c04b8352803f01fc18f84bb09de016400f8c41189e3c643518540803f002400c84ff09f2007c01a405f86fa0c14195830909cd0006000801880070214001405584e6000a024c0d90005010e1558002807f394c001403d84ee000a01dc271000500c60418002805709ac001402581020062002c00304ba0012007c00f089202c420b8447001f02c4248806e8017002c03940018122003c1e98001082d003e00080d70742003c000841708e6027c01580550645003e000841701ae097402e80f31e3202d403080330c261124047800f23fa042401e802511c100ae28e83890125007e0408f3b1ede485c0364019800a000a005c397008d000e00584c70005004e1cc839300e1000e0158003002e0e8471c8013036a3792009c013003200c41cc83c51639006603b8b2303a229ba009c393072a02ac03b40038056000c0008013120e0ca4051801f185d004e0458021088e004c08a8fe30006006401d80a91c2e) (ReplayFast.packedGroup 3 0x5c001804b055a0014000800300c60134014824f00d20144003805b00fe002403e83eb005a019a003c07f00ea41cc03340038012000c00680eb0029000e00c909f000e0acc005800f0005002e00382b3001a0384809893a800f0014004800d00020044044800714ba288c2018a3107c604443e840078012000400880890016289c01b8007080608dc01c8032801700440098089001604c403f8033046e2572005c009072e002c5048a07032a1f8a009c01901020072008c009001a004c0088a1901ce111c463401380120034000844714210046004800d01c2004c4f08011213e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24164 : (runProg 6 (evenMask 217) (s24164,get4 s24164 0) p24164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h86 h90 h93 h100 h102 h107 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u118 := (R u126 (R u114 (R u86 Z2816 86) 114) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s24164 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4744 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1105 86),(R Z5349 u90 90),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2254,(R (R Z6777 u52 52) u116 116),Z2254,Z2254⟩,⟨Z3546,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4869 u76 76) u107 107),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1388,Z5472,Z1388,Z1388⟩,⟨(R (R Z2480 u46 46) u64 64),Z6934,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3828,(R (R Z7846 u52 52) u116 116),Z3828,Z3828⟩⟩,⟨⟨Z503,(R Z5002 u102 102),Z503,Z503⟩,⟨(R u65 Z1694 65),(R Z5713 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2850,(R Z7130 u28 28),Z2850,Z2850⟩,Z4091⟩,⟨⟨(R u71 Z749 71),(R (R Z5118 u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2013 71),(R Z5810 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3059 121),Z7302,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4455⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4767 u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),(R Z5378 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,Z6814,Z2295,Z2295⟩,⟨Z3644,(R Z7743 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z331 71),(R Z4897 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1490 93),Z5503,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6996 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3866⟩,⟨⟨Z561,(R Z5021 u107 107),Z561,Z561⟩,⟨Z1791,(R Z5737 u102 102),Z1791,Z1791⟩,⟨Z2872,(R (R Z7156 u52 52) u116 116),Z2872,Z2872⟩,(R Z4161 u84 84)⟩,⟨⟨Z800,(R Z5150 u84 84),Z800,Z800⟩,⟨(R (R Z2077 u100 100) u102 102),Z5833,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z3254,Z7439,Z3254,Z3254⟩,Z4563⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4804 u76 76) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1212 86),(R Z5396 u90 90),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6858,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3716,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z365 71),(R Z4939 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1581 93),Z5613,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2634 u52 52),Z7035,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z3989 u76 76)⟩,⟨⟨Z652,Z5041,Z652,Z652⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5760 u107 107),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7198,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,(R Z4288 u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5173 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2131 u107 107),Z5864,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3339,(R Z7491 u28 28),Z3339,Z3339⟩,Z4631⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z4850 u76 76) u102 102) u107 107),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1362 u28 28),Z5433,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2437,(R (R Z6883 u52 52) u116 116),Z2437,Z2437⟩,⟨Z3762,Z7818,Z3762,Z3762⟩⟩,⟨⟨Z440,Z4959,Z440,Z440⟩,⟨(R u30 Z1609 30),Z5631,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2745 u61 61),Z7077,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4038 u76 76)⟩,⟨⟨(R Z699 u94 94),(R (R Z5081 u84 84) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5785,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3018,(R (R Z7270 u52 52) u116 116),Z3018,Z3018⟩,Z4343⟩,⟨⟨(R Z967 u84 84),(R Z5317 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2210,Z6741,Z2210,Z2210⟩,⟨Z3428,(R Z7593 u28 28),Z3428,Z3428⟩,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4749 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R (R Z5364 u90 90) u102 102) u107 107),(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R (R u86 Z1124 86) u94 94) u118 118)⟩,⟨Z2258,Z6786,Z2258,Z2258⟩,⟨Z3570,(R Z7692 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4875 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1392,(R Z5479 u107 107),Z1392,Z1392⟩,⟨Z2485,Z6941,Z2485,Z2485⟩,⟨Z3833,(R (R Z7852 u52 52) u116 116),Z3833,Z3833⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5008 u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1701 65),(R (R Z5720 u102 102) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2855,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2855,Z2855⟩,Z4111⟩,⟨⟨Z765,(R Z5125 u84 84),Z765,Z765⟩,⟨(R u71 Z2021 71),(R Z5814 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7326,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4467⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4789 u76 76) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1169 71),(R (R Z5382 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6829 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3663,(R Z7750 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z336 7),(R Z4908 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5507,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z7003,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3881⟩,⟨⟨(R Z571 u28 28),(R Z5027 u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5747 u102 102),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2876,(R (R Z7161 u52 52) u116 116),Z2876,Z2876⟩,(R Z4175 u84 84)⟩,⟨⟨(R Z807 u76 76),(R Z5155 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z2081 u100 100),Z5837,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7450 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,Z4587⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4811 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1233 u84 84),(R Z5401 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6864,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3724,Z7799,Z3724,Z3724⟩⟩,⟨⟨(R u71 Z369 71),(R Z4944 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1588,(R Z5617 u107 107),Z1588,Z1588⟩,⟨(R Z2660 u116 116),(R Z7043 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z3999 u76 76)⟩,⟨⟨(R u30 Z658 30),Z5051,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1871,Z5766,Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z7220,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4299 u90 90)⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R Z5177 u84 84),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5870,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3357,(R Z7512 u28 28),Z3357,Z3357⟩,Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4856 u76 76) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1366 u28 28),(R Z5454 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2450 u107 107),Z6896,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3786,(R (R Z7825 u52 52) u116 116),Z3786,Z3786⟩⟩,⟨⟨Z454,Z4964,Z454,Z454⟩,⟨Z1638,Z5636,Z1638,Z1638⟩,⟨(R (R Z2767 u118 118) u125 125),Z7084,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4049 u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z5086 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5791 u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R (R Z7276 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4359⟩,⟨⟨Z973,(R Z5322 u90 90),Z973,Z973⟩,⟨Z2242,Z6745,Z2242,Z2242⟩,⟨Z3437,Z7607,Z3437,Z3437⟩,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),(R (R Z5369 u90 90) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2262 36),(R (R Z6791 u52 52) u116 116),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3579,(R (R Z7725 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z321 71),(R Z4881 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5486,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u110 Z2493 110),Z6973,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3854⟩,⟨⟨Z547,(R Z5012 u107 107),Z547,Z547⟩,⟨(R u36 Z1723 36),(R Z5725 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2860,Z7144,Z2860,Z2860⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨Z774,(R (R Z5141 u84 84) u102 102),Z774,Z774⟩,⟨Z2038,Z5819,Z2038,Z2038⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7347,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4794 u76 76) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),(R (R Z5387 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u110 Z2325 110),(R Z6841 u28 28),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3675,(R Z7755 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z340 7),(R Z4913 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5601 u102 102),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),Z7022,(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122)⟩,Z3885⟩,⟨⟨Z621,Z5032,Z621,Z621⟩,⟨(R u36 Z1822 36),(R Z5751 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7167,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4262 u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z5160 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2089 57),Z5846,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3263 u125 125),Z7469,(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4829 u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5410 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2404,Z6869,Z2404,Z2404⟩,⟨Z3738,(R (R Z7806 u52 52) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z418 65),(R Z4949 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1592 93),(R Z5622 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2664 u116 116),Z7061,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u30 Z669 30),Z5055,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1919 u102 102),Z5772,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7243,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4308 u90 90)⟩,⟨⟨Z926,(R Z5187 u84 84),Z926,Z926⟩,⟨Z2164,Z6731,Z2164,Z2164⟩,⟨Z3382,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3382,Z3382⟩,Z4655⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4860 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1372,(R Z5462 u102 102),Z1372,Z1372⟩,⟨Z2454,(R (R Z6915 u52 52) u116 116),Z2454,Z2454⟩,⟨Z3803,(R (R Z7830 u52 52) u116 116),Z3803,Z3803⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4982 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5647,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2826,Z7102,Z2826,Z2826⟩,(R Z4059 u90 90)⟩,⟨⟨(R u71 Z733 71),(R (R Z5093 u84 84) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1987 7),(R Z5795 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),Z7284,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4434 u107 107)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5326 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2246,Z6751,Z2246,Z2246⟩,⟨Z3469,(R (R Z7616 u52 52) u116 116),Z3469,Z3469⟩,(R (R Z4733 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4761 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),(R (R Z5373 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6808 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3613,(R Z7736 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z326 71),(R Z4886 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5491,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2507,Z6981,Z2507,Z2507⟩,Z3861⟩,⟨⟨Z553,Z5017,Z553,Z553⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5730 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2865,Z7148,Z2865,Z2865⟩,(R Z4130 u84 84)⟩,⟨⟨Z780,(R (R Z5146 u84 84) u102 102),Z780,Z780⟩,⟨(R u36 Z2047 36),Z5829,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3231,Z7388,Z3231,Z3231⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4798 u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,(R Z5392 u90 90),Z1201,Z1201⟩,⟨Z2336,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2336,Z2336⟩,⟨Z3710,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z361 71),(R Z4918 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1572,(R Z5608 u107 107),Z1572,Z1572⟩,⟨(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),Z7027,(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122)⟩,(R (R Z3977 u76 76) u84 84)⟩,⟨⟨(R u93 Z637 93),Z5037,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u36 Z1829 36),(R Z5756 u107 107),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2914,(R (R Z7172 u52 52) u116 116),Z2914,Z2914⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z5167 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2117 121),Z5850,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z7479,Z3326,Z3326⟩,(R Z4611 u107 107)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4835 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u30 Z1305 30),(R Z5414 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2413,(R (R Z6876 u52 52) u116 116),Z2413,Z2413⟩,⟨Z3758,Z7812,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z427 65),(R Z4955 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1598,Z5627,Z1598,Z1598⟩,⟨(R (R Z2740 u54 54) u61 61),Z7071,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4022 u76 76)⟩,⟨⟨(R u110 Z685 110),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1925,Z5781,Z1925,Z1925⟩,⟨(R u121 Z2961 121),(R Z7254 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4334 u107 107)⟩,⟨⟨Z954,(R Z5191 u84 84),Z954,Z954⟩,⟨(R u110 Z2180 110),Z6735,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3388,Z7584,Z3388,Z3388⟩,Z4667⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4865 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1376,Z5466,Z1376,Z1376⟩,⟨(R (R Z2475 u46 46) u64 64),Z6926,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3823,(R (R Z7840 u52 52) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R Z491 u90 90),Z4987,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1672 1),Z5652,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2830,Z7124,Z2830,Z2830⟩,Z4071⟩,⟨⟨(R u71 Z742 71),(R Z5098 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1997 7),(R Z5800 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z7295,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4439⟩,⟨⟨(R u93 (R u86 Z1051 86) 93),(R Z5344 u90 90),(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨(R u36 Z2250 36),Z6760,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3505,Z7627,Z3505,Z3505⟩,(R (R Z4740 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4746 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1108 86),(R Z5350 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2255,Z6780,Z2255,Z2255⟩,⟨Z3547,(R (R Z7665 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4871 u76 76) u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1389,(R Z5473 u107 107),Z1389,Z1389⟩,⟨(R u110 Z2481 110),Z6938,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3829,(R (R Z7848 u52 52) u116 116),Z3829,Z3829⟩⟩,⟨⟨Z514,(R Z5004 u102 102),Z514,Z514⟩,⟨(R u65 Z1695 65),(R Z5714 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2852,(R Z7132 u28 28),Z2852,Z2852⟩,Z4095⟩,⟨⟨(R u71 Z751 71),(R Z5119 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2016 71),(R Z5811 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z7303,Z3071,Z3071⟩,Z4459⟩⟩,⟨⟨⟨Z35,(R (R Z4784 u76 76) u90 90),Z35,Z35⟩,⟨(R u71 Z1163 71),(R Z5379 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,Z6815,Z2310,Z2310⟩,⟨Z3653,(R Z7744 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z332 71),(R Z4899 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5504,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6997 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3868⟩,⟨⟨Z564,(R Z5022 u107 107),Z564,Z564⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5744 u102 102),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2873,Z7158,Z2873,Z2873⟩,(R Z4162 u84 84)⟩,⟨⟨Z804,(R Z5152 u84 84),Z804,Z804⟩,⟨(R (R Z2078 u100 100) u102 102),Z5834,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3255,Z7440,Z3255,Z3255⟩,Z4564⟩⟩,⟨⟨⟨Z88,(R Z4805 u76 76),Z88,Z88⟩,⟨(R u86 Z1222 86),(R Z5398 u90 90),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6859,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3718,(R (R Z7780 u52 52) u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4941 u90 90) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1582 93),Z5614,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2635 u52 52),Z7038,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z3990 u76 76)⟩,⟨⟨Z653,Z5048,Z653,Z653⟩,⟨(R (R u36 Z1842 36) u52 52),Z5761,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z7200 u52 52) u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,(R Z4295 u90 90)⟩,⟨⟨Z859,(R Z5174 u84 84),Z859,Z859⟩,⟨Z2136,Z5866,Z2136,Z2136⟩,⟨Z3341,Z7496,Z3341,Z3341⟩,Z4635⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4852 u76 76) u102 102),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1363 u28 28),Z5435,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2443,Z6893,Z2443,Z2443⟩,⟨Z3763,(R (R Z7821 u52 52) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z443,Z4961,Z443,Z443⟩,⟨Z1614,Z5633,Z1614,Z1614⟩,⟨Z2757,Z7078,Z2757,Z2757⟩,(R Z4042 u76 76)⟩,⟨⟨Z705,(R (R Z5083 u84 84) u90 90),Z705,Z705⟩,⟨(R Z1946 u46 46),Z5786,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3019 57),Z7273,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4351⟩,⟨⟨(R Z968 u84 84),(R (R Z5318 u90 90) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2212,Z6742,Z2212,Z2212⟩,⟨Z3430,(R Z7594 u28 28),Z3430,Z3430⟩,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4750 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R Z5365 u90 90) u102 102),(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R (R u86 Z1126 86) u94 94) u118 118)⟩,⟨(R u36 Z2259 36),Z6787,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3572,(R Z7693 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z318 71),(R Z4876 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1393,Z5483,Z1393,Z1393⟩,⟨Z2487,Z6942,Z2487,Z2487⟩,Z3835⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5009 u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1703 65),(R (R Z5721 u102 102) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2856,(R Z7136 u28 28),Z2856,Z2856⟩,Z4115⟩,⟨⟨Z770,(R Z5126 u84 84),Z770,Z770⟩,⟨(R u71 Z2022 71),(R Z5815 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7337,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4523 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),(R (R Z5383 u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6835,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3671,(R Z7751 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4910 u84 84) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5598 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2550 121),(R (R Z7014 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3882⟩,⟨⟨(R Z572 u28 28),(R Z5028 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1817 u107 107),(R Z5748 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2877,Z7162,Z2877,Z2877⟩,(R Z4180 u84 84)⟩,⟨⟨Z808,(R Z5156 u84 84),Z808,Z808⟩,⟨(R (R Z2082 u100 100) u102 102),Z5843,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R (R Z7451 u28 28) u52 52) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4812 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,(R Z5402 u90 90),Z1235,Z1235⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6865,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨Z3733,Z7800,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z370 71),(R Z4945 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1589,(R Z5618 u107 107),Z1589,Z1589⟩,⟨(R Z2661 u116 116),Z7049,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨Z663,Z5052,Z663,Z663⟩,⟨Z1879,Z5769,Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z7224,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4300 u90 90)⟩,⟨⟨(R u114 (R u86 Z897 86) 114),(R Z5183 u84 84),(R u114 (R u86 Z897 86) 114),(R u114 (R u86 Z897 86) 114)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5871,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,Z7518,Z3372,Z3372⟩,Z4645⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4857 u76 76) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1368,(R Z5457 u102 102),Z1368,Z1368⟩,⟨Z2451,Z6897,Z2451,Z2451⟩,⟨Z3787,Z7826,Z3787,Z3787⟩⟩,⟨⟨Z456,Z4965,Z456,Z456⟩,⟨Z1649,Z5637,Z1649,Z1649⟩,⟨(R (R Z2769 u118 118) u125 125),Z7091,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4051 u84 84)⟩,⟨⟨(R u7 Z722 7),(R (R Z5087 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1977,(R Z5792 u107 107),Z1977,Z1977⟩,⟨(R u57 Z3029 57),Z7279,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4365⟩,⟨⟨Z976,(R Z5323 u90 90),Z976,Z976⟩,⟨Z2243,(R (R Z6746 u52 52) u116 116),Z2243,Z2243⟩,⟨Z3439,Z7608,Z3439,Z3439⟩,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4758 u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),(R (R Z5370 u90 90) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2280,(R Z6796 u28 28),Z2280,Z2280⟩,⟨Z3606,(R (R Z7732 u52 52) u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z322 71),(R Z4882 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5487,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u110 Z2495 110),Z6976,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3858⟩,⟨⟨Z548,Z5013,Z548,Z548⟩,⟨Z1730,(R Z5727 u102 102),Z1730,Z1730⟩,⟨Z2862,Z7145,Z2862,Z2862⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z776,(R (R Z5143 u84 84) u102 102),Z776,Z776⟩,⟨(R u36 Z2041 36),Z5820,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7357 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R Z4543 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4795 u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,(R (R Z5388 u90 90) u107 107),Z1182,Z1182⟩,⟨(R u110 Z2326 110),(R Z6843 u28 28),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3677,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z341 7),(R Z4914 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1553,(R Z5605 u102 102),Z1553,Z1553⟩,⟨(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),Z7024,(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u93 Z628 93),Z5033,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u36 Z1823 36),(R Z5752 u102 102),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7168 u52 52) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u1 Z827 1),(R (R Z5161 u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2091 57),Z5847,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,Z7471,Z3321,Z3321⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4830 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5411 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2407,(R (R Z6872 u52 52) u116 116),Z2407,Z2407⟩,⟨Z3739,Z7808,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z421 65),(R Z4950 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1594 93),(R Z5623 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2719,Z7063,Z2719,Z2719⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨(R Z674 u46 46),Z5056,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1920 u102 102),Z5773,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2955 121),Z7244,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4311 u90 90)⟩,⟨⟨Z930,(R Z5188 u84 84),Z930,Z930⟩,⟨(R u110 Z2173 110),Z6732,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3384,(R (R Z7564 u52 52) u116 116),Z3384,Z3384⟩,Z4659⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4861 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1373,(R Z5463 u102 102),Z1373,Z1373⟩,⟨Z2461,Z6920,Z2461,Z2461⟩,⟨Z3805,(R (R Z7832 u52 52) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R Z488 u76 76),Z4983,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5648,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2827,Z7103,Z2827,Z2827⟩,(R Z4060 u90 90)⟩,⟨⟨(R u71 Z736 71),(R Z5094 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1990 7),(R Z5797 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),(R (R Z7285 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4435 u107 107)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5341 u90 90) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u36 Z2247 36),Z6753,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3470,(R (R Z7621 u52 52) u116 116),Z3470,Z3470⟩,(R (R Z4735 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4763 u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),(R Z5374 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6810,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3618,(R Z7737 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z327 71),(R Z4887 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1484 93),Z5492,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2518 57),Z6986,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3862⟩,⟨⟨Z555,Z5018,Z555,Z555⟩,⟨Z1765,(R Z5731 u102 102),Z1765,Z1765⟩,⟨Z2866,(R (R Z7150 u52 52) u116 116),Z2866,Z2866⟩,(R Z4138 u84 84)⟩,⟨⟨Z787,(R (R Z5147 u84 84) u102 102),Z787,Z787⟩,⟨Z2050,Z5830,Z2050,Z2050⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7390 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4559⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4800 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1203 u22 22),(R Z5393 u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2339,Z6853,Z2339,Z2339⟩,⟨Z3712,(R Z7763 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z362 71),(R Z4919 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1574 u29 29),Z5609,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2613,(R (R Z7029 u52 52) u116 116),Z2613,Z2613⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u93 Z641 93),Z5038,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u36 Z1831 36),(R Z5757 u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7189,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,(R Z4283 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5169 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2119 121),Z5851,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,(R (R Z7481 u52 52) u116 116),Z3333,Z3333⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨Z162,(R Z4836 u76 76),Z162,Z162⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5415 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2426,Z6878,Z2426,Z2426⟩,⟨Z3759,(R (R Z7813 u52 52) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z428 65),Z4956,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1604,Z5628,Z1604,Z1604⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7072 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4023 u76 76)⟩,⟨⟨(R u110 Z687 110),(R (R Z5078 u84 84) u90 90),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1928,Z5782,Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R Z7256 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4337⟩,⟨⟨Z958,(R Z5192 u84 84),Z958,Z958⟩,⟨Z2196,Z6737,Z2196,Z2196⟩,⟨Z3422,(R (R Z7586 u52 52) u116 116),Z3422,Z3422⟩,Z4671⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4866 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1378,Z5469,Z1378,Z1378⟩,⟨(R (R Z2477 u46 46) u64 64),Z6927,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3824,(R (R Z7842 u52 52) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4988,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1678 1),(R Z5709 u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2833,(R (R Z7126 u52 52) u116 116),Z2833,Z2833⟩,(R Z4079 u102 102)⟩,⟨⟨(R u71 Z745 71),(R Z5099 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2007 71),(R Z5807 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3048 121),Z7299,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4443⟩,⟨⟨(R u93 (R u86 Z1054 86) 93),(R Z5345 u90 90),(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨(R u36 Z2251 36),Z6761,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3512,(R (R Z7630 u52 52) u116 116),Z3512,Z3512⟩,(R Z4741 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4747 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z1114 86),(R Z5351 u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u36 Z2256 36),Z6782,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3563,(R (R Z7671 u52 52) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4872 u76 76) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1390,(R Z5474 u107 107),Z1390,Z1390⟩,⟨(R u110 Z2482 110),Z6939,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3830,(R (R Z7849 u52 52) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z515,(R Z5005 u102 102),Z515,Z515⟩,⟨(R u65 Z1698 65),(R Z5716 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2853,(R Z7133 u28 28),Z2853,Z2853⟩,Z4103⟩,⟨⟨Z758,(R Z5120 u84 84),Z758,Z758⟩,⟨(R u71 Z2018 71),(R Z5812 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7305 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4463⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4786 u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1165 71),(R Z5380 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2313,(R (R Z6816 u52 52) u116 116),Z2313,Z2313⟩,⟨Z3656,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4905 u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5505,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 Z2544 121),(R Z6998 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3875⟩,⟨⟨(R Z569 u28 28),(R Z5024 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1814 u100 100),(R Z5745 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2874,Z7159,Z2874,Z2874⟩,(R Z4170 u84 84)⟩,⟨⟨(R Z805 u76 76),(R Z5153 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5835,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3256,(R (R Z7442 u52 52) u116 116),Z3256,Z3256⟩,Z4571⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4806 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 Z1223 86),(R Z5399 u90 90),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6860,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3719,(R (R Z7792 u52 52) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u71 Z367 71),(R Z4942 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1583 93),Z5615,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2652,Z7040,Z2652,Z2652⟩,(R Z3997 u76 76)⟩,⟨⟨Z654,Z5049,Z654,Z654⟩,⟨(R (R u36 Z1843 36) u52 52),Z5763,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u57 Z2939 57),Z7211,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4297 u90 90)⟩,⟨⟨Z864,(R Z5175 u84 84),Z864,Z864⟩,⟨Z2145,Z5868,Z2145,Z2145⟩,⟨Z3351,Z7497,Z3351,Z3351⟩,Z4639⟩⟩,⟨⟨⟨Z194,(R (R Z4854 u76 76) u102 102),Z194,Z194⟩,⟨(R Z1364 u28 28),Z5439,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2448 u107 107),Z6894,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3764,Z7823,Z3764,Z3764⟩⟩,⟨⟨Z452,Z4962,Z452,Z452⟩,⟨(R u30 Z1620 30),Z5634,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2761,(R (R Z7080 u52 52) u116 116),Z2761,Z2761⟩,(R Z4043 u76 76)⟩,⟨⟨(R u7 Z710 7),(R (R Z5084 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5787,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z7274,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4353⟩,⟨⟨Z969,(R Z5319 u90 90),Z969,Z969⟩,⟨Z2213,Z6743,Z2213,Z2213⟩,⟨Z3433,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3433,Z3433⟩,Z4711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R Z5366 u90 90) u102 102),(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R u36 Z2260 36),Z6789,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3574,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z319 71),(R Z4878 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1427,Z5484,Z1427,Z1427⟩,⟨Z2489,(R (R Z6944 u52 52) u116 116),Z2489,Z2489⟩,Z3837⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5010 u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1704 65),(R (R Z5723 u102 102) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2857,Z7139,Z2857,Z2857⟩,Z4116⟩,⟨⟨Z771,(R (R Z5138 u84 84) u102 102),Z771,Z771⟩,⟨(R u71 Z2023 71),(R Z5816 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3107,Z7338,Z3107,Z3107⟩,(R Z4534 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4791 u76 76) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1172 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6837 u52 52) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3672,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z338 7),(R Z4911 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5599 u102 102) u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2551 121),Z7019,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3883⟩,⟨⟨Z599,Z5029,Z599,Z599⟩,⟨(R u36 Z1819 36),(R Z5749 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2878,Z7163,Z2878,Z2878⟩,(R Z4185 u84 84)⟩,⟨⟨(R Z809 u76 76),(R (R Z5157 u84 84) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z2083,Z5844,Z2083,Z2083⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7459 u52 52) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4827 u76 76) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5408 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2401,Z6866,Z2401,Z2401⟩,⟨Z3735,(R (R Z7801 u52 52) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z389 1),(R Z4947 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1590 93),(R Z5620 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2662 u116 116),(R (R Z7051 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4007 u76 76) u102 102)⟩,⟨⟨(R u30 Z664 30),Z5053,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1897,Z5770,Z1897,Z1897⟩,⟨(R u57 Z2946 57),(R (R Z7225 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4303 u90 90)⟩,⟨⟨(R u114 (R u86 Z909 86) 114),(R Z5184 u84 84),(R u114 (R u86 Z909 86) 114),(R u114 (R u86 Z909 86) 114)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5872,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3373,(R (R Z7520 u52 52) u116 116),Z3373,Z3373⟩,Z4647⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4858 u76 76) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1369,(R Z5460 u102 102),Z1369,Z1369⟩,⟨(R Z2452 u107 107),(R (R Z6899 u52 52) u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3789,Z7827,Z3789,Z3789⟩⟩,⟨⟨Z459,(R Z4980 u102 102),Z459,Z459⟩,⟨(R Z1653 u94 94),Z5644,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7096,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4057 u90 90)⟩,⟨⟨(R u7 Z723 7),(R (R Z5091 u84 84) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1981 7),(R Z5793 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),(R (R Z7281 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4367⟩,⟨⟨Z982,(R Z5324 u90 90),Z982,Z982⟩,⟨(R u36 Z2244 36),Z6749,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3443,Z7613,Z3443,Z3443⟩,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1137 7),(R (R Z5371 u90 90) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6802,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3610,(R Z7733 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z324 71),(R Z4884 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5489,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2498,Z6977,Z2498,Z2498⟩,Z3859⟩,⟨⟨Z550,Z5014,Z550,Z550⟩,⟨(R u114 Z1746 114),(R Z5728 u102 102),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2863,Z7146,Z2863,Z2863⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z777,(R (R Z5144 u84 84) u102 102),Z777,Z777⟩,⟨(R u36 Z2042 36),Z5821,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7359 u28 28),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,(R Z4548 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4796 u76 76) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1189,(R (R Z5389 u90 90) u107 107),Z1189,Z1189⟩,⟨(R u110 Z2330 110),(R Z6844 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3707,(R Z7759 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z342 7),(R Z4916 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1560,(R Z5606 u102 102),Z1560,Z1560⟩,⟨(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R Z7025 u52 52) u116 116),(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R (R u114 Z2610 114) u116 116) u122 122)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u93 Z631 93),Z5034,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u36 Z1825 36),(R Z5753 u107 107),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7169,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R (R Z4271 u90 90) u102 102)⟩,⟨⟨(R u65 Z840 65),(R (R Z5162 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2093 57),Z5848,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,(R (R Z7472 u52 52) u116 116),Z3323,Z3323⟩,(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4831 u76 76),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5412 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2409,Z6874,Z2409,Z2409⟩,⟨Z3756,Z7809,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z422 65),(R Z4951 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1595 93),(R Z5624 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2732,Z7064,Z2732,Z2732⟩,(R Z4018 u76 76)⟩,⟨⟨Z680,(R (R Z5073 u84 84) u90 90),Z680,Z680⟩,⟨(R Z1921 u102 102),Z5779,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2956 121),(R Z7248 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4318⟩,⟨⟨Z938,(R Z5189 u84 84),Z938,Z938⟩,⟨(R u110 Z2175 110),Z6733,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3385,(R (R Z7566 u52 52) u116 116),Z3385,Z3385⟩,Z4663⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4863 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1374,(R Z5464 u107 107),Z1374,Z1374⟩,⟨Z2463,Z6924,Z2463,Z2463⟩,⟨Z3806,(R (R Z7835 u52 52) u116 116),Z3806,Z3806⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4984,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5650,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2828,(R (R Z7105 u52 52) u116 116),Z2828,Z2828⟩,Z4063⟩,⟨⟨(R u71 Z739 71),(R Z5095 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1992 7),(R Z5798 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),(R (R Z7288 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4436 u107 107)⟩,⟨⟨Z1023,(R Z5342 u90 90),Z1023,Z1023⟩,⟨Z2248,(R Z6754 u28 28),Z2248,Z2248⟩,⟨Z3471,Z7623,Z3471,Z3471⟩,(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4765 u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),(R Z5375 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6811,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3619,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z329 71),(R Z4888 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1485 93),Z5493,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6993 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3863⟩,⟨⟨Z557,Z5019,Z557,Z557⟩,⟨(R u36 Z1771 36),(R Z5733 u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2868,Z7153,Z2868,Z2868⟩,(R (R Z4145 u84 84) u102 102)⟩,⟨⟨Z794,(R (R Z5148 u84 84) u107 107),Z794,Z794⟩,⟨Z2064,Z5831,Z2064,Z2064⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7421 u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4561⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4802 u76 76) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1206 u22 22),(R Z5394 u90 90),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R Z2347 u125 125),(R (R Z6854 u52 52) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3713,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z363 71),(R Z4920 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1577 u29 29),Z5610,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2629,(R (R Z7032 u52 52) u116 116),Z2629,Z2629⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u93 Z644 93),Z5039,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u36 Z1833 36),(R Z5758 u107 107),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7191,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R Z4285 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5170 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2126 121),Z5852,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,(R (R Z7484 u52 52) u116 116),Z3335,Z3335⟩,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4837 u76 76),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1341,(R Z5416 u90 90),Z1341,Z1341⟩,⟨Z2430,(R (R Z6879 u52 52) u116 116),Z2430,Z2430⟩,⟨Z3760,(R (R Z7815 u52 52) u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z430 65),(R Z4957 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,Z5629,Z1606,Z1606⟩,⟨(R (R Z2743 u54 54) u61 61),Z7074,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4024 u76 76)⟩,⟨⟨(R u110 Z691 110),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1931,Z5783,Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z7261,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4339⟩,⟨⟨(R Z964 u84 84),(R Z5314 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2198,(R Z6738 u28 28),Z2198,Z2198⟩,⟨Z3425,(R Z7589 u28 28),Z3425,Z3425⟩,Z4695⟩⟩,⟨⟨⟨(R u86 Z285 86),(R Z4867 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1379,Z5470,Z1379,Z1379⟩,⟨(R (R Z2478 u46 46) u64 64),Z6928,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3826,(R (R Z7844 u52 52) u116 116),Z3826,Z3826⟩⟩,⟨⟨Z493,Z4989,Z493,Z493⟩,⟨(R u65 Z1689 65),(R Z5710 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2834,(R Z7128 u28 28),Z2834,Z2834⟩,Z4083⟩,⟨⟨(R u71 Z746 71),(R Z5101 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2010 71),(R Z5808 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3055 121),Z7300,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4450⟩,⟨⟨(R u93 (R u86 Z1058 86) 93),(R Z5347 u90 90),(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨Z2252,(R (R Z6762 u52 52) u116 116),Z2252,Z2252⟩,⟨Z3524,(R (R Z7632 u52 52) u116 116),Z3524,Z3524⟩,(R (R Z4742 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4748 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5363 u90 90) u102 102),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u36 Z2257 36),(R Z6783 u28 28),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3564,(R (R Z7676 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4874 u76 76) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1391,(R Z5476 u107 107),Z1391,Z1391⟩,⟨(R u110 Z2484 110),Z6940,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3831,(R (R Z7851 u52 52) u116 116),Z3831,Z3831⟩⟩,⟨⟨(R Z540 u76 76),(R Z5007 u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1700 65),(R (R Z5717 u102 102) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2854,(R Z7134 u28 28),Z2854,Z2854⟩,Z4107⟩,⟨⟨Z762,(R Z5124 u84 84),Z762,Z762⟩,⟨(R u71 Z2019 71),(R Z5813 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7314,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4465⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4788 u76 76) u90 90) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1167 71),(R Z5381 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6827 u52 52) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3658,(R Z7749 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z335 7),(R Z4906 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5506,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2547 121),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3880⟩,⟨⟨(R Z570 u28 28),(R Z5026 u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5746 u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2875,Z7160,Z2875,Z2875⟩,(R Z4173 u84 84)⟩,⟨⟨(R Z806 u76 76),(R Z5154 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z2080 u102 102),Z5836,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3257,(R Z7449 u28 28),Z3257,Z3257⟩,Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4810 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z1224 86),(R Z5400 u90 90),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R (R Z6861 u52 52) u116 116),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3722,Z7798,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4943 u90 90) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1586,Z5616,Z1586,Z1586⟩,⟨Z2657,Z7042,Z2657,Z2657⟩,(R Z3998 u76 76)⟩,⟨⟨Z657,Z5050,Z657,Z657⟩,⟨(R (R u36 Z1844 36) u52 52),Z5765,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u57 Z2940 57),(R (R Z7213 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4298 u90 90)⟩,⟨⟨Z866,(R Z5176 u84 84),Z866,Z866⟩,⟨(R (R Z2157 u46 46) u58 58),Z5869,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3353,(R (R Z7499 u52 52) u116 116),Z3353,Z3353⟩,Z4643⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4855 u76 76) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1365 u28 28),Z5441,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2449 u107 107),Z6895,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3784,Z7824,Z3784,Z3784⟩⟩,⟨⟨Z453,Z4963,Z453,Z453⟩,⟨(R (R Z1631 u28 28) u64 64),Z5635,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7082,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4046 u76 76)⟩,⟨⟨(R u7 Z713 7),(R (R Z5085 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5789 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z7275,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4355⟩,⟨⟨Z971,(R Z5320 u90 90),Z971,Z971⟩,⟨Z2214,Z6744,Z2214,Z2214⟩,⟨Z3436,Z7605,Z3436,Z3436⟩,Z4713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4755 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u86 Z1128 86) u94 94) u118 118),(R (R Z5368 u90 90) u102 102),(R (R (R u86 Z1128 86) u94 94) u118 118),(R (R (R u86 Z1128 86) u94 94) u118 118)⟩,⟨Z2261,Z6790,Z2261,Z2261⟩,⟨Z3575,(R (R Z7716 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z320 71),(R Z4880 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5485,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u110 Z2491 110),Z6968,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3840⟩,⟨⟨(R Z545 u107 107),(R Z5011 u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1712,(R (R Z5724 u102 102) u107 107),Z1712,Z1712⟩,⟨Z2859,(R (R Z7143 u52 52) u116 116),Z2859,Z2859⟩,Z4119⟩,⟨⟨Z773,(R (R (R Z5139 u84 84) u102 102) u107 107),Z773,Z773⟩,⟨Z2030,Z5818,Z2030,Z2030⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7340,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4792 u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),(R (R Z5386 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2321 u61 61),(R Z6839 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3674,(R Z7754 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4912 u84 84) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5600 u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u114 Z2596 114),(R (R Z7020 u52 52) u116 116),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3884⟩,⟨⟨Z603,Z5031,Z603,Z603⟩,⟨(R u36 Z1820 36),(R Z5750 u102 102),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7165 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4255 u90 90)⟩,⟨⟨(R Z810 u76 76),(R (R Z5158 u84 84) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u57 Z2086 57),Z5845,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7466 u52 52) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4828 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5409 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2402,(R (R Z6867 u52 52) u116 116),Z2402,Z2402⟩,⟨Z3737,Z7803,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z415 65),(R Z4948 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1591 93),(R Z5621 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2663 u116 116),Z7060,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4011 u76 76)⟩,⟨⟨(R u30 Z666 30),Z5054,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1914,Z5771,Z1914,Z1914⟩,⟨(R u57 Z2947 57),Z7240,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4307 u90 90)⟩,⟨⟨Z917,(R Z5186 u84 84),Z917,Z917⟩,⟨(R u110 Z2163 110),Z6725,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3375,(R Z7523 u28 28),Z3375,Z3375⟩,Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4859 u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1370,(R Z5461 u102 102),Z1370,Z1370⟩,⟨(R Z2453 u107 107),Z6913,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3801,(R (R Z7828 u52 52) u116 116),Z3801,Z3801⟩⟩,⟨⟨Z460,Z4981,Z460,Z460⟩,⟨(R (R Z1654 u94 94) u128 128),Z5645,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2825,Z7099,Z2825,Z2825⟩,(R Z4058 u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z5092 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1986 7),(R Z5794 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),Z7283,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4431⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5325 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2245,Z6750,Z2245,Z2245⟩,⟨Z3454,Z7614,Z3454,Z3454⟩,Z4727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4760 u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),(R (R Z5372 u90 90) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R Z6804 u52 52) u116 116),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3611,(R Z7734 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z325 71),(R Z4885 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5490,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2505 u128 128),Z6979,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3860⟩,⟨⟨Z551,Z5016,Z551,Z551⟩,⟨(R u114 Z1758 114),(R Z5729 u102 102),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2864,Z7147,Z2864,Z2864⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z779,(R (R Z5145 u84 84) u102 102),Z779,Z779⟩,⟨Z2044,Z5822,Z2044,Z2044⟩,⟨Z3211,(R (R Z7375 u52 52) u116 116),Z3211,Z3211⟩,(R Z4551 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4797 u76 76) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1200,(R Z5390 u90 90),Z1200,Z1200⟩,⟨Z2334,(R Z6845 u28 28),Z2334,Z2334⟩,⟨Z3708,(R Z7760 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z344 7),(R Z4917 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1571,(R Z5607 u102 102),Z1571,Z1571⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7026,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u93 Z635 93),Z5035,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u36 Z1827 36),(R Z5754 u107 107),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7170 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4275 u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z5163 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2095 57),Z5849,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,(R (R Z7477 u52 52) u116 116),Z3325,Z3325⟩,(R Z4607 u107 107)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4834 u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5413 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2411,Z6875,Z2411,Z2411⟩,⟨Z3757,(R (R Z7810 u52 52) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z424 65),Z4953,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1597,Z5625,Z1597,Z1597⟩,⟨Z2735,(R (R Z7066 u52 52) u116 116),Z2735,Z2735⟩,(R Z4019 u76 76)⟩,⟨⟨(R u110 Z682 110),(R (R Z5075 u84 84) u90 90),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R Z1922 u102 102),Z5780,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2957 121),(R Z7253 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4325 u102 102)⟩,⟨⟨Z940,(R Z5190 u84 84),Z940,Z940⟩,⟨Z2177,Z6734,Z2177,Z2177⟩,⟨Z3386,(R Z7578 u28 28),Z3386,Z3386⟩,Z4666⟩⟩,⟨⟨⟨Z247,(R Z4864 u76 76),Z247,Z247⟩,⟨Z1375,Z5465,Z1375,Z1375⟩,⟨Z2472,Z6925,Z2472,Z2472⟩,⟨Z3808,(R (R Z7838 u52 52) u116 116),Z3808,Z3808⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4986,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1659,Z5651,Z1659,Z1659⟩,⟨Z2829,Z7106,Z2829,Z2829⟩,Z4070⟩,⟨⟨(R u71 Z740 71),(R Z5097 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1995 7),(R Z5799 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),(R (R Z7290 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4437⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R (R Z5343 u90 90) u107 107),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2249,Z6757,Z2249,Z2249⟩,⟨Z3491,(R (R Z7625 u52 52) u116 116),Z3491,Z3491⟩,(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4766 u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),(R Z5377 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6813,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3620,(R Z7742 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z330 71),(R Z4894 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1487 93),Z5501,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6995 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3864⟩,⟨⟨Z559,Z5020,Z559,Z559⟩,⟨(R u36 Z1773 36),(R Z5736 u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2869,Z7154,Z2869,Z2869⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z798,(R Z5149 u84 84),Z798,Z798⟩,⟨Z2076,Z5832,Z2076,Z2076⟩,⟨(R (R Z3234 u61 61) u64 64),Z7436,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4803 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1210 86),(R Z5395 u90 90),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6856,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3715,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z364 71),(R Z4937 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1580 93),Z5612,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2632,(R (R Z7034 u52 52) u116 116),Z2632,Z2632⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z647,Z5040,Z647,Z647⟩,⟨(R u36 Z1836 36),(R Z5759 u107 107),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7192 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4287 u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5171 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2128 121),Z5863,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,(R (R Z7486 u52 52) u116 116),Z3337,Z3337⟩,Z4623⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4849 u76 76) u102 102),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1358,(R Z5417 u90 90),Z1358,Z1358⟩,⟨Z2435,(R (R Z6881 u52 52) u116 116),Z2435,Z2435⟩,⟨Z3761,(R (R Z7817 u52 52) u116 116),Z3761,Z3761⟩⟩,⟨⟨(R u65 Z431 65),Z4958,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1608 30),Z5630,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7075,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u110 Z693 110),(R (R Z5080 u84 84) u90 90),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1937,Z5784,Z1937,Z1937⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7268,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4342⟩,⟨⟨(R Z966 u84 84),(R (R Z5316 u90 90) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2207,Z6740,Z2207,Z2207⟩,⟨Z3427,(R Z7592 u28 28),Z3427,Z3427⟩,Z4699⟩⟩,⟨⟨⟨(R u86 Z287 86),(R (R Z4868 u76 76) u107 107),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1386,Z5471,Z1386,Z1386⟩,⟨(R Z2479 u64 64),(R (R Z6930 u52 52) u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3827,Z7845,Z3827,Z3827⟩⟩,⟨⟨Z497,Z4990,Z497,Z497⟩,⟨(R u65 Z1692 65),(R Z5712 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2836,(R Z7129 u28 28),Z2836,Z2836⟩,(R Z4087 u107 107)⟩,⟨⟨(R u71 Z748 71),(R Z5117 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2012 71),(R Z5809 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3057 121),Z7301,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4451⟩,⟨⟨(R u86 Z1103 86),(R Z5348 u90 90),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u36 Z2253 36),(R Z6769 u28 28),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3545,(R Z7649 u28 28),Z3545,Z3545⟩,(R Z4743 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24164 ok24164)
