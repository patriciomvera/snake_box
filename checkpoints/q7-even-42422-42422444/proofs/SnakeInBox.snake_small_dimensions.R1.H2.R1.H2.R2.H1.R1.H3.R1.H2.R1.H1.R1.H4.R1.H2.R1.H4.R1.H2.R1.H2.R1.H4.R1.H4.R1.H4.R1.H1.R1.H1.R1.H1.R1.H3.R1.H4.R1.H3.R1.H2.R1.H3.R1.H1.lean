import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s30265 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85764859985931) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 126450683002924) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 7674611221371986198536) (lf 1695823) (lf 1695823)) (node (lf 202317723467824) (lf 7305703380186586021930) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 352267) (lf 136348502523980) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 126458870415412) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834291348) (lf 828750301761896460) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310257855) (lf 8781587036667273412678) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1204243) (lf 1116978477548339228) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 131956428636246) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008928926708908190) (lf 891813891221798932) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260711)) (node (node (lf 10671595675) (lf 131948911951912) (lf 10671595675) (lf 10671595675)) (node (lf 15235342531) (lf 5682227753418909384712) (lf 15235342531) (lf 15235342531)) (node (lf 16712081637) (lf 8781532972581023940640) (lf 16712081637) (lf 16712081637)) (lf 3440987))) (node (node (node (lf 1204359) (lf 15033491496) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 1144039658134208556) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 7969849198544423469064) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 7674737344151785357360) (lf 2023669) (lf 2023669))) (node (node (lf 85771370446980) (lf 1026940568519524363) (lf 85771370446980) (lf 85771370446980)) (node (lf 3154468903) (lf 1144046255204073524) (lf 3154468903) (lf 3154468903)) (node (lf 8120901717) (lf 7453250294686092181516) (lf 8120901717) (lf 8120901717)) (lf 3350935)) (node (node (lf 1220629) (lf 1116978477548535836) (lf 1220629) (lf 1220629)) (node (lf 12819194011) (lf 1080990369439416422) (lf 12819194011) (lf 12819194011)) (node (lf 1013431976714698912) (lf 828753600967917590) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391797)) (node (node (lf 121506572230797) (lf 136354475212840) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 6124985639985762959368) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407411765419) (lf 7674638258362913259556) (lf 131407411765419) (lf 131407411765419)) (lf 3424615))) (node (node (node (lf 2483134469) (lf 15032745995) (lf 2483134469) (lf 2483134469)) (node (lf 125355399856260) (lf 116553870311476) (lf 125355399856260) (lf 125355399856260)) (node (lf 1080987069898670224) (lf 8191327221019652587528) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147495) (lf 1071965575314260038) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 85764860084252) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 9371981917422762115126) (lf 1450033) (lf 1450033)) (node (lf 122610379350171) (lf 7969885229540465754124) (lf 122610379350171) (lf 122610379350171)) (lf 3162383)) (node (node (lf 84023517546408279781031942) (lf 8486484144393913319452) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564855) (lf 1103500665089097736) (lf 1564855) (lf 1564855)) (node (lf 195719848542244) (lf 6051252716781923729434) (lf 195719848542244) (lf 195719848542244)) (lf 3211591)) (node (node (lf 6375596059) (lf 125351036878892) (lf 6375596059) (lf 6375596059)) (node (lf 4765294601) (lf 7305586267904576503816) (lf 4765294601) (lf 4765294601)) (node (lf 69826438324327) (lf 8191327236412815376420) (lf 69826438324327) (lf 69826438324327)) (lf 3457393))) (node (node (node (lf 73735) (lf 125351036878859) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 1117009263874179124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734814781461) (lf 8191020978444014092300) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 7453376426261984362564) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 1026906483658686492) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 1117009263874195540) (lf 1466531) (lf 1466531)) (node (lf 14832803997) (lf 7231844334202947633172) (lf 14832803997) (lf 14832803997)) (lf 3326231)) (node (node (lf 14563844233) (lf 5100634152) (lf 14563844233) (lf 14563844233)) (node (lf 104465954111648) (lf 134702523777060) (lf 104465954111648) (lf 104465954111648)) (node (lf 13208400238163494748198) (lf 7305658338692754096160) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490125)) (node (node (lf 1297054836638056464) (lf 126450682921004) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 99740291233317385788735498) (lf 828752500516749320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994831) (lf 7305766428382346068006) (lf 131407411994831) (lf 131407411994831)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 123155772399644) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 1026940568519524396) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 7453277314084833198088) (lf 7449747535) (lf 7449747535)) (node (lf 16175194289) (lf 7674737340853250474026) (lf 16175194289) (lf 16175194289))) (node (node (lf 1400971) (lf 1026937272333533268) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 139653010145332) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470487) (lf 7969714092754625363980) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204243140798) (lf 8191327260602071187536) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1812127763) (lf 819740899860201500) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 1144040757645852758) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025212121) (lf 7674728321559367811092) (lf 123710025212121) (lf 123710025212121)) (lf 3522857)) (node (node (lf 14698111123) (lf 116553870311464) (lf 14698111123) (lf 14698111123)) (node (lf 5704818755) (lf 6493884492663606050824) (lf 5704818755) (lf 5704818755)) (node (lf 16644964582) (lf 8191246169420499304480) (lf 16644964582) (lf 16644964582)) (lf 3277151))) (node (node (node (lf 1335435) (lf 126453166161960) (lf 1335435) (lf 1335435)) (node (lf 29139809902627) (lf 1144042956669141036) (lf 29139809902627) (lf 29139809902627)) (node (lf 16040845519) (lf 7969876220142187741192) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 7969930285327948841008) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 131956428824688) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 1008922876978036790) (lf 7449468967) (lf 7449468967)) (node (lf 16711950553) (lf 882806691430170636) (lf 16711950553) (lf 16711950553)) (lf 3383707)) (node (node (lf 10182981059645083369476) (lf 1008922875233206300) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12752076954) (lf 1144046261780856944) (lf 12752076954) (lf 12752076954)) (node (lf 6913040483) (lf 7674638250666331865110) (lf 6913040483) (lf 6913040483)) (lf 3359031)) (node (node (lf 720662262378037388) (lf 1080990361923141672) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5839052867) (lf 7231790284410349322248) (lf 5839052867) (lf 5839052867)) (node (lf 1071986469458493610) (lf 936849888569327652) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3441003))) (node (node (node (lf 4630814725) (lf 131948911886347) (lf 4630814725) (lf 4630814725)) (node (lf 56628003282983) (lf 125351037075508) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107603027) (lf 5903624713299868942348) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 999913478834339920) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433735) (lf 123155771621404) (lf 1433735) (lf 1433735)) (node (lf 91882494582086001678942224) (lf 15033090124) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610245001371) (lf 8781623033578455236620) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 12416376981) (lf 1035951070067343388) (lf 12416376981) (lf 12416376981)) (node (lf 12819292319) (lf 1103472078054785036) (lf 12819292319) (lf 12819292319)) (node (lf 15369789637) (lf 7305631313796454940698) (lf 15369789637) (lf 15369789637)) (lf 3342663)) (node (node (lf 10805829787) (lf 136347495333932) (lf 10805829787) (lf 10805829787)) (node (lf 5973352517) (lf 5903651732698609958920) (lf 5973352517) (lf 5973352517)) (node (lf 110620845065368920025317422) (lf 828759099599880230) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3424627))) (node (node (node (lf 1122439) (lf 128652189450292) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 126450683002932) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531270608053633044) (lf 6051225687487578062860) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924184) (lf 8781541999571487998020) (lf 25233924184) (lf 25233924184))) (node (node (lf 5436219409) (lf 1116978477548273692) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 1144037464882528340) (lf 1499191) (lf 1499191)) (node (lf 69825364451407) (lf 6125057704176870785044) (lf 69825364451407) (lf 69825364451407)) (lf 3277083)) (node (node (lf 14564139169) (lf 128649974349864) (lf 14564139169) (lf 14564139169)) (node (lf 12349472928) (lf 1103503965637296166) (lf 12349472928) (lf 12349472928)) (node (lf 15504007335) (lf 7231916398394055458848) (lf 15504007335) (lf 15504007335)) (lf 3342673)) (node (node (lf 158331889221648) (lf 139646433067052) (lf 158331889221648) (lf 158331889221648)) (node (lf 1053955576127045770) (lf 7969732104954111623176) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140203773452463) (lf 7674728331454972461094) (lf 140203773452463) (lf 140203773452463)) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 2953117703) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 1144034160575987756) (lf 6644097059) (lf 6644097059)) (node (lf 6375989319) (lf 891813890416492552) (lf 6375989319) (lf 6375989319)) (node (lf 132507057660081) (lf 936849889374634032) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 80999653353768227677749252) (lf 119856096297046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288702989) (lf 1117018059967332404) (lf 3288702989) (lf 3288702989)) (node (lf 65426780905495) (lf 7453223273088327909388) (lf 65426780905495) (lf 65426780905495)) (lf 3187075)) (node (node (lf 12013707411) (lf 8486322014807327686684) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1053965472737607770) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179297) (lf 7969885233938512265236) (lf 123710025179297) (lf 123710025179297)) (lf 3309867)) (node (node (lf 18143888236557) (lf 116554004594728) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778691653) (lf 7453115184498247565320) (lf 6778691653) (lf 6778691653)) (node (lf 61030076604459) (lf 6494001601647080685604) (lf 61030076604459) (lf 61030076604459)) (lf 3375461))) (node (node (node (lf 1597603) (lf 136347495235595) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 100061329932340) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436448785) (lf 7674737322161552801800) (lf 5436448785) (lf 5436448785)) (node (lf 1859763) (lf 936856486981271620) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 1035953267681312868) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 123157516828726) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 1071957875780075532) (lf 52232909840411) (lf 52232909840411)) (lf 3260681)) (node (node (lf 10537312389) (lf 981870486714236956) (lf 10537312389) (lf 10537312389)) (node (lf 434205) (lf 1103463281693196296) (lf 434205) (lf 434205)) (node (lf 7181459491) (lf 972878684648833046) (lf 7181459491) (lf 7181459491)) (lf 3277119)) (node (node (lf 990879889489035404) (lf 1144042956669141032) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821735768159698950) (lf 8191020976244990836744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726117) (lf 7674728330355460833316) (lf 15906726117) (lf 15906726117)) (lf 3162479))) (node (node (node (lf 13221568645) (lf 100059182432267) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 136347495530548) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698586323) (lf 6493920523659648335884) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 1071978769453793374) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695919) (lf 1144000075715117084) (lf 1695919) (lf 1695919)) (node (lf 16174686353) (lf 136354475212876) (lf 16174686353) (lf 16174686353)) (node (lf 999920078253801626) (lf 828747003763834900) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227925)) (node (node (lf 14563942551) (lf 8486529180390187106332) (lf 14563942551) (lf 14563942551)) (node (lf 17114325175) (lf 1103490770289606676) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 999900282681540634) (lf 15369543845) (lf 15369543845)) (lf 3162443)) (node (node (lf 10671579287) (lf 1053942375476805676) (lf 10671579287) (lf 10671579287)) (node (lf 1477229061658427460) (lf 7969687068957837836296) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 132507192090855) (lf 855785095410728998) (lf 132507192090855) (lf 132507192090855)) (lf 3375481))) (node (node (node (lf 1122313) (lf 100064618528822) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 139646433148980) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 7231817308207136849932) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 8781587035567761784900) (lf 2007261) (lf 2007261))) (node (node (lf 14026940557) (lf 954848888547082268) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 9150639019429028773972) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025195727) (lf 6494001592850987663380) (lf 123710025195727) (lf 123710025195727)) (lf 3211553)) (node (node (lf 972878685320429716) (lf 100059182432296) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 5033746499) (lf 1103490773108179006) (lf 5033746499) (lf 5033746499)) (node (lf 16577781959) (lf 891813892027105312) (lf 16577781959) (lf 16577781959)) (lf 3473749)) (node (node (lf 15100813471) (lf 1026937269984591916) (lf 15100813471) (lf 15100813471)) (node (lf 44535388921925) (lf 7231871349203642138632) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762365821102) (lf 7674737338654227218470) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 85771235328007)))) (node (node (node (node (lf 1138821) (lf 9060319272) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 131956428636204) (lf 15235063971) (lf 15235063971)) (node (lf 14027448519) (lf 1071957875511640072) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 7674728336952530599984) (lf 811091) (lf 811091))) (node (node (lf 86321394720901) (lf 126452897726550) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719403) (lf 1080992560946430004) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 7231871351402665394188) (lf 1777753) (lf 1777753)) (lf 3285391)) (node (node (lf 14161207443) (lf 954848888547278876) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 9150639022727563657306) (lf 16711622839) (lf 16711622839)) (node (lf 123709890896033) (lf 828747003898052630) (lf 123709890896033) (lf 123709890896033)) (lf 3522861)) (node (node (lf 1946329101) (lf 15033090088) (lf 1946329101) (lf 1946329101)) (node (lf 125908377182341) (lf 5534689829625983565832) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630361895557480490) (lf 7969741127546529169444) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506533))) (node (node (node (lf 1409359877) (lf 5100634123) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 1053942375476805684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131956429430990) (lf 7674755336560062316552) (lf 131956429430990) (lf 131956429430990)) (node (lf 2007269) (lf 909835988728627270) (lf 2007269) (lf 2007269))) (node (node (lf 1187975) (lf 1117018059967332363) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 1026943872557416502) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224209946) (lf 7305793435686459179020) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244301)) (node (node (lf 1237015) (lf 1116978477548617756) (lf 1237015) (lf 1237015)) (node (lf 69823216672799) (lf 134702523547656) (lf 69823216672799) (lf 69823216672799)) (node (lf 15772475619) (lf 7674737329858134196246) (lf 15772475619) (lf 15772475619)) (lf 3457347)) (node (node (lf 4228128799) (lf 116553870114860) (lf 4228128799) (lf 4228128799)) (node (lf 126457663250566) (lf 6124994647185017716744) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856929895) (lf 8191246171619522560036) (lf 62129856929895) (lf 62129856929895)) (lf 3342703))) (node (node (node (lf 11074183301) (lf 119852807651339) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 1026937269984591924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698569875) (lf 7305577262904345001996) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 7674737351848366751806) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731789) (lf 954848888547016732) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 1144050653250650188) (lf 3557187619) (lf 3557187619)) (node (lf 14832853205) (lf 7969687075554907602964) (lf 14832853205) (lf 14832853205)) (lf 3211543)) (node (node (lf 10805747849) (lf 9150638988642703196188) (lf 10805747849) (lf 10805747849)) (node (lf 12819308721) (lf 1103475377529241626) (lf 12819308721) (lf 12819308721)) (node (lf 61029808365607) (lf 7305649331493499338784) (lf 61029808365607) (lf 61029808365607)) (lf 3342667)) (node (node (lf 14966579351) (lf 116553870311468) (lf 14966579351) (lf 14966579351)) (node (lf 58829174300739) (lf 7305631303900850290696) (lf 58829174300739) (lf 58829174300739)) (node (lf 140203907735783) (lf 936849888703545382) (lf 140203907735783) (lf 140203907735783)) (lf 3473785))) (node (node (node (lf 79174032212100) (lf 116557292929100) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 1080983764853276724) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9003002018649834406084) (lf 7969687071156861091852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438225983) (lf 8191264204709729747014) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879587985) (lf 1026906483658752028) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 1117012562409111638) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202833862815) (lf 7674593213570546450452) (lf 140202833862815) (lf 140202833862815)) (lf 3195173)) (node (node (lf 1269787) (lf 119852807651368) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1103496271203270726) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 7969849211738563002400) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424599)) (node (node (lf 10805813393) (lf 1117009263874179116) (lf 10805813393) (lf 10805813393)) (node (lf 1495239061920104516) (lf 8781397851398063046664) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 7969930279830390702118) (lf 62129856716849) (lf 62129856716849)) (lf 9060319243))))) (node (node (node (node (node (lf 155653) (lf 954848891969896476) (lf 155653) (lf 155653)) (node (lf 1843361) (lf 128649974693932) (lf 1843361) (lf 1843361)) (node (lf 5436465227) (lf 828759097586614280) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107217) (lf 882806693443436586) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 614411) (lf 116557292945492) (lf 614411) (lf 614411)) (node (lf 3288703019) (lf 128657893703732) (lf 3288703019) (lf 3288703019)) (node (lf 52232775721031) (lf 7231844329804901122060) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203773386943) (lf 8191327255104513048646) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1543675923) (lf 1144000075715215388) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 136354475212886) (lf 135802102669479) (lf 135802102669479)) (node (lf 1144037465621479582) (lf 972878684514615316) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3309863)) (node (node (lf 10537361555) (lf 136347495333928) (lf 10537361555) (lf 10537361555)) (node (lf 14161633475) (lf 5903588682303826657288) (lf 14161633475) (lf 14161633475)) (node (lf 136355549855972) (lf 7453376406470775062560) (lf 136355549855972) (lf 136355549855972)) (lf 3473755))) (node (node (node (lf 1335431) (lf 125353386082344) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 1117019159478976556) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 7305793433487435923464) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 7969885249331675054128) (lf 2007267) (lf 2007267))) (node (node (lf 139275) (lf 125359359058020) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 1144050653250650164) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930389) (lf 828759097855049740) (lf 136904298930389) (lf 136904298930389)) (lf 3482023)) (node (node (lf 46732801187861) (lf 1144000075715411996) (lf 46732801187861) (lf 46732801187861)) (node (lf 12013887643) (lf 1144040764222718054) (lf 12013887643) (lf 12013887643)) (node (lf 1013431976446263456) (lf 7305658333195195957270) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473717)) (node (node (lf 88521223348365) (lf 139653010145320) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 6493920521460625080328) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 129207851638955) (lf 7969786163542802956324) (lf 129207851638955) (lf 129207851638955)) (lf 3457383))) (node (node (node (lf 4630618117) (lf 125351036813323) (lf 4630618117) (lf 4630618117)) (node (lf 125355399856260) (lf 5771984948) (lf 125355399856260) (lf 125355399856260)) (node (lf 131956429430928) (lf 8781623031379431981064) (lf 131956429430928) (lf 131956429430928)) (node (lf 8121147479) (lf 936859785516154954) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 85765396955164) (lf 1433739) (lf 1433739)) (node (lf 26941189365801) (lf 9371999931821271629878) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510733373595) (lf 8191291194421656813580) (lf 121510733373595) (lf 121510733373595)) (lf 3211535)) (node (node (lf 100615985488019) (lf 9150566931048665137180) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564847) (lf 1103503963624030216) (lf 1564847) (lf 1564847)) (node (lf 1603336999258325028) (lf 6125039693076896153626) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3227975)) (node (node (lf 4228112407) (lf 126450682724396) (lf 4228112407) (lf 4228112407)) (node (lf 5973352519) (lf 7674521149379438624776) (lf 5973352519) (lf 5973352519)) (node (lf 61030076833839) (lf 8781623046772594769956) (lf 61030076833839) (lf 61030076833839)) (lf 3482023))) (node (node (node (lf 188423) (lf 126450682724363) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 1144030862041055284) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933972254741) (lf 8781316788803793485836) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 7674737355146901635140) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957257) (lf 1035913683047645212) (lf 5435957257) (lf 5435957257)) (node (lf 1466515) (lf 9150566961834990714964) (lf 1466515) (lf 1466515)) (node (lf 1008927827197329564) (lf 7305631310497920057364) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3162395)) (node (node (lf 14564139157) (lf 116553870049320) (lf 14564139157) (lf 14564139157)) (node (lf 12752191664) (lf 1103489671851704356) (lf 12752191664) (lf 12752191664)) (node (lf 13208400242012120989734) (lf 7674593220167616217120) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3178833)) (node (node (lf 1297054836638056464) (lf 128649974612012) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 129207314800843) (lf 7305649318299359805448) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485263) (lf 7969849215037097885734) (lf 140203773485263) (lf 140203773485263)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 123155771523083) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 1053962166686400556) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 7674638242969750470664) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 8781541985277836836906) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1663115) (lf 1026937269984591883) (lf 1663115) (lf 1663115)) (node (lf 3020251149) (lf 1035953265466703924) (lf 3020251149) (lf 3020251149)) (node (lf 47834326425623) (lf 6125057699778824273932) (lf 47834326425623) (lf 47834326425623)) (lf 140203706269886)) (node (node (lf 5570224147) (lf 8043600157037493141532) (lf 5570224147) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 1117021358502264918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025212113) (lf 7969876226739257507860) (lf 123710025212113) (lf 123710025212113)) (lf 3162411)) (node (node (lf 8043492070650799079562) (lf 15033008168) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6778560579) (lf 828739306377019400) (lf 6778560579) (lf 6778560579)) (node (lf 16644964580) (lf 8781541979780278698016) (lf 16644964580) (lf 16644964580)) (lf 3318163))) (node (node (node (lf 1597579) (lf 128651921014824) (lf 1597579) (lf 1597579)) (node (lf 55528088969251) (lf 1117024657037197356) (lf 55528088969251) (lf 55528088969251)) (node (lf 8781650092566125297862) (lf 8191237149027105013768) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 891817192172601406) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 136354475335800) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 8412670160794827784246) (lf 7449600047) (lf 7449600047)) (node (lf 136354476007636) (lf 891813890684928012) (lf 136354476007636) (lf 136354476007636)) (lf 3178761)) (node (node (lf 10537312403) (lf 8486457122796149047324) (lf 10537312403) (lf 10537312403)) (node (lf 11946770586) (lf 1144050659827368056) (lf 11946770586) (lf 11946770586)) (node (lf 7181475939) (lf 882806692101259286) (lf 7181475939) (lf 7181475939)) (lf 3424567)) (node (node (lf 990879889489084564) (lf 1117019159478976552) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6912794691) (lf 7305577260705321746440) (lf 6912794691) (lf 6912794691)) (node (lf 1062978719843958954) (lf 972878685588357156) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3457387))) (node (node (node (lf 9463472261) (lf 136347495268363) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 126450682921012) (lf 56628540153895) (lf 56628540153895)) (node (lf 5704933395) (lf 6051198665889813790732) (lf 5704933395) (lf 5704933395)) (node (lf 8523800631) (lf 1071971072872398928) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 1026906483658653724) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795126800) (lf 136347495612492) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 120410684874907) (lf 7231799298206673846292) (lf 120410684874907) (lf 120410684874907)) (lf 3326223)) (node (node (lf 14563860629) (lf 1080987066341130268) (lf 14563860629) (lf 14563860629)) (node (lf 17114325175) (lf 1103489670241091596) (lf 17114325175) (lf 17114325175)) (node (lf 15369789605) (lf 7674566195271317061658) (lf 15369789605) (lf 15369789605)) (lf 3408201)) (node (node (lf 10805829783) (lf 139646432870444) (lf 10805829783) (lf 10805829783)) (node (lf 5436383241) (lf 7231817306008113594376) (lf 5436383241) (lf 5436383241)) (node (lf 110621361578709332567638062) (lf 7305703377987562766374) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3473779))) (node (node (node (lf 1237127) (lf 131948911951883) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508196) (lf 128649974693940) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1531272257522401300) (lf 6125012663782550487052) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16711884985) (lf 7674755369545411149892) (lf 16711884985) (lf 16711884985))) (node (node (lf 9731940489) (lf 1144000075715149852) (lf 9731940489) (lf 9731940489)) (node (lf 34638307680279) (lf 9150611997831264501844) (lf 34638307680279) (lf 34638307680279)) (node (lf 12913148743045081579550) (lf 6493992585651732906004) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3293467)) (node (node (lf 14564139145) (lf 131948911886376) (lf 14564139145) (lf 14564139145)) (node (lf 1597507) (lf 1103489672657010736) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 7305703374689027883040) (lf 16577847527) (lf 16577847527)) (lf 3375445)) (node (node (lf 10805829789) (lf 116554004594732) (lf 10805829789) (lf 10805829789)) (node (lf 1053962173398212746) (lf 8781388844198808289288) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9372026984762366017742) (lf 7969876236634862157862) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 2953117707) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 125359358771244) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 936849886690279432) (lf 7449731143) (lf 7449731143)) (node (lf 16174948529) (lf 972878686393663536) (lf 16174948529) (lf 16174948529))) (node (node (lf 81000833945388945089052676) (lf 15033491542) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3020201997) (lf 1144039658134208564) (lf 3020201997) (lf 3020201997)) (node (lf 103367511432038939215151174) (lf 7674584201973245181964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195139)) (node (node (lf 14161191059) (lf 8855256896282189807644) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1080987070501879898) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025113761) (lf 8191246162823429537812) (lf 123710025113761) (lf 123710025113761)) (lf 3375405)) (node (node (lf 15944730714125) (lf 123159530078248) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 7674476113383164837896) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098570) (lf 828753601907441700) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 139647037456424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 123157516566580) (lf 55528894308389) (lf 55528894308389)) (node (lf 12396716465226540220432) (lf 7969885227341442498568) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1728691) (lf 972885284000301124) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 1053967664244621323) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1026920777310191670) (lf 16040468655) (lf 16040468655)) (node (lf 50033349713947) (lf 7305766414088694906892) (lf 50033349713947) (lf 50033349713947)) (lf 3293449)) (node (node (lf 14295474325) (lf 123155771998236) (lf 14295474325) (lf 14295474325)) (node (lf 368669) (lf 1103464381204840456) (lf 368669) (lf 368669)) (node (lf 15772459235) (lf 999900282413105174) (lf 15772459235) (lf 15772459235)) (lf 3309887)) (node (node (lf 1302559) (lf 1144046255204073512) (lf 1302559) (lf 1302559)) (node (lf 113263053914246) (lf 8781316786604770230280) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175177957) (lf 7453376408669798318116) (lf 16175177957) (lf 16175177957)) (lf 3244399))) (node (node (node (lf 10000375941) (lf 5100699659) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 139646433067060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 828743704692031500) (lf 14295916739) (lf 14295916739)) (node (lf 17114800375) (lf 7305793463174249873470) (lf 17114800375) (lf 17114800375))) (node (node (lf 7600842271574581133446) (lf 85765396987932) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 131953275027600) (lf 139653010145356) (lf 131953275027600) (lf 131953275027600)) (node (lf 990912328639266970) (lf 7231817312605183361044) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277077)) (node (node (lf 12416376969) (lf 9371972895929856196636) (lf 12416376969) (lf 12416376969)) (node (lf 17114325167) (lf 1103472078725873686) (lf 17114325167) (lf 17114325167)) (node (lf 130307497435301) (lf 7305793443383040573466) (lf 130307497435301) (lf 130307497435301)) (lf 3195211)) (node (node (lf 12819095707) (lf 1080963973643681836) (lf 12819095707) (lf 12819095707)) (node (lf 1477229060987322376) (lf 6125039683181291503624) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 140203907735787) (lf 882806693175001126) (lf 140203907735787) (lf 140203907735787)) (lf 3408249))) (node (node (node (lf 2751537157) (lf 100061329932299) (lf 2751537157) (lf 2751537157)) (node (lf 58826892337187) (lf 123159932780596) (lf 58826892337187) (lf 58826892337187)) (node (lf 121510599237829) (lf 7305604284502109274124) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941725) (lf 8191327254005001420868) (lf 1941725) (lf 1941725))) (node (node (lf 10805715081) (lf 85767678754844) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 9372062998708729348180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862875) (lf 828753600833699860) (lf 140202833862875) (lf 140202833862875)) (lf 3244321)) (node (node (lf 972878684649324680) (lf 5100699688) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 97322144410151951708749891) (lf 1103490773510832196) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16577781927) (lf 936849888300892192) (lf 16577781927) (lf 16577781927)) (lf 3490133)) (node (node (lf 10805813393) (lf 1035944469373550636) (lf 10805813393) (lf 10805813393)) (node (lf 44535388921869) (lf 7305658325498614562824) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762097385646) (lf 7969885243834116915238) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 85770966892555)))) (node (node (node (node (lf 1204357) (lf 116557292929064) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 136354475212844) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 7231979435594699227144) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 7969876242132420296752) (lf 811059) (lf 811059))) (node (node (lf 702640716170477700) (lf 128649974693899) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719399) (lf 1117021358502264884) (lf 3288719399) (lf 3288719399)) (node (lf 5973401685) (lf 7305658327697637818380) (lf 5973401685) (lf 5973401685)) (lf 3293443)) (node (node (lf 12013756563) (lf 85767678951452) (lf 12013756563) (lf 12013756563)) (node (lf 2039993) (lf 9372063002007264231514) (lf 2039993) (lf 2039993)) (node (lf 123709622460577) (lf 7305631311597431685142) (lf 123709622460577) (lf 123709622460577)) (lf 3178801)) (node (node (lf 88521223397525) (lf 136347495612456) (lf 88521223397525) (lf 88521223397525)) (node (lf 125358554259650) (lf 5682263782215928414216) (lf 125358554259650) (lf 125358554259650)) (node (lf 13355938164155175485482) (lf 828759099465662500) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539301))) (node (node (node (lf 2483101701) (lf 116553870049287) (lf 2483101701) (lf 2483101701)) (node (lf 11074289796) (lf 1080963973643681844) (lf 11074289796) (lf 11074289796)) (node (lf 123159329751184) (lf 7969930263337716285448) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007253) (lf 936857586492899398) (lf 2007253) (lf 2007253))) (node (node (lf 1302673) (lf 1144039658134208523) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 1117015865104990262) (lf 12819226791) (lf 12819226791)) (node (lf 1558295504352788506) (lf 7674728317161321299980) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260685)) (node (node (lf 10256632915856606773254) (lf 1144000075715493916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1432179319744348190) (lf 1103489669972656136) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15504007363) (lf 7969885235038023893014) (lf 15504007363) (lf 15504007363)) (lf 3178821)) (node (node (lf 6375612447) (lf 5771788332) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 6493929528659879837704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826572574827) (lf 8781541981979301953572) (lf 69826572574827) (lf 69826572574827)) (lf 3375473))) (node (node (node (lf 13221666949) (lf 15033491508) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1035944469373550644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981901281160872082) (lf 7453151215494289850380) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114783927) (lf 8191246185913173721150) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473613) (lf 85767678689308) (lf 3288473613) (lf 3288473613)) (node (lf 1499315) (lf 123159530094676) (lf 1499315) (lf 1499315)) (node (lf 14832853149) (lf 6051252713483388846100) (lf 14832853149) (lf 14832853149)) (lf 3227927)) (node (node (lf 12416458901) (lf 9372062967922403770396) (lf 12416458901) (lf 12416458901)) (node (lf 12819308705) (lf 1103492969715548186) (lf 12819308705) (lf 12819308705)) (node (lf 61029808136231) (lf 7674584212968361459744) (lf 61029808136231) (lf 61029808136231)) (lf 3375437)) (node (node (lf 14966841503) (lf 119852807847980) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 7674566185375712411656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735759) (lf 972878685722574886) (lf 140203907735759) (lf 140203907735759)) (lf 3506553))) (node (node (node (lf 1138699) (lf 15033491532) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 1117012562409111604) (lf 15772016811) (lf 15772016811)) (node (lf 9003002018649834406036) (lf 8781343810401557757964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884563640414) (lf 8781560015069509140550) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14027071633) (lf 1035913683047710748) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957911) (lf 1144034160575987798) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202699612367) (lf 8781397857995132813332) (lf 140202699612367) (lf 140202699612367)) (lf 3162407)) (node (node (lf 10404098780955983101962) (lf 15032811560) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235326147) (lf 1103500669249847366) (lf 15235326147) (lf 15235326147)) (node (lf 16175128805) (lf 7305793446681575456800) (lf 16175128805) (lf 16175128805)) (lf 3490135)) (node (node (lf 123705863938193) (lf 1144030862041055276) (lf 123705863938193) (lf 123705863938193)) (node (lf 1495239061920104460) (lf 828755799051681800) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317723713616) (lf 8191327237512327004198) (lf 202317723713616) (lf 202317723713616)) (lf 15033491467))))) (node (node (node (node (node (lf 286725) (lf 85770967367708) (lf 286725) (lf 286725)) (node (lf 15100813457) (lf 139646433148972) (lf 15100813457) (lf 15100813457)) (node (lf 5436465223) (lf 7231916385199915925512) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107185) (lf 891813892698193962) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1155211) (lf 116557561380948) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 131956428636212) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 7305631306099873546252) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204243271902) (lf 8781650087062056714310) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1812111379) (lf 819740899189112860) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 139653010145366) (lf 135802102669463) (lf 135802102669463)) (node (lf 1144037465621381278) (lf 1071957876316946452) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3326247)) (node (node (lf 14698127515) (lf 139646432870440) (lf 14698127515) (lf 14698127515)) (node (lf 15235375299) (lf 6051162634893771505672) (lf 15235375299) (lf 15235375299)) (node (lf 16108011748) (lf 7674737335355692335136) (lf 16108011748) (lf 16108011748)) (lf 3490139))) (node (node (node (lf 1597575) (lf 125351036780555) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1080992560946429996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972615) (lf 7453367386077380771848) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 8191246178216592326704) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 125359358771211) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 954863182198439990) (lf 7449468971) (lf 7449468971)) (node (lf 15101272277) (lf 7305703363693911605260) (lf 15101272277) (lf 15101272277)) (lf 3514795)) (node (node (lf 10182836931262867980292) (lf 954848888681562140) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12752142506) (lf 1117021365481701482) (lf 12752142506) (lf 12752142506)) (node (lf 1013430876934635680) (lf 7674593214670058078230) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3506485)) (node (node (lf 121506840682637) (lf 1117018059967332392) (lf 121506840682637) (lf 121506840682637)) (node (lf 125358554259588) (lf 828743704423596040) (lf 125358554259588) (lf 125358554259588)) (node (lf 1071986469458690250) (lf 882806693040783396) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3359083))) (node (node (node (lf 2483200005) (lf 126450682658827) (lf 2483200005) (lf 2483200005)) (node (lf 15302172804) (lf 119852807847988) (lf 15302172804) (lf 15302172804)) (node (lf 1728595) (lf 5534689831825006821388) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1071967774337515594) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 954848888546983964) (lf 1695883) (lf 1695883)) (node (lf 62125695672361) (lf 9372062982216054931510) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610245066955) (lf 8781587004781436207116) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 819742003734659206) (lf 9371927859933582409756) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564831) (lf 1103463281961631756) (lf 1564831) (lf 1564831)) (node (lf 1603336999258325028) (lf 828750302701420570) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260743)) (node (node (lf 6375596055) (lf 128649974415404) (lf 6375596055) (lf 6375596055)) (node (lf 5436399625) (lf 7969669054559328321544) (lf 5436399625) (lf 5436399625)) (node (lf 69826438324303) (lf 828755801064947750) (lf 69826438324303) (lf 69826438324303)) (lf 3359091))) (node (node (node (lf 319495) (lf 128651921014836) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 15033090100) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531272257522516036) (lf 7305586270103599759372) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 25233924214) (lf 7969885260326791331908) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288604689) (lf 1053928081825562652) (lf 3288604689) (lf 3288604689)) (node (lf 3557072917) (lf 1035951073825439828) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 7674566191972782178324) (lf 1826911) (lf 1826911)) (lf 3195163)) (node (node (lf 12416458889) (lf 15032746024) (lf 12416458889) (lf 12416458889)) (node (lf 12752191648) (lf 134702523793446) (lf 12752191648) (lf 12752191648)) (node (lf 16040911075) (lf 7305676353091263610912) (lf 16040911075) (lf 16040911075)) (lf 3211601)) (node (node (lf 158331889238044) (lf 131948912148524) (lf 158331889238044) (lf 158331889238044)) (node (lf 129207314768067) (lf 7453223270889304653832) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773485231) (lf 7305793449980110340134) (lf 140203773485231) (lf 140203773485231)) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 1026906483658555403) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 1080983764853276716) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 7969786148149640167432) (lf 6375989323) (lf 6375989323)) (node (lf 16175177937) (lf 882806693846089776) (lf 16175177937) (lf 16175177937))) (node (node (lf 1155085) (lf 1035944471588290644) (lf 1155085) (lf 1155085)) (node (lf 3288703013) (lf 1053967664244621364) (lf 3288703013) (lf 3288703013)) (node (lf 52232641372183) (lf 6272631652368769122316) (lf 52232641372183) (lf 52232641372183)) (lf 1148553160883421374)) (node (node (lf 10134659219) (lf 1008906382558543900) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1144050653250650198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025212065) (lf 8191237155624174780436) (lf 123710025212065) (lf 123710025212065)) (lf 3195179)) (node (node (lf 1286173) (lf 125351037075496) (lf 1286173) (lf 1286173)) (node (lf 5704884293) (lf 7231754255613330292744) (lf 5704884293) (lf 5704884293)) (node (lf 1925227) (lf 8191327234213792120864) (lf 1925227) (lf 1925227)) (lf 3342687))) (node (node (node (lf 1335443) (lf 128652189450280) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 1144050653250650156) (lf 55528894275619) (lf 55528894275619)) (node (lf 1712209) (lf 8781532959386884407304) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 891820490707484740) (lf 2023603) (lf 2023603))) (node (node (lf 385031) (lf 136354475212811) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 9150539923744552026166) (lf 11879702699) (lf 11879702699)) (node (lf 1794139) (lf 909828289194442764) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 14295408787) (lf 9150539909450900865052) (lf 14295408787) (lf 14295408787)) (node (lf 104465551409306) (lf 9372063008604333998182) (lf 104465551409306) (lf 104465551409306)) (node (lf 7181492323) (lf 891813891356016662) (lf 7181492323) (lf 7181492323)) (lf 3522871)) (node (node (lf 990879889489084556) (lf 1080992560946429992) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5839118407) (lf 7674512142180183867400) (lf 5839118407) (lf 5839118407)) (node (lf 1071985919098699946) (lf 7305766427282834440228) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506539))) (node (node (node (lf 10000343173) (lf 136348770959404) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 128649974612020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107619411) (lf 6124985642184786214924) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 999917876880851032) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 1053928081825529884) (lf 1433759) (lf 1433759)) (node (lf 11216124826914795094032) (lf 123159932780620) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 999920078253867210) (lf 6051225691885624573972) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178773)) (node (node (lf 10805764233) (lf 1117015863360159772) (lf 10805764233) (lf 10805764233)) (node (lf 17114325167) (lf 1103490769752735756) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 7969714100451206758426) (lf 15906676933) (lf 15906676933)) (lf 3457353)) (node (node (lf 12819112095) (lf 954863182198259756) (lf 12819112095) (lf 12819112095)) (node (lf 5973254153) (lf 7305604282303086018568) (lf 5973254153) (lf 5973254153)) (node (lf 110621361578709332299202606) (lf 7674638259462424887334) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3506547))) (node (node (node (lf 1368199) (lf 136347495333899) (lf 1368199) (lf 1368199)) (node (lf 1333088032240467976) (lf 131948912230452) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 121510599237843) (lf 6272586616372495335436) (lf 121510599237843) (lf 121510599237843)) (node (lf 1121531563521802424) (lf 7969930296323065118788) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805715085) (lf 819740897712701468) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 9371972926716181774420) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913288357382577569822) (lf 7305649324896429572116) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3326235)) (node (node (lf 828750302433935496) (lf 136347495268392) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4765294659) (lf 1103490772168654896) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 7674638256163890004000) (lf 16040911047) (lf 16040911047)) (lf 3391829)) (node (node (lf 123705863954589) (lf 981901273039798316) (lf 123705863954589) (lf 123705863954589)) (node (lf 1053962173196812426) (lf 6494001586253917896712) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9372026984762366017710) (lf 8191237165519779430438) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3489988619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 126458870415404) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 972878683709308936) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919390896) (lf 7305766433879904206896) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81000834017446539126980612) (lf 15033090059) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068262641749675245580) (lf 1053968763756265524) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 103367511432038939215151126) (lf 7969732107153134878732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227907)) (node (node (lf 10403111059) (lf 9150404801462079504412) (lf 10403111059) (lf 10403111059)) (node (lf 1515703) (lf 1117015867520909402) (lf 1515703) (lf 1515703)) (node (lf 123709890961617) (lf 7969930269934786052116) (lf 123709890961617) (lf 123709890961617)) (lf 3391789)) (node (node (lf 18143888187405) (lf 1026937269984591912) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115943859833552900) (lf 7969624018563054534664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1630363545429098538) (lf 7305658340891777351716) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424613))) (node (node (node (lf 1089541) (lf 3490021387) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 1026920777309929524) (lf 55528894341157) (lf 55528894341157)) (node (lf 132506252353743) (lf 8191246156226359771144) (lf 132506252353743) (lf 132506252353743)) (node (lf 1108019663920054450) (lf 999906881764573252) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81605370723245044590002182) (lf 1080989262411497483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1116992771199778870) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275530) (lf 7674701295563557027852) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178765)) (node (node (lf 14295408773) (lf 1026906483659030556) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 1103472077786349576) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 7305793441184017317910) (lf 15369789635) (lf 15369789635)) (lf 3350935)) (node (node (lf 2214846491) (lf 100059182432300) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177349128326) (lf 5903633718300100444168) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957302051044) (lf 7674737337554715590692) (lf 131957302051044) (lf 131957302051044)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 116553870114827) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360931) (lf 116554004594740) (lf 100617059360931) (lf 100617059360931)) (node (lf 14295916691) (lf 7010429357724455305228) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 7674728344649111994430) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 819740897712635932) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1117018059967332428) (lf 1466419) (lf 1466419)) (node (lf 999919527894007962) (lf 7305604288900155785236) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293461)) (node (node (lf 14563860617) (lf 9150620974244193681436) (lf 14563860617) (lf 14563860617)) (node (lf 17114325151) (lf 1103489670912180246) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 7674728324857902694426) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244363)) (node (node (lf 14966579355) (lf 1116992771199516716) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 828750301493461000) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 891813892429758502) (lf 132507192090831) (lf 132507192090831)) (lf 3424633))) (node (node (node (lf 2751602697) (lf 123157517230134) (lf 2751602697) (lf 2751602697)) (node (lf 10994466657705893576714) (lf 1026940568519524404) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311307415701) (lf 7453178237092054122508) (lf 119311307415701) (lf 119311307415701)) (node (lf 16376496348) (lf 7674755370644922777670) (lf 16376496348) (lf 16376496348))) (node (node (lf 11879456905) (lf 981870486713958428) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 123159932780630) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195679) (lf 7231871355800711905300) (lf 123710025195679) (lf 123710025195679)) (lf 3277089)) (node (node (lf 972878685320429704) (lf 116553870114856) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 13356277955) (lf 1103496271069052996) (lf 13356277955) (lf 13356277955)) (node (lf 15503777959) (lf 7231979448788838760480) (lf 15503777959) (lf 15503777959)) (lf 3359063)) (node (node (lf 1319069) (lf 1053958868151468076) (lf 1319069) (lf 1319069)) (node (lf 42336231399437) (lf 7674593206973476683784) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372022478413690945710) (lf 8191246172719034187814) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 9060024331)))) (node (node (node (node (lf 1335429) (lf 9060401192) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 139653010145324) (lf 12013854883) (lf 12013854883)) (node (lf 16040730831) (lf 7305766411889671651336) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 8191237171017337569328) (lf 679987) (lf 679987))) (node (node (lf 79174300680324) (lf 139646433148939) (lf 79174300680324) (lf 79174300680324)) (node (lf 4228259887) (lf 1144042956669141044) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 7674593209172499939340) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 14161240211) (lf 981870486714155036) (lf 14161240211) (lf 14161240211)) (node (lf 12819259563) (lf 1035953273654001764) (lf 12819259563) (lf 12819259563)) (node (lf 1013431976714764496) (lf 7305649325995941199894) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244337)) (node (node (lf 88521223397517) (lf 1117012562409111592) (lf 88521223397517) (lf 88521223397517)) (node (lf 116561454579844) (lf 5903624711100845686792) (lf 116561454579844) (lf 116561454579844)) (node (lf 130307900137643) (lf 7305703376888051138596) (lf 130307900137643) (lf 130307900137643)) (lf 3359079))) (node (node (node (lf 4630585349) (lf 116553870049291) (lf 4630585349) (lf 4630585349)) (node (lf 15302172834) (lf 1116992771199516724) (lf 15302172834) (lf 15302172834)) (node (lf 131955422773392) (lf 8191291192222633558024) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023543) (lf 972886383511928902) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 1117019160485757030) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 1144037462869262390) (lf 16040452263) (lf 16040452263)) (node (lf 12765570287405265141786) (lf 7453376395475658784780) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293453)) (node (node (lf 10256777031044682629126) (lf 1008926173768138780) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1432213954964602910) (lf 1103490769484300296) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1876069) (lf 8191246163922941165590) (lf 1876069) (lf 1876069)) (lf 3260741)) (node (node (lf 2080595991) (lf 119852807651372) (lf 2080595991) (lf 2080595991)) (node (lf 5436399685) (lf 828744803935240200) (lf 5436399685) (lf 5436399685)) (node (lf 62129856929839) (lf 7969930278730879074340) (lf 62129856929839) (lf 62129856929839)) (lf 3408241))) (node (node (node (lf 13221798021) (lf 15032811531) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 1053958868151468084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1744981) (lf 7674512144379207122956) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 7969930293024530235454) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 981870486713892892) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 1026937269984608340) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 6125039689778361270292) (lf 15101305045) (lf 15101305045)) (lf 3277079)) (node (node (lf 14563942549) (lf 3490021416) (lf 14563942549) (lf 14563942549)) (node (lf 12819243169) (lf 1103472079396962336) (lf 12819243169) (lf 12819243169)) (node (lf 13208400242012121219142) (lf 828753601639006240) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391821)) (node (node (lf 8191210140627843104918) (lf 15033008172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99740291179273090748661770) (lf 6125057697579801018376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203907735727) (lf 999900283486847014) (lf 140203907735727) (lf 140203907735727)) (lf 3539321))) (node (node (node (lf 106507) (lf 125353386082380) (lf 106507) (lf 106507)) (node (lf 15771984035) (lf 1144034160575987764) (lf 15771984035) (lf 15771984035)) (node (lf 9002984002601856041108) (lf 6051252709085342334988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884563640382) (lf 7969930297422576746566) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14027202705) (lf 1053928081825628188) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 125359358771286) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612319) (lf 7231916391796985692180) (lf 140202699612319) (lf 140202699612319)) (lf 3211559)) (node (node (lf 85232590831888008332066826) (lf 125351036878888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 1103503967784779846) (lf 13624729795) (lf 13624729795)) (node (lf 16711999717) (lf 7674728328156437577760) (lf 16711999717) (lf 16711999717)) (lf 3359067)) (node (node (lf 15100813469) (lf 15033090092) (lf 15100813469) (lf 15100813469)) (node (lf 1495237412451287052) (lf 7231889363602151653384) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317723713584) (lf 8781623047872106397734) (lf 202317723713584) (lf 202317723713584)) (lf 126452897726475))))) (node (node (node (node (node (lf 155655) (lf 85767678558219) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 123159932780588) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 7305703361494888349704) (lf 6376005711) (lf 6376005711)) (node (lf 16175194321) (lf 7453376411968333201450) (lf 16175194321) (lf 16175194321))) (node (node (lf 1269899) (lf 123159530496084) (lf 1269899) (lf 1269899)) (node (lf 3020251173) (lf 136354475212852) (lf 3020251173) (lf 3020251173)) (node (lf 48934106488855) (lf 7674566187574735667212) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204243271870) (lf 8191291228506517274698) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3422724115) (lf 7822239228152575868956) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841239) (lf 1117018059967332438) (lf 105015642841239) (lf 105015642841239)) (node (lf 1144036915530023070) (lf 7305793440084505690132) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3457321)) (node (node (lf 14698143899) (lf 100061329932328) (lf 14698143899) (lf 14698143899)) (node (lf 1613893) (lf 6124949611188743929864) (lf 1613893) (lf 1613893)) (node (lf 16644882660) (lf 7969885240535582031904) (lf 16644882660) (lf 16644882660)) (lf 3211615))) (node (node (node (lf 1204363) (lf 126452897726504) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1117021358502264876) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 7674728314962298044424) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 8781541988576371720240) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 126458870685798) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 1116992771199696950) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 7674638245168773726220) (lf 16711885013) (lf 16711885013)) (lf 3547567)) (node (node (lf 10182981046450943836164) (lf 8043735265026314502172) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12752142490) (lf 1144042963245973610) (lf 12752142490) (lf 12752142490)) (node (lf 1859683) (lf 7305703369191469744150) (lf 1859683) (lf 1859683)) (lf 3522869)) (node (node (lf 121506572181645) (lf 1053968763756265512) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 7010429355525432049672) (lf 1630279) (lf 1630279)) (node (lf 1071986469458690218) (lf 891813892295540772) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3391851))) (node (node (node (lf 4630683653) (lf 128649974349835) (lf 4630683653) (lf 4630683653)) (node (lf 30239321546787) (lf 15033008180) (lf 30239321546787) (lf 30239321546787)) (node (lf 5839167571) (lf 5682263784414951669772) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 972891881070067792) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302663) (lf 85767678656540) (lf 1302663) (lf 1302663)) (node (lf 11215841098488869093392) (lf 1117009263874179148) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245066907) (lf 8191327223218675843084) (lf 122610245066907) (lf 122610245066907)) (lf 3260687)) (node (node (lf 10134659209) (lf 1026943870812586012) (lf 10134659209) (lf 10134659209)) (node (lf 2089151) (lf 1103466580496564236) (lf 2089151) (lf 2089151)) (node (lf 195719848296484) (lf 7231844337501482516506) (lf 195719848296484) (lf 195719848296484)) (lf 3293511)) (node (node (lf 6375858207) (lf 131948911951916) (lf 6375858207) (lf 6375858207)) (node (lf 5973270537) (lf 8191029983444245594120) (lf 5973270537) (lf 5973270537)) (node (lf 69826438324271) (lf 7305676356389798494246) (lf 69826438324271) (lf 69826438324271)) (lf 3391859))) (node (node (node (lf 581639) (lf 128649974415371) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 125351037157428) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522515988) (lf 7674521151578461880332) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 206716307161176) (lf 8191246189211708604484) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5436088337) (lf 1080949679992438812) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 1117015867118256212) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364451415) (lf 7969714097152671875092) (lf 69825364451415) (lf 69825364451415)) (lf 3244315)) (node (node (lf 14563942537) (lf 125351036813352) (lf 14563942537) (lf 14563942537)) (node (lf 12752126112) (lf 1103490771497566246) (lf 12752126112) (lf 12752126112)) (node (lf 15504007367) (lf 828759099197227040) (lf 15504007367) (lf 15504007367)) (lf 3244369)) (node (node (lf 158331889238032) (lf 136347495530540) (lf 158331889238032) (lf 158331889238032)) (node (lf 981897982089117834) (lf 7674584199774221926408) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203773452495) (lf 7453367402570055188518) (lf 140203773452495) (lf 140203773452495)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 1116978478555529244) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 1117012562409111596) (lf 3422871587) (lf 3422871587)) (node (lf 7449731147) (lf 882806691161735176) (lf 7449731147) (lf 7449731147)) (node (lf 16175177905) (lf 891813893100847152) (lf 16175177905) (lf 16175177905))) (node (node (lf 42334217805837) (lf 119855827861590) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 1080989262411497524) (lf 26941055082509) (lf 26941055082509)) (node (lf 65427317907479) (lf 7231862344203410636812) (lf 65427317907479) (lf 65427317907479)) (lf 3162371)) (node (node (lf 10403094675) (lf 8412535038512355262492) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1026943874973335642) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025179345) (lf 7674737328758622568468) (lf 123710025179345) (lf 123710025179345)) (lf 3244331)) (node (node (lf 18143888236565) (lf 136347495530536) (lf 18143888236565) (lf 18143888236565)) (node (lf 6778626117) (lf 7305541231908302716936) (lf 6778626117) (lf 6778626117)) (node (lf 61030076801099) (lf 8781623044573571514400) (lf 61030076801099) (lf 61030076801099)) (lf 3514795))) (node (node (node (lf 1597587) (lf 136348502523944) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 954863182198259764) (lf 29140078370853) (lf 29140078370853)) (node (lf 7583965261) (lf 7453376393276635529224) (lf 7583965261) (lf 7583965261)) (node (lf 1859795) (lf 909834889216999492) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 139653010145291) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 981884780365398070) (lf 11879702695) (lf 11879702695)) (node (lf 52232909905995) (lf 936849886958714892) (lf 52232909905995) (lf 52232909905995)) (lf 3227913)) (node (node (lf 117108525670547) (lf 9371900838335818137628) (lf 117108525670547) (lf 117108525670547)) (node (lf 434221) (lf 9372063010803357253738) (lf 434221) (lf 434221)) (node (lf 7181459523) (lf 936849887629803542) (lf 7181459523) (lf 7181459523)) (lf 3244351)) (node (node (lf 990878240020267148) (lf 1117021358502264872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6912925767) (lf 7969660047360073564168) (lf 6912925767) (lf 6912925767)) (node (lf 16175177963) (lf 7969849213937586257956) (lf 16175177963) (lf 16175177963)) (lf 3539307))) (node (node (node (lf 11074084997) (lf 139646432804875) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 131948912148532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839151171) (lf 6272559594774731063308) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 1071975470918910040) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 1116978477548240924) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 1117012562409111628) (lf 16174686383) (lf 16174686383)) (node (lf 999920078253867162) (lf 6125012668180596998164) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195157)) (node (node (lf 12416458903) (lf 1144037461124431900) (lf 12416458903) (lf 12416458903)) (node (lf 17114325151) (lf 1103489670777962516) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 828753601236353050) (lf 15906676901) (lf 15906676901)) (lf 3490121)) (node (node (lf 14966595743) (lf 123157516566572) (lf 14966595743) (lf 14966595743)) (node (lf 5973352457) (lf 7674539163777948139528) (lf 5973352457) (lf 5973352457)) (node (lf 110621361574202983892762670) (lf 7969786164642314584102) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3252619))) (node (node (node (lf 1630343) (lf 139646432870411) (lf 1630343) (lf 1630343)) (node (lf 1333091880732491784) (lf 136347495612468) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 119311307530437) (lf 828747003226963980) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007277) (lf 8191291225207982391364) (lf 2007277) (lf 2007277))) (node (node (lf 11879456909) (lf 85767007666204) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 9150621005030519259220) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913288357382309134366) (lf 7674584206371291693076) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3178785)) (node (node (lf 972865490509791368) (lf 139646432804904) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 5033730115) (lf 134703463465030) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 882806692772347936) (lf 16040911015) (lf 16040911015)) (lf 3424597)) (node (node (lf 1319071) (lf 123159530078252) (lf 1319071) (lf 1319071)) (node (lf 8634058124478159274122) (lf 828753600028393480) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 7453376409769309945894) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 100059182333963) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 128657893703724) (lf 12013838499) (lf 12013838499)) (node (lf 14027448523) (lf 999900281473581064) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 7305793455477668479024) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136196747268) (lf 125351037157387) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 1117019159478976564) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 828753600296828940) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260675)) (node (node (lf 12013723795) (lf 9371765730346996776988) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 1144037465285181530) (lf 16711622839) (lf 16711622839)) (node (lf 123709890961569) (lf 8191327227616722354196) (lf 123709890961569) (lf 123709890961569)) (lf 3440941)) (node (node (lf 2214830093) (lf 1117009263874179112) (lf 2214830093) (lf 2214830093)) (node (lf 125908377182403) (lf 8781280757807751200776) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545428901930) (lf 7674593222366639472676) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457381))) (node (node (node (lf 872488965) (lf 100059182366731) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 1035927976698888244) (lf 55528894275589) (lf 55528894275589)) (node (lf 132506252353681) (lf 8781541966586139164680) (lf 132506252353681) (lf 132506252353681)) (node (lf 2040053) (lf 1071964475802632260) (lf 2040053) (lf 2040053))) (node (node (lf 1187979) (lf 1117018060974129252) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 1144014369366655030) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224275482) (lf 7969849200743446724620) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195149)) (node (node (lf 954848892909928580) (lf 1035913683047989276) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216672815) (lf 1103473177297993736) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789603) (lf 7674728322658879438870) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 2214846487) (lf 5100699692) (lf 2214846487) (lf 2214846487)) (node (lf 126457193447558) (lf 6051207670890045292552) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 7969885242734605287460) (lf 1957999) (lf 1957999)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 5771788299) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 123159530078260) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569923) (lf 7231790286609372577804) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 8191237178713918963774) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 85767007600668) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 1117021358502264908) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 7674539170375017906196) (lf 15101305051) (lf 15101305051)) (lf 3162391)) (node (node (lf 14564139159) (lf 9371981903129110954012) (lf 14564139159) (lf 14564139159)) (node (lf 140200551833775) (lf 1103490770423824406) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 7674737332057157451802) (lf 1892455) (lf 1892455)) (lf 3293515)) (node (node (lf 12819095703) (lf 1144014369366392876) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 7231844327605877866504) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 909828290939273254) (lf 132507192090799) (lf 132507192090799)) (lf 3449251))) (node (node (node (lf 9740061023700435124228) (lf 123157516566539) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884478223274941366282) (lf 1053962166686400564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 7674539165976971395084) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089087) (lf 7969903275824812474438) (lf 2089087) (lf 2089087))) (node (node (lf 14026940553) (lf 123155771719708) (lf 14026940553) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 1035947767908483158) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862863) (lf 7305658332095684329492) (lf 140202833862863) (lf 140202833862863)) (lf 3326241)) (node (node (lf 972878685320413320) (lf 5771788328) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 13624713411) (lf 1103500669115629636) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 7305766425083811184672) (lf 131407143297191) (lf 131407143297191)) (lf 3408215)) (node (node (lf 15100813469) (lf 1080980466318344236) (lf 15100813469) (lf 15100813469)) (node (lf 44535388872717) (lf 7969741112153366380552) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 8781541983078813581350) (lf 1974385) (lf 1974385)) (lf 100064618266635)))) (node (node (node (node (lf 1597573) (lf 119855827861544) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 1117018059967332396) (lf 15235080355) (lf 15235080355)) (node (lf 13893198023) (lf 7674701293364533772296) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 7453376415266868084784) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85771571798154) (lf 123159932780555) (lf 85771571798154) (lf 85771571798154)) (node (lf 7449485359) (lf 1117024657037197364) (lf 7449485359) (lf 7449485359)) (node (lf 8120901719) (lf 7305676342096147333132) (lf 8120901719) (lf 8120901719)) (lf 3326211)) (node (node (lf 7748434236364146507923) (lf 1035913683047907356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259547) (lf 1144039664711090276) (lf 12819259547) (lf 12819259547)) (node (lf 1013431976714764448) (lf 7674584207470803320854) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309873)) (node (node (lf 121506840682651) (lf 125359358771240) (lf 121506840682651) (lf 121506840682651)) (node (lf 125357547602052) (lf 6051198663690790535176) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407411962027) (lf 7453277329477995986980) (lf 131407411962027) (lf 131407411962027)) (lf 3408231))) (node (node (node (lf 1409392645) (lf 119852807585803) (lf 1409392645) (lf 1409392645)) (node (lf 125355399856260) (lf 1144014369366392884) (lf 125355399856260) (lf 125355399856260)) (node (lf 1080987069898670224) (lf 8781587002582412951560) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523817079) (lf 999907981276201030) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695889) (lf 1117021358502264843) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 9150611981338590085174) (lf 16040583343) (lf 16040583343)) (node (lf 122610379350219) (lf 7674737324360576057356) (lf 122610379350219) (lf 122610379350219)) (lf 3326221)) (node (node (lf 10256777044239291965446) (lf 8412697168098940895260) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11732696719070564040734) (lf 1103496267042521096) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 195719848542276) (lf 7969930271034297679894) (lf 195719848542276) (lf 195719848542276)) (lf 3293509)) (node (node (lf 4228112411) (lf 15032811564) (lf 4228112411) (lf 4228112411)) (node (lf 5973270597) (lf 7231799291609604079624) (lf 5973270597) (lf 5973270597)) (node (lf 69826572574823) (lf 8781587017975575740452) (lf 69826572574823) (lf 69826572574823)) (lf 3441009))) (node (node (node (lf 1105927) (lf 15033524276) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 1080980466318344244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933972369429) (lf 7969660049559096819724) (lf 48933972369429) (lf 48933972369429)) (node (lf 1144050661371723958) (lf 8191327250706466537534) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 2214731785) (lf 123155771654172) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 1035944469373567060) (lf 12282388627) (lf 12282388627)) (node (lf 15101304989) (lf 828750302298767380) (lf 15101304989) (lf 15101304989)) (lf 3293463)) (node (node (lf 12416360585) (lf 100059182366760) (lf 12416360585) (lf 12416360585)) (node (lf 12416589985) (lf 1103489671583268896) (lf 12416589985) (lf 12416589985)) (node (lf 13208400242012121219110) (lf 7231871362397781671968) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440973)) (node (node (lf 1318945) (lf 125351037075500) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385855918090) (lf 6272631650169745866760) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773485287) (lf 1071957877524906022) (lf 140203773485287) (lf 140203773485287)) (lf 3187075))) (node (node (node (lf 221195) (lf 125351037075467) (lf 221195) (lf 221195)) (node (lf 1053937981793255562) (lf 125359358771252) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9003002017000365523092) (lf 6125039685380314759180) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563509310) (lf 8191291226307494019142) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7674638256168252833928) (lf 1080949679992504348) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091735) (lf 128657893703766) (lf 105015777091735) (lf 105015777091735)) (node (lf 1144037465621479630) (lf 7305703368091958116372) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3227943)) (node (node (lf 10404368998033136959498) (lf 128649974415400) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161600707) (lf 5460866824533992112136) (lf 14161600707) (lf 14161600707)) (node (lf 16712081639) (lf 8191237162221244547104) (lf 16712081639) (lf 16712081639)) (lf 3391835)) (node (node (lf 1319057) (lf 125351037157420) (lf 1319057) (lf 1319057)) (node (lf 1495239061920055308) (lf 7305676339897124077576) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792661942320) (lf 8781650069469870669862) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 136348502523915))))))
set_option maxRecDepth 524288 in
private def p30265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6d47d94f8788323e1a7b3c06d1ecd3b8e0448ee29dc302247704ea580de3a9275cc0fb1d710f9e04583e681430214050409d810a027212cc06d04b10fa604583e887db022c1f6426180da098212ec06d04b9096e036825a84bf01b412f427f811209fa23dc63b08f5051603581448137021404d409f810a027a2aac6390aa9120631d848088fb18ec23e44798c7611e223fc63b08fd19b631b866c9d2f021c74b418b810e062a1dbc06f076d0ee603783b8876701bc1d94ec586fa3b1275ac04f1d693ee607b8f449d2301b47484fb7857e3d8a385c70b04ed3ed67ae80769f6701fc082818f02f53d5e0708f569f630a7407282c69ee306fc03282ef1ee13b062898ec09f5f15441cf4fad8a3611021ddc06f07753d662e9868a8e671e2c39947598e6a1d62371c6b50fbe1b8a122c24504a51b0603e80db051e0104048469181ca020c7ac86910d813eae081813a9f53021c0ea8f9e9f4f18241694fa584663a8a7d1c213057a3e6e0368f9a8d8f00c41d140b58d8e02d27acc4031eb101e6011801d00f13e8607e841901a53e7e07e8f9d8836034a7a7cf4f01291b4e3da86d29f3715bc12d4f9981023d6a7cbc6e50e813e1e0368f869f2b1f1c3cf4f6b9ed6079a7c1c3711f051c7e38f80b49f2703f44d94f3f8e821d4e3f087529367022415680d287d7022c1f549ad816a3cfc09e43ef81160fba4d4c9a9135a17044d94f9180da0abc0694f8f84060d9a7c5c1bf00fe3e2a7c6c41b0a0d1c0e17787029f1704247c4c2ef1eb53e1e2ba83b88d971b2c05a4f8580c204f27c1c59107c13e0636080b49eff184c2204f7d848a093a3e3c7e30f8e187a7bdc06104ca00ec03b471d8d5e1c727a3c0df04ce0a6c3814f3383663dea381c0611e8e1e2c381824d001e00147994f4780c21acc36f8f468e3f1c7c1284f7b8cf20cfa398c7b50e613de630982d29e6f02d479b81e69eef1b6c37347118f161c423a4c7350e913d3e7a780b49eeb01547b9c21504751b0e36180b49ebb3d740f046e984261ba27b8c10902753c660368f189edf11242324275810209d27b6c06101be06dc0f0813b1ed71b6c3794f698ed21cd435f46bd8e221e2c35e4f55810a03bc7aa46a18d421da27b3c2af04b11c1e3e187068d4b1a943b94f19855e3c623bfc7e30efd1f563eb87d48d931b2405a4ecf8ef61e3c3f7476d8fc61db2385c70b1d9e0b1a7b2c1fd06cd068e07681a28fcb1f9c3f2867e9ec710740694f618fbe1c2a7afc20d0ab6094a37fc7cf0dfd3d7637986af8f9e1aba7abc06504ce3d5a7adc063016a3cfc0a04f5981d202d27abc03900ed1ade3f086b69e433c841644f2b8c3e3cac3c84f5580aa026a386c7e10e191c7e38f86fe9ea707f41b44f4b80ca3d2a7a8c1b5032202d40498f4f8d821f7c35a4f4d81b60a3c16446a1816a1a8436546c58d8a02d23a1c7cf0e853d2e106824e9e930dc424683b09e8f01dc001813a9e8b013c75942cb859602d27a1c08b082e034a7a0cf3f01691a6634c80b48db71f3c36d4f3f8db61c7e3e786c48d331a6436342cb8d920b2c34ec69d0e3d3c762e089c2834702140d18f1c8daf1f7c36b4f2f80c600ec06f8f1f80ee02d478f86aa8dd30aec03682fd04b11b763da86e88d331a6436e813a8df73cbc37d4f3d837a04ea79dc7df0df51b963f086e48d231a4479cc6ef03c53cde78f86ee9e6b1b743da87009e6704ec03b8f318dae3cbe3ef86aa9e5b1bc4367c7e10d9d3cae3f387c49e531a743814f278b263c963f487a78fc61e9a122c703016a1a74364423d847a00741224f23858e3c8605a871b1e3f1f7c3604f1d80a6026a78dc06d05763c6610982588f8301b415d821304b51a8e35187c09e2f18fc783867c9e2b007c018823a9e2701447544f1181ea0b4a74dc63f1d353c3e31f86648d531f9435487d10cc91cb62ec86868d4f1a9c3964f0d843a087c31a4f0b8ee6199c352c6a50fb53c1e78387e49e131904331467f8c7e19fa390c7e30e413c1e35487d10ccd3c1632b8637062e19b2781c63f0ccd3c0610c80329dff192c33f47298fce1ca277ec1f3026606aa77dc33111c13be622484669def238419889c08f931f2430f476f8fae1dba77ac6530d0d3bce27b8ee49de30d641ad86150ce619ac2924eef8ed61df63f3877c9ddb1df43f387d09dd707f42924ee989261dac3bac7e70ee93b9e193832905c209fa772c2d1059e034a771c223057209fa770c2b504fd110e3f287e70f7510e621c80bf08853b7e24d8edd888e119276dc01b005e0e7276cc217042a0caa76bc32706563b560448215056e09fa769c347064d3ac61be8eb09da3022c20f837d07dd3b3e3ef871a9d9b1d14765c7b50db90ed61da8ec98ace15c431a4ec7818a032c0194219842e086431a4ec580de107c1d94ec38852034a760c41b1d7f073c2804ebd880610ca75dc6370ca619b275cc5131d6f106c2204eb580d203d403c4eb380d201e2758c08b083e0f9a757c5190ce93ab628586749d4f022c1bb8ea69d571064281c06f06ea0ed227fc503019e13fa754c06901ee01e2753c41707cd3a9620c83b29d4719942a08ea18fa61e4e3f187929d3f0f5c25d4e9d8c7e15e42db8e9b8cca19f43e88e998fce1f9274bc11d03153a5632286669d27114c22a80329d23086c15a82609d1f113425a4e8d849609aa745c3af07a1) (ReplayFast.packedGroup 6 0x42aa872c58d04fd438e323867ca1c303e486fc1cf01a5437671983cb1c8d436e21383b8a1b30ab413f82d30b5e169286bc613083210f23f2c7e50fa1435622484b6a1a7151c7508664a1a314ac2a250cfa17a034c043832a90fb0e341c8887ca19b17f4865c6a30fb143261f385aca18f03ec0768c5c99f70a6c14f8cfaa18b00dc1f98092a18712c41ed47e3850a1f8a860c0e3080626b213cc20d0b2209e27dfc0471f7d42fe2c885caa17b022415b80d2a177040c0848c469eef1a4c35649ad80c626b20bdc1bd02f63ddc09e50b9850a083413a50b780ba154412050b580ba00ca29dc53b0cba18d213bc29904160a0413b50b381a202fc03c825aa163074408a8144a127107c8494f41836e3d0409f50af8b2a0cd41388324a15b1e143f787830f5616ec2c986170cf542ae077809c8b8b0d0416d832489d313a42e2867aa14f429c1b450a980960272848c20309ba4242853cff30a49429629485409bff092c2df8dfea14712a426f851ea143137433a509f89ba11e284ec5bb0cf9426e27883e8a133114423c50978b5e19d284ac31b0cd9424e1be83baa123149428f83691fe60d92847c53f074b1e543d4439b8736007c1d2508d80ae422e1bb839ca1131364228847aa10f1f4c78150858eda1e4c29f861908c912f627384bca107111c3b68464a103114423f507f8c7219d283ec185035d41ee2dd8596a0f314cc2d2507783fa0d9283ac7a50eb541ce3ed8666a0e3136c837c185099d41b629b8535006541ae22884cca0d3020c0408596a0cf188433a5065886e1482831c5dd01a507ee0fd81ed01a54186099847aa0b71eb43b0905aa0bf16c433a505d868e1a2a82dc42f07f541660b181aaa0af0ae482ac21504fd218e041808120952116422832f10c5414e3ea87a8a0a31a04193504f868e1a1a826c41b086e034a825c52b0b31412622484ba8e8f01943a387431e52411e362800b049d4116041840f0f1d410e00d823aa0830dd41d94f959f2a157a81fc0f1207b015c04d503b80b2090281cc1cf01f63e7281bc063091a1f247668140a06b0654048433b853a0cea819c5390b4940c614e86c9205f1ccc19d502d81b60fd402180948fc7036c1fa80430fc540ae26f81b0a053386c71183cd1c2d386e1e083c71c35409e025809aa04b0acc305841d0bdd408e04384f709e6034c010818aa043131c74b501f81223f067e081e2a03b03d480dc0511d6540660e182ef0275405e1ba8fe09fcb16c47f2501585a6034421e50138a2a19d2743ce87080e104473a4e879d0e101473c50118cee141a807c63b0ce940362708674a0170e041bf8634a013069404d50078f1213ba802c4190775400e3c084b4a003176c3424fff8aa2017476c82408df708247bd86fb04993ff603581d701a53ce636b8f389f4f0acc7d34ffb8c2610f2308c6110ce93fe6068843a9fef1b9437881e09feb0d140694ff38562076c7cf4ff183b63b0a7f7c5f30be214e42d54fed8baa034a7f5c10d02893ede0eb806b1f6d3fa60f180931f831adc378473988523f021b9c3730e713b0e15f8ec29fcf10941dc4fe58a6616aa7f1c6d10d713f8621283b29f831a0c7e046bd81ca065401f86bc9fbf0fdc04946bd850a1af27eec03700ed3f6e09e8f3504a53f6609e8ecb0d2d3f567e98fd49faf106421d4fd581da10f27e9c60d0ce93f4607881a701353f3e1ba839c9f9b00c41cf4f8b841a0a647c54fcb8c6e19d27e4c13d0dae1b327e3c04b01d63aca7e2c48d02813f0e3c78f389f830afc2f94fbf88c6049a7d9ced904753eae09e8f7702f93e8621385029f173d5c3558f6104f13e162a883a09f071b947d94f818efa12d27bec375073d3d7e078809c9ea30dd41d046bd81221af413b470b81020a04105870a86f70dec1bc86349e9f015404e4f4980ee3cc479e4f4781f610ea797c449071a11923f3c6fd0e1a09e2185c30b0c5a0c4a385c2990e151f8e03e8f4e8fc301947be471f80ca1c7a3efc0d91ea10ed603783b48faf06dc79747cf81063e0a3e6c2a71f151f2e0338f5e8f9310347a447c5836e3eaa3e1c06f1f411ee60db8f848f6f06dc7a347b580b208ea03bc06100ed05ee03f817a849b0194126409580fa025204bc07d012d09de040827682fb01fc0be417f80fe05fa048c07d01210f7604183dc8763019c1d8425380ca094a127c065049d094603282508283018c0a0413d80c604f209fc063027d04ee031813a87b7020c1ed43df81060f7a049c07d012509e6040827887c3020c1f047b18fae1f223d0c7d70f411de63eb87788e571f5c39547958fae1e523aec7e30eb91c563f187148d2b1f3c34a46d18f9e1b423c7c7df1f011a3e3ef868e8ea31f7c3d847378fbe1d42393c7370e4d1c6639b87188e131cdc38447858f1e1e123bdc78f0ef51dce3c787728ec31e3c3b0474f8f1e1d3a1b9c7c306e51eae3e187aa8f471f0c3d1474d8f861d323cbc7c30f2d1a7e3f3869e8f4b1f9c3d2479d8fce1e7239ac7350f711e3639a878c8ed31cd43b4478b8f161eda3c4c7b50f111bd63da86f48d271f8434946f98fc21be230fc7cd0c3d1ce63e5861e8d3f1f1430f43738e720dca00ac69f00291a6e34d80148d2f1a5c00a46958d2a0052349c69300291a3e34780149f7b037c7dac0611f693eee0df82a306753cf608480631e793bf62708efc9f67)) (q (ReplayFast.packedGroup 6 0x914284850f094a2eb48de91a6848b12640358069173206dc0368ba117622cc406580c700de017c18987fb1126141428088ab09560ebc2458491075a114426c88a708fe19644588bad01ce198c3e987930a4e18d42bc82d50d061f1c5d38211054e0bbc1224527870e149c2a4853f11452ece0358069173206dc06580b9088201b45d0806f1756017c309912717462ecc67d80e50826156c8ec83b1001a00444d651d98e8a1d0c76586c5001204f2136c7230e0e09b28ebc74f0fb547560b18c12a3a719d48e8c0c90172183c16947df80fe1f7a8e7c7530df940ee15387029b9f154481d4da39b4609941348df90c26373a6d1cd991b7a099c3098da2969f009400b863b0c720e845a751cd806e3c7a8e5c2671c193e1601280171f09460640d9180a393032c05c806f087638ea8e3c475095547162a89184a38702e400b809aa383063404d4fe3832a3f8a8dfd1bf1a92064c64251bf832a063c63951bda34219d2352c6690d4a3b7a8ddc6d7027546e62a68674a36f009400b839ca36b18fc33d51b385de0a9c7a051b188de12aa8d7c45109b2058c23f517f819600948bf50ed86e20f6a5e4c55b0b992e6e0de90ec9707136433a4b8197022e745bf819117352e065c08b8303262f225c0c195031e2e028d5c025002e15341cf4fe381263f8c093517f8b5e0fa2728c2a9053630643048c029c9b468c60843138636394425391ab235e0c4c0378e4d078a38fa726c0cb018e01bc01280170a0a45fc72683a1234546be189806f00da0f146ea51ad836e1e3a8d5c0cb018e01b40348025002e46ac5f78c17181e14141d0917f1c9946ae189806f00d20ef460851a780de469c8d4c3c50796341a8d3c06f00d246965d583bd1751468e1e283cb1c5939367268820a343009400b854d0741394672891a1062601bc0348c41078a3a0a8d0d1a11041394618d8e50a3433c148d0831300de01a401280171c9a0f0c1e783c9073e308a726c57d1c9946868cd8312a32b0b5c8ca519f80de01b40348bf3233b36541348dcaa33701bc036806907860f3c5f94d9780da01a45fa8d9704d237328ccc49b1125465e03780691886156c61951958a5242943278f2a9c9b21d412588a69133156c131882686270c6c189487190ea229c125882086270c4c728806b00de01b47268e3f1a663774243866d0caa195c44c887104962072728c0cb018e19b432985049163032c446c0b908750c4e33583130196031c03685051bba0c4c44680c701961414335806f1c92449c71f855b1ca1223633583130196031c2538505019602e401280171c9211042bf8581111a22c41d083911c69464e26d8185035546463b6846aa31f13841ce5187868e0d9a8c1c4db0ce94606036806917de37241348d929037099c1328d9a8627194c253866b2302032c05c806f004a005c8c38313088238ec40d918f0742460c1d7881ca31f01a4609806f231b38ec8c5c3c11c61206e0348c13019202e413382d31c210c4e8c386530afe160440d9185004a005c1d0806910460c4c44688b10722303c1328da48627009400b83a104960c4a411c06f00d230441328da68627156c037806d00d601a489c83af0d060c4c438481b804a005c1d0806f103a206c4138823075e0e44716518980de01a460882671c1d461e06580b900de01b40348025002e37546ec8bef088216041d083c11ba5461600b80230481460e2be8826a3031a147249127819602e4893517f80da01ac1a5830a867706e419d517d85361f828b6c2db064d1b8e06e81c1032612c47ef86e322d945ee10491798552093a8bbcec7077545d621383baa2e715d487a5171817e02f434185f4a2df0ddc1f3516d820a064c0be516b8cb61a1a8b4c29f01b61b128b3c4b102fd45960de81090281458e03181c50d9145862648eb0a2bf0a841294fab837a04240c78faaa2bb0e6402c8554a2b71eac3c15159862a0d928abc06b00d2080c0b7515580da096c01480d2a2a717648a8c6590d09114e23d848108a60e7a8a7c391229b14ac29f514b89be14828a4c65b06961a228a3c38f0a7d451611982e70e461c943cb87730a821864233514387224212230c61908c215128a0c673035a06ac029809ca27f1d843cc508fa11e164a89ec5b90a5a164a89dc057014144e671b8c190782390289bcbef1ba644d61e08dd4a26737146eb85911bbd44c6253866c8e5b1964396512f8462151a896c24b1f2944ae21785faa253022c04384db09a1449e3038440a24b080c0b8512384060da2890ce990cf9447e1c9911d8c3e446e3b9846499bf16ac2d685af0be5334666f8cd10322314a88cc5b70d0d445e3228664a22b17343c586c8a227336c0c88c4aa22308c4887c52b0a8144361eb84b4a213022c04384d92211442e1eb8598a213114426947dd8ce606b2353c019005208ea2b2c5650c690bd632282f50cce1a9c3ee510783ea0d92882c085010e137c881c1f7035931de0ca818f18ed440606180b705a543fe2e986149913064c64450fd856a086c12d4f319e6204ea87dc2af21e9265602b809c931326541c78988844308841118634a1f318d4111832aa1ef020414c86c8a1eb084c12d4f3f88160dc41d88f3f07c143ce2888504887f03f421f50f180ca082434750ef881e0dc42ad83b0a1db04244d650eb810610343c750e981b603945c150e780a6) (ReplayFast.packedGroup 6 0x149c5f68d11079e343a5f6c3c7078a3452293c06f00d2149c5d54899819602e4037806b00d222645a08e471822305459c83bf0c22303c5f684409c8f2d0406580b900de01ac03486130882391c71e8b6f079a2fb47164e47968201ac03483c1078e2ddc7198beda3562de67578174968301bc5a08b79078e2df61e28e4696f338f45b9c3cf1c75226612284e5019602e403791d30742056c72b851f1efe22625a1cb7b079a2dca44cc899078a0f041e38e6c91332de41e58b72911301ac0348bc5091a224a411c06f00d601a46198bc1090a224a122c2451046222444c8b7d078a0f041e38bed168530e68d5867497f3032c05c8ffa97db30e4739850b1cd92d0e44c8b7d048a208c4448b42970b08343f04b4387820f1c5bb8e3516852dde1d08b7696870f1c1e28b431c8d2df61228823111222640378b7d17da0f341e78e63170a38ea5f6c06f1c7a39f41e58b851cc92f4e1508f4a96fb2264444806f17a6208c1228b7d0a26361c06f806d1be6008c5f68f7b0f6a36da5f6c06b00de34ec2898d87036e037c3588bdd8dea079a37dc2650df52f4e44c83cd104609144448b7d0a162e5c0378bd316e63f4a5e9c3a11fa52e5e06580b908792e261608267233d2df606580b900de3a0c5be83cd079e399c73f8c39115122664448823048a01bc034889916822e246198c3107922e146114b89968201a45c48c3b077a2e146144b89968201a41e183bf170a309a5c3c7e51e1d2e1661c8b4382b614925a0c06f00d2304460a83c318252266411824511122d0c5a0806f00d22f4c44c917d171e0efc5c648998172032c21e806f00da01a4012801700460e7c8be8b8f170e184c3038dcf0af62e245cb889917092f4e5a080b9019610f42fb851300de01b4035806900be008c03e918517e62ee45e983bf0c26181c0db80d917e22fb45fc8dcf053e104c5ee828f059546165a080b9019610f48c283a123563ab28c2c51300de01a4309860723224614611855b185946160378069077e461460351918a2601bc03486130c0e464460283bf180d4646046807d00de01ac034805f053643a48c28c23177e2f5c6168487036e104c4d691d900220ec28c2c069011a43a4037806b00460efc0218bc117b206dc8c2901f051e1ed45f15185818e01bc0348021002e06340c88137179a408484f4b418172032c21e850b00d22d047e9517d802e3d7a72bc06f00d22d0459e83bf167533ee131917c99df177c34343a1804a005c31d863907412d0e0378069188230d41df8c2b168630e6012801708ee0e725a1c06900de30d462083c3187a2d0c71a48a99fa610f2444c823048a01a445488890a1e30e2444c8a9048a01a44448c3982c6305a444c245104622a467780690a1222241de8163094a2ce48de8c0e911322a403491d5048921f661c83f5172521e643e8879071e2222677c8a919f60912454c823048a22a46774e358cea387606580b91b47183421e48a987820f2c1c3806f1152143c6d148a980de22a2677c823048a01bc012801719de143c2848163094a38741d091a120fd38768d18e309c3735cc1e28d709bd735ec1e28d7c9b47058c71f4cef894a33ba68bce5706b23872677d1b702c638d2443cf5d1ef5216e718850f1c69208e411885b114e0ebc449485b90b60c4c12291c7048a208c42d8887019602e4036806919de2fbc60783bd18261104309857b18062084131918517c133be122816310b5221e1e280cb017201b40128017110e058c23a83a11f0a15ec22088211bb209946d4488787820f1406580b900de221c22088a982c64632443c06f00da20840b1918d1ba6184c8e5485b90b6221a43dc8a9085e21ea443c823062622ac06580b900da01a444384a11a2e2fdc6778c29077a0e4461d8da3114533be18988ab110e12841c38cef0cd1368e22091270af6465c4534d17862622ac44384a110460f1468b80cb017201b47c28da3088237e4686cd0d1b79368e0368da29a2f0f041e280cb017201b47368deb0882184c67c8e1a90470c4c4558245019602e4037806d00d2208c42d88870942345c6198df31cca0f2c73e84410c2633e47114d1780de01a40b18c112346472267dc06f00d2058c6084823848a345c42d842d062622ac03780690046221c250882319f633b2411c06f00da058c6ea8f851046208268bc3131156091442d88870942345c0b191c89a2f032c05c8d17088201bc0348c3300da008c6e78da39b46208242dc24502662024198885a9a2f01bc0368069004638ec6f88c3102c633da689c2ef1cb133ee6198cf79b9e34345d84ced80de01b46f9919b1be12ec66db83cf1b690916037806d00d2009400b824519ee2eac5d88d0f234e33ec1cf85511a1a33b267dc24500de01a45d58bb11a1e0f3c68891a716a2345c6894cefa3221f4a5d8c06900de0914689806b17620914034806f175601b467b80cb017211043098cf919fd09161228cfb116233ba67cc267104133be1e083c51a1233e48e28cee99f301b467c8d0d84ca208267dc24507822d3c1e383c51a1a33ec6848d151a2f142425291bc9a1b345c68691db804a005c252839c99f701a40358bb18a1e144c0b7420f8422083c34f4ba78cc61a7c3e84527975e0f0c5d6424580d22ec40358b99174a09145ce8169175e0f0c2438bad0a26224a122c069176201ac59881df02de))) (q (q (ReplayFast.packedGroup 6 0x1ac5e08103037a04f436c86cf04922e3c0c68127008a2f8c05c8f4e849301a4037806b1782040c1248bcd037a3f242934249807e01a4037806b1782040c0368bf3018e00840c5818d024e1b3436886d70d72406409e8c1d014a06dc190809117b22ffc142835f180d084624c908911050056122806900de00541248c31042230cc1e484531845149e01f8193024d123e36886e688a712240378069167a048400b8675234215342294489804a005c26e839c84231264034806f049230c400a8c11048a032c06380b9004a008400b84a5095205a4108850909ae137c61a818b073a0f9c04d8bcd184630bc5c780470dc50846122806900de00545ec8249167a02e400b85210cea13948d08c23042206340ca809b171d0846122804700d201bc1248c3101ce01ac5e081b7020601b45f9805f03c61bcc36886db024e1f14223838905da0bc424987770ef61f1c3ed82110cd21ffc34a438b832a3fa2124c249172d0c4e01f80d91fc50926122806900de005459e8121049214547e94249849201a4035816e849301a4037806b1782144c28d8c35090a30ca00ac0cb017210ec034806f182201ac5e08527186619ac034806f18620914608806b1782149c619816917b20c4c2038489091e039c0db810300da2fcc455888d008e198c3e8820f10f61fec02f85f7002a228c2bd88a710e2208417482490d3100561c7838b08661da400a431380de01a40358bc10a4e30cc12281210196031c61a83130a0212ac455845109b2190c23f8387111b198c8eb83d28a4f1214277c49f062622aa122c06f00d20914293888d09de2db459b8b7702c62eaa5bbc06b00d205a40b18b99173a12345d94b37819613bc05c8b6d088222345bb824500de01b4035806900be005c59c8ba518222fbc5de8c0f08220714246836d224e184c89c8c030ab60ec43a48b3717163f447e94b6d911a2ddc037806916da304460783bd18252db65bb888d16da33da685c06f00d22f5e5eb8bdb077a2f62683c3bd17e92ea65c983bd17192cc660283bd181513be4468b770a4e09142778d0b0a363444598867509ca33d259bc07d0536036c36544ef89de22345bb852700de01a46088c0f17aa0ef428d8c1289df2cdc4468b77048a01bc03481bb1a0e30446078411077a0db460984ef175245f45c54ba9819602e4034805f00fa03643658e51087913be034806f182201ac5de848d0822032c06487490f1a0ec427785570ab619dc5d48c189a2b45f45c74d07848a13940ef852716ee22346888cf51a0d344628a8d0b82c633da683c527111a2cc433a4d0180d601a45df8cfd877a2f0a67bc069234e2eb2598c06902c62cc267ac6731c3a14825f6d0cb0bf52ea630385f296f701ac0348b33177e0ef45e18b518a2a38d259bc88d16ee149c037806d00d22fcc5f883bd17ea1454034806d166e38d2446cb7b0a4e01bc5f68ba9111a14545a88b6f0ce92d4628a806f02c62d4433a488d819622345d4cba907962dec293806f1c76058c6874ccb85de1eda5f6cba907962dec5f68b6d00de38746874bed97520f2c5bb80cb017201bc6d1918c975f0a3c04a4ba996f62ddc293806f1c5a058c6834b7b848a149c5bb83c1078a2dec0b18ba896f701ac665848d16f52ea61e283c116ee091406580b900de01b4035918d1a56374c21e8e570c2638325bdc411019602e4036806b00be34246658cf5087a0714309917d19fa315c03e8e7296ef149c444c017004a0e7c2a6839d08e62222350c6a108652db60b18526969f22c428a8bec9133475c1e84889874219d2411c82318220f347164823878e0efc60745279132009401080170a4e137c26e839d111204dc41148a98c86199a444c021002e04dc037806911122eac1e68d0691130f1c1df8ba88a4f22c4293482380de01a45d78d110782342a293c899048a139403780231682149c4548889104633b45a78e7d079633dc7324b4f80de01ac8cc83cd079e398c69c8477090a220a444c4e5115201a44449199078e0f0c24183bf110611dc613488980da01ac011888907820f147368df91a7e373c2468dbd04ca2072454c15b0a45226612284e5113222a42938b4f16ee2db428e888896db2ddc272848316d92dde037806909ca01ac6198bc1090a2db628e8892969f2d04037806b169e33b45b683cf1a7238842428e4696db01bc67684e500d6008c73e8e231a760f2c2038267053639946e78bb10a3a056c6c387fb0fad2d3e036806b078e0f146fc8d3f1cae38a2454c0cb01722d3c5b683c1078e2ddc4544b6d969e01bc0368b6d1be60f345f68de496db032c05c806f00d62db45ab88a896db22640378b7b16da38d25bdcb4f04ce091444c8d1516f613945bc806f1a0234425bdc0cb017201bc2208d311d062dec7e94e839a62032c05c844107822ddc7e94e7381c2099c14d878f135a1aac00180769c271aac03b4d3191260f1c037806d00d612146938cf91a4534565a7806f11320914036806b1a2a38f46988ddb1c26395e2468e4784ce207268ac06f048a01b403583c71a5a37548c48b79890a20725a7c06f00d601a45a78c11182a2ce41df8c0f23562de44584b4f916209145a784e51a03056c28f4bed874238d25a7c06917d9226603488990a4e2d3c5f6cb311c692d3e44c852717da0f045a78e3497db01bc03580691a020d7c0b7452780de) (ReplayFast.packedGroup 6 0x123411c86e103ee1e3440284eb095a062c5e8819301362e52083c069020e0b245a08c13002a0ef46078b390a4d114e8d580cb017210ec2448674820f041c06f80e101ae00541e283c10df238447068ca308a6359a37cc0cb01723fec0378015078a041c06b8caf01be1be470d47c58172005c04e46f98172005c0fa809a820f00541e2806f00da041c37c918d1bb23dec8e28da88df3091408380150782032405c806d0df2374c7ab8f791c191ede80984408df3091401c810700ee2fe48e29180820f041c16488891681149e012801707130e741cf847323710b263e280cb01720b240348245024201ac0b94239838a083e246813c820f1aac36b8015078a0f041e3824500d638cc7188d2b0206041c28d885b1ade12343dc4107802a0f040368dd3078a38c435587511e76032c06480b900de01a40118441224e17dc30991391c1a104c2ad829f04ce3d2c2e490e51c05005606580b900de0054083820f04720e248d182c91c750e26107806f020e08e41c4851716de30e21c4c20f00de041c0358d2d00da37541c48527066a0bbc18588748a4f01bc707835d1c550e2600a806f041e01b467c8dd48593146c21d4239848a01ac1078069024205ca107c107002a032c05c806f00d6009400b835f041e0e2411c8e231a4e0f3c710843b073e144c2a88e250a4e2de211cc389041e041c122801500720b24081823908a633b47ab844f8d5a1b3c05c8025002e026c1ce818d089d14be7539089073908e61af803900de14bc67682671eae1ab437c91c5176208e465f83cf198108e61048025002e0a3c11c853d073d14be09080cb017201bc0128017235610f41ce839f0c0e160484485510a923a9c29385a5103a2064417881f1056127c1eb8e768593038401c806f00da01ac6918d3b04ce0f3c69c80770d661a742298c6500d601bc0368d230536032c05c8025002e10f41cf85f70aa20b241478d1c88a70e8406580b9002e40247ea438982d2041a1b9c28f012108460e2813a841f041c00a806f042205a41074211819602e46d1806f02d22d0c06580b91d5e10ea107c20f079e0f34731420f9cca0f2c73e4107848a01bc0838d71041e08446b542f588ba0e72176cd7b07963612108c06f00d6346c081806d1ac20d646bb81c3054e0bbc80c902f0dbd083e122806f00d6041c68d810300da358400a8f5705361aac7b086d7203235dc1078211190a46fc19090b91ac908461228015020e0844107c06f00d6346c081806d1ac23d5c35586ad0d9e1adc070803900be049c22e91b71af60e341c4809308a632146b28f751ab21fe48784107848a005401c806f00da01ac10782ed06e614bc05781b7037234b46918d391a4e0f2c1e78f5704ce34d469d86ab0d5a19ac79d86cf236e1174093800f020e093417a84a5115514be00a824501be00e4037806d0a5e37c471082671f6914be00a824501be00e4037806d00d60f2c0f186f30d5e1b4403b85270f6e3d5c691852f1bc91ede037806b1c2e349c297cf850206113e22e812686e71f141ac8373002a113c1e587b7048a1fcc08182ed0a5d1ede037806d004a005c5b387b71bc91fce037806b004a005c5ab8d350f6f463c8e9452f81be00e403781b71eda07847de82ef0de6099472986d11b5a049c22e8f84889f0bb41078015048a01bc036806b1c7637c469c810306b2344c7b6437385da083c122812100d601a40b6816f0fe6005406f805f06e60f2c227852f10121ffc0dd84071f85113e037806d16ce113c6f2452f854e0d640378b711ca6113e43d91d287b30c84704437380d601bc69c806d1be2037c00b802305e23dec11d8db485e306dc06f8f5c85db083c12280b900de005c0c6819505da026c65f42ed848a06540c6806f017201ac00b82ed01363192176c18d048a065403780b900da005c176809b19350bb60db82450206063400a83cb10060f3c0ca80df007201bc02f91c319722d34660887b23a632944078f5704ce1edc38186ab0d5a0bc41768cb30dae0c843dc8c9f01023e2c229878f089e0f64297837290f7009400b887188e60e72407c06f05360a9c1508e1506423802401c18d00de02e400b809b237d1ffe24c84a50952200c402880f088e190c3fdc4930ef641ca3e2c245024201ac034816c841f083c0db806b00de06ec69e824500d20484458850f02dd083e06580b9041e10ea123c6db02061f1412386948dc70aa41508e0a8a4f2e24037919f092f09946ce420f8dc645f400a824500721bc435b842d024201bc036806b00d2017c81585270fe605bc24c84a50952200c402880f088e190c33187d90fa21d343ba83d1092e0e341c4810304921a4c1078c9a8dc7005406f81e30a4f031c0c6802100de091400a8211237e062c26b81950a4e46ac65c83cd1982143c67a452780de2d3433a4211831a470a00ac06f00d209140358c111782040c00a821117b206dc09e86db0de6149c61886e301b23452371c06900de01ac5e081b703c6065468a452780d201bc0358bc1036e040c09e86db0de6039c0f1818d032a470c5c74249832a0922229c081041a1a4a124c0d9012508460378069042205a4619421180d201bc012801704221174231839d18450846034806f00d6126409080c7004208441248b8f08a62f340c5819d02dd114e034806f024208441248b8f0172005c04d806900de)) (q (ReplayFast.packedGroup 6 0xbcc30d855e817318a4311862f1e1a017e157825a802f156c8bc4015819602e4035801500be005c08383c7078a34fc21d80170a4d041e035806900da2f145dc83c3077e2f0c5df91ab17f22eec0838245178e120c8e28bb704c62072122c06b00d22ccc75641079126120c277401780d601a402f8107002a1d44122801702d22ed200bc0cb0172009400b83c1074210ec1c48488848b1d4402f8015048a1ecc1e083a101be0f1401c806b019602e40368025002e10ec2448d25073a0e7c239855123a6347c6948f7b0d5a1adc1b9809d18cd1ece034805f00d62ccc3a880151162122443d91d3177601a4035806d1772009400b839f0aa22edc131882086e706541b9475180be00543a887b307822d441d0c06b07422d523d9c75100d601a402f80151666404c8d58b7a8ea3005402f91db091301ac68083c1078a34da229c3bd1879113e783867a871700fc1c542c9841233ea02fc2c91112017a1d6c50f05e312b428042478992062a0f0c1b701ca26b2064c23b0aa9017e16482f100be032c05c843b0a2a129471a80690c7221e459d405f802a0bc4227806901922cc414d82c9020e05a468580e5036e0914081805f075a114c12381e1031a06548e18ba888a701a4040807f18022f3c1908366875b0054178844f00d2032459882c9020e05a4685824502060ef414d80e5036e01a402f81e70de6091c36d808100fe40645fe8bcb0642306a19dc6df0e660cea1d5c2750e2243da123c6f30dde1b6c3c783ad0279032612380c884df036480f4247802a01a41788245020e0b241d5860908a6104c22781691a1606dc0818017048e309c073826f00fa42ac5c6426f855201a402f869905de0d6460d4247802a01a41788245020e0b241d5860908a6104c227855b0bee19ac0b48d0b0582040c1de836d167e474c137857b0912091c24682391d9a0ec2123c015077a0bc41648069187a14241238820891301a400b807d21562e4a123c245002a0bc402f8247116e0e3c4404453987e0ef4616426f802a0bc4122810705920eac227866b02d2342c0db80690582040c02f84130ab60aa43fe8827117a091c61380e7135a229c24685091855091e154855b0826040c1b68047048e1ecc2e68f0f0fb21c1c13782090d2e3b2c11c9019170d113e03680691a0e2fc2064c0c901720b4a1d5c0cb017219ac30991d10882162c28a907e8753143c21d42f187520bc400a83c10592041c0b4806d07562d3c6af43ab87520bc400a83c10592041c0b480cb01720eac5a78b5f0c2647443db43ab85e20b245a783a905e200541e082450592041c0b48103019602e46b4866b1eae099c14d86ab0dae1d44417823920322e1c6bf8d751066143c34184411b0217dc2098bc887530bc416480cb01720ea428a843a87530bc400a83c1048a0b2408380cb0172017c1d487b9089e110430980cb01720eac2208b6b1fa5113e06f8025002e143c252839d036e040c7b582392032345a1d5c3a108a50ea60db80df05e200541e082450592040c03688b10a1e12941d483ab04722da42298dec8757037c05c80170db61bcc8e081e287530b2428781b7048a040c00a806d236e32646f681951e7208e2178c015078a0f0412280390592041c0b4806d0fee12243f983ab01be0bc41d48de9089e01dc8e991c51b2d113e1e283c100da113c6f443a981be0f041e287f700be1ee41d487c5089e474c70c47c59ef61f12227c0390206113a3dcc1b701be040c7ab826705361aac35786d71e761ee41d783ad208d0ea60db80df07820f143fb810300be47148e98e191eae099c14d86ab0d5e1fd436286d7075a1ee2178c2f1002e008c11d42f182060bc406f83c50196031c0368c9d192609947bd86ab0dae3cec11c87b92032330c1d78cb50a0a45ec3418cc485e319ac06f83c1078a1fdc01c8103032a0bc41d480770d5a1b3c093845d09550ea68e98d9685e3037c1e083c50fee00e4081805f07520bc47ab87c5a3a63682178c19505e10ea603e83a887570f041e28039020601bc036805f1bd6358c3e28c8700fa035c8e28d5b075308241d58f7b07523dda1d5c20904ca01f406b8f7b0d561b5c79d90f1027a0eac057824e8fe7091400a8107059212241e0816900de009400b87f310e237aa3f9c2c910f60b24083866b0fe6138425547f3802a0f041e282450172005c04d8cbb032a2022244c3c5078205a406580c7004a00843f984d70912137c284818b07ce35f47378d551cd612342588faa8fe712941e083c50fee05a43f991d3007202e403680171ada38646e680df036e3e146d082651f6a06340ca809b194d1fde1d08b748fe712941e283c10fe60b0403682671b2e3e146f447f381c200e403b86ab094a0f141e0816900da017c3f991c50fea20746f48d7d075a0a6c8d647f381c200e403b86ab1e761b5c081806d236e0f141e08de91afa36c414d87b904120ebc12742c9848a04848ab82c88df306540c78c788593032c05c843b002a0b241e283c7078239b40368df9048a048406580c711261234744850121123e1468642c9802a0b2424388930a4f0914090915685930914090806b00d205bc083801505920914081806918761014036806917ee017c1af835b181a308414d80e905de070c34c83150fed0b2600a8245019602e421d8103018e02e40348021002e144c62081c50822) (ReplayFast.packedGroup 6 0x170474d4b6f866a2e1a545c97d14ea2a4c5458a35089214b432385c122592db686e8c1496d7007c1204b699dda19925b3c1c906cd2d5e211861496ab19642c148039e1611aa2ccc80302e90e961d285988fcb1f943334b51875e15722cdc52d0b82166a5a7c5bb089d2d3610a855496870e4476f4b418ee61f6c7814625899e189433a4b3f8b763c5a59ec2030a412cee0e480d29673419c3444b3780c63d02599c33112711ebe3d787a89663194c3444b2d857217c245fc63f0c8a28fa45ec05d1f5d125e211849686e703941b9438b81b20e2a45cc07d22d122de0e290369163075481146bd85321af23dbc0850f6d22ae0208bae914f07048b348a383ee428a44dc0dd1fbd224e07e90d6911b073c879417b821205ea444c0fd1ef1220e01f9034897b113425e4881854609d23e7c40b0f9d1f2e15287ca8f93019c3e445ed89b217b240cc21d10311cae02e872a8a4f100c293424783aa091a438c0ef2079092601f824890c70c6c898481381c243a2400c5b120f102e62b480b88e270754810459f8b3e3b8a30bc5af0972185c05f809f013a219c00f83ec8c2f16bc25c83eb07d2219c00f80a08973212442d809c88e71c4c23984b90b5e20ca25cc4730e2620cc30b84b900fa020c2d98713100208f464848018b66204a25cc71308e620cc2d987130972185c339807d010221c4431807f00fa122444080d10846107c13f803104460fb40c284cf18d631ec639862b100122061f583e9070641ba438c8710e25218e11e88131919216e00e801f0f0b09fc06883e88c2f1c4c23984b91102185c078867301da148442d46178c2e20cc04e8053013e2654339807f010616cc19788431106218c41f87ad0f0a12ec824844508fe20f2441c18509a1220625c8881017e0fac1f4801f1092219c0504881813e027400e801f07da0fa4068827f10cf19cc42ec185099e18cc1954813902608cc1178842909302f405f884784fe00c41f444b988e61c4c27284b8906f10a4412c2b901a5204e4128235102520be4178be504ce367a417c26304ca3022400c55b0af2211225cc331065e211c400882f0ce601fc041807d109216cc42188630f5a1d843c283fd09720e1c1c9883f107a1d6e2288597826611fa239c7130b2e11cc30bc32f108d167619a8f6488e7217438984e50ce601fc041832f10e211cc3ad8e990efa12e441f81850c2e20f422884d30b3a17141948837066a0d1c77f884e8c2f165c437886710b619cc0fe8525035a03c48a044738b2e21bc417808300fa0ff42398393107911ce041807d105e0fec21683fd070e216c339807f0102185c2928481213e073c0d1845108e631d42ce8c6c90bb1c4c42e885a90f718b4192487985820d9a438c33110e12176389867310ba21d6101851e90e30cbc400485d8b2e20bc30b885d10ce21c42d8808300fa10bc1c683fb0ebe1dbc76f889a90e3020c03e842f071a0fec3af876f1dbe225a437c8430b62211a433c499105e020c03e839307fa1d7c3ca876f08d61194172846090bb0cbc41e46178932165c417808300fa128c43385b110ba10bc1c783fb0ebe1f543ca853f0a8e185c11a866310952176041807d1172225c217864307f621743314867810601f445f842f07f619a442ec7d50ebd216e19788408b2f20bc2cb832f010601f4040884f20b641ea2cbc32f010602041a3885b10ce1f6c3d6885d2232165a433c4e500fe020c3c284b9108213cc41f485d8c7a194c332884a90b7020c040868b0d1216dc31e86530b2e212c42ac7a910a31f54332483983fa452a2f6c1850bd920d6109825890670cbc424482f865e20e238cc2db06191c5e11985408e271c5c43587190e25209e315866c8f5f1e542a04719906a0b1440a4717810601f42d785b310ce214c43088630f5a1d841c783fc8e2701f4040871310d616bc2d9883510ce218443187af0e320a5411888148e27205438988670b62215441a886110a61c5c118879510430e3c2a34713904e1ebc38c88210e262112410c8270f4e1ef42dc85fc8e2720d4389886d102a01f4040829504622082413c713104e21b2389c815105e20cc2db871310a2191433287d30e2a215443385bb0b7221bc42288598cb2413a42ac07d010221c2419c08300fa02042fe8597106a1ef443387150b62216a389c82f00fe020c03e8081106620ac437907b10ce16c441a886110a608c414a87170e261f543ca877d0cc644bc2a08499070e0e4c30c84bb10aa217442c8451213d21c62d8883510b721841188294906718f431f886f06961a1a417c7a90faa20bc332864510a120be3d487a70faa1ef478785fd10de16dc415c34b22d5209e041913d10c62114410c57d10c1207e11890a4903b0abc12f481985f20972407c21304b920261f38fe4900b1804865866890073fac0bb47ff81e2027a3fec2811f611fe6106915e8fef016409b47f5872643423f9c3310666272237cc6f9191235323e2c64d0c86192459647b981fa03e429147b780d203ac76147b384120a9c126475181d6409a395c551047f085411f45ed88a2133a227c63f089d17ae1ba8ea48a4f0dbc1f883da89df15b48ba44978b420fa2244c21b1dc111ce0cd8e9687434674133849687130e241d088d3046623821d0c22f046223e21c4c8c1119608d446142458bd603442f641078b7e19f43f5872b0f42)))) (q (q (q (ReplayFast.packedGroup 6 0x2f2c653844910cd166e4a9893f0b3625424edc3d507d60fb406880310afe09fc3f4ccb50fd214ac1978a1d13b60e4c29f87910f4a329450a49db93b6166c4f047e9963e2c3c58e859b889214b42e08647194a166c3d487e90f62319c33e4cb5951229fc1108791229d08863d28220978f065c69881971a22356c1fe8cb5178d356e20b83ea996b3b441f583ed01a2033c2118b57006200bc1c2827f196a20e46604cb58b8a3d9c41c818b06560ca431683350af232d26aac32f11d52f1e68883fd032e0f541f5841710722f1c4694d11832e3444698c0c907d9219e19788dc8b3714b4224877f0f4e1f1c82488670b3534466808d111a6235361978a1a9a7f0cbc5074d3d865e287a698c63f1a62345a69dc2d7174d34c62958d29865e3e944b24d25865e281a691c63f1a3f199c3e98793229d34761c990849a2f0cbc5094a09865e2822688cd011a222a1a68ac52b1e061f4c3c987a70a820a1c8254d118c7e29fc29589bf12f608c47514d01951233ee1978a1c9967294c653c3930447088c3b8846499372d5c1f54c67866a0b5419243fd87fa32ca545c03104fd219e138886687fb0cc40cb83fd031a022c1ea83eb07da0344067802f03162e6477380c9066a329a1fec19707f9219e0bc82d506550ff60c68ed107d60fb406880cf082e108c5ab8031005e0e1413f818b01921714195832904b20b54316835d0af20ff42918a8b093214ac64e8393066631e44e54221994a2a020cbcc67032e219c11087850662319e0cb8867044230064dc833311e108860cb82210ce633ec424c34722fe022c345887b0846177442480d28ec309c48254221832e219c110866f9966326a110cc67065e0882230c673095221d2110cc67032e219c6888d011a2a345c47581970cde45fc3398c010442235432582d70a5611843c8869f088e236a230c1970b661d8222fc3930a560b9423087f508be3caa68bc33118cd34560cb88671a2a319a680c19710ce34046334d118b660f546808d150662238c68888ea861b0b6c2e283410cae0c5c244830c9a2b0cc446b4d018b663bea633c19710ce16cc1ea8d011a0e34341c9829320960a2c1438c6685270e4c1494d13803a3d9a688cca50f521e543b04d0d866623ba42dc33311d9088632e808b17321714265885b044214ec0194d019a02065a433c673074a219a685c33311f5341e19988f89a0316cc1ea89c1136e272c29583931a020e4c2bf89c9094231e2680c5b3138214ac59c908e99f7061c1aa84cf0c561a222b1c563049625fa67cc79d0fa133de16b864f0d3d33d6118897e99db132c31a4cc5944e0cbc54d4cc389121c6259ccf1d13951fb654485c11501065e59c819684471e5c8a64197844621740cb87ed0f0a23c265dc9f5065e29723f6c1970fd9238602a80a08fdb0cc43d64197844621740cb87ed1932088c42e81970fda23842bd85811976330619788e8997718e433a84c306520cd465ac32f16e323ac5b888e298cb248c652891e91c3088c42e81970fda32d43f6832f11ae238447488eb1f96130c2e28c65065223543f483350c9619f42e0857f11c532d6197885d11ae2384475863f18ca1f4c333849d11b531963c987608fdb022c1ea890311a623f4632863901920fa4068857b11f6170465287ab0fda438c19a8ee7098619d2632c3d511fa2f1e47788f9072614ac5e3853f0516319242ec4db10b9065e0cb8cb3866232420cbc331032e0ccc83f84d7137d0326018801f0191329629685c10b25065e11183d5032e3294261832906560cd416d8ca7994614ac19987f3139626d43258cb30b8215fc4e14ca5832e3f2c3f94197832e135c1fec333137d065e11183d50cea189c1928ca30a560cd464e83930666272c31f8ca507fa0fe40cb842d194e32ce793867c994f16dc30a835d07362d7a652c75f0f2a14fa651c3331381327619989b6874b12e40c281f50359088e1d28c9d044618943c2c32f11b1088e3c2822304e20f545208a5d14b214ac82587a90f2a451a64ec331074a1eb619989b8874b1e14111827107aa0e943128c9b0c4a2f1c649904b0f520cbc3ca88d70ec30e243fa42938f521eb43ca87610fea0a4c1fe4c9b91fa326619788e499270cbc47043a58f0a088c13883d506620e94648c33313890e9619989c1074a26da3c2c02d005e1e12111c85b044600c4064c38506ee0322111c3e91d8e088c10a8c8d873a1552644c055013531e629f8ea11e05319e3fa8c65a27e0ff261fd085210d30e6198892c981b0cc44954c0989ae19d25abc41716ad300622c8189099d118633387d30f261db4230846497f30c541b14b39868e2ce434484c317ef18b47694bd18cb61a225e5c8ef11e62f261c98edc978f23bc47c83a587260e9229dc2db0a752f161be841f07d1189626d81850c4921ee43d8688978712744994bbb80fe01f442290fd0ab631aa5dcc08b1d2611e423d8377025e00ca5bdc5c116f52ede27384b4976b16ec273844e97671ea43ca914c81970b5c1734025804a032c1f74bb18fde19ea5d7c7730f312ea632c8578974b0c3c5cec1d1022a062a5ccc34122d92e5e3e98664972b1f543344b93866a05e41934b7b89ce2dea5c6c6470b7e19ea5c4c52b0e2d2dee1d78e8496f30c6c0f78364964316ec2e08b2096ef194c8004b75889241247778464874b14ac1d2853e96e3) (ReplayFast.packedGroup 6 0x194c1a38cb51dea10a428085978182357a274c4e10eb61384274859697db05e46c044e997da13a2653c52d0b7216525f6c62b068e345465a44e989c213a42288ca6967b108428244e9967a13a25dac42f17d913a609984e883f308dc0d581af003a07e404e44e989c2120424c8bb909d22ed26d0c2ad1b3f03bc1694bb594e629945418a89150e2ed454244e989d213846cec6392371365e1938329011235e26c0c4e517ed35fe0438089065135f60c182369af30b8417180329aeb020c86041f383e606c4075816e984335e472f8de3184206ec44344e989c21d6c2744d3186520c9c0448d309ad3034405f82d297ef2fdc65a4d67868e0d926b1c2ad04fd357e0ea8bb29a6318b41a38ee70652345e15c86869987190c3228ab089d313842cb8cc309d20d1c68ac6330c560c9c0ea8d118a02342e21486869987138466185968b3f0c942cf8634998713a43158cb49983049c79681e2996b0d1c34444e989d211442708ca7830a134c2f6842122122ecc2824ca386ee0fa264cc5bb2369324e1978a2a992318e417085370c692cf62708b3c991f14b42e090af21c531e62dd85fa98cf07e41b34c3d865e2832274ccfb09d2349238cc341062a1c62274c95117720cbc50c89dd07ae13a2428c8510f7d2f2e8668f0e977313845dbc5b320fd2ece06681db1dcd2e2624c8bed0ccd13a64fe844d09ce42b425a43ab8b76192c7878e9b0fa61f643e8833706721e9c3518e9920f6164c2fe85fb09d214c407483aa96f7086411d4b77889a2eda47cc65705b60c9424488f8967b129c58e485d89b60e9442e4ac38b8a0d04661467f86ee0fb22aec32f14150ff624987790f01065e31f8645158500960cb855d0cfe0ff40128a8293c339bc73f83c118790ff6012855d032e27841fe4b1d826612022aec1970bda00942ae89f3992223f22aec5ed07f900960cb80250aba1374251851d082e356c1f4845106ee427a2aec9f3004a0fac21185811da215fc5bb83d5163a157459e8a888abb33ec2ae8b71865e28522aec32f0ab92c7658f8afd163a2dec58749f3832e00942c084a713e515762ae89fc967b2a042ae8a6491f30c6438c4541846a08cc4b24025832e1504012867f89ba356c33f4025804a2a1c2a0819711f227861f6838306ee117a47cc02510910e1611a823312d909d62738b02804b15041f5842320ba15041f68377070600940cb845f07d603441f68031084609fc2e28385005e033c768808b07aa062c7738275066a1c3c63387219a16270a387c9cb0b8f0ccc481445f89c2165a13ac2370c5a15e44f0848905760ca211bc32b064e042e15b827e804b15040cb83eb082e042c22f80248217137459e402587da00c41f580d104fe17141bb838306d6007c47880250c760f5447c84e1177211fc33a8499024211cc68b852b065e2e2431f88550cce3e943e987d10e421e9c394904b0b26171c4e782d70f8e0b9c116823704ea1c3c37f8bd305ee018c085869491f30fac21183ed0062034413f8385005e033c768808b03163b9c5cc832b066a18b44f0832f06622dc2469c0cf031515060cb85ed0a82234c3f9c7f31201234e2a081970bda21261988cc08abb192429585c1194a0ebc3d487a10ab915060cb845109b2133c0c3863b0cea21242d985ed17661504469890311f20f5463c89f28a832ecc0cb845109b2133c0c3863b0cea21242a08333032e18ec26c86750b66328c29589b7179627ca63cc4991a292ece0cb863b09b219d42d985ed06622ecc31f8c930a560cbc7d288c09767114426c84cf030e18ec33a88490bda35525c9cea10cc52e264eb86451f4a25ba4f9c4d908a211e4844837700b60e7a3f4c22f133d1eb6118897a8cff129428e4243972619fa064c5b30191065e1218cbb0f5a090c0cb83d507d62ddc2bf858117120fac2bf858116ee0f545d989f3194a1ea43ca87e893e70cbc4f94c678b82329479290e297670cbc4fd4b8994c629645208a5b194a0e3c5d949db93b609fa478c5b31a611fa619789f11712258a3d6c7e90486065c76883eb07da034420b8031005e0e1413f87ad11e22e5e19789f891e3105c21183d501a217143d680cf172e20e40c5832b0c5a27844784b97882e17143d68aa90c8a108c2e280d107aa23c44f0862d065605e45cb877f18ce12ec197844d13d5319e19789ec91e30cbc4fd885513e51eb63d688f11072295a42ac63f10aa3292632c2e306492f2e24c838f18f1090e3f48242978f446c3cc4b4d89be2a2e0c5832a91cb111c57c47e9832e0d1c345842307d5185e1988c9288bf0d1c345887b0846177454583ee87fb0cbc145c33111c9090e0cb83fd0ce6090c1f584171679090e4a9819707fa0fb41f582430afe0344018827f0b660f543f4424392a60f540cb83fd0c2e16cc1f583ed06ee007c018824301a209fc680828b1a2e17146a6863f1a4a1124197852b13ba273c1c982d70d3e117c3b5846893c309642bc428b94fe26fc52383930526412c143828b191d150619989ca87fb0ff42a089e1032e356c5a6883919312d3641c88fc93c315044a949db8a6e2d324a9ca8312a30cbc50b493f94160cbc53b459b865e289a2a0cbc707fa065c04583d50b02276c6ad883907d60fb406880cf084600c4017857f04fe062c1c48ee706563bc4316866d0932166c29585410f221e643d2877318ca)) (q (ReplayFast.packedGroup 6 0x192430f8e1d154d2a4e58d876115b11eae590852483f308840fe84df030a07e23c1cdf311462b845788ac70a56330c0bc818515c625441eb8e9f0f021e0c3d5904b04e217145568a9314c1330e11081fd09be07e611b81f9035a00748558f5f19860da2451c22109be3f2c2da81fd1c8e06040c284df114612a428384350a493ebe1978a529c8f08840fe84df1f963604193823722820d1401180bf063616523fac447046a1fd25d9c1811765187e54982d70f02187c25b877302f2391c2334ecf94560cbc54f467b8c923b3c33d4fa58c92192c55a4f81895214924b5c32f12d53dde05f85069e3b12a484a4eff86aa06041934ee3871e44ba750c3530bba1a1a6f9c2211b02137c0fe8d31068e0d9c0c08325055a09fc00e8023215606c468b86210cea16d43028ee51a5313dc3454d17868e0c941b382ad06ca32d47cf8cc382c6149250ac447223d27f60fd852492a311242268ae08ccf0d4c68b8324895f138423d428da2b63a7a110c28d04421eea146c28d12a50a4e1a38d310d0e060477f428d851a18cc75084e112a20a4c78e852b051a0b6c19789cf0c8a199c3e98793228e27721d5c52b1a762d3c25783aa92a3126483047199f4a258a2cacee506d112267bb89fa851b3e044a8828d0a563ebc7718f81198617146f9827109121c6431e865d1a5227f45038a1d142a139c2e085950cf534a61978f80998714ac6618d28851b3e041468d4c9f5f3e044a88ea18a563c747c08ea10c7e34a27d5c32f12c93a867508cfb1f013e2e0c283269f0b139c4fe424389ce090a7c0cf851f02127c5324f8595060a4e7c089bf14ca190c1494f81851a2a1a767cecf09293dfe31f82430ccd0a0e2dd828284871f4c3e8877f1d32090c25b47e58c7e1f92793cf27141d3b8e0c283270c7611442f68ee30d0213427bdc6430c8a2aba7bbca110892272c69d89d69edb26147aec32f12dd3d5e4fd8f4b865e298a792c65d0e31165679285949d43088475087ba9dff176c77f4f41943e0cbc5484f39a1aa3cb65ca87809e4f0cbc53d42878e6e1ad2141c2830f7a1e4c3d3910f050e3bb2790c0e90bf20a7c7904ea1861a37cc78b8f1d093a111c7508f27065e273a793cd3b0a562542750cf171be63c7424e8cc3150626fc149c2931d413c761468a1b065e2a1a78bc9ef065e295a69dc6451a753c1e1188ea18cc63a848874eff8bba3b9463380d29d472ebc8684bc79f021e423facbc70fe90a36110828d0f77284c1978a7e8f5b44843dd428d851a254a3adc0b50f1213aa149c2350f590a36146875b1a023494149830d93fa0cbc5324293861a14ac22684e71dfe3a8c1494eff889a0cbc4ee89cf07ae2a4c8014293937e291c52b83d7072612d4149878120961e5414390d09a4b34945394efd865e2a225bbc3d716ed35f60168d7c9df744bc4bf4ea389c23a8a549c2d70ca21ec253ac179035528265048a74944328841978a929d47218c3158eee9d070c6c88347af94220e961978a7c851b3a8c31b818509b63b8c33a863306560c9c1a28e8307490a0e29585fd05060a343d78eec9ddf04cc253847a9ddb14ac2ca44d1a1f208da1d2c4db030a0e942684ee389b6061483884d317662cf2111c3910892088a770c52d0c9e16e42afc24b0abd3b4677a8429166105260a4814f03553b3621085009d8f00c422d4ec387ae0fe23b0c3d707263dbc5ba877102f21eac3b0832a9d4734c40c2875a9d1b402c1dd4e77975e151a648c42f07f121760188c908d5302fc2824221844239dc42e86a909b63f2c0c28bb31d07141405f81f5228139de0c28d309cdf033c21d422184421d6c3544e6b81a20ae472fc5010d15395e32c86869c5716fc6e74beda196180250bc42107d508861108bec900b0b142fe47ed858a2012274c5bb17950886274857d0b02291c5418a73150a2a241eb87ed085e08843dd85fa91f303b402b81ae8c8f0b1474644e98d52191c32988f91a620d1c65a81851dea10a42db84e90b0215f42f782b9064a0b541978a1713de273c4b28a15140e092c296864f08923e52590c16920b123e61a888f88c8f33ec3548581061a15f419789dd142e28644b28a15139e2c84125842f0c8e14b42fd855f0f3a1eea354c6a9150e13a43548da317da06146988e2b0fd61f543548b991d2a28ca715cbed1cae1aa45428a8310ba38ac54446a98d52353264cc5bb0c9619ea354cbed030a34c442e84e51cae0cbc50e8a17143218fc3548c989a630d1c6984e5789b62eda728c42107d1391e09081aa9c6b0e3476f485d830a136c42e84d09c57139464c4e29842a358a70ec34122b13736316868697db37342748e111c3912ee25a8bed097538766d18a4714662a1c52b8e1d14e537367088dcd065e286c4ee89cf140e388e2508e1d871a191470a4dcd89d2373270dc4a1071a38567858f6e9c230c5470840ed835606bc076809c9c230d048834e0988923a7a6fcc01d00620e726f9c5c50912196c38c4ded871a2dd26f1c38d15a52e5e5cb8a609b9f0b145e54dcd865e27ba6d8c2e10649041e32581069b5b0b5c32282f29b472a1c6cec4a114ad2aa62508aa8976703045d94c91805a116c6484d5f9af20c9256dcadb0942357a56dcadb093e2b9a6c0c087005208da6afc49b16052b0631f86450c822b02274c4e11b3a13a268ac4e102663bf44ca81ae8eb7) (ReplayFast.packedGroup 6 0x17b257cc5d10b4d2bce0438089065520ee2d9883a95cf076c1934ae5883614124a8c2ad0566169a44dc0bb1cdd221e19a8e9a8c07182440041a18b6618e423885b30c7240340d043798086226a0d0c5b30c7219d40fa81a083f300b482141a795f207e458541a195b6088429984db0c0606841bc8f73042a01642bd81a902f20c841b28367062a0b4430490d907aa069c5df8ac10cc61f4c3bf87af20923d5a0d3c88715ce2c540d38b74910f3c0c3e9877f110e295c8248a72910f0cbc5d946038b6618e433a81f50c0514d61f6853506ee1552301c1a10c060d941b482d109b616cc110853306f2155413e83210c1243640d480c900b6323241dc01d00623232301c5b30af6068426d822106f243f42998555070e063418a860306ce4074309860910020f54064839d07ce016c21081a902f212ac0b78139110e20ec6d18d4d0c7e2aa478782d70fa21ca417b84a11326092c5724887910e254457948879842221c0e381b91b19221e6218679198e31046e08d8d1bf6221c7444c439b86310c6c78dfd1a2e3322610ccb71b5e397406e8c2095e72bcc5ba8b1a910f03744434d1781b2221a659c1030279180e11084db06f216cc29985550af6068431c8321063a06a402d8cb319190de629985b30b4e16ac2ea80c907cd069e573838d15a106862d981a70af618e433a81a11732069430184e1198614cc2aa8057211a0e742d583790f570c743d54d15881a3a1a661c5b30c7232ee23882209967197c1bd49519582198c3e9876d12a1180e2d9832706ce18c407789950aa9069e2d986390cea06845cc81a5034e13842388fc71eea0cac19483450c060b8c0a24c0b87060f9a5fdce0317f60f047024bbf95e62b646f68b1a9767281c82489ee974f02ec7bb4b2f857e17d258ec42507752c262468b9a95c7302c70c83c11c41254658b8ae91bc63dba472c95111ca2b8a549c65d05ba18d240dc1b713591fd63fa8be11036364a4f6cf6f140d0b7616e89ec941f015c7af49fd83b205d2451c0bd017e17d23fac8a30fe927b616f803293d7106c21d49cd857a096a49fc0651ce5228e134826317dd04be2708e93006604bc23d483b9656128457447f59b92206c60147ab8cbe18d23bec111022618d23b0c63f1f491c660d6815d035d187e00a80328c0712ac0b745ed8c7211c22cdc6411611165671e8e330782305227ac6610b1113461a18ff488e3137c33a43a5893e29b21aac4a1093e27aa18fcd37177e0f1469a4197832e088426f831f0c661344830431f863e13440cb8221074a0d54238431f89a208840cb831f074913460cb84a5044112260c284d288e307dc11084df0a3e14945d984350a0d0d561108451030a08dc01884df0bda426c269431f89be18ec33a831f06aa18ac8304355864a360411084df1d421a24343827f09ee180c01189fc863f088426f83550c660c7c68a847886ab0d541a9822109be18ec33a8d81091211c423d84d10336147c29291ab209913461aa83530442137c11b84d100461a04141851c88e3122411084df06a20d546be814508e207dc0b781f3215206c2244c22109be2c721d2c22109be065c31d87f485270dd41db4283886a10dc86742238a56164a0fcc3d71595065e5078293050607e41118595032e32ec1d2893e87570cbc4b443a5872238520fcc22109be07e4319862709ea19d2149ca0f044616541498cbb032e198c8a187d2852716541118cbb1a6205e40c282930c5a32d42728f39127d0a4e11081fd068e0d9c6988181220a137c19282ad04fe007401185b5215619d481586211a2d0a0e11081fd09be0a0c313862d152619d2111c52b044207f42ca84df044618cc16a86270c5a0b6c33a859b152613d414983a51a4612221d2c3a5065e112429583ab089214ac51f877d14a50a4e26f86270cea18b40fe8a9305b614ac14989b9139a191438c459b8442137c11186270fe90eae31f8ba6844714ac2ca81f904460a0c50783ab091218fc68f863f0a561c644dc43ab850607e414983a5075618fc783832f0ec225ca1d5c1f905060a4c1d28449065e32ca1d2c3a50c7e3c1c197897885273d2c31f8f07065e25d2141c221220a07f41a387ab064a0d9c31082cf0526008c13f422383f208840fe85951146283c1d582830446166a141c1f9141e0eac30f883b05060cbc51d483b865e28fa30fc6451a3d0eae295861f13da27dc41d89b9139a0eac2444a0f844207f470e461f865e187c52f48a38442165426f8347064a09c433487d30f4e3bb42db86870c421fd23d5c221220a07f426f8eff068e0c941b382cf0c2209fc41c80231de5166e5068a11167e166c19a88788efb191488f461f8506298a2cdc5bb219a3c0a2cac22109be187c31982d50c4e18b416d88a3141e19d40fe8a93172e13d42ca859b0a5634fc22483910efa447411a8a2d0c9627522caca51153628f453d8aa3072614ac224864b223913d626f818509a645fc88281fd09be061483884f509e245042ca84370f552a4e1a383670c0a1a1a507c61f0c4e088426f87f49147088426f8fcb0b6a07dc25486271fa614923fac5b50ce91e0e7b484328efb3a8c7b7461f9be6228c3c181f90c3e2c2c56b8b2f1632111c1c984e708ca1dac3be84b702f2330a30fc22103fa137c2958a930c3e1d841c98a0f15f21fd453d461f959e2b2c528895109ce))) (q (q (ReplayFast.packedGroup 6 0x423e0b28c52a11b098c1338c4b16fe421e8428fb918b942161e28b7f18a605ac83fc3c318bd41e662f816b18a540de14d80650fc21b24103820d0f16313c2e483210b1a0c7411b41bf838e06fc63084c9188d1c0e3818c449fdf09a4625415398a6054c0ab8b7f078e317a7cbce6d036a42c46234ed186f600ca736c14f189133460a98c529877156c1b68413076115962b58564985330ec61483c51cd930ee1de83c1187531be6378cd0907700c410f883b0745373e0db8487027d35060268eb299bf040c34c4cdb80b604da66cc2a5217d335619581d30649333625f90228df31be466c4b4981122bcc6bf8221068e18c457c8b4898ff023c1ff4c7d9fde16a25b0d11319992d7e63e8d410326336a5aec19318fd2d4e8df8cd49697141426b84d296930314061808b0112337a59ac19103c52b763e48f97114d09b613682e6942716ec6e749918c8624d65c9914c918f02240458fe4910b0c8c31a40b9a1fa02e42d347e987264532338c67114c11b3e0a8830e8ce30e4c528438989923afa0a4c6cf04060522120c97b14fe08c44df41498292090431b84a114dd052624c8121071205bc3388149216240da2a0c5410fd2284a0a4c671029209040918463118e3b4449a86450466434a338c12109320e2418a817682930904091849902420e240b781770ce242c40a4890884830904367c6370c762b6a120c499071219c431c85250a3e26443678ea5202e00c400f8241166a0f345b146cf893204841c4816f0ce2147c31d88850a4a076403586390c46188431b858b0b0e413430986070af20aec1b343898d9e118c56e84630932048433886391f8e41e40d88b490a4a3c4c5b1838916952d2631b863b1b46048c250894c95bb126433886370c762d7c789852515b51b3e36789918c7218ec4c88add046629521c4c19507111b3e5ae907916c2054c5a981031b5e1b643678fc7169200fc0ca8126a0f318e411e4b5d8c7208f45ae5073830a2e62363c05d0d8e0902837c0f120cf105c21e506383fa147a795cf2b0a7d418635b8248a0bb048c528500d838632ca768c6371da124d631c893514cd3b4653786370c762b840918938926b048c49a4d1f8a72169a2afc64f0abd2fde0e781c917ed2cc61a38ed116623bd468f8d669b6b18ec8064383870613141f74be797ce0f1c6da4fcd803a3f32415c5df1055416e21786009a2f10a468b4c3f871a30fa573c1d515cd2f6e07080e501d22f6a6b6c0e301be35b282cc06101c20a6405a42c7a00609a41634f239e460d2c8b5836103fe176a828c63b1705412e25284809983040c0db8cc0a08f135c26f818a9dd301547af4bc7889214ac1c9853f07ae2f1a23cc05b08f1351e76e84471dd13516226910c99db33b419545f1885217c257cc53915f131be6a38d4518dd410e2e89032a06f19c40d54d47832a31ba635c195031e31aa641c419077131c66388193031e320a638cc71032a351a66accd518b1333e6678c4c99cf3a9400f8eb299b3317c66c819119cd3376669819119c13356671819119a9333e667819119b940d662b8c81877e3162637cc81031e31ba6a2c1931a8908d64d28983046a25b2818c22f04622a425bdc04f16f5400e01d90028be30afc2f8470184ce1c02817c25f04b60c0c786502780560e7a048c03701210426084813ca01f13748075023884245ba810c21b1f35407e2758101095a062a163c71d058d4066330858aa0130bbc09f500384d201da7fac0fd08793fae05d80cf08793f8e26e84a502ee147c0b7847b062a076408c81449947105c6514fd180363f427efc4a50a493f56040807f18d91c2e6288c4b0e16313a7e8c02f073d3c86204828f1e413f2648688c9049625227e2c21b056a0962009c00d00261f827dac0b921f61552737c5b11cdd3ec620a85ce95db2bb42528b1e9f4b0af412f4b41888e12745a084669f3b0bcc17b81c302793dde21083e69ed313ac0be86e50f0d2aee2dd91b519322aea5abcb570baa1692791c1ef06920d8244cc8990cc52f2e07484071e45221e2dd888706ce0b045e54e03893a380a7abc7930eda151c172846880930dbc02486969e733c3412e4f338aea140a783c81907763a34018830304b93bfe0e2848519653bce07b806903b63e72777c089056a034a776c105036a05f2751c115048d3a860e28fc49d1303dc739c50f13d52cb62d08b2c9cdf14cc2d34e5d8ba6169a3a5c76d0e95391e316862b030a41448384e1989b60614590485189c24182398c731067917f642885fc9c2b37542468ddc9c073c0c84187d286e700fc1b94d1589ca345257cc5af15f1122626d84889bfb138477747b783b61eda455c0db1155220e06c88829a7f136484c43198cae0c6469f4df385563cca6f6c06523651a6603186989b8706e48184dc180c647626d7c1b719651c0638086b100ee00141274d8f809e3c026c6c7930a8d360632c85e90d0d2fb65f686649afb40943454d3f895219b269bc4f90a4134d61c686a49a4703ec7b146678d0e0ae433383290236062a2edc5db20c5347e1b18d1785664382664c34f069a034a663c34d0d0e0acc7b24cb7840a0d9a43ac4a510e9310e06680cf0be13106315862d023d30860fe902a95532aa455d427584ea2c523e2c5371075166e3e2859a977f295c7b78a729767175c4a8861496eb3acc0b74b0b8b66) (ReplayFast.packedGroup 6 0x37b403f8009188e07440e98c4518aa3b4417787b296f32de40ec8c4496f3075462381db18aa004462682ef1ee21ece79a87b28ffb10443fe8c588f6731540088c4d04ae2dfc7dc8c4b04121ecc12982630aae31443098b790b1137b612b8b7f0022313403281b3016a3b2c6688c451bda31840ed81d518aa3dc46234ded84ae2dfc8478c490022313476890bb03a631546f98dec9da3095c5bf81b3027a37ce2429078861305ac62f42578022313403281b3061231540e681d303b631246238c6101be01fc12b8c590ffa314c1ac85eb18a2315c14d8267110300f478f47fd882a1034305cc630c16316a12bc30918aa074c623807f03b631840eb8c45002231340d980cd0822123449f82568613004462681b3054e0c2462281d103b2072c6238c61189201fc06f87fd0dde079a3fec011189a01940d990eb0f1e316c20a841118c63164305c37d09dd0c260088c4d019a0c2413382568613004462681b3019a40ec070825791123142107c2ef18a9050e07280e1018f31248478b7e80f306cc0eb81d303b6311485d820f18c1008e07090028023008c0088b7f213201e2008c0c70046072c62480df00c2076463081d718aa00440d980bb019a01dc35986af0d3a050c12c8fc50426313c62587fd217e314420a840705a6318c3058c5c8287426401140c78046033406380c1168a00ec01e8c4b18ae084c12d82590cba0c240a190b48047095c01147d7970a3152386c57504b5008e62280231892073462a81cf18c2072462380cd0e1a096488982e918c63cf436f87331be51c3662481cd0392087410d832c80472dfc00880df0e1a318c88982130436312c627803b00ee1aac35986d70d3a008c62a87fd2199008e0d981d3004642ec09e470d96fe3c1c386803b22ae312a386c0110fae037c0d9870d00ee0024798470d80c200440d980df0fae3d2478f8c470556074c62a4257843e01e60668259017601e2008c21f019a096400e80bb1d66004210fc31518a504fe2098c62802303345bf801121ea097c62590b9043e3112008cb7f00c206cc05d80cd0aae15bc2ba857318c631642098011188a075c0e881d9039631546238c6118920aac33c807f01be0f0436186c918ae1c343c585cd0bee04fc12c8fc5040e313c44082c505a6314209fc0c701822d1412b90b90612050c85a8c4a802315bc631857518b2104c5bf8ed1002231840ed81cf027d3b4606682590426312c10fcb7f18a609a4628835f06b204fe10f8c48802331642468c630aae06cc174813f0dc21d241d88075001a004434c82ab054a3b4462a5113819a3e6a866d15f18a13c1e209840f21991f5e1748fc5189e0a9404080cd04b2084c625801d04be02ec7598b7f0fae104c889421f96fe03345a28f0705d2096412f801d0062087c10e85750ae618d462c83c118ae0f1c62f846f07393c1e5bf80df18aa033c5a29157189609a46288c5322be318c8ad8c590aea3c1a8afc0bb1f4d456e0d982ab08262cdc2468c6103aa311c85d807f0d312cde6e08b37010245660068c4f0762155c87e515796fe0334109917318b20f0485b8c56a29f400c625514d9f8a0204627513f85d2096289cc7e11c271e3c0028e12a22715d462c40238ade084c62580310052008c8ba8c59091a121c6308c5f08523fc434181db2226223486780fea2630a94631829918a215bc889512d83ae0512768ced1189d449e14e82ab18a2318c07e841d1f2144867e28c4ea1ef100c1b783dc81d3155c0748c5d056a313c04082af18a20af46318063052e034405e90f70f1e1e2c37791210b9a17dc21e512181a2033433b867918c2141428981e7189103a615a8c4f01020abc62882bd18c6018c14b80d1019a03a420485f90d961b0c39a86e50b9217342c886770cf2316c6308507095a132462390bb02fd3f6e0e1806305de3f6c3628f5b0dfe003c1294fdb8012002c7ed511f852e0abc1588c4d18aa0834177911984a63cd48b2511381aa03d45bf80f91892444c62680bd223e316488c825aa23f03d45bf80fd22370f1462e5119806202fc1dd5113836e099481d8c5321f30d6462a50f3891a428a5a5c1db0d0616845a58506a0133c4c62b80f71d663d148798c4b18b2098c61d8c5318a21d141ac8ecb20123152879c04f1896098c62880f5003e43a4878cea518b943a680d8c5721cb314c0b590e38792317a870c019016e3aca86ec06901ea034a86bc3c5078e31742878c5ea1ab0f2c62b50c183720a743c750bf81020a8c362414fa17e4344860814f18a543460ab8c52a17f055485f4f9385360a846288f93189d433e20e86830a1e141285fc14d219e42fc62e50cf880a100c866cc5921973b1462d50c188022d140bb830505f642fc62e840508123164631856d1d1942fe62f8b4519a22dfc0bb830505f60f1c62c900b1d4942e61328c530602313285ac37b216942be62983011889408614b829905360a7c6278c4d2042318a856c15518bd0a061408c4ea14b0d6462950a3828a311284fc35f18a5426e1e283c316fe059c62f48478572108c2d08846a1330c046294d139a263aca1c1c42107053b467e28b8585fa314a340c0811709131e62783078642311a035c05d168a06cc0dd81b9036e06d46308c55188a311c20d850f00d6021c08a85050a0242c434084c7060e0864768471f84a21c7c79d80011c25)) (q (ReplayFast.packedGroup 6 0x464205840518b631743038b2d043d046600b8c6300be315434180270e5e314408c80210022050c37e80d3022a31140de807f00c602ac08086c30dca05fc2568ba682a705ac5bf405f8e5e314402f8c4d022a311417781528e5f005c631805f189a045462281bd00fe045c62c80ab02020084013801105661b9c37e80d301fa31742028c53116e1a6237ec01718c6045c62c841d075b421462e421f9af20caa0a9c1190286017c6268b4b022e316408a8c450042009c0088401080a034c62e80f7218e2dfc6658c488233050c00b8c6300be313408a8c45037a045c62c8101005e004406882bf0572315462782ef02a62d2c0bf8411081612b46308c5b07de1794283401780be313408a8c45037a01fc08b8c590156156c2098017075a31440a18119043e2dfc1778f7118a90eb600b80d1022e316402f8c4d0ab6045462281bd0202004415682b1189e3154106911f05de1cbc24387cb043e318462f86fd00f21b9462e83ad02fd005e08b8c5900be31342ad8115188a040401080270022005c06a807901a6317420d841718c22b7462d4017822e3164209805f189a045462281bd00fe018c05586c91e52348c628908d0232005c7098b7e9a470454622805f189a087c620cc53116f0bbc87c421f822e3ccc62c411f822e316408a8c4502020084013801101aa01e40698c5d0836105c63088b718b5017e016821f023e050c02f8c50823f05e410f811f005a0b245a542df8836143c280411f822e316408a8c450042009c01680110802104c208840518c6318462e82bd1a463e7c13080d305be03dc08f8b7f08b20bf45d3421f805a087c15d85cf970a096210fc11502f2310401685cf00f2050c62e8c511ece087c16f830f16fe0d7c06f8c488b9f155c2b4856f0b9e045c62c8c631e67104c5a5c115188a01fc0de88a7820202ac34c45cf822e31646318413022a31140de807f00c602ac080802f005a004417487d718a2050c12c8fc50d861b240688c4f0dca1e2c0bf84ad21920fbc62d8591114e173c8088c60822f0454622802f168a045c0e281bd18c2311c2128b4a822f04546228f331ed6313462982ef18aa045c183c35918a1045e01784ef0156050c08b8f350aae3d8c5bf82670d02313c08a8c451e660bbc62a8c631f2240dc03f83069f23318c01785f921e13dc615882b718a2313c0a182670d013dae2ba8f349ec700bc00d8eb3017e0eca1f0c3e118a9045e20081169e7b04546228021004e00447f980fd18aa3e441778c4c9e6b00bc1db4f33822e10946308115188a10040e2841918ba01e408080ab083e316c04186989e630f3c62f4f0787963ccc62b4ed19e6a1fe25a5c11b023a0ed23ebc2af005a44fa375cf5b05930ba412e41538dd61ccc1778fba8233050c2ad82c9210e312a08bc02f0765045608a80d1005e0ecc37641158232045c0178b45022a054c1da8c588dbb446c5bf4115822a1b745bf80e101be314484f8c488dbb01e462e908f18920394293c21f18a10f868528c50822b149c62a811518a60bfc7cb4115822a107c20b8c5918ba0f141e190ad16fd045608a8c4700fe02ac20083e1189a019405a86dd0202316c4538c61084a1bb60a98c588dcf0084013801101aa01e4069841d18b9149e08a8335022e0c9a1f0d099005a0962055c0ab052e00b412c80ab07c2318c15587d687c302ac14b802d1f3502ae14b802d189a0a84627827f189a0a8462782a718aa0c8405582a918c600441f08c610d062d2c22c850687c331341508c4f0552318c2d08c5b0b1a0a9c62a8321188e02cc080802f0962229c376875907c20dc42778c58815731341548c630846316c2138c5906e210a463080211da231741508c4f053631441538c55016602b40558101005e006c0138d790642311c25888a70dce1bb43ac83e10a4e163462b8ed71896082434a803b203a2dfa768c2a918c6004420e8f929cdb071c7cb82ff18a937ce01883b68e5f0aa4246855b22310cfe2048413081e317462c8c5b01161f0a17ec677189206dc17480d5016e314415e801100e203fc62982fd18aa449c19f872f0ade1abc6f6d0f5229d00260e186af00c601e485f8c4f0d5600243c782a7189a15bc87e4577878a31621bdcb450796315c1bd83c518b215d41db413b8386018c03c8001000600ec09d8c4b0db643ec1e28c590aee318c6e7c40905561b125cdcc55038631140dc8e6c8f1b0c846274691890a019404181bb080e01e4008829b0d221b2c5cd89ad031a1e3480f8c469a2741e41e18c58843f03f4008806921c21f346318eb3003e407462b8fb91896087c62682091a263a9462c4d13a11e31243058c610376344c6688c45091a4022689c3bf002e317c38281550e9231142468c3a843f03f410f8d128f9b0acc7b147b384c63ee4625460ba0f23c4c81a82579fc2007c754837518ae439462e420f9e521fe2008c01116fe095c62e80bb21d1004612b8c5d0022316406781cd8796410462b40c78806182a03cc0e301ce031a008c25718ba00441e28b7e80230044622815504ae41fc62e401184ae31741e28b7f20f2095c62e84050022313424380791892423c0e481cd16fe311c62a80e30f9901e612b8c5d0366039c7b58011189a373c03c820e84af095c5bf908f189200446268b7918a20a6c07287b296f3184c7f547b3802231345bc8c610ffa) (q (ReplayFast.packedGroup 6 0x4c07b8b7f083a181c62981170b1219ac62f411f817a15bc12f85f306020bf46224013883a00440a080e918a20a6c08f8c53023631240a18607083a054c62f866b0882162428785570ada318462c87fd0376004c24681571889054e62981191d5205ac80d801f18be315c2778c80823f1074008811f189a099c3d98b7e8283313408fc2bd0ade455208dc11d0236317a08ec0fb0c0e10747d6411ba11e04665bf841d022f0f341e38c5718b215b4281411586ea13ba074c607083a3fd2055c16918a502a615785ce814706ec875405f81fa1f3200bc0150042004400b82b31f3d00860068029003200ac0458c5b081631642b69176802f31245bf8c51002e100400880d30042313402f82fd014641342b785f281471004008850480bf2dfc00b80a9016620d4625856f058e3a441404021802e02a405880b30022332c62a8021209a079c39c86f50aae1c02010c6830802141200bc2bd057e31346658c54801b00bc08b8c59002e311c00684010822102c08f8c60801b005c6238115188a02ac0808021004e00440068c6101d2046c0518c63023210a4069805f18ba431c7d48c4903c2314202fc11d00be312208fcc5b09920f9a02fc11b0146318c08c800d18c2017c0748115188a02ac080881a81470034630811b00be03a400b8c47022e316408a8c450156040401080270022028c6288fa918ba047c62481b7078a2dfc86e842118b6020c4d6411f823600346308021002e311c0518c511f52317408ec11721363162051c11718b2028c626855b001a318408d805f01d2045462280ab0042009c8468013036e312484790390db9046e07480a3189a045c62c8115188a02ac08d811f023a318c2ad8fdb18aa0ac415b8c51189e42348428bd318ba1c143a490ef1876316c7538c56823f034407480a3189a0034630811718b204546228101014a01e40a18c5d18a23cf415982ad0282318c62786df0ab6083a08ec0e90146313408a8c450156040415f82b918aa313c0e182ef1f31046e07480a3189a00346308017188e045462280ab0202132462d80830236047463182bf18aa070c7c4411d8236005c623800d18c2132462d84ad01d2028c626811718b2045462280ab0ab63f6c79f8c550b220adc627411b81a203a40068c61022a311408080a500f2050c62e8c511e7a0acc156814118c6313c36c8753023903a60518c4d001a318408b8c59022a3114008848718be03a403c814300be317462880d10a1e3cf415982ad0a02318c627855b0ff2473c08e40e9822e316408a8c45090e317c0068c610042009c07481b70386312462a908f16fe046c81c911a823703441a6888c81d3045462280a3189a314c0748c55022e31642438c5f075e046c183826702a5046e0518c4d002e311c05586810f1903a608a8c4501463134055810105de03a463181190d3103a60748115188a02ac0808699022e31640518c4d0ab616dc0068c61002e311c0178021004e00440408083108a313c62d842109920fbc0698ba70b462ea2074c0a3189a00346308017188e045c62c802f0022034407480810106313c62d82b909920fbc63185070b46156c5d4884481d304544538c448147028c08a8c4502360abc6288143057631540e180e88147046c15a8c4f010202ac1578c51028604546228063057631540e1878f0dde028c62481c303cd047600b8c47022e316425684c90f9e316a051c11b056a313c04080ab055e31440a18115188a018c15d8c5503861b2c3ac82bd18c603440068c61002e311c08b8c59023a121c62f851101463afc62d84ad0f9d047608d82af18a2050c08a8c45057631540e182b5189e02040558101005a1baa08dc017188e0474017801b0042009c0168b4504b2096c2b48a92814710841c4405f8042009c00880d500f2034c20d8c5c801b00b402f8c4d001a0aec89f805f189a003415d8115188a071408b8c59091a005c62380ab0202028c7ad80810f19028e016811a801b017c626802d18aa028c006814318a20abc08dc11f0aae096a006cc5502fe045c62c8101022a31140518ea10dc21d2436d805f189a07142468017188e046c03180ab005a3d6c85f800d189e0ec415a855702320984631830f0cb619e444e417f822e31640808115188a028c75086e10e921b6c02f8c4d038a123403180ab02fe3d6c85f915882ff005c623811d168a050c62882af205e155c08f40a380be31343eb8c5102860ba408a8c45038a00b412e80e904b1017e08b8c590312318c2ad8115188a123400b8c470156017c04080a3189e3f6c1908c5480bf05fc628811718b20624631855b00be045c62c8115188a040415682b1189e31541778ed11d41017e08a8c4500be310408f418982fe314408a8c45038a045c62c848d0156040415986e7135a046600b8c47005e04620bfc115188a071408b8c59091a02ac080814302fe2dfc8478c49135a02040c48c4e843f156c84680128313005c623811718b20454622810106423154177833b1d4105fe0a18115188a071408b8c59091a005c62380ab005e099c009855b18c6017c08cc0810106313c62d84230b4206241f7405f822a311405581c5022e316424681011359004e3a380130761005e08b8c59022a3114055807f0e5e31440a1801718c21044584401780be315401380210dfa005c6318179022e3164017801b0d06) (ReplayFast.packedGroup 6 0x4c07e8c5d02fe2dfc0408309189d003637690d1001a00440a2814f05d2004c06a80bf02fe2dfc5a2802118ba431c07e8c4902ee314418082ff060a0bec6268c551d1a099c14d81b90aae1c7a010c17f1e622dfa009c06b18b20084009842502a63182009c01318ba01ac62c817f039a2dfa010c01318ba05fc5bf90d500d631641ba806b18b20ecc0bf8b7f00c201e40a1806d189a0a6c0358c59083e316c133842518c243ac38d801318ba109c63185f90599004e009806b18b200842ab8c82804302c462d8c6300d6316420c801100de00840a090bd189e16440368c4d041a01e414d817f16fe099c3f38bd2804302c462d8083037e01e40368c4d0536050c0588c5b010605fc5bf8061004201ac62c82670aae3aac4408c56837f008403c806d189a0a6c0bf8b7f04ce050c03091388283315420c8011038e06e46308c491fce3ae4289872d0a0902c603580ab9d8a3162010c06b18b20084631840f219500860588c6100f201b4626829b028605fc5bf82670156045c62a806b18b201bc0108ff0816301e40368c4d0536050c0bf8b7f04ce02ac08b8c5500d631640378011080e10542068c5d18c6316c15f8f428157003400880aa80d70034008806b01620504055c14f028901ae006801100d60ba4851820902fe2dfc1e38c5f036e02ac624406b80da31348428c5d037e05fc5bf807904ce0a6c12887050e6a08240a1801318c60f0462b83c718be1bec625806b1892054462281c518c2106c75c888d0bee19dc2e6420980da31348428c5d037e01e414d817f16fe099c0a1800d002205040a282e90e3d06fe2ad81888283421462e81410313004c63141418282155c0bf8b7f00f201b46268c45210a317414d826702860044209821f078e0054340848d18be313c630850f08363adc28290bd0e59050603c806d189a0a6c0bf8b7f04ce050c03082c918c6156c2098845227101b60bf8b7f028231742bb814118ba01b4068817f1e0e2dfa0a0c1411f0e31620a0c06d056a313c04082bb18aa0af4631829700f2050c0bf8b7f00c2104c0a0818918b6328c1bb8ea70b1a39bc1cf81bf00ba1b24625871104ed062603682b5189e0af46318591028201e40a182c104120624385420982fe2dfc1348c4b0313084c85b414182fe2dfc1e08c5680db01b403c814302fe2dfc0308011168a050462e8f4318b6020c1048c590312102c13480131896314c63190f50dd220d418082f906060a7c2ab856918aa311431a81c30d8a1d0c3e483c70782318462f8c5721ae19ac8d842098282317403680110832034c0158575200906260a08c5d00da00441ea818918c2106c77780d3189e004c63185910412106c0bf8b7f21ae1102104c0130c1a16a441641898282317403c817f16fe0f1c0098c5f18c6095c14f83710816020c0a1817f16fe018400680110d8a1d0c10487c903120ec2104c29f028605fc5bf8061208a1aac2ab8dec82a70db462941418282054a03ccc51050201e462682af028315d40a0407985fa3174628828100de004419d80790812100c6318c5b0566022c06940798676314c628828100de004403c8c630566034c1ac8d7e80f331441078209189e0a8417e8c5d00f205fc5bf80610712020436286ff0ff20ba419d828100de0034008827918b6022c06982b118aa0bbc85142798412313c15082fd18ba01e40bf8b7f00c20e2404086c90e2209e21c4cc5318a20d645cd433b8412313c150817f16fe314c17e8c5d00f23144140820f00c203442008425083e109c6308c5b18c60cec1b6ce6d038a311219dc59101021b2c39a85c90bee0b4a104c17f16fe08241328c4b05fa0c2462e420985fa317403c8c51050201bc107801118a60db44d9833b0802109420f84271896318462d8c630412020c8bd82a91e520eb43f0436d98a60bf462e807918a20a04037820f02fe2dfc0308011189e02041508bd30dfe3ca41c4836d01a6100421286c918c20eb6736916318890db6627808b10520db462d4389989e020403c817f16fe018415982b118c631545cd8dce86db159c2b685ad18c61644416433b85fa31740bf8b7f06131cac86a42fd98a2224c140c2811ff60eb462c42c982fe2dfc009911a858f1e2c2e6428198b205fc5bf911b01a23de212bc1bb038a31240a88c44841f083c62685570502182430982cf18c63174154855b18b201e4008833f02fe2dfc03082572126109462d8c610106429462a8679038e1cc405a4281841e31342ab8fa705a6318c068855b18b2140c62b828111263172140c17f07962dfa12bc06f01a600ac1dd420f855e083c7bc8c5c841f155c0a982af02810786786825a831342bc879417f82fe317468981e118a6083c62690cb031231440bf8c5d19a231148478c490d220c22107c57521660ee20c4cc53203a315c0b5818883c3095c630418982fe438c62e417f8a4e05fc07b8ce682ff40840a1801318c63344622908f1892182c6308415036e3164754848d003a01446e08c5718760db462683b10aae0b2459b4153a10a31620a0cdf30e19047e2128f068237207407e8c5d0233314c18182f906f5045e62281c30e0503a629985548027004c07b8b7f01d2314420e860718a6046c08f8c4d04ce0a6c0a181170aae15b462c811918be19ac2c583c118ae15446258209049e3cec35590028233004c07b8118822f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a6c2508a5d01f303e480742c98c92111c249877b17610af615e858115190af65358a4d0afe2a541d785290c9a451c3c8879d0ac225fc1258319147103e633985b3151a29344e282bd059229ac07c8a9b05d2128c52e8b430ee21e5c771897e81f3271452685b3151a0bf424c8a9d14d619241c78cf501f10bf633982e885f7128461f42e98c1a1492164c9c5057f07f419988fc857b080c27b84f910ca21a47729186856b22a4535400b801639f2159c12308d50a8603e806101ae4732146c7ad0bf50a0628d8f4684f307e43fb425984be0aec192422584fa08920f0c30f06220aec0f0425787ae0a342c942538a5201e2128c347039b073465a424f84963722074c5b101d109366fe84a7104d090e0c28506843f06dc0f1421d836e3ef210dc6050ce9083e2b78fa4841b196427b85e70d0907361b283631a2e1a1a0dfc1bf039a2632104d00b076507361c68988837f0e444c441af862a441a0c4c6590d1105fe20b83e682a71034275414f881a430a0a1c1ad00a606aa0a0c05900aa06ba09fc06104ce0a6c78f413b821e062a08fd00b076d046e2538b2a8233046426e83311511046626e894e822f09d459540f99726151a063c5d30d0d02ce2eb8fec80f30e4c29f406d816201b432186450c7a01e4343406d80da02c631f864315f502a67e3902a80db01b4054864315e902ae26e85248153179c2f486430c8a2abc4478891229213e40698205062a359a03cc351155d01b6321864115ed01ae045842121bd00860ea8ecc80273b6c8234011939a169a005cc29079630ca004c62b0c5a0024008830d0026196400540138026008201ac44d04850086273844d1efd005e2dd912a80271264428401180120044186801700261964316862b0017002c69240138cb212b427f8012802f195456d40139e1e1f443ba85730caa18f4255844d09ce1f9424a82ef1bf5004632e800c801f12745e4400d939e0cbc51940098c5618b432c8009001741c42448ae716790026006862b08be196400587d30eda18ac582800915d2378c76e400d8cb22c5c582844d0c7a002c3e8865d157a2a2416b869f0fa61db40078793001a1efc3af838700262ca400b8b1f0022151a00bc38715a610bc2fd83f90b6e0f542c78801164d004e32c86550026068458f40138cb218842959097164d004611989a2801f13845698e3515d100363ea800b8cb22c1432e8abd0c563a54004c499093a2144574400583b61412001c2450be6108c2d54001800a0ba40058c4d001a3114000801300063c6462591312241000e0bf800300020024009400582fe000c0008013000a002662880ff053e0622002c00b189a00040068c450026002462a8005189e44c46258213015100160048c5500163134002800d188a05fc5bf801301aa086c1908c471e9200d401d823b1895002600980fd18ba002c6268005001a31140bf8b7f000202cc05780d5055604ec63180770d5600248dd400b98a600041538c5505360c1a002c001000a313414d82a707c100160008013016e05fc5bf80110016315414e912718a2317408c806a8007000400980f920423142000c00d002603540bf8b7f0002000c00290c7002e313408b8c5306b63152001c02118a205fc5bf826700063132002c00102fe008400980ff000a316c00780aa800b0034622817f081e1034002400380423144000817f16fe000c7f740218002003c62c8013017a004407e833f018e317200bc00f18b205fc5bf8407023e3182007c00d188a004c0bf84050826104462e90c7000b318c00b8c608007084c00980bd04b645cc2b7813f18b100060008005189a000c005cb85002602f40bf8b7f04be3c6c625826918a203f42ba857718b9000e0078001000a3134036800d188a004c06a817f16fe018478f800300761a6462582e900150016000806d000a003e009800d188a06dc62490c7038a31840bf8b7f0796315c84d901718b100160078c5100420034622801301aa02fc0bf8b7f00c21b1478f893f0dfe001412783af0aae0ee462c400f80420004036800d188a004c07c8c49036e03f462e80d5017e05fc5bf80611e3e00f40074021802605fc5bf826718a203f40108c5c80db020403f84c68043004c05f817f16fe0f2c007cc57078a410462c4001801a311400980d5017e05fc5bf806118aa070c0008c5101fa31740108c4d05de1bec0078c4a80430004628802100d705fc5bf8013023603f462e8f67043a15cc1bd4001804205fc5bf800104d2099c03c8c4b04263132000c01301aa05fc5bf800d188a31540e1800120763132000c02102fe2dfc000803b1896002e1098013017a0962000c00d188a31540e1817f16fe018400980d51e3e008462a800d188a004c05e80810002002c627806b1896085403c806d0d563cec0588835189902c6177824c80f3004c05e817f16fe099c12c8c4c80db004c06a817f00ee2dfa035c021001a311462a817f16fe09a40358c4d05de205a035d14d004331540108c4d00d601fc623808318b602046278013017e2d1487e8c530ad2197417c86350996302a035c2e900d6004c06a817f16fe018462e90c701fa31246e18c5080d705fc08c8b7e80430ba40068c4518aa070c00980d5017e05fc5bf806120761bec1338c4b18a203f462e800f80421b1434c86ff001e0f2c1298c57078a155c2818c588043) (ReplayFast.packedGroup 6 0x1cae32a866c8e3f177c5d446178c2e341c4e0471b88a23a5a38cc8e70662271a128c3471afe0942388c4e1090115061eb88548483150412047038e062d82386c70d03260644672470d8002063c643470b927a24cc273894e8e0b021c59d470396be06540c78c6888b7135c26e845a8e031c0471382a51c011c0614c829f1c151bfe03e808318e91bf64ad894309ce24e237dc5bb15b1046e321811a8ddb020403e808319411bae2dc89b0848f00bc12344598c6a00ce22c845700651ba624e89988dcf101420484031cf51b7608987f68a871fdc66d855487a714a43b887970e9a1e8c2a183d304ca1582365c4370c291a7e1d78b528d33022441b4691868e0c92346cf0920a6329a340c2310466272a095c12b03510e8e02883a28cfb3b142bc46738072037c03b466781020a643624651810201f464f464981be035c64243d189363b7c3a583d08c4714a48a3460b81b626b2302c5df206516b60798f4488ff0064813445f8a5a157a1fec42307cd0b56250892e854f01742a88f5085473b6c66d427581ae3f720f0c0d9012902c631881e080df0a9c1518dc480db0b8476283b3017e13bc25384a5093218c431983a700da182c03785a50b5a19cc13a83230e3202c450d8333129902c6058830c8237191431f8ab68163190c22686630fa21dd424984e71a0101be03684a5094e01bc1d980c5025a182c05883fd089a190c24c811b076e0b54319845d074e181408c847f070e117c576852b1e55117e31983a70af62b4c22f8b288c0b113432184e709261ddc3bd877f0f8e1fbc8da858f1d1d0ff624c811b076e18cc1d38b050c7e0ff457e857b15922c0422fc42f0d210ff649a838f1591046e57f83a70c8611341fe8b2681632c9476283b3084a149c24c83a701622c0a08bc7610ca22b12058c11702362b4432480b087fb139c3fd40b1889a0ff46a2406d8c1602c41d98ec5084a149c1db84ef094e129424c83a7162e2bd458a806d08be140c4008b130cfa199c44c445f8a4e2c4422f857b169e2c4a22fcb0f0cfa264213ac99508be027a058c06f076603140968ec5084a149c1db84ef094e129424c862d074e188c34682750d0209d40588b11093218cc34c8b130d3e15ec302469f8af619f234cc6670d23126433188990fb20e1c351847f0bf616ec08c46818c6218cc2d285030ce62c4c23f82db070e199c7bd889884eb09d458d4667885e2b32311c06f0766031409684ef1d8a18c4311831d0b59188e19a806f1d8a0edc1d984250a4e129c25284990c66182c58886230cce11fc08c82750d0215ec59f8b128d03181433ecb0f071e2b32333c38707321812311c0c51af1182e1d98425076e13bc8a8412d825a04d40194605961e045c57a8991162118066bf8ee6880f06d4203411989c204622f8c1db219d17a62078cd88b9f020482c45a984063f8a2d1c5af16ad065e29e8196896f033425b459b881643b22bbc3f121ed0dee26e837a823f188c08f4575a20a2d222b9c6830be115be0708d6c8ad3063c77645638b5e3972244c6610911149e26c906a8a0716bc821450180fa3f521a9c3530ccd01a60348d8e89d716cc64644c7894a424225bc34d1cd5128e26b8b4c892b16bc5d944898c7e166a221c419050111062d285ab084e2092010c4c90041107e02c8f00880f036459a4109837a0422048c2850121071e0e386792229002e0058c29078e0f0c1df8c268017002c20383cd079230c2203ce63079e308a005c00b1cc90fe67268e3a823f18a4318811e87df0aec12f40f981f22a0a1f0c367058217f21d6c3471de90cee27d9000831306842c340f981f20cec78e8a9a81f30cec54d818909ca03e454c863d0cae194c32a8a39153a29ac54a8b8d0b7e1fac3d083af0ac50e260fb84df1f010dee251847a86db137c853907686770cec54e818909e629dc535844d0c861394698817916d212da19fc4df1dd50cee07c8a990312139478787d90d461f4c3bf876d170e0cd44f984df03fa21e4300842d0a4a126419d84a514b90cee26f818909ca0c3c53b919314d604845a0430f88923be425b8309824229d2183c5bf1d350c1633e84430bfd0ad626f9062831329340c4820305d2147c15a8a5c8313080c4bf8e1d03110af61a08364831328e452684dd14ba0ad40c4820309ae29dc54e80f91532388c54d831b057a0da45358a95048a20742738dfe857f128479742bd8caa425215ac49909522a6c69a8a6a8313062415a84a915350ad615a80f9153210bc52642b5856a452451c42b583120ad42db864501f22e2454c42b581f219848a885888313080c29183470d160624812836681f30af454d80f909be27ca07cc9f3057e2a7407c81fd0a3e126415a42bf857e03e45269153152a190426e84d714ba386c53b42bf840603e443288690a4210d421b8cc90c0e1a2a15ac677057e19840d08a8d149a30fc15a42bf81f219cc2d98a8d149a27141c78305057e1f4c3c98efa860b16cc5468a4d071e19cc07c9153152a14a48a387990e9e0c1428e842d14d6127c74543058b662a3452680f922a62a5429491470f2e1f6424c8f0885fb0e4c5e48baf0a7d0afe54e863f0cc6126415f851e85d3137443a42b5a01e297207cca4d01f229741c682bd15360ad453b84f3153a380c53542b581f22974526838d05d23dbc3b987db057a0ad454d42e9857a)) (q (ReplayFast.packedGroup 6 0x2c3e1d08bf304c6301a33ec5390cf926c676a89b091b3236446b8e3511b52c2616282948bcb14240b745e38bca178c0694b0580aa42aa581c5af21fd2bbe1a68d8095c70f5c3d9d13d0f663b823ffd11719f23b8226ac14509fa135234cc6990ffe18524d0c6e913412b760a2816e8bfb0b142fe4a9395c62b745494ae195c20ebc577400198e233740004afd87ce408c57e4b018166169a57fcbd70e8737ac1e5874295d7033413f8cd493fb424c7d085a484c3034413046fb8df62b5a2ccc4290a0d115e4fe8598806744a401984ce87cb061426d845707ca134a2f9c0bd017e17ca56acaff15d60e341c88ad495ff0e3c1c88ac695fb178c3454afb838a354257ccac10cc927661c7839113b12bde2a88586887f35a421f46118a4a147c07e8611083610f2381c70317012bd64ce89ae95db14cc2d88440959b2bb456683c107963962576ce5518360f147294a3996a62e041e08c71000228e40c88cd295d3424c8ba880095cf46a468483c11a1d2b761e583c51c2d2b668d28bac947333841e08ce293172e7c1318ba092530f2c51c48fd885e262a3fcc7f912511c0e381826511f92b3660e83bd183d29ae5358acc95933b1486d880094ef3f141078e6e90472b245f7431f863e29dc4114acf95962b642738ace95a70ac4169482399fa2f022cac8230b292b4657c8e6f0b0d2b3671e8b7d18292b266ea83c51bb1000e00185a6958b3b142b6880088a730ac2298c34956f2fa46de83c51b6d2abe6d383c51b512a762a883f89537036479b42899b26325c1448dc48e3b0f341e38e2c859b038413382cd0e3a01da54ace0f1c1a0f04601474f8e9e2a520bac17506c92a665f28beb0b222f7a54acbf517e20ef45f9474f8e9e0f2c1e28de48e9f1d3c6f84a93980a0ef46034a8d81be079a541cbfd185a16446124a7787960f0469c4a758836147a52ac0fd20290a362dd828c87f30fe452a918b182529ae5358c1307863042535c3c716e5297621c800a933b263c1eb899c94ab468c1de8c0e949b0e4473b8b4294730f046ab4a03885e0e341d783d093e7278c4fa8e35140514fe3c9876d0a7e271e30c846880f301e47ab49c59f8e2fba4e0c52d0b82157a4d9c6610b0d26c682b868a8e2312843884925924a0ebc4954711893e2952346c2710d19136626c8bb683e7137c0fb8133094a06ac38890b1073207cc5ba49a3865e03e24ccc3f70d410ffe21783fe822f190c08b409181ae024241dc2131075264e26d907c8dff01fc37f499180c23c7a09fc0e1027d0d4e0668352931b07047b441538376054a4c4c0e5218120ee00e883a8093020c0244501977614023fdcd7f0ff525fe25089ee88cf119c483475f8b6e1d7a4a7c2b11b3d23fe78985a882eb05d447f912c8f0b0cc43c2493f8666270a49ec20302ed24d619888a7914e2352494cd7d06cd23fe0bb810d02e923f66678c6b16ba350a413c683104d239e224910c91830cc419788c09197232c460832f1185232e19888a8916f230c454c33312b9071e20a81c6914f0cbc42d489d89a20d9a43dc87b10f9226632c83471a62133465a86870b3f07542cf488181e2322238cc71911020ccc47f489183fa0882447c967065e25f2446c97d0662232a0aec15d02c60d920d8c05500b206c21abc3570bba45aa440c32f0e3121f64e18333044223ea43dc32f066208844714879949e03e41eb8a7890eb033405d82d28dd31ba44c94011a1fa0042434c5d522dd21965e1892890ab137409981f7094a1c442928a0f036121460188b6a908f05c40ba804d1d5102ae252820301551aa605d86a88e373b5c110871a8ffb18ec228863488f7034c823906488f311e423d434b85b60d045d28b98839b0d2c0e642dd85ba18d23a3c1fd09be18fc3a58525066a10b43a38f648b3b0b042ce436d83fa44141b682b48e971d2c5c3467d8cfa40ca389c347018e32d438981d51a6100862e985af018e3d64316862900420c9a19dc65b22920c5419d84fd0f961ff20e6c65b062a073241ac835108e0fcc1f88ca8908f38bc1fb8cac906f21f41f883f7172120d66578e4307ea38c2416cf5f0a490c4616e8310904f13e44138cb70bb520a61a38d7f104b0c6c412482785a21f2c2ed8d288e270d1c6888cb48b3f1c4c0c582e30b3d133627984cc8d3303bc04f4015802a1a62382c0150e09116600a8458806700540194251802a094220fc015083d04b600a812c888300542204825802a2cc21b6c01506d9073600a81cc80d7005403540b3802a02ca40dc0151e85017e00a805e902f005483647fd802a3c8a3fdc0151abd1fe600a8cc88bb700542ed47ef802a345a268c01509a104be00a812e8507005414142dd802a0b723f5c0151af11f9e00a8d968fc300544d947d7802a42f2263c015098d07ee00a81fa8fab00547f847cf802a3fca3e6c0151f511f2e00a8ee481a7005406947c9802a3a4a3d9c7a70f3d1eb626f9097032d01e630c80788f1b08cc8ca45038a06161a3bdc02d1d8d1dde32c8cee8143028489d805501d11dd62798684804300842d244cd996a18ac1a3868b10f6135c42384cc8ebf2ed4331474f878237a23a6c4e516dd1d2e27282b483d32edc11e41e599e22e8c1328cea814b07a405281e48e8f0b045f647438782361239cc4e30ce91cd626b90968e631364840472f8b7203e2352c49d0d49) (ReplayFast.packedGroup 6 0xaf2004c2b30402088410082b300122ee400b8639089607f409742b384020024112c5b11b69050e32c858880130024100822104020bdc2af800905ee08040fe8017025f0894097832f01f2221c51f412f93a2221c4eb400986120024100866105e629dc2c48533164e1c7a004c01702862af400b80e9070e050c184866104020bcc53b82250c7e3c3c3308aa90b1204bc593832f0011089651d832f13a5005e1598201002e0882097cda3061d005e184864504020acc33280e9070e14cc4638017044a04bc37483aa83070cbc4bd412f89c20e641cb812f0c3e11d40c188f887573eac187c7d30eda2efa184c2010c7216c48c142b385ee080431c844b02860bdc00b82b312d60eac2358f5c856703e44c2846b1301050e2d885ed0401005e1008017044208040f98142802f050c1ff80170c8a080433088c701d229dc2998397073216242b08309065e0acc59380090932089409740098a6600244ee875f0af10ace0a183ff0cc208042b0858901d20e641cb800905650c2610083ff0ac2005c1978a188287005c19786a5040208841848499067e10b431c847102860ad450b84e507fe112c88280170c8a19943e987d10efe1ca418787dd17da0b047b28335068636b43a58ef3105e27a41eb8a28861f28944f289f711ce2832184c63904020ffc3528221089611c40a181fd09be005c3228663065e1f4c3ec876d0efe1a8c18487dd0fda08040fe84df08923be41878d3b024213940d5914b02f210b482485fb0b1e27ca184ca2513ca27dc1848a0c8fdb27ec23589f48fbb282c2358a10828708840fe84df030a1f740a190ab1ebe3d4c70c833e8d4b08042b080e9070e16c400b86390fda460c35247ed865e25fa352c6450cc60cbc3e9876d13da27ba2b0c5b10bd90ffe31c82010cc20bcc2d98cba85ef2c2c100401784020bdc00b822103e6080200bc2f7040208841ff82f70402005c100855f8c72112e0fe84df068e461c308815d18423684077869105a610c63168cc6802f07f407c84310942005a218ca5f110e298a184ce0906123be200bc0f90862191433287d90d461f4c3b6875d03fa112c1c6801709eb464c090838d1005112e5958a5e886326dc5278a1314a5005e52280171ede0f5c6488a5e802f29e400b8a7c87ff0bdc661820085ef16c4100863908e20bdc6da8a5685ef16c4100863908e2198422e8da3040216c431c847101d20e1c32286630fa61db47b7918314e50bce29980e90b6218e40d091830ba6169406487ec840313d43c282f3040224d2179c85b040313d435286450402367433187d30eda0bcc07483871dba251447942f38c8a13d435282011b3a198c3e9876d138613d41ff857b0d4a08046ce85b3115203e449f84310c8a198c3e887290fb21e8c3e9876d0eba092c296855f0ac216dc03382f71dba0bcc4dd443181f2191433187d90f460ccc43e89c113950806352820111de191425086630fa61db44bb420189ea1a9432283ff0c72080407483871696198c3e9876d1ede1cd44de42018d4a19141ff85b30c72128433187d30eda10c44b9838d040110c61ff86a50942191433187d30eda1f643d187d10e521d7407c857b0ffe10c42254465886a1fe2218c431136e38d44dd444b949638d453444318b66092c296845f0ac216dc03382f305ef0e1c2aa8629209d0bce76e84651486215c30e844b18fe0bdc1798f9d0862070c36d8dce8fff0ffc35284a10af6191433187d90f461f4c3b680f90ffe270449f47ff94a638d453847ed868e2bf2352c4f50942191433187d306621db419788d88c0b0cc46aa43ff8e320ffc45383310fd911ae101888687ff0ffc32286650fa60cbc198876d09ea23621ffc60511ee19145a486050cca13d43308da307fe0e3464e43ff8fa61db43ae846b03320ffc52346059692181407c86450cca1f4c3b686a50ffe22644e1c8ef12ef0e344bb46a592e60e3435249779dbe23ca44cc6050666270c4db866506661f64351863901f2226400b89ca8d4b1a944bb4b4989ea1e12598c331120d1fb619989b48eeb080c29146058fda181459889348c0b03a42d886610b12181445f8b488c0b08342ef86590c0a1dd48b74b31969a1fb627a8b310cc2368c3f688b6969b13d45a58b4d0c8a19943e984f501d20e1c2d88639065e30243b6878506623dbc46e4b4d8c8a2d22522ca411ede29125a4c4f501d20e1c33287d316922d2e250878496931db42d8863918121e147b789bd937a0ccc47a42019812080242dc85b13692d1659e897a967f0cc44864b3d8662232259dc5d31cdd1fae3f588d6966f0d1c0104b35866623da27ac4f512f12cc6197833111bd1fb654289bf148e10bc3f644f589ea13745db44f58e3217dc0558feb05d2106c25284dd0c722cc427a88990cea141c2a68d3e89eb17dc27a4b318c7216c48504b2d928a23da3c2c78518012cae00b8a6292f3251446f832f11ed25161998331137d1fae1998331136d178e7b7894488b30cc44e542e183de07fc2f142b38a66231c31c87eb08b20896170822484033dbc159897883e307c410080b2839705dc0b981cb02892ca680d80f302e12c9e2b68eb11001089653b82248d33027c4518698964b181c7538800963f358c1ac8324963712847b74b17958e023c4fc4b158c0e002a589c38d1a8d178e46385e29623233c4c7808f12d9))) (q (q (ReplayFast.packedGroup 6 0x16cc18783990aa2152c78a88e102fe0fb47bb83e7017e033c2118f4516023dcc02c83f9034216cc30a835f09c62b343a7800b1472055c18f82ef0a7d138e2298a390d010e662d9853501d21d7c2c081a122de02fc81e901b06ee0c3c2bd90930fce016c1cc80090b0215ec5db84e304061a7a187c581034215ec2d986390efa14d429980e922de0c3c0678e970cbe22123becf1503f2234c1f34211820608423bbc86512991d7e25f875f1eb22cdc2798f151eed1d7e25f85331eb216cc31c8555199a425a34fc75f1356233c34f899a8ebf1c0c48a88e9120224e44aa822f075e092c6ca46a58b661a942aa8f13203a1852352cfb91d6a185225fc025142e12fc5db45038af6424a270c4ab235e13fa11fc0670106102c36241e983d2215411041e98c76138484b41898ebe06240f48347034107a60c483210eee08843af823f003e016402a8993035207a40bf850283d316bc0f4835d0c2907a62e8858683131ddc110875f03d2174c2e8818883d31a9426d81e88d4b1d7c3bb8221047a068440086a50d151dde26f81e88ebf160411e426384ca098c608901d1c1d19f62b690da8ccf036c3334003a1fa000c00845df8bbe19f23a6c73507d11d2e575818b046d1d1e05e8ff88e1b2e0438683c516a50f066558b8b078232a2394c06100ce304238fcdd508223772388c49b159502c631480b08bc31784737400180022d4c1de870d8e1a1c446a5471b92522f3a388c70d18ee335a229c9e108a60f14387c3cb1ccd0b7632d86390a920b72374c3af162504de3be81368d9f13747ef425b8b663ed441d825a8d4b03247bb468191ba236c27388ea872f16c42d2434b844211ea109c21300210c46027815506210b761cc846f072e0b72179c2f30cba0d2a30fc9f9024623a21e9c3d31685185e5738ad88c0b126c30242bd85b60d0436782bc8c0b111c326911c82e72ca40b945f5819a033c2fa4041808217ee06c8fe88bdb0ecc75284251071179e2f38afb1a31179e0de81c11a65171e27d85e722a1163e19889168a8f26f41988867137914fe19788ec8a7b14f427ac23d001d11a61c9846888f718143874465868e1dda019c4db006511664638aec85f7021c23d42318c661c6a0e3c4d70a49057615581c68267088438c400f8cc20024007858a80f30cfc0ae8c20801f01e4099822100f22cdc00740798012003c09991050cc201e411891050bb2209c17d4231868e08c217dd10503fa20e421b8464857700d453f4133826625e2118c68b09ee13e43e58f8e826719840078347001208c409987770b0508c603c823082670d1c2668d31026621d40c5802d003600bc6b187fa84630d1c6988133059e0b4445881498c121a2a099c3471f1d01e62e983471cae161a01ac331128d003e03c814919f601e401a8133001e215403c8605029301e45448079026600d4007885500f21c3a007ce110c0a261453189cb14a60e4c89787990ee6003c5384079806a01e40a4832f0576277415d832f0462259215dc855065e1fac46082319e1e1f4c3c982331041052603c803500120524118897b166a138431d8f0f0fa61e4c88880f9212e4062118c07910aa00d403c81491a1a3c3c3e9879306663b8c4614149857626fa03ccf0f0fa600d40048231065e052403c832f1e1e1f4c3c982330a8e27bc1c989dc829300d40048231065e17ec0a442319e1e1f4c3c982fb046213d44b9845912e913d678787d30f2644bc52b8393148d08c617d8f0f0fa608c40a442fb936e0bec4dc403580122884099800909ea0cbc30b8f0f05b641cc504803514cd13d630b8f0f05b641cc504803513fd12062df912a826704cc240818383062592240c00902661eec24086811dfa275c4f486450cca1f4c1c78d8c890300240998481065e291c3dd8f0f0fa61e4c77144818266277400481330f763c3c3e9879304822082118c2310b1d11661c982410a8d04ce099800908b20aec7b644599eda052678787d30f261db446584df111e01e4197897512e6347400783930fd2126429f80f90e8e052424040798f2625844ae8963072601e2099c4f50bda12940998459065e171a22cc4a5026611622f6c4f500122884340861f0bda44bc7a583931f5d187e4eb89e913f619141c990d28bdb1e5c3ec8665065e22fa2c7c793065e163c2a3445988b223aa27ac4f505771294174874d057513d60048f0f0fa61e4c2f684f5065e44bc2c7cee30722290227ac58f03fa3c3c3e9876d0c7e187c1978a5909420e3427a8f6f1411187e1978a488bdb17b42fdcf0f0fa61e4c2fd84a1228517ee4dc823313b2151a2f6c9f113be3c3c3e9876d1c6a27fa2c7c58f1e1e1f4c3c98617065e44bc1998785072623ba2c7cef71e1e1f4c5a591430f09120684b898082bf3c4c0af84808577080c26e863b0c220d9a099c13306da163c2d4425f84be0aec1b1458f9f8e057c6104579805a062a2afc3e3004914163e584d106c50d561aa832f0e21112e3e5889c87ff2e9c3dc43ab94ea14921b0c66103421622096c12d0e610c3e29985b10b5621a473743098662252217bc3a1161e2f8a058c62f01610bce2e28b9921fa0bca00bc2930cfe10aa004c0091c22005a179cb9d06150ace2828ae50852185212ac203062a0d8200bc01712f108065db8588825f198456d400384aa000a00bc009002e0c5400440178406) (ReplayFast.packedGroup 6 0x4061378375021a34840878d4f037a044c088810100a6376c5b28485027a1b6c37984071aba05645f783cf1bb210641da405385be014c6e984750bdd014e1a8816117de014c64b82df0ae6376428d850f083235746ee81bb0a9a375c54680d7006e053c6a7808707ea06ec03080910de61bc437786af0d6e43ac13a81e1052e0b0c0698b791b91053e0c8814e8a9b3b1416fc0bd05be374c23a82a285bf058489a8bee817b02f4137cc9700a7014c048809c83ef3c4c5f7419ba0362fba05ec351017a374c0cd81f704de066c5f780bd1ba6016c1a88b6505be376c23a90130a9a0e6a16fc0910d82137c20c82779efa2edc21e426fa296405c41141f783ee0d420cdc0bd0d7e374a0a3cddf053e372205ec0bd01ae036413b8bee817b0d4405e8ddb028e34840b08043070e06340488bef0796376428d8d5d036e09bc89b8419087a224c16f8dc8828f1aac05ec0bd1a420f340a340bd8336121c6ea83510086063405e80930d761bd410f81f71ab902f61fa80bc8337010c0c6819b0d760efc1bc80931baa37641fa8dd7178a3ac420c835101222d9439a843c8337063476586f50212087c6a7819b1ab91ab62fb86130c0e37246ef829f1e991aae0a58dda870710a406943518d5605841a88dd3012215cc1c191368d570d446e980959bb61aac04a43839fae37621a8c09100b61ab46ea838306a2376a1c1c161070612ac356839b1046160421c46c1878e375235fc05b01223aca1a8c3c706a11ab61c185ef80b63f3a1c1c3831bb217bc3338dda890b12141d984251bb91aae0488d408ccf02441e483cf1ba62fbc02d8eb2828f051c5f745ef88ea374c1c18dd90ae70584204c3cb17dd0e0e04883831ba63f5c1fb8161226d0fde6ea839f877e376a1c1c47716ca0dae7e9843886a33acc5f742df850a0a3c6e281891b2509de0ac8d5c81d72fbc0308dc900fa04541538ddf1b261fd479040d582a2348205ecec51bad02460488dd9017e02f46ed83c90786374c8208dd4817b02f433e80bd017e377c06a90411ba503560488dd9081203541e58bef01ea03ac0798dc9192e35742fc83f70f060d4205ec0911bb203544118dd501ea03ac0798067080a0ef46e48c971aba374c03e82df0d6e02f46ef829f070502f607a8dc900ce02446ec840501e635740758c9700fa0b7c35a89891ba21afc3b487371ec21adc02880d504ee02f46ee836b1bae0dc41ee858d0ae617dc75e436b81ea37240798d5d01d6325c03e89891ba203545b2836b1b8a0a641c1c6c3036e0dce0aa8d20817b03d46e480eb192e01440488dd901e6357416f86b51ec209dc35f8769080a03540dd84330bee02f21b5c5a1063a0e0c2b2917084ef02446ec80bf07e6375c1bb849707d20e7c6e2858d0aa209dc6c942df80a20d441f98dd706ee0b7c1ce847519e50d46124816119e502f602880eb192e03cc6ae80f51b92035405e8dd706ee058467981951f820b7e1cf83730aa2364a05ec0eb192e02446ec83f301e6357407a8dc901aa02f46c988ab17ba1aea05ec5510b16129c363409181fa03dc6e48bef017a008c6c980910f7244da048c091052319f46ef40bd8122377c07b8bef01f635740788c9701fa372405f80bd0d561ab435787370d6e0b7c2f88ddb052233cc3ac8ddd06a204546e986070ada13bc84985ef06d6375c2c683f5081a0f721a8cbef00c201f489b871f08ea26243338dd11b8a14146c983510d811d665f785f11bb6143c30384388be30f341e38dd3022a375216fc1bb05be37746ed83cd078e17366e98413a02e37521a8c1910642353a148c6ad0d6e0a4444142df837606e46ee85f11ba1024607b8351226e104c6ed87851bba143c1a88dd301fa372414f80f717de01840788c97006e03ec6ae80bf01763f9c1d982df1d8a1aa42ab836b095a375c33b840f07ea1f7c1ed8d4f0eae1d64048878b0d7e09d42e682c520591e1607d8d5d037603c464b80f7082a035407e8dc9053e0d4489b87851e2a3a92209c3511ba603dc04ac3cd17dd024635686b70d560d446e980fd1b920a7c07b8bef00c203c464b803700fa03ec6ae80d5082626243c78dd1036e348404a83f51bae3a8c0c680910fb9025604a82850fbb0c846e244138826103c6ea91611bad0d4607b8bef0bd637541a887bb878e376a1a8c5eb1baa104c07e8dc9053e03dc0788c9701aa0d443c287b980ba15443c9c851073d1e1603e8bef006e1fd44c8435181f635740dd81b9036a06dc6ee8dd11a9e348428790b106a21aa23bec9830662233a38bc4dd209500863188021063a158a34fc4df04011a062a28773138d187e54b832f1445157e06f8fc2840308042c345058aa20e6a271c91502462ab21c2c98f14a208bc4f3428789923dda0a7c36f07ea053c143809285e712b427f427d8962263213dc61f139106be0ff8704833f0d040d7868100d70c542718bb70a66171413d827d05b62bcc5cc834106c60d9416881c9033e02cc28290d900d6157c1794235870a08d20d8c1b10475138e2e2827b062a0d0434f438589c640c41c289c88d3f0d8c16981ff1c391a0615e823d001e108a29fc87516cd138e4d29031143d108e42487f2857b195c18b82bd1e090e6630d8716861f2adc5f383cf07862f8a185c0f32035016602c83150ebe16040d0830b173a45b202cc75f0b0206842bd90930116)) (q (ReplayFast.packedGroup 6 0x3fdc2b4408d80a633cc0c68195207e325a003c04b1bae001c2058dd5081e0a4202ec05303be05c2003c05d1bba001c0cd8dd8800f001c6ef805d1bb617c45f7808d1e26374a046c0071bbe01746ed83bf0cfa3752003c0071ba601746ed8ddd011a2fbc1e38412811b06d464b812500a633cc0ca80d9000e374c0bb8dd1055606e46ee804b1bae020c80b8dd500ce1b0c35b8fb9011a220a0dac0071ba605dc6e882ab1bba405c6ea8067036a283c6ec41b58372012c6eb80830122039c7e1818d2079001e02e8ddb0096375c0298cf308c60f345f781b5000e049c1fa8312836b012c6eb808300ba376c0bb8dd103720aac1e68bef00a633cc7e38c9701b20fd483086c282ef01740ef805302ee014c679805d1bb607846e984631bba012c6eb8091036a377c3db87d5192e021c1fa8313020a353a0dac05319e607846e980471bba076c04881b508361f5c6e281df0096375c15281f70f9e021c0428d4f035231bc64b87f107ea1f7a0fbc04b1bae37142c8805319e637247dc8d9304161af409341e1836a07dc0da805d1bb60f1c2f58dd4836b01746ed8dd9036a0f3c5f741b5824a049a0cdcddb07920f0c2e6405d9bba01740cd8125024e208a0cdcddd012239ca093cfc7192d04960298cf3032a0492088c0d901be271464b405d884a0ecc00f809100ba376480b8dd301223acc204405d884a0ea2025cec5024e325c0888d5d00a633cc0ca8125009601720c9c4c9142d049e0c98dd9024e066c12441938222357402e809116ca105c025837d1d6241bc3a68fd6822301740c981111bb103560298cf302060352088c19b1ba6044402e419b80ba014c6798199192e3b140cd8125032a35740b388228337017476281b4833302444ca405d8332325c1ea8fc700b906666ed819917de3b1436041999d8a014c1fb8dd303c2014c6798199024901766ed8dd717de01741e78dd880bb024420b843b17de024402e802320cd01766ed83cd1ba5008e5f7805d1b2602442fb86130c0e37243fa8ddf053e008c359869d1e9a265464b405d81222d942a8805d086a18340cd867480bb154402e8053073611fc7e687c906f6162a046c08d0512364c1478dc9055a04940488f78833710ec26e839a824b066c0298cf3024a040c69081051a9e09dc4118375076e3c94858419b843e09da093cec51ba90496092819b04ed049613b8dd901ba014c679803f024a2fbc1408dd7218a1ae441186d106ea049c22e8077076e12ac2be839a850304947628822824b126413b83871bb203740298cf300a2059c6ae81551a420a046ea81251bae0ddc01f82f519810496202806301ba00fc03e83f306e2024c18986b90d6a1b4436d86950e6e04946d782d907ba122c248853122390a060b38d5d02aa34840db8dd900a633cc7628dd707e60e2a13bcdd900a633cc01f80911ba60f2c1bc8bef0d721b441e48ddb04ee3d1409282e51b2509de0298cf302060dca0cdcddb1bb202441e7819a84eb0534690426f82ce3572124c3bd1ba5087e048901a841b0dd4255846f00da18d20dac41700960a046ae4193882e0a020becce71ba904f61fa838a822702447eb89eb1c29026e6d78d208097375420b80910096026c5f78e890876377408990a9192d026e0298cf300e2037c04d86b10dea04f40c68195192e40fc89b413d882e024421d850f03c606ec6ee409b80a633cc0388417012219cc89b843d06ee22f430987f4809737540ef805319e6353c082818f036a012c04d86f10dca05f409e91368137077c6ea804b17de037c0298cf31a9e06d40c781e28097353c20b805301223a2421d8ddd0a2a064c64b804b0356026a0f0c37700a214ba09ec4ad1d4d044e20b809103c2357428d81c90e0a376c14b8113038a34840a6813c8227376c03e84170116014c048811301ae036c5f78dc900be1f841df8dd306ee3a9c65190891cde0e8a089c4830822019c089875a83c301f4208806700a633cc04881bb01b206547e181e3052e1bcc40d86db03a234842468cb28327014c679819303c2376c28d8d5d080e3e0c37841e180a633cc082841109062634089c4ad1d4e0efc6e940bd890612341b98dda80ef024405e901b1bb202f41ba8ec51bae044c1d984251bba020c2778ddf0526155c5f780e300a633cc01c8061054e08340ae8ebd1ba21d9c3b286af0d6e01dc3fa821f03c2325a10fc05319e609241ae8d5c841b02f41538dd906ea3b146eb811309de377c14983b3041a033c048839b08b200242be86fa83c30dd402b839c82270fcc1ce8057192d043e6ec810d17dd02f66ec8dd3017a043c20481b31ba637640298cf31d8a375c041840307e2059c6ae815501ce0e2c6908c9700c61d440c684df043e3f0c69b86f10dee1d4c3b48577086616342de85f71886377a087c0bd1ba6376408781118796059c5f7410f817a374c6ec8d5d08123b141b98dd31bb2375c1f884030106039c0298cf30122018c0db838b192e02143a8818d043e3f0c37886f7052e1d4c3b480d30aee10cc21385bd1bbd02f66e98dd9012b0f246ed4053817a374c02980948203043c3fb40bd817a37540298ddb07860f1c0fb8dd8817b044423b80bd0202336a088c1131bb204446ea80531bb63c4c09ec3c717dd044e0888dd500a60f0c6ed411180a6376c08886671bb1044620c805b012209da086c3cf1bb5) (ReplayFast.packedGroup 6 0x8e2df85bb134d005641a898f04962a9a003c0391bb200540118dd3007e2fbc0038d5d079a110c6ed40398046374c01f8408804700fc5f780150bd63764086801506ea008c1d984ef0526001c6ae8151002a10946ee803f17de17ac6ec80e31bbe10042ab805319e600e4030804b1bae020c69081c5008e01146e485f9053e05744c88dd10fea0c847ff4047838a00fc5f780e31bbe01840258dd70106371489982a522c61b0c3c587531f621724273842f07bd01166ef8015084a377401f8bef01c6155c03080071aba012c6eb808306ba37440ae85f71ad1008e02280231bb2005408a8ddf06ea00fc5f780071aba012c6eb8b6505260ecc2b88567084a0f3c6ee8ddb041a03542be84a71ea2054402b8d21192e07146ba80eb05560d746e84045804600fc00a8077094a043a011c03f002a024420c8fd7004610f201fc21f1ba600fc6ec8095000e09ba01fc0071aba059c78980071aba09d46ed8dd301223d146c9812700a633cc081806308c6012c6eb836f008e001c6ae808307ea01141ca80490d361a4c34b869d0db21b4c77f81291bba08cc01f40498096375c1b783f500a633cc2318047008a0e5408180071aba08b411581290d9a1b5436b869d1dfe1ab475c8ddc808b014c679810300c6118c0258dd706de011c0038d5d01061cfc39d873d0d3a1b5c34786d31dfe04a46ee8229007f1ab475c4015800e357400a8151007e2fbc3dd8dd4807f001c6ae814d002b37540038d5d1a42017400a848702ce376a00ac05d0092014c6798d210206012c6eb8dd506e2102c03380071aba020c03786d90ea61adc2cd83dd0b1a00546ee84b11a9e01140c6819d192e00fc04980db012e1a4c6e4820704e6358c6e24045800e35740e481c500a633cc081804b1bae102c04181671bb60efc1e18dd31bb2407481f81771b92182c64b40159baa012c6eb8371081634840248071076201bc36c875307ba14b42c6859b095a1b7c39986b70aae001c6ae8091039e011400a8dc5010a02346e8809b1a9e31940c5409b8b6e012c6eb84b31f76193c1758f94811b10a43418b2e810b0634042817b1a9d02160c680071aba014c6798087033a1fbc64b8dc9007e036c04940459baa012c6eb8371081634840248071076201bc36c875307ba163436f873300ba014c679810300ce020c0488ddf2266170c2e08f451b2601143498207010a353c0de810b067a3742042c3211ba2070c19e406f8096375c6ea8d2100920dc4205805d00a633cc08180670106024411c8109201a37746a78dd11e8a364c022806f07ba1d5434a820b0fb901be04880870faa012c037407180a633cc081804b1bae0dc420580910e821d143a98ecb07ba08e4084900d1bba353c6e880870faa01be190913280bb01bc0298cf317de00e40248d210206012c6eb8dd506e2102c03380071aba020c41183c71bb604746ef805d1bba071411c8fd90db21b8410387530e920f741d8858d2266170c4d680e11ac63722037c0491a42012c6eb8dd50816001c6ae848d090e37746ed81cf0a22208c1d78eb91d822b942fb84ad0cee047406c859b1bbe0b1c3ab405d800e35740488084809337540248dd3226e001c6ae8167073d012669080491bb237540038d5d0122017464b806f17de02146ee81c500e2036c80e8dc8810b144c4f54071800e35740378bef02ce376c243805319e6040c0258dd70816019c0418091196626b436d901d01b2372421e88b9083a377a037c7bb01ae014c67981030096375c20580071aba020c048851b087227ac0898ddd038a03644d6405d809237646ea80071aba2d9481f81a51e262fbc1e38ddb0a360daa024c04b1bae02441f983f1192e26546e94007800e049464b80490332374a024c007024a325c6ec83cb1389001e0468dd3000e06ec0258dd700a633cc024813d192d012602e8049011a001c0dd804b1bae014c67980711baa044411f86db00dd01c6752801f1ebd01be89b8155017a026a02ec04b1bae02346e9800700a633cc0488ddb00de353c043805d03a20efc6ea841901a61d1c6ed808d1ba6012c6eb805319e6001c0378d4f079a2fbc02e8071095a2e740ef80a880e3376c0298cf30096375c003808d1ba601bc6a7840d079a2fbc1b7805d010a054c3c3875300e102165b284832162375420c8ea507720dfc29d407187b60fd4093406f820a063c2588fbf091e15a2024c091009201bc5f7817d017a001a037c071011a2d9489b8419077215b42b88ddf04120aac1528dd1063a3712024c08d028e34840249137052e024420c8ea5077200ac7fe8dd10ada0aac6ef4049828e34840298cf3009204140ca8d4e8093051c690819b1b923ad46c980ad014e02346e980070376012c6eb805319e602440da8dc500de0a941058dd11bbe01247db86f5010e021463581e2836b051c690819b1b920a5c0468dd3011206d46ef82ab1ba2075c3e18dd5077e05546ed41b58096375c003840d00a633cc02f81d11a9e063c13e419b81220a7414c829f1ba237146ef80891f6d051e0298cf31b5e1b6c37980a7000e06ec0f340d98c26181c0a3408d83be014c0468f1302d9023678980d91a9e06540258dd71e262fbc030808d000e10340dd80830abd06560e88177810e024414b80d3083a377c15582a50fba374206ccbef01be014c679808d0096375c00381bb0962)))) (q (q (q (ReplayFast.packedGroup 6 0x16a01ec009004a015404680510406004c2a886070c26021401e85f700ee02bc04382cd1c49023603e80831dd232f203bc13f00ee0aa47134087840616cc31c81bb038207146a48d1b08e22e7203bc0610f1e04fc3778a8d1ad500ae101801300121544028802500aa181c309854b002a00a42bd85810b6618e403b90fd21ea203c380835703422204015830105f20c0c31a86dd202605ba03bc0611bde35846e580771bed02160308e611cce385c6bd8e6901ca01de0dd806f853e411402d4055804a014400485510026080c2d9914b00de015468a86151f4601dc70b8de51af6099c14d81bb0542238465c40778ade345401e80770796388473a8d8504ce0a6c04181bb132101de1e58df080ab014400485510af600043048e2921f601543718df10796379202ac203001215440288743002601bc0dd805480df399c1e58e7e80ab080c02880090aa21d0c0288061004a002458280011c521bb4009860900aa080c324878f00b71bbc54640558dce345473f4025802600040124051801200040288f1507d90146101801517b2004c61a81bb00121544611857b000217dc617809b0106015430986091c522c1487d8c31186e2ffc5c7883717e60374152805080ab004c00a809b185e00242a88c23186a080c5ec85b30bee301c0728055186218541f88fa308662fcc3b180650536028a02ac009002a30bc1018bd901ca01542bd85810a2a0802024c1bb1102012202ac203002a2f640098c350376154461180290a46147c21b84df191201265c78043027a053c5d58101179900ae6558e390e5235c471f8e051c1e38b420681bb0fc500a600982e8804f25644a183d71241006616b8604802b004c10180151f723ad4291816b224500562c080150c0e004c35286290d0a0684754863100360074000874a802b15ec2c080090c3e3f1c00982030a421b3c291914b02c205ac00a901b1db60a4c05d904718de233c480804911d208bc6d340158026080c291816b02aa15ec2c080090c3e00042d985351f8e18e42aa862f0c5202c479c8015000d004e01480130002285c2d986390032009c2c0857b03421a647f3802b03b63e3430a83590cea403c2848e45196239047258e4f07e61c44570402b8b02000400c85b30342080c31c83670cea0b3c30081d5031601540168d62804f006400085990af617d200cc6390b6615ec00c8085004e19d2014c019176e15ec0148085004d00a62bd8001012e016c2fa8598804f080c00085b30a160d9c0468614803316cc31c80290032009c01580b71d6619d48078ead0a120e742bd91770015004e00980c50182141c2db8089010e0d1c0374071855e096a009c5810c7216cc75680130af63f9a009c0010b6e01c404282cf0026075403b40138b6618e433a84dd059e000405380550c02004c4ed40a78b6615ec16882cf000218e433a835909ba14241a0865f10ba09fc5358eb30d4a006c31884a2812f002478a8b1d1d6a184c2a88bb70a12002a042c4f709f21f2a038c5b700b716cc30a850b176d012e0258f152009015e2718a3c80ab0c9419482e3208d014603286a080974014755804a802f14d42158017023e1552025c3810aa90006000804b012e013c02a88c700a2015c30380ac80af000404b8533003e168c31c88010e6a0f9a028c5b30c723abc2d98097118e07c430a404b812e231c2d980710c2a07c404b857b0a66168c1dc80010b02002400e85b30022187c2aa805100e22c0c0d080a70c2a015c02d88c701fe012c05981d306cd01c629985b30aaa18e439a8b2480971c0c0388b528003021404b8eb301e63aa43678b030b02068429986a51f8e15ec2d183b9017200242a88489001216dc0548f7304f2135c0e38fe50a42126402584e5089e000449d895712461ba449740b9810a025c7598ea9160618e405c8735174d02e62d98085012e3acc0798ea90d9e14cc5818581034202442a1857b0c3e1a942db80bb092a3f1c2d187750a420bec24c816b09ae31bc496893912b6012437e82c8810b025c0428bb709be145428b85b30c2a231c05080ad81fe025405940a99e2a3dcc40440a7919e012417b4085814e2edc28c8084814f2edc26e84d709be160404b857b0a66168c31c8367014e02a42e986070a0e1dd2054c5330b4616cc73786cb0fad029e1a7834903ae197c09b816e813730d42068c2e812f180c29985b30c7203242c0857b0c1202e404b8e6f0036067c33a873508b601641a387aa812f180c06485330b6618e404b90a109d5025e3048f731cdd02561a283668123006c01781f909d50216286877480ef076c30040718c3e0ebc4cd406f9b9a0cb2031c4d1064901760ed824280a7132c74b404b848e0a1a019c719203200cc07c85b10c7211c454240338b1a00cc43c8053154218fc0258a5f14f2112433287d30efe12d42738a6c80a7012c52f803314f2112425d8a6d0f0212745ca40338e322a1426b804b14be406400481851db205040198a6d09ca13cc24e8aa116821f94090833513263dd4194404b950a0e940298a790096002426e863b0cea154c2528d3e80a7012c0298aa11e061f4c3bf8719149e158407c8b7714d9014e536844d09ba18ec29e8a8f1e5a12b482f88790975012e29e8a8e80930ebc49c4047922616fc4884023804626a2022ceb30036013401fd12d02e100e61b48ad306c9) (ReplayFast.packedGroup 6 0x1bc047901d01d21612047c055010a01bc2c285b10aaa27f45578be0811b26fc02a8a85058a0214540805b150e36441258a3300cf0c5c6cd4055810a2a04037805b150e26fc2d7858114fe25ec294881f0f221e7404680550b4a16dc0338a6480ab016c543858114fe09043148054811b021402d8a872126160411e824115020c6c6d38087875e2992042c05b150e19542be8a7f04820156431805480ef016c18d8a8680e33b843d087bf1009019e3268b5080b72cb40388a8500b601bc0338b3b03120022038c05b00de002411380711502190433287d90e0e26fc0cf8a330c8e25ea033c071150219044df8a8900ee2a142df806680ef2cb4330853d034229fa038c05b00e22a2431f89bf0af62a144bd82c517da10bc523407188ca01be1108b2c80cf17f44bd405b8a7a29fa02aca65149a3c5a011c9a900461baa028c1231e2d0126125803d800e00ee40e825e805f218c253831b02e618ac23e402b944e16e4515402986ce0b0413540278e5e2a7a012cb43175e188a00bc561002b07f444380f880272c5c047905c800318e42d98c0900022c2c3378b0b004e15ec00b8013002a0cc433487d30fa21e9c74c802505b61c84647847a804b15ec0138b0b002e004c00a8333066219a43ec87a3136a1c844658b3908bd004e01380090026080c24c8523086a10dc30986a71139005e0098203230e0d1c0a44015804e005c014857b004a2c2c4928015094200bc48f8911071a1914785802a805f15ec0138009004a2c2c01480170aa2249400a800111e2203c296802f118623d447788ed07ae0e341258de6805f005c1d7802716161904250866312621f4c3b687d108923dbc67b838d1209005658580270012154400b857b002a004c1018bd10cb61f0434286090c0e019c1d38a9315fe0fe4229874f17b60a6c17f841103760c7c7e1848d100d009601380290af616040d08025123224ac4938541125d00962c081a1004e005c014857b0026080c01287730fb63c3c4ab82d51e110096012838d123e0ebc48d4025805600bc0128b1b123900be16a85e280572c6c4a04025804a0ebc498402587ae009483a8ca4804f16042bd861f002e0ebc013869f1271009e2c0857b0c3e005c1d7833114dd00967618f6f085a126429140178026009401386130af619f400085b3076e0ee4018801f0476005a013c67d0af616cc6418614804b004c000802508020fac01e86071d0e34542018e7e804b16042bd80250c3e00a400a80130406000401386090c0e00ac291802f01062bd401d8a930092114c1fc874f010e055c0b182670536092c5e08cdf175501262bd8fa30f8a273201dc5511bf2273417b402f840600540138609005616cc0008c9b0c0e00942bd85810026387c6178d831cf239d404383cb00ee39846f7855104ce0a6c6d9883100762642013c025005215ec2c08013040600042d980490a421854038802700a2015401780871cf239fc33f870e80ab37c46f783cb0cfe3792017c055005e154433f8db31b06099401d80df10622642017c02f05d9015615486e31cf638a429a402f81be018402a83cb1cea14d41f683eb1c522c1401780cf197e19448238fc30322355a02ace610a6a0fb41f58e29160a00bc0678cb90ca2411c7e181911aa5014601380290af616cc024861500e200540098203000217dc5ec8c35186e30bc6188bf3010e14d433f80e700ca0aa47148b0518462e3c3288998804f00a42bd85b30092185403882030026452c00a85f70106009c5ec8c35186e30c45f9808701ce019415486a107e60fc45c788711845009e0008581004a2bd4014857b0b66012430a8071002a004c01384531bea15441328db8804f080c02480290af616cc30a8071000216040128af500aa0144009914b0c3e0054043802680ab1d0c6b0855104ca3562028cdf71d0209941e58dbb0aa239a2013c58115ea01d4013857b0b661854038805105520aac152874f1bc2371c2a885491db621c419085430e05014603081a7010617dc05186c9016a1d8c3c5878900aa12c427385e90b960f5c5638acf08660f4434583d90e3501262c0857b004a187c01480150026080c000842d1ab6184c015804900c2016c70f8e251c4e020c57a808700a243f46e583a104960aa42a88e0f0d8a40a40ab86db02c6349c1088cfe80a3389c700859100a1016e024806104060054309802b0002356c012857b0b02004c2fb805b1b0636246c5808315ea021c14f826904ce1b246ac8d610f161f0487e8d771aca19e42f4405b809200046ad80250af61604009806f1cf22bd413482671b7237d402d8e3e80df01240308203002a184c01580011ab610b40148581004a15ec30f808700de39ec14f80771bde099c4cb8831135e263c1c683d1016a17048034077a1fa381c2e786f5151901be0308af504d2099c0378dbb1bee390402dc315101d015658c85c109d9012610180150c2600ac0008d5b085a0094014857b0b02004c5ec8c35186e30bc6038087053e020c028899d0b222ffc87e82f717e615440328c231f860634024405195ae2bc41c683d1034d00ae02d8bd901ca301a012c0130406014401280550c0e184c01e802b00b7038406f8d6a807b00f420684151cf500f673c840f1d0900ae004802500aa0234309805100c215ec0098203007a00ac6c48df51c4a1f0472d81b91312)) (q (ReplayFast.packedGroup 6 0x241a085c51c522fe2059c80d0662218204dc07b0a7a1f4c3d380830102026c83d8ca720d221142db80b310b222ea059c07b0012089c3d390690b6e02046538845010641ec0598859109d02ce3d390690eba1c54041807d01020a542fc832f07f6214a04dc07b0a7a026c421886f0c7202cc41f808300fe1f4c3bf9049107a428442040b38c723024420409b865e01ec29e87d310c2205438a807b0136089c00440a78a7a01ea04dc07d01022c22047d0491115022e0d1882c80f701ec04580898952008a03dc089115a227c03d8825115e0af443b88950c96008c24c807f0106113427384bd0f021dbc3bc84a709263c5c1d78b43108a15f44524089915a18dc001847323060222022c18509b601ec03f808300fa020433a86250c4e2d645ad8b470842011424b80ef01e21852045c86d065e212a044c3311015016e0f4858a80ab022404580c3018a31f2028c64b051901362d383fd0b5501260e78382808f1d8408b8b0c808b134419340238636008a01fc233045e277a01ece9110320962017c23307260b9c39187250f2e1a02011c05100aa1cac7828023005e012402d402f8b020114017899f0b0200bc02280551e0a00f455c402f807e01140478055005e1cac7828b3d0466026c11982d7049602cc003826d009a1c7201fc72b007e16040238293008a08f4053860d04820c3a053c03f1e0a011c2c08fd10396023c66d84771f9500fe023803f0e560a4c05a40498092019a011c0a7008e008a053c0a70e56008c14985f7016b10e453540a7804600fe782803f0406011c22b40238046016e782832f126a0db44e740239e0a1cac02a85f70092008c2c2404d876e0ee4018826080470154017872b1d76029c02d8eb501ea03a47598fa700460134682405b9d761cac02a80a7005e016c2d68368814f165464190db15922db40118e370792392a02dc0e906d2008c1228e371a0a393c1e681591831015602a80510e562dc202ac05506da0144017872b181a02f4198849b123e0e3468182a31c650156336862b1e0a0152028c003008b3c14101803f08ae016c75d8f05008900fe101866d0c521cac78284610a460da40ba8613008e3ee4053402f824202dc01781210e5603040288a5b0172126c47d8f050006080c892893d216200fa028c0b5018200bc395808f00a22522060c1210cda18ac1bd80030cda18ac090837b095e00bc3958308817300bc33681210c561cac53480b915be12bc05ec331126d02e6395802f14d2048c0478936808f40741858368805f02e433681210c5600bc1bd8944805f02e4023802f1e0a1cac01d800704960cc44ba40b98e563c1401d808f008e00bc33681210c561cac7828007049623141bd8fc8808f02e40918047005e3aec01e808f11a102e60238ebb005e261401ec24b0e563c1401e4047808e02d60908ebb1e0a080c49e805b008b135c1b2836907fe0112023c0030246011c04789328167092c1198007101e36aa047cf050169011e0238003024600bc2238f05011e160405980b583ea3a0c0ba836901ea0112059c9470f1a2322047c121016e252a023c003005e04843958f05024602dc464824b020e001c19a881d06c500be78280b30172023c091890d017a00bc78280b90166023c0918909088e1cac02381210406449409c805b0936135c33d84e71215023e05c808f01663c14598408f8cda18ac0908f0506f612bc04740b38cda048431580b306f6000a059cf05024228bc05a80b321623c14518849b0006080c49e803f9f8e1be2017c66d024218f43958f050b0200fc5188a3712e228d41d7802f018228ba01fc12101aa00be2c0866d0c5611f47e88f05005e072c0a6803e81ab160478280d515560484552839b071e3c5c1b68907016642c4101893d1f8e31c206ac5811e0a048c1cd80d51212261c559836d0466026a06ac5811e0a048c06a890f06da2ae206ac49b072238ca060c49b07220f4a05ecebb1e0a28fc2c780b9824202de78281f506d205c401f90b1003642ac09540b59e0a23b41b68002816704841989125000500fe782803f06c902c62c585870ba22b42037c35501620ba42cb849901620d54055885505d202cc26e806f0b5204d405a8f8d027634c205ac63b09ba19d469f800f0aa61e4a059c35501620ba405582031ace131c06091091f1902c624f830c815f11f431984550e9608c410a8cd4815b02b438583331f0a281a056ca1d06661c2a054c1e5131609a41338ce8814f15542c2409b967e0c6c1268f17149a2ac204bc32f0005023e4a2890c811b2cdc110406395e6018a043c19f158502160198a9e80ef01f454d406f82d6057a033c96b1301016e25483190a4a147c22b8ea9108e006c0ec814480ab080c26e80ab05d211e4754845680230c6c254836c80070154042806f000614cc2c2400392f6016c543831b00de01dc033824101d216c402a808500b62a1c31b885f010e29dc87e80110006195c7828fe51e1a452416e84c50ef5021e003806f00ee019c12085b1010a03a44fe8a81010e098a03bc055010a01bc11e8f150b622ba4109808d087e3ad403b8a9c811b016c543831b010a01bc11e8f1515d226fc02a8a85058a2a0402d8a8710be02341278a32811b195c782855106222a52033c055150a02144df82c500de016c543808f011a16140338a76811f01dc02a843f010a) (ReplayFast.packedGroup 6 0x562a3807d0152088479380210f5e00542a340a980fa0204054800114f102a6110854680fb02042a3807d0442000461e4083807a11c2040c4f51e4d01fe78787d11d321f64351863f213a13a463c8c9906720cdc054407d9e4e00843d785470442224405988870ab901ee01184a9000501267e28d1e807b18e411e86370c7618e41cd800f046a2b545b1402783d601f2012cec5088214e408f401984a2004e0108013004e01ec32d86590ca6187c040801914a22a44129879b0e12461c16080d7130608d413540198ca6004c32c807b007a187c5378a510002280c0424013804200f401380190b62188423880128033194c01e84cd0cb2009c04185af0c52174c2d290930cb6158c748804911ca187c03d8ad507360ebc6f28edf1cd215643b58cf70032009455340498ca600f426688e50cb2187c32d8ab5160e1e344cd40278042009c32c86530b0d006655f8019160d009e0138653007a00047674027804e194c5138653007a133401388e50cb2187c32d863d009228f453d8a5115c6260a024c52d099a01244ea4027807a133432988e50cb2187c000862d065e29ec01380f90a5a294412b81791da501ee3298021172d00f6010803c80af00346b3403d807a000a024c2d70f621f1c3d4879f227a3b844ce403d80ae00f43298c92807b00f406482210ca601ea01ec03d0ca634f201ec04900fe194c4cb899b05ae00f44c786530cb2187c294863d142901fe32986590c3e1e344728e471872111c59940498ca6196430f8529007a196c5568ab505fa2a9a01ec65315b50036414808100420d1c5fb8d7f040607d40ff81cd009201fc30f800d0d0e16dc2ed803d0ef900361a3800d009307fc0fa820317ee0204024862d0d223b4c25b818b005a09fa024c3471afe32d434383530091020623288290b0e020417083ac810303242c4407181f2035422f89b4804303740048081004208842328661017a1622010c0dd0012020403883470d0e32d431c80d90cc2167c7698d31004211942c4408180e20d1c34380e1196a35fc06e8639039a036404084f906a6167c0698ed31a623b64102863305c616c43da8b7b028a179433a407181ba18b406f8001001203941a38ed301c614fc00d807081cb0374004808101bd038e7b9869081bf037407185b10192196c33080de81c7037400480d90c5a1a4425b905481c3342c34440dd936640641a3872c81b313d406e863901b20d1c33a800d0d12130469840dd8192036433080dd01bf29dc2c486590bbd037646386610676021c2c440d98a9e0022058c0b115f1035e51e824b13050356000887a81a329a41978a00819b442409640c58b6636d406285810af62bdc0048422818b16cc31c8b830b66000406480c513b61a4431687128193000459b40c5819a03441a685dd1cbd021e32e8315010d030e2558a5c81830fe480985948173002431c80b78a9e19d2059c0010066005c2a340b181661994321866900de02c4320882b14d102ce058866900de20ac19786650c82190c50040b19e1e19943218a71065e2812022c0451f8502a60228bca814f01143c740a1808a0b2a04fce6f016100be1c98233005e186c30e8545175e11a204dc4e71561025633583f8811f129c0114081868e0202014c203005102062b08f6503fa137c7148db1036101c6006818a80af17dc04740138ca6108a006c00d002618b47c587188027004c02b806f00ae133432c862d10f6391c192868d0cdd015e007823d0c4216c433a863d0c5a0c9c26188010b6e0b841f0403d9d9e33146a68a3d00e22722009c6531c8e108a006c00d1afe004c1b382d100ae1a2c2ed803d02ae061c0ee403d802618841b38d7f00ae1a2c10d84db0ca600f4211405789f613f43e5403d801e00f426c823c807b004c1b382d10c42003c11e81f90b661d7c8c18279007a3d140b7403d8cb618ac85884d4802718b4193865b0ca600340ff81ef0cb235fc2ed868b02b605a484481f506be059426684c1176e08f404f800f0c3e08d401e80810152015c125827b1b32322c0098776801b0d9410186590cb600ec04a8183000e092c0064095800619645b8408f8ca6050a041c65316a902064d08b11192901fe57785c701a501f60c080950356439c0d6407b8662253202cc1a11205011603d804500b219143218872808b01ec0228669014e01f4035806e80b3011402c407d80f6011402c8643112d0166332807a808b026c02c80a1011e029c03f808300fa02044308331101a136c0c284730cea2d1c0228b5b16b20f9425c408f8fa61dfc03d807f010602cc29e808f114102ce3e9877f0f4e01ec059853d00fe020445088b310fe3a7c30c910a816716bc6da807b0a7a02ca050c07b0a7a22d202cc0b701720304299807b0cc202f431c85b30cea01fc03e80810142030c0648059009a130c6364059818601ec33080bd014218e42d986750b423f142bd8503018a0c842618058818b01fc03e8c730a0231ea061c07b0cc202f405085330b6616947f286ff0bae17541908609035e0d9a060c0c100f6198405e85b3000212fc06180091daa38a482a836701a20ae47a38614818716cc041807d010232842bd8698818301ec33080bd0c7216cc33a8001068e2cdc698807b001223843af81f90dda0c8c10a89b109821d2a05ec001011a068205cc83310d502de035807b016b))) (q (q (ReplayFast.packedGroup 6 0x2d42db85d90ba602c401083d7044602de3d487950c4502d6827900f0b5e00040448659016218b426680150042000c29586230f221e9488582710d21000e0018f408167000c767402b800600aa023c003008d02c6001861e815f000c1c240ad8006108a054c0030ce1029600188e48143000c53740878006279a042c00314a101fe0018a6080fb000c4fc406d800628aa035c003143501a60018a2c809f000c426404d80062a8a025c00313a9012600189c8807b000c4b640318006260a016c003132d00a604c90aa8043000c6624017800628ac51385bb1459003e0018aa300fa0212001c0210005002e7e2825d07de36c2004c4df0141000e00586610b0e000c005836080070024001819f0095000e38c8021000611ec00580b10fb21a8c197833111c6120446b4003802e17dc23d800b001e089c80c80b10fb21c1c0048721060e38ac0358335000626d41258028801713d40438009001e3c540fc8551006215ec29c803d009239bc2b6856b1fca10e40168661118e01b431980690956002a024c009001e3dcc02780310af61544562802d0cc2030a01ec57b001216c4007802d0cc200c478a85510a722c9c0268f73009e030a018c02d001216c400780490af614e42b082030aa200f44a88eb51eaa07e413c88751112014c26b9047164e28e4018800b0c2e2bfc3a780a506b2055c28486f3159a0c7c22986db05de084201ec009001e012401685611e2a09e401e8f751ee6013c2d8800f0aa2080c2b0802100fe200402984d706ce2c9c1f3817f1eee0c842008aff0e9e2a4c386845300ca204c14d80a880ff080c29c856d0ad60d9c19a8e9d08f500f600485b1001e3c547f285e1007a0f9a004c00912a6002400b822100fe02bc0998a13015902be0108009069501fe02580b509e9002600484df017213d2004c009004211ea019c5bb07ae3a7c30c85928013080c00484f5000219bc4438718801300cc78787d11d3218fc00b807f001213a42ce909c801313d40048f0f0fa61db44f180af1c22005401682bf13e901fe50989a2806713d400084df00fe00cc708802c80ff13d405780088067005401984f500123c3c3e9877f065e27dc4f28a251c1205e403f40af89b6061403f4017816602bc00b80011689005e059801700d617141a080b70042019c05788d1119211ac46640b7802e003c7148255128902ce057853d111902be708801680ff05047d94017804214f403f897d000626140008067002e232a03fc53d065e259c19780210cc2232c4af881112de259405e856100ce01fc4b4409181220052056c94511bd0286037858a812b007c7f08094807b00f4604409b807a1842048c03d230501c601e87ac80df00f484b406d807a33b2034c03d00d1016601e8fd2806300f4060402d805a003c02c804f047500b6037800f00b2013c036802d0062085410b8eb3017602fc038802115160fa4354852680e3003c10a84f50a6e00c42d88e6f009a003c02582170cc2114401e85650b1101be0078059009e3acc07b80aa80b3003c27a8551007a003c27a805909ba02da02cc0591e2a003a02cc04b0cc2008421c806d001e016401e84511a7e1cc4066821902c6085c32f8ec907f1016602584f5023619943e88e99087213fc23d806f015a0164229406f8cc202b438c8abb0cdd01b627a822509ea07cc1104059958a2b22029c03d0ce9012e27a857b09ea1984029804b00420684000812f1582198c3ec87a300da03e406a88b700b20ccc59c807080b3068402c89c111d901b6465812f00422b0433187d90f460cbc145833111d6238c4e088d480a713d402580090a0a00f427a8661009600840d085b300021ce427a857b001214cc02580211e2a2ba40488661034209e400084ab00da00f433084f50af6012c010865f000212ac0048f1515d2068458a804f1d662dec7b980bb0c663f94029832a80db027c4008f7307c6013c005889b1e8e2b72025c4f50b66198406281a10af6012c29980091e2a2ba4036915d0f6a3dcc10b804d0cbe1ff2036c03d11c2154478a85330af603142d980010e6201347b9804f00da002c1fc81690cea197c27f846d08a62214386870a80db181c0bf8800809701bc27a80010012154478a80c91e8a01b47148ed520aa012c1b383630e8e05a4005406d807a13d42d980010cc203140d0857b0012414433a8551101e07e478a80c91e8a026c194834300d9026e00a8b9d03160754067889b068a0eec566874f063e114c08c82ef013501b627a80010cc203140d0857b001216cc82888f10aa23c5435380c91e8a152c1948fb3068a13448ae806d015e182430983b707f21384215406d89ea002435380c901a6100433080c5034207e42d99051031615442bd880f1e2a3d14470800100da0284059804b8af616cc02584ef0c2902ce2ca835b065102862fb816902a2001c1db82b300ca2fec1e08a950bce0a6414280db014101b601e84f50cc203140d0800903f216cc828818b01923d1447085511e2a1a9c00080b3151618cc20f867506ce11f408c833500da1f9451c870a819300f427a80c50af619840d085b300020b44451861501f6414403783670cea0cd408c80ad0fc902ce3168a8a815306ec0224081830a0052024c5b1041e012200acd25002a00442a3407d8b7603e200ac547010200542b08a070102151c00a8561012d) (ReplayFast.packedGroup 5 0x24016804d00270cbc00740098012137c00181970932004c04080910b6a005c319801500ae394400f80ed0116440a00bc08109be2bcc193832b046e0adc00e80ed011606b40f681fb0506014c28e40138cee000c0cb849909be07f415a802707560232007c00f016201ac00985830ac20084043802b1c22012c03684df00920b5c01e852d0c9e1ecc1258ae307aa3e54040844500ad003e0358011001e15840018087007a215403e802f0091003e009806b0066003c0fe836706ca0cfc41c84df00f22c840148062801f01ac19f8839010e004c708804b00da0cd41a38069002e192c0078f53058210bc182400f868e013c009806b09be003c59080bf00b900ce01080131c22012c036842d00660cd41a3805100d100ce216806b010e0084009806d09be009c04181fd009e0d9c160805f01fa395c8a08069002e05e404085ff0f7a1dfc3d38032802701ac26f802703fa020c02785b300de000c0cb849900260cfa01cc0830aea0154110402d801a162a007c4d1015a106c05584df067e35a47a98b2102c6003c61040118022022405640118022137c0fe802d0242308402c81ab0166137c0fe852101e200e42168a55087a0c547b2841d066a0c8404f80210b124544023828d00d20cbc026402d8242308401680ef18ce02fc0fe84df0356461c02e402d824207f426f81ab00b201c405a8c210132026c007d1050faa143c190809f03263d3c7e391050faa027c010800f013a265400f85ed016e00b4057838d012a2a0a05bca991b7e0f146dd400f89a213dc007832f002d026e038850f0711026602c81fd0242137c0d58c2100c707f41b382d31ad2368403140959ce20f14734402d80fe01f4117802c80c70754040806308620232038c1fd09be01c404d836680e3308419f80f109be07f41d5910509a1016626f80590002048461081fd016e02541b48f65220a0cfc24c80b901321f547788071000502e60908c2103fa137c0d580b7013a02fc0ea800d0485025616781fd09be06ac3e6833f09320b440008c211f8e265404e8071012a000a05bc1fd09be0164290403986d203bc01c40b582421c5c47f80aa811b12b42834015899e005202bc4d30029014e278801480270eac21b844a801b0034009808c801b004c59b83471a62015c00691870c12183c02986870d16130431681d50af22c7a052cd710cd6361a009c089002602141978086802702d400980a5068e031a052c4cd002a022401083d7016a029400980b70d0a139425a87810f2a00040018bc7221e02e403f40b78112133400a802107ae000400185b70bb2088c05b80b0817308cc01640b5899a005404480010006)) (q (ReplayFast.packedGroup 4 0x4e3dc8004801b001400b850500020da40028b051d6a0d94158818d00460034007c14b03520af4858400d87f23b148b9867d000e019441a800d00ea0f2c6b78e2f1a5638dc20781b705520112006cbd5181e2e2c5de8043036e17ea002c36506d20ac40058f11002e00640008017001a0e6c1b4800b14aa35a41b2894f031a0074044800507f2007c76281bf106a00fc00783cb1b510036009800106d2002c1b282b105a615f400b8edb2202022400688172116006411085f3072d004e000857d06d2002c6b48a550029003e60b8be117aa2e2c0dd8040801b000400d8365026205b415e912c801700042c08017073615fc00680891d0607d41b482d10c1e184c3048039057a08841a284d1001602440128401000202240118499000e0fe4007801f00ca3f1c0aa82a9002632ac69680a5036e01da00fc23d0482369200ec07b0001005e0478000802b0ee41fc401385e60ef42ad80131c91003e71b8e4b077a3902004c3992289000e0448001815a000442a8009015900060078001009200c4162807f0142021424d905b071a420c3de4001815a00240598001000500260048220802703442738b22801f004c0564003800602b2004c0030b62003c04180968007003c197805b0012000c0078da3014202a403f8edd0ee21e5c89780308013) (q (ReplayFast.packedGroup 3 0x740448b3c800b0014000801d046615f4000800301120aea002c0010afa000c00e8005011200d2002c001000a0af4001801d0046126400b80090f321e6c3b9872701960b9c198861d08cd00260008005003a008c24c80170012022478b4005800215f4001801d0046126400b80111e2e048c4a38933072239dc76e400383ea002c0018439000600041b48005160a3ad4005818d0046003403388fd182635cc6578037043a003c697400d86d2001475a800d182601cc03a8061160a32bc6b983650562063400983f91c623b1441a8e4322e619f4049836f000e392c35a82a9081e1cdc05380a307b606cc724842505e1) (ReplayFast.packedGroup 1 0x831b00020af40008003000a0024044803b1f92001a004c3310039001600080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30265 : (runProg 6 (evenMask 217) (s30265,get4 s30265 0) p30265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h48 h64 h76 h84 h86 h90 h93 h96 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30265 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4055 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z802 76),(R (R Z5280 u86 86) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1977,Z6824,Z1977,Z1977⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7636,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4546 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z5398 u48 48) u90 90),Z1077,Z1077⟩,⟨Z2188,(R Z6936 u28 28),Z2188,Z2188⟩,⟨Z3256,Z7826,Z3256,Z3256⟩⟩,⟨⟨Z387,(R Z4950 u90 90),Z387,Z387⟩,⟨Z1375,(R (R Z5799 u48 48) u107 107),Z1375,Z1375⟩,⟨(R Z2449 u107 107),(R Z7130 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3503⟩,⟨⟨(R u93 Z628 93),(R (R Z5085 u84 84) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1701 65),Z6715,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2703 116),Z7467,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4162 u48 48) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z5302 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),Z6852,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z7713,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4627,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u7 Z1141 7),(R Z5416 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2256 36),Z6976,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3328⟩,⟨⟨Z440,(R Z5010 u102 102),Z440,Z440⟩,⟨(R u93 Z1487 93),(R Z5844 u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2504 u128 128),(R Z7217 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3564⟩,⟨⟨Z687,(R (R Z5176 u48 48) u84 84),Z687,Z687⟩,⟨(R Z1762 u100 100),Z6735,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2761,Z7517,Z2761,Z2761⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4227 u48 48) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5363 u90 90) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2081 u100 100),Z6878,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3020 57),(R Z7753 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4904 u84 84) u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z5502,Z1182,Z1182⟩,⟨Z2325,Z7018,Z2325,Z2325⟩,Z3382⟩,⟨⟨Z519,Z5031,Z519,Z519⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6014,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7293,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3644⟩,⟨⟨(R u7 Z720 7),(R (R Z5202 u86 86) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1822 36),Z6757,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2836,Z7561,Z2836,Z2836⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R Z5380 u90 90),Z969,Z969⟩,⟨Z2145,Z6898,Z2145,Z2145⟩,⟨Z3071,Z7797,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),(R Z4931 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5759 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2393 126),Z7074,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3430⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5062 u84 84) u86 86) u102 102),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6362 u28 28),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2637 u52 52),Z7416,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3677⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5263 u86 86) u102 102),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1897,(R Z6796 u28 28),Z1897,Z1897⟩,⟨Z2863,Z7598,Z2863,Z2863⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4094 u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z5286 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),Z6833,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2911 116),Z7668,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4566,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R Z5402 u48 48) u90 90),Z1082,Z1082⟩,⟨Z2202,Z6942,Z2202,Z2202⟩,⟨(R (R Z3260 u125 125) u128 128),Z7843,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4957 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R Z5810 u107 107),Z1381,Z1381⟩,⟨Z2481,Z7147,Z2481,Z2481⟩,Z3515⟩,⟨⟨(R u93 Z644 93),(R (R Z5138 u84 84) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u36 Z1714 36),Z6720,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7471,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4172 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z866,(R Z5309 u86 86),Z866,Z866⟩,⟨(R u71 Z2023 71),Z6859,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z7723,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4662 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5466 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2287 76),(R Z6993 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3341⟩,⟨⟨(R Z464 u12 12),(R Z5014 u48 48),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5851 u48 48),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z7243,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3572⟩,⟨⟨(R Z699 u94 94),(R Z5184 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1767 36),Z6740,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2769 u125 125),(R Z7526 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4243 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,(R (R Z5367 u90 90) u102 102),Z924,Z924⟩,⟨(R u57 Z2089 57),Z6886,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),(R Z7760 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4914 u48 48) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1205,(R (R (R Z5718 u48 48) u102 102) u107 107),Z1205,Z1205⟩,⟨Z2336,Z7033,Z2336,Z2336⟩,Z3388⟩,⟨⟨(R u76 Z575 76),(R Z5037 u48 48),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u96 Z1585 96),Z6046,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u116 Z2589 116),Z7300,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3651⟩,⟨⟨(R u71 Z733 71),(R (R Z5206 u86 86) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1829 36),Z6764,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2848,(R Z7578 u28 28),Z2848,Z2848⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4300 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R (R Z5385 u90 90) u107 107),Z982,Z982⟩,⟨(R (R Z2161 u46 46) u58 58),Z6918,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7802,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4935 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z5773 u48 48),Z1341,Z1341⟩,⟨Z2415,Z7082,Z2415,Z2415⟩,Z3446⟩,⟨⟨(R u76 Z591 76),(R (R Z5069 u84 84) u86 86),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6438,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u116 Z2643 116),Z7436,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3696⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),(R (R Z5267 u86 86) u102 102),(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨(R Z1920 u102 102),Z6802,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2869,Z7607,Z2869,Z2869⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4121 u84 84) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R Z5291 u86 86),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1995 7),(R Z6841 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2920,(R Z7692 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z268,(R Z4592 u107 107),Z268,Z268⟩,⟨(R u30 Z1090 30),(R Z5406 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2209,Z6953,Z2209,Z2209⟩,Z3318⟩,⟨⟨(R u65 Z421 65),Z4961,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R Z5819 u48 48),Z1391,Z1391⟩,⟨Z2487,Z7154,Z2487,Z2487⟩,Z3524⟩,⟨⟨Z654,(R (R Z5148 u84 84) u107 107),Z654,Z654⟩,⟨(R u36 Z1726 36),Z6725,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2735,Z7490,Z2735,Z2735⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4183 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,(R (R Z5318 u90 90) u107 107),Z877,Z877⟩,⟨(R u36 Z2043 36),Z6864,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u121 Z2962 121),(R Z7743 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4674,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R (R Z5474 u48 48) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,(R Z7000 u28 28),Z2310,Z2310⟩,Z3355⟩,⟨⟨(R u76 Z477 76),(R Z5021 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5958,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2525 57),(R Z7253 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3610⟩,⟨⟨(R Z704 u94 94),(R Z5189 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1791,Z6745,Z1791,Z1791⟩,⟨(R u126 Z2803 126),Z7541,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4255 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z942,(R (R Z5371 u90 90) u102 102),Z942,Z942⟩,⟨(R u121 Z2115 121),Z6890,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),(R Z7767 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4920 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1228 96),(R (R Z5736 u48 48) u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2345 u125 125),(R Z7058 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3415⟩,⟨⟨(R u76 Z579 76),Z5042,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u93 Z1592 93),Z6142,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u116 Z2602 116),(R Z7359 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3661⟩,⟨⟨(R u71 Z742 71),(R Z5218 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6775,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2852,(R Z7588 u28 28),Z2852,Z2852⟩,Z3858⟩⟩,⟨⟨⟨Z141,(R Z4334 u107 107),Z141,Z141⟩,⟨Z1023,(R (R Z5389 u90 90) u107 107),Z1023,Z1023⟩,⟨Z2171,Z6924,Z2171,Z2171⟩,⟨(R u126 Z3205 126),Z7811,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4942 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1361,Z5784,Z1361,Z1361⟩,⟨Z2429,Z7096,Z2429,Z2429⟩,Z3470⟩,⟨⟨(R u76 Z595 76),(R (R Z5073 u84 84) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u1 Z1672 1),Z6574,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2647 116),(R Z7446 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3712⟩,⟨⟨(R u76 Z791 76),(R Z5271 u86 86),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1925,Z6810,Z1925,Z1925⟩,⟨Z2875,Z7613,Z2875,Z2875⟩,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4146 u84 84) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R Z5295 u48 48) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2010 71),(R Z6847 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z7707,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z284,(R Z4602 u107 107),Z284,Z284⟩,⟨(R u7 Z1132 7),(R Z5412 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6963,Z2242,Z2242⟩,Z3324⟩,⟨⟨(R u65 Z428 65),(R Z5002 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1430 76),Z5833,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2495,(R Z7178 u28 28),Z2495,Z2495⟩,Z3534⟩,⟨⟨(R u30 Z669 30),(R (R (R Z5158 u48 48) u84 84) u107 107),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1758,Z6731,Z1758,Z1758⟩,⟨(R (R Z2744 u54 54) u61 61),Z7497,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4211 u86 86) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z887,(R Z5323 u90 90),Z887,Z887⟩,⟨(R (R Z2077 u100 100) u102 102),Z6869,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7748 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4687,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R Z5488 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7009,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3375⟩,⟨⟨Z493,(R Z5027 u107 107),Z493,Z493⟩,⟨Z1572,(R Z5990 u28 28),Z1572,Z1572⟩,⟨(R u121 Z2544 121),Z7273,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3627⟩,⟨⟨(R u7 Z713 7),(R (R Z5198 u86 86) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6751,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2826,Z7549,Z2826,Z2826⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4283 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R Z5376 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2128 121),Z6894,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3055 121),Z7777,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4927 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),(R Z5752 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2380 126),Z7064,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3424⟩,⟨⟨(R u76 Z583 76),Z5052,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u96 Z1637 96),Z6246,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2626,Z7404,Z2626,Z2626⟩,Z3670⟩,⟨⟨(R u71 Z749 71),(R (R Z5258 u86 86) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1883,Z6786,Z1883,Z1883⟩,⟨Z2856,(R Z7592 u28 28),Z2856,Z2856⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4514 u102 102),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1049 u29 29),(R Z5394 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2183,Z6928,Z2183,Z2183⟩,⟨Z3231,Z7820,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z368 71),(R Z4946 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R Z5794 u107 107),Z1369,Z1369⟩,⟨Z2437,Z7102,Z2437,Z2437⟩,Z3489⟩,⟨⟨Z599,(R (R Z5080 u84 84) u90 90),Z599,Z599⟩,⟨(R u65 Z1694 65),Z6634,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z7457,Z2665,Z2665⟩,Z3719⟩,⟨⟨(R u96 Z798 96),(R Z5275 u86 86),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6817,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,Z7623,Z2888,Z2888⟩,(R Z3931 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4082,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u76 Z803 76) 96),(R (R Z5281 u86 86) u107 107),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R u7 Z1981 7),(R Z6829 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2907,(R Z7644 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1078 30),(R (R Z5399 u48 48) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2194,Z6938,Z2194,Z2194⟩,⟨Z3257,Z7827,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z389 1),(R Z4951 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R (R Z5800 u48 48) u107 107),Z1376,Z1376⟩,⟨(R Z2450 u107 107),(R Z7133 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3505⟩,⟨⟨(R u93 Z631 93),(R (R Z5086 u84 84) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1703 65),Z6716,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7468,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4166 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z5305 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),Z6856,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z7714,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4650 u48 48),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R Z5417 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2280,(R Z6982 u28 28),Z2280,Z2280⟩,Z3335⟩,⟨⟨Z459,(R Z5011 u102 102),Z459,Z459⟩,⟨(R u93 Z1490 93),(R Z5846 u48 48),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2505 u128 128),Z7220,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3568⟩,⟨⟨Z689,(R (R Z5177 u48 48) u84 84),Z689,Z689⟩,⟨(R Z1763 u102 102),Z6737,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2764,Z7518,Z2764,Z2764⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4231 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5364 u90 90) u102 102) u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6880,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z3021 57),(R Z7754 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4905 u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1183,Z5505,Z1183,Z1183⟩,⟨Z2330,Z7028,Z2330,Z2330⟩,Z3384⟩,⟨⟨Z531,Z5034,Z531,Z531⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6018,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7294,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3645⟩,⟨⟨(R u7 Z722 7),(R (R Z5203 u86 86) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1823 36),Z6759,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2838,Z7563,Z2838,Z2838⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R Z5381 u90 90),Z971,Z971⟩,⟨Z2151,Z6900,Z2151,Z2151⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7798,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4932 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5766,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2396 u102 102),Z7075,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3441⟩,⟨⟨(R u76 Z588 76),(R (R Z5063 u84 84) u86 86),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6370,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2638 u52 52),Z7418,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3689⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z5264 u86 86) u102 102),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1911,Z6799,Z1911,Z1911⟩,⟨Z2865,Z7601,Z2865,Z2865⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4095 u48 48),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5288 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),Z6834,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,Z7672,Z2914,Z2914⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4567,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1084 30),(R Z5403 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2204,Z6946,Z2204,Z2204⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u1 Z402 1),Z4958,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1388,(R Z5812 u107 107),Z1388,Z1388⟩,⟨Z2482,Z7148,Z2482,Z2482⟩,Z3517⟩,⟨⟨Z647,(R (R (R Z5141 u48 48) u84 84) u102 102),Z647,Z647⟩,⟨(R u36 Z1715 36),(R Z6721 u28 28),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7473,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4174 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z868,(R Z5310 u86 86),Z868,Z868⟩,⟨Z2024,Z6860,Z2024,Z2024⟩,⟨(R u121 Z2956 121),(R Z7734 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4666 u48 48),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),Z5467,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6994 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3351⟩,⟨⟨(R u76 Z467 76),Z5016,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5852 u48 48),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z7249 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3575⟩,⟨⟨(R Z701 u94 94),(R Z5185 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1768 36),Z6741,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2770 u125 125),(R Z7527 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4247 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R (R Z5368 u90 90) u102 102),Z926,Z926⟩,⟨(R u57 Z2093 57),Z6887,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3031 57),(R Z7762 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4915 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1206 u32 32),(R (R Z5723 u102 102) u107 107),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2339,Z7045,Z2339,Z2339⟩,Z3390⟩,⟨⟨(R u76 Z576 76),(R Z5039 u48 48),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u96 Z1586 96),Z6070,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u116 Z2590 116),Z7302,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3653⟩,⟨⟨(R u71 Z736 71),(R (R Z5207 u86 86) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1831 36),Z6771,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2849,Z7581,Z2849,Z2849⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4303 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5386 u90 90) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6919,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u116 Z3117 116),Z7803,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4936 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1353,Z5777,Z1353,Z1353⟩,⟨(R Z2423 u48 48),Z7084,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3447⟩,⟨⟨(R u76 Z592 76),(R (R Z5070 u84 84) u86 86),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1659,Z6502,Z1659,Z1659⟩,⟨(R u116 Z2644 116),Z7437,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3707⟩,⟨⟨(R u96 Z787 96),(R (R Z5268 u86 86) u107 107),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1921 u102 102),Z6805,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2872,Z7608,Z2872,Z2872⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4123 u84 84) u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z5292 u48 48) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),(R Z6843 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2923 116),(R Z7693 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z269,(R (R Z4594 u48 48) u107 107),Z269,Z269⟩,⟨(R u30 Z1093 30),(R Z5407 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2210,Z6954,Z2210,Z2210⟩,Z3319⟩,⟨⟨(R u65 Z422 65),Z4963,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R Z5820 u48 48),Z1392,Z1392⟩,⟨Z2489,Z7155,Z2489,Z2489⟩,Z3527⟩,⟨⟨Z657,(R (R Z5150 u48 48) u84 84),Z657,Z657⟩,⟨Z1729,Z6726,Z1729,Z1729⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7491 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4186 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z879,(R (R Z5320 u48 48) u90 90),Z879,Z879⟩,⟨(R Z2054 u48 48),Z6865,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2963 121),(R Z7744 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4679,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z5475 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2313,Z7002,Z2313,Z2313⟩,Z3357⟩,⟨⟨(R u76 Z479 76),(R (R Z5022 u48 48) u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5962,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2538 121),(R Z7254 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3611⟩,⟨⟨Z705,(R Z5191 u84 84),Z705,Z705⟩,⟨(R (R Z1813 u100 100) u107 107),Z6747,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 Z2809 126),Z7546,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4271 u90 90) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R (R Z5372 u90 90) u102 102),Z943,Z943⟩,⟨(R u121 Z2117 121),(R Z6891 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3045 121),Z7769,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4921 u86 86) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5737 u48 48) u102 102),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z2346 u125 125),Z7060,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3417⟩,⟨⟨(R u76 Z580 76),Z5046,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1594 93),Z6178,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2605,Z7370,Z2605,Z2605⟩,Z3663⟩,⟨⟨(R u71 Z745 71),(R Z5219 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6780,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2853,(R Z7589 u28 28),Z2853,Z2853⟩,Z3859⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4335 u107 107),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1030,(R (R Z5390 u48 48) u90 90),Z1030,Z1030⟩,⟨Z2173,Z6925,Z2173,Z2173⟩,⟨(R u126 Z3207 126),Z7812,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4943 u90 90) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),Z5788,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2430,(R Z7097 u28 28),Z2430,Z2430⟩,Z3471⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1680,Z6602,Z1680,Z1680⟩,⟨(R u116 Z2648 116),(R Z7448 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3713⟩,⟨⟨(R u76 Z795 76),(R Z5272 u86 86),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1928,Z6811,Z1928,Z1928⟩,⟨Z2876,Z7614,Z2876,Z2876⟩,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4150 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R Z5296 u48 48) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),Z6848,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7708,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4607 u107 107),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u7 Z1135 7),(R Z5413 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2244 36),Z6964,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3325⟩,⟨⟨(R u65 Z430 65),(R (R Z5003 u102 102) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5837,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2498,Z7195,Z2498,Z2498⟩,Z3545⟩,⟨⟨Z679,(R (R Z5163 u84 84) u107 107),Z679,Z679⟩,⟨(R (R Z1759 u100 100) u102 102),Z6732,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2745 u61 61),(R Z7512 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4213 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5324 u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6874,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7749 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4691,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z5492 u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7011,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3376⟩,⟨⟨(R Z514 u12 12),(R Z5028 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5998,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u121 Z2547 121),Z7274,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3632⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1817 u107 107),Z6753,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2827,Z7551,Z2827,Z2827⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4286 u48 48) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z5377 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2131 u107 107),Z6895,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3057 121),Z7779,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4928 u86 86) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5754 u48 48) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 Z2384 126),Z7068,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3425⟩,⟨⟨(R u76 Z584 76),Z5056,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u96 Z1638 96),Z6270,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2632,Z7406,Z2632,Z2632⟩,Z3671⟩,⟨⟨(R u71 Z751 71),(R (R Z5260 u86 86) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,Z6788,Z1893,Z1893⟩,⟨Z2859,(R Z7593 u28 28),Z2859,Z2859⟩,Z3863⟩⟩,⟨⟨⟨Z194,(R (R Z4526 u48 48) u102 102),Z194,Z194⟩,⟨(R u93 Z1064 93),(R Z5395 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2185,Z6931,Z2185,Z2185⟩,⟨(R (R Z3232 u61 61) u64 64),Z7822,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4947 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1370,(R Z5795 u107 107),Z1370,Z1370⟩,⟨Z2441,Z7106,Z2441,Z2441⟩,Z3498⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5081 u48 48) u84 84) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1695 65),Z6638,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2693 116),Z7461,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3722⟩,⟨⟨Z799,(R Z5276 u86 86),Z799,Z799⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6819 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7627,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z3947 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4086 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z804 96),(R (R Z5284 u86 86) u107 107),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u7 Z1984 7),Z6831,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2908,(R Z7645 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4556 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R (R Z5400 u48 48) u90 90),Z1079,Z1079⟩,⟨Z2196,Z6939,Z2196,Z2196⟩,⟨(R (R Z3258 u125 125) u128 128),Z7831,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4955 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,(R (R Z5801 u48 48) u107 107),Z1377,Z1377⟩,⟨(R Z2452 u107 107),(R Z7136 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3506⟩,⟨⟨(R u93 Z635 93),(R (R Z5087 u84 84) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1704 65),Z6717,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7469,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4167 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R Z5307 u86 86),Z859,Z859⟩,⟨(R u71 Z2021 71),Z6857,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z7715,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4651 u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5454 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2281 76),Z6985,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3337⟩,⟨⟨(R Z461 u12 12),(R Z5012 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5848 u48 48),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2506 u128 128),Z7222,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3569⟩,⟨⟨Z693,(R Z5181 u84 84),Z693,Z693⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6738 u28 28),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2766 u125 125),(R Z7523 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4235 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z5365 u90 90) u102 102),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z2083,Z6884,Z2083,Z2083⟩,⟨(R u57 Z3022 57),(R Z7758 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4911 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1195,Z5508,Z1195,Z1195⟩,⟨Z2332,Z7030,Z2332,Z2332⟩,Z3385⟩,⟨⟨(R Z545 u107 107),Z5035,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6030,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7297 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3647⟩,⟨⟨(R u7 Z723 7),(R (R Z5204 u86 86) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1825 36),Z6760,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2839,(R Z7568 u28 28),Z2839,Z2839⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4298 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R (R (R Z5383 u48 48) u90 90) u107 107),Z973,Z973⟩,⟨(R (R Z2157 u46 46) u58 58),Z6910,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7799,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4933 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1305 30),(R Z5769 u48 48),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2401,Z7077,Z2401,Z2401⟩,Z3443⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5066 u48 48) u84 84) u86 86),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z6410 u28 28),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u116 Z2640 116),Z7427,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3690⟩,⟨⟨(R (R (R Z781 u12 12) u32 32) u48 48),(R (R Z5265 u86 86) u102 102),(R (R (R Z781 u12 12) u32 32) u48 48),(R (R (R Z781 u12 12) u32 32) u48 48)⟩,⟨Z1914,Z6800,Z1914,Z1914⟩,⟨Z2866,Z7605,Z2866,Z2866⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4099,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z5289 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),Z6835,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2916 116),(R Z7689 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z247,Z4570,Z247,Z247⟩,⟨(R u30 Z1087 30),(R Z5404 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2207,Z6947,Z2207,Z2207⟩,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z415 65),(R Z4959 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R Z5816 u107 107),Z1389,Z1389⟩,⟨Z2484,Z7149,Z2484,Z2484⟩,Z3519⟩,⟨⟨Z652,(R (R Z5142 u84 84) u102 102),Z652,Z652⟩,⟨(R u36 Z1723 36),Z6723,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2719,Z7483,Z2719,Z2719⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4176 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R Z5312 u86 86),Z873,Z873⟩,⟨Z2030,Z6862,Z2030,Z2030⟩,⟨(R u121 Z2957 121),(R Z7741 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4667 u48 48),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),Z5471,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2295,(R Z6995 u28 28),Z2295,Z2295⟩,Z3352⟩,⟨⟨(R u76 Z470 76),Z5019,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5868,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2518 57),(R Z7250 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3579⟩,⟨⟨(R Z702 u94 94),(R Z5187 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1770 36),Z6743,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2771 u125 125),Z7532,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4248 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z938,(R (R Z5369 u90 90) u102 102),Z938,Z938⟩,⟨(R u57 Z2095 57),Z6888,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R Z7763 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4917 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u32 32),(R (R Z5725 u48 48) u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2342 u125 125),Z7054,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3412⟩,⟨⟨(R u76 Z577 76),(R Z5040 u48 48),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u96 Z1588 96),Z6074,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u116 Z2598 116),Z7303,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3656⟩,⟨⟨(R u71 Z739 71),(R Z5212 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1833 36),Z6772,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2850,Z7583,Z2850,Z2850⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5387 u90 90) u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2163,Z6920,Z2163,Z2163⟩,⟨(R Z3120 u128 128),Z7808,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4937 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1355,Z5778,Z1355,Z1355⟩,⟨(R Z2425 u48 48),Z7088,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3449⟩,⟨⟨(R u76 Z593 76),(R (R Z5071 u84 84) u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1663 1),Z6506,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),Z7439,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3708⟩,⟨⟨Z788,(R Z5269 u86 86),Z788,Z788⟩,⟨(R Z1922 u102 102),Z6807,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2873,Z7609,Z2873,Z2873⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4127 u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z5293 u48 48) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R Z6844 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2928 u128 128),Z7698,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z270,(R (R Z4595 u48 48) u107 107),Z270,Z270⟩,⟨(R Z1099 u54 54),(R Z5408 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2212,Z6955,Z2212,Z2212⟩,Z3321⟩,⟨⟨(R u65 Z424 65),Z4964,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5821 u48 48),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2491,Z7163,Z2491,Z2491⟩,Z3528⟩,⟨⟨Z663,(R Z5151 u84 84),Z663,Z663⟩,⟨Z1737,Z6727,Z1737,Z1737⟩,⟨(R (R Z2741 u54 54) u61 61),Z7494,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3778⟩⟩,⟨⟨⟨Z35,(R (R Z4191 u86 86) u90 90),Z35,Z35⟩,⟨Z882,(R Z5321 u90 90),Z882,Z882⟩,⟨Z2064,Z6866,Z2064,Z2064⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7745 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4683,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z5479 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7004,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3372⟩,⟨⟨(R u76 Z481 76),(R Z5023 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1553,Z5974,Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z7265,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩,⟨⟨(R u7 Z707 7),(R (R Z5193 u86 86) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1814 u100 100),Z6749,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2821 u86 86) u102 102),Z7547,(R (R Z2821 u86 86) u102 102),(R (R Z2821 u86 86) u102 102)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4275 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z954,(R (R Z5373 u90 90) u107 107),Z954,Z954⟩,⟨(R u121 Z2119 121),Z6892,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),Z7771,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,(R Z4922 u86 86),Z334,Z334⟩,⟨Z1235,(R Z5741 u102 102),Z1235,Z1235⟩,⟨(R Z2347 u125 125),Z7061,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3418⟩,⟨⟨(R u76 Z581 76),Z5049,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u93 Z1595 93),Z6202,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2611,Z7372,Z2611,Z2611⟩,Z3665⟩,⟨⟨(R u71 Z746 71),(R Z5220 u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z6783 u28 28),Z1871,Z1871⟩,⟨Z2854,(R Z7590 u28 28),Z2854,Z2854⟩,Z3860⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4342 u48 48),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1044 u29 29),(R Z5391 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2177,Z6926,Z2177,Z2177⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7818,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4944 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R (R Z5789 u48 48) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2431,Z7099,Z2431,Z2431⟩,Z3472⟩,⟨⟨(R u76 Z597 76),(R (R Z5078 u84 84) u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1689 65),Z6610,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2649 116),Z7453,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3716⟩,⟨⟨(R u96 (R u76 Z796 76) 96),(R Z5273 u86 86),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨Z1931,Z6813,Z1931,Z1931⟩,⟨Z2877,Z7615,Z2877,Z2877⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4154 u84 84) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R (R Z5297 u48 48) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2013 71),Z6849,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z7709,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4619 u107 107),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u7 Z1137 7),(R Z5414 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,Z6966,Z2245,Z2245⟩,Z3326⟩,⟨⟨(R u65 Z431 65),(R Z5004 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1484 93),(R Z5838 u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2501 u128 128),Z7208,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3547⟩,⟨⟨Z680,(R Z5170 u84 84),Z680,Z680⟩,⟨(R (R Z1760 u100 100) u102 102),Z6733,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2755,Z7515,Z2755,Z2755⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4215 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5325 u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6875,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3018,(R Z7750 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),Z4702,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z5493 u48 48),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2321 u61 61),Z7016,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3378⟩,⟨⟨(R Z515 u12 12),(R Z5029 u48 48),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1577 u29 29) u32 32),Z6002,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2560,Z7275,Z2560,Z2560⟩,Z3637⟩,⟨⟨(R u7 Z716 7),(R (R Z5200 u86 86) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1819 36),(R Z6754 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2829,Z7557,Z2829,Z2829⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4287 u48 48) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R Z5378 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2136,Z6896,Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z7787,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4929 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z5755 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),Z7069,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3427⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5057 u84 84) u86 86) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u96 Z1640 96),Z6294,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2634 u52 52),(R Z7413 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3672⟩,⟨⟨Z754,(R (R (R Z5261 u48 48) u86 86) u102 102),Z754,Z754⟩,⟨Z1894,Z6793,Z1894,Z1894⟩,⟨Z2860,(R Z7594 u28 28),Z2860,Z2860⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4530 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1067 93),(R Z5396 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2186,Z6932,Z2186,Z2186⟩,⟨(R (R Z3233 u61 61) u64 64),Z7823,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4948 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,(R (R Z5796 u48 48) u107 107),Z1372,Z1372⟩,⟨Z2443,Z7120,Z2443,Z2443⟩,Z3500⟩,⟨⟨Z621,(R (R Z5082 u84 84) u90 90),Z621,Z621⟩,⟨(R u65 Z1698 65),Z6642,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2694 116),Z7463,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3733⟩,⟨⟨(R u96 Z800 96),(R (R (R Z5278 u48 48) u86 86) u107 107),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6821,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7629,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4087 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z811,(R (R Z5285 u48 48) u86 86),Z811,Z811⟩,⟨(R u7 Z1986 7),Z6832,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2910 116),Z7667,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4562 u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1081 30),(R (R Z5401 u48 48) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2198,Z6941,Z2198,Z2198⟩,⟨(R (R Z3259 u125 125) u128 128),Z7834,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),Z4956,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1379,(R Z5805 u107 107),Z1379,Z1379⟩,⟨(R Z2453 u107 107),Z7145,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3512⟩,⟨⟨(R u93 Z641 93),(R (R Z5093 u84 84) u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1712,Z6718,Z1712,Z1712⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7470,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4170 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z5308 u86 86),Z864,Z864⟩,⟨(R u71 Z2022 71),Z6858,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),Z7717,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4654 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z5462 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2284 76),Z6987,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3339⟩,⟨⟨(R Z462 u12 12),Z5013,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5849 u48 48),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2507,Z7241,Z2507,Z2507⟩,Z3570⟩,⟨⟨Z696,(R Z5183 u84 84),Z696,Z696⟩,⟨Z1765,Z6739,Z1765,Z1765⟩,⟨(R Z2767 u125 125),(R Z7524 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4239 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z919,(R (R (R Z5366 u48 48) u90 90) u102 102),Z919,Z919⟩,⟨(R u57 Z2086 57),Z6885,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),(R Z7759 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4912 u84 84) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u32 32),(R Z5715 u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2334,Z7031,Z2334,Z2334⟩,Z3386⟩,⟨⟨(R u76 Z574 76),(R Z5036 u48 48),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6038,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7299,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3649⟩,⟨⟨(R u7 Z725 7),(R (R Z5205 u86 86) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1827 36),Z6761,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2840,Z7571,Z2840,Z2840⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4299 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R (R Z5384 u90 90) u107 107),Z976,Z976⟩,⟨(R (R Z2159 u46 46) u58 58),Z6912,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7800,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4934 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5772 u48 48),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2413,Z7078,Z2413,Z2413⟩,Z3445⟩,⟨⟨(R u76 Z590 76),(R (R Z5067 u84 84) u86 86),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6422,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u116 Z2642 116),(R Z7434 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3691⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),(R (R Z5266 u86 86) u102 102),(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨(R Z1919 u102 102),Z6801,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2868,Z7606,Z2868,Z2868⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4114,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z5290 u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1993 7),(R Z6840 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2917 116),(R Z7690 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z267,(R Z4590 u107 107),Z267,Z267⟩,⟨Z1088,(R Z5405 u90 90),Z1088,Z1088⟩,⟨Z2208,Z6951,Z2208,Z2208⟩,Z3317⟩,⟨⟨(R u65 Z418 65),Z4960,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R Z5817 u48 48),Z1390,Z1390⟩,⟨Z2485,Z7153,Z2485,Z2485⟩,Z3521⟩,⟨⟨Z653,(R (R Z5146 u84 84) u102 102),Z653,Z653⟩,⟨(R u36 Z1724 36),Z6724,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2731,Z7485,Z2731,Z2731⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4182 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,(R Z5317 u90 90),Z875,Z875⟩,⟨(R u36 Z2042 36),Z6863,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2961 121),(R Z7742 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4671 u48 48),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z5473 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2306,(R Z6996 u28 28),Z2306,Z2306⟩,Z3353⟩,⟨⟨Z473,Z5020,Z473,Z473⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5871,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2524 57),(R Z7252 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3609⟩,⟨⟨(R Z703 u94 94),(R Z5188 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1773 36),Z6744,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u126 Z2800 126),Z7535,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4251 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,(R (R Z5370 u90 90) u102 102),Z940,Z940⟩,⟨(R u57 Z2097 57),Z6889,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),(R Z7765 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4919 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1217 96),(R Z5730 u102 102),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2344 u125 125),Z7055,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3413⟩,⟨⟨(R u76 Z578 76),(R Z5041 u48 48),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u96 Z1589 96),Z6138,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u116 Z2599 116),(R Z7322 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3658⟩,⟨⟨(R u71 Z740 71),(R (R Z5215 u48 48) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1836 36),Z6774,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2851,Z7584,Z2851,Z2851⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4311 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5388 u90 90) u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2164,(R Z6922 u28 28),Z2164,Z2164⟩,⟨(R u126 Z3204 126),Z7809,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4941 u90 90) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,Z5781,Z1358,Z1358⟩,⟨(R Z2426 u48 48),Z7090,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3469⟩,⟨⟨(R u76 Z594 76),(R (R Z5072 u84 84) u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u1 Z1666 1),(R Z6542 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),(R Z7445 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3710⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R (R Z5270 u48 48) u86 86),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1923,(R Z6808 u28 28),Z1923,Z1923⟩,⟨Z2874,Z7612,Z2874,Z2874⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4131 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R Z5294 u48 48) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2007 71),(R Z6845 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z7705,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z272,(R Z4599 u107 107),Z272,Z272⟩,⟨Z1129,(R Z5410 u90 90),Z1129,Z1129⟩,⟨Z2213,(R Z6961 u28 28),Z2213,Z2213⟩,Z3323⟩,⟨⟨(R u65 Z427 65),Z4965,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1427 96),(R Z5822 u48 48),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2493,Z7167,Z2493,Z2493⟩,Z3530⟩,⟨⟨(R u30 Z666 30),(R Z5155 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1746,Z6730,Z1746,Z1746⟩,⟨(R (R Z2743 u54 54) u61 61),Z7496,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4195 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,(R Z5322 u90 90),Z884,Z884⟩,⟨Z2076,Z6868,Z2076,Z2076⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7747 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4686,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z5480 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7005,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3373⟩,⟨⟨(R Z491 u90 90),(R Z5024 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1571,Z5978,Z1571,Z1571⟩,⟨(R u121 Z2542 121),Z7267,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5197 u86 86) u90 90) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6750,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2825,Z7548,Z2825,Z2825⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4279 u90 90) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R (R Z5375 u48 48) u90 90),Z958,Z958⟩,⟨(R u121 Z2126 121),Z6893,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),Z7773,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4926 u86 86) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R Z5748 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),Z7063,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3422⟩,⟨⟨(R u76 Z582 76),Z5050,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1597,Z6206,Z1597,Z1597⟩,⟨Z2613,Z7378,Z2613,Z2613⟩,Z3668⟩,⟨⟨(R u71 Z748 71),(R Z5221 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z6785,Z1879,Z1879⟩,⟨Z2855,(R Z7591 u28 28),Z2855,Z2855⟩,Z3861⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4343 u48 48),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1046,(R Z5393 u90 90),Z1046,Z1046⟩,⟨Z2180,Z6927,Z2180,Z2180⟩,⟨Z3211,Z7819,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4945 u48 48) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),(R Z5791 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2435,Z7100,Z2435,Z2435⟩,Z3475⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1692 65),Z6614,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z7454,Z2658,Z2658⟩,Z3718⟩,⟨⟨(R u76 Z797 76),(R Z5274 u86 86),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1937,Z6814,Z1937,Z1937⟩,⟨Z2878,Z7617,Z2878,Z2878⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4158 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z5301 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2016 71),Z6851,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7712,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4623 u48 48),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u7 Z1139 7),(R Z5415 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2250 36),Z6975,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3327⟩,⟨⟨Z436,(R Z5007 u102 102),Z436,Z436⟩,⟨(R u93 Z1485 93),(R Z5842 u48 48),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2503 u128 128),Z7210,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3550⟩,⟨⟨Z682,(R (R Z5172 u48 48) u84 84),Z682,Z682⟩,⟨(R (R Z1761 u100 100) u102 102),Z6734,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2758,Z7516,Z2758,Z2758⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4223 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5326 u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2080 u102 102),Z6877,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z3019 57),(R Z7751 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4715,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z5497,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2323,Z7017,Z2323,Z2323⟩,Z3380⟩,⟨⟨(R Z518 u12 12),Z5030,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1578 u32 32),Z6010,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7283,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3639⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5201 u48 48) u86 86) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1820 36),Z6756,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2830,Z7560,Z2830,Z2830⟩,Z3828⟩⟩,⟨⟨⟨Z88,(R (R Z4288 u48 48) u90 90),Z88,Z88⟩,⟨(R Z968 u84 84),(R Z5379 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2140,Z6897,Z2140,Z2140⟩,⟨(R Z3069 u107 107),Z7791,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4930 u48 48) u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z5756 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2390 126),(R Z7072 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3428⟩,⟨⟨(R u76 Z586 76),(R (R Z5058 u84 84) u86 86),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u96 Z1649 96),Z6318,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2635 u52 52),Z7415,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3674⟩,⟨⟨Z758,(R (R Z5262 u86 86) u102 102),Z758,Z758⟩,⟨Z1895,Z6794,Z1895,Z1895⟩,⟨Z2862,(R Z7596 u28 28),Z2862,Z2862⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4531 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u86 86),(R (R Z5397 u48 48) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2187,Z6933,Z2187,Z2187⟩,⟨(R (R Z3234 u61 61) u64 64),Z7824,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z386,(R Z4949 u90 90),Z386,Z386⟩,⟨Z1373,(R (R Z5798 u48 48) u107 107),Z1373,Z1373⟩,⟨(R Z2448 u107 107),Z7121,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3501⟩,⟨⟨(R Z625 u29 29),(R (R Z5084 u84 84) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1700 65),Z6713,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2697 116),Z7465,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3735⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R (R Z5279 u86 86) u107 107),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6822,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7631,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3967⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30265 ok30265)
