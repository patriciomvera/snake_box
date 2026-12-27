import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s37949 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 101165807435798) (lf 90117)) (node (lf 6644129827) (lf 15301959780) (lf 6644129827) (lf 6644129827)) (node (lf 8412670172896167501956) (lf 1053962166686400570) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808365607) (lf 138001460477988) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1155211) (lf 85770966990876) (lf 7453250305681208459296) (lf 1155211)) (node (lf 59926672416805) (lf 9150611967044938924060) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 8855419052257054507084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 1130522267282505802) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013756563) (lf 1053936880133685292) (lf 7453340383171314171946) (lf 12013756563)) (node (lf 12282388627) (lf 14227767336) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 126458870415456) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 792708304429416456) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069845) (lf 13422911560) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581121) (lf 8634103141776224976940) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 1130507969470382092) (lf 15101304989) (lf 15101304989)) (node (lf 3277077) (lf 76970511745036) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597573) (lf 3391829) (lf 122058139484182) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 774704900767809564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 9150503900445091135552) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584145481) (lf 1130514568285077542) (lf 7584145481) (lf 7584145481))) (node (node (lf 7526974222789667537028) (lf 1008892087766876188) (lf 91264163037220) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 11543085096) (lf 3288719399) (lf 3288719399)) (node (lf 131956429390024) (lf 8634058127770183745620) (lf 131956429390024) (lf 131956429390024)) (node (lf 132507192090855) (lf 7453115184498247565320) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1745045) (lf 1053942377691824182) (lf 8781560002974881234992) (lf 1745045)) (node (lf 101717107957927) (lf 1117018059967332392) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 128658296356966) (lf 14564384981) (lf 14564384981)) (node (lf 2105595) (lf 765686708141637640) (lf 2105595) (lf 2105595))) (node (node (lf 720662262378037388) (lf 1008922873824018516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197695665) (lf 1080963973643714614) (lf 141300197695665) (lf 141300197695665)) (node (lf 123160269373598) (lf 137999446966294) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211553) (lf 7453232280287582666764) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 101165404815386) (lf 4630585349)) (node (lf 26940786647049) (lf 981870486714007580) (lf 26940786647049) (lf 26940786647049)) (node (lf 50032947060803) (lf 9150666030031676768320) (lf 50032947060803) (lf 50032947060803)) (node (lf 13282196226605524254760) (lf 855780694075883568) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 1187979) (lf 9060171816) (lf 999910174259494948) (lf 1187979)) (node (lf 12819226791) (lf 117653516009512) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 9150639019429028773972) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837104) (lf 747672307484508168) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12416458889) (lf 131950724382778) (lf 882809985267433534) (lf 12416458889)) (node (lf 2039993) (lf 900814488306401324) (lf 2039993) (lf 2039993)) (node (lf 51133398212635) (lf 1130484879457419272) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195139) (lf 855758700689211400) (lf 3195139) (lf 3195139))) (node (node (lf 10805829787) (lf 1035945571099918422) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 8486484158687564480566) (lf 14161584323) (lf 14161584323)) (node (lf 15101305049) (lf 765696606900404250) (lf 15101305049) (lf 15101305049)) (node (lf 3326251) (lf 972854491232124940) (lf 3326251) (lf 3326251)))) (node (node (node (lf 319495) (lf 3408249) (lf 7453340374375221149722) (lf 319495)) (node (lf 129204361732267) (lf 9150503880653881835548) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 8855464086054305038408) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1130511271360757822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288604689) (lf 131950724382760) (lf 855775193363628070) (lf 3288604689)) (node (lf 132504104607919) (lf 1035937872303685672) (lf 132504104607919) (lf 132504104607919)) (node (lf 990909030104334484) (lf 8855491115348650704982) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1126035161941164210) (lf 693629114103578632) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 85231410240267290920763402) (lf 12885426187) (lf 8781650089261079969866) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 8412634126500250615852) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 1130525561388253192) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 8191327221019652587528) (lf 3293449) (lf 3293449))) (node (node (lf 12953329823) (lf 14630838362) (lf 12953329823) (lf 12953329823)) (node (lf 125907571876035) (lf 1026926274868150330) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772475619) (lf 1130500274231050272) (lf 15772475619) (lf 15772475619)) (node (lf 3522875) (lf 101165002440724) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 101166210138134) (lf 548871)) (node (lf 12013887651) (lf 15436144742) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 1035953265466703930) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941351) (lf 138003608223780) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 819740903416971292) (lf 909828290536620064) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 126454307012636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6375989319) (lf 8855464088253328293964) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 1130534363252768862) (lf 16175177901) (lf 16175177901))) (node (node (lf 1243008891726479364) (lf 11543863340) (lf 7969903260431649685546) (lf 1243008891726479364)) (node (lf 1458324) (lf 1008926169741606952) (lf 1458324) (lf 1458324)) (node (lf 53332287348809) (lf 131956428636256) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754200477880) (lf 972852292208590856) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 33537319477261) (lf 981896878281670732) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221944865) (lf 8855473077860397006892) (lf 35738221944865) (lf 35738221944865)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 828747003226963980) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3227993) (lf 972881979022753814) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1035913683047612444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 8855401031261475225664) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912811049) (lf 1130500274902138922) (lf 6912811049) (lf 6912811049))) (node (node (lf 139275) (lf 1035913685531148316) (lf 909820588183601188) (lf 139275)) (node (lf 4228243499) (lf 954863182198259752) (lf 4228243499) (lf 4228243499)) (node (lf 131956429357200) (lf 8412724220483030745172) (lf 131956429357200) (lf 131956429357200)) (node (lf 131957436268718) (lf 5682263782215928414216) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 47832446984211) (lf 12214919222) (lf 107764488126532) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 1117019159478976552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 131957099724906) (lf 14564384969) (lf 14564384969)) (node (lf 2105565) (lf 7231916385199915925512) (lf 2105565) (lf 2105565))) (node (node (lf 990879889489035404) (lf 1035944471588290644) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1153027620231119024) (lf 7896107283534492270646) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332690051105) (lf 138000520839190) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227941) (lf 7453250294686092181516) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 7010510430214329516058) (lf 2483200005)) (node (lf 1400875) (lf 7379562406379015110684) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 7896161336625625464904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930564976683) (lf 1130514568956166192) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302667) (lf 109960491499560) (lf 7453250308979743342630) (lf 1302667)) (node (lf 35737416622121) (lf 131948912001064) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 136353669906516) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007699) (lf 882780298318888968) (lf 1007699) (lf 1007699))) (node (node (lf 101165808386184) (lf 900825487919087680) (lf 999903577189695550) (lf 101165808386184)) (node (lf 34638576115739) (lf 1080958476085575724) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961290) (lf 137997836386312) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 882780298453483528) (lf 3260675) (lf 3260675))) (node (node (lf 14966579355) (lf 1117010364392734806) (lf 14966579355) (lf 14966579355)) (node (lf 1017928978064244931) (lf 8634103147273783115830) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15101272225) (lf 1130507970409906202) (lf 15101272225) (lf 15101272225)) (node (lf 3178801) (lf 8781559983183671934988) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3539321) (lf 909811792090808346) (lf 1122313)) (node (lf 1053937981860438154) (lf 8855392004271011168284) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344827939107644646129676) (lf 9150620998433449492552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194667) (lf 1130525565012131902) (lf 7584194667) (lf 7584194667))) (node (node (lf 1187981) (lf 327691) (lf 7453367402570055188518) (lf 1187981)) (node (lf 132504104607889) (lf 954875276826345512) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775720983) (lf 9150593986731289870426) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 720650709586149384) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 963880280480464968) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148527) (lf 112161729380396) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321749) (lf 1130484879725854732) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 666609713080860684) (lf 3244301) (lf 3244301))) (node (node (lf 15100813469) (lf 1035951068658057312) (lf 15100813469) (lf 15100813469)) (node (lf 125907840344261) (lf 12885426234) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 137999447277600) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 882786895523250196) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 792726996127137814) (lf 286739)) (node (lf 55528357437477) (lf 1117021359777448042) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687883331) (lf 15435874362) (lf 56630687883331) (lf 56630687883331)) (node (lf 135255434215590) (lf 101166210785318) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 80999653353768227677749252) (lf 900805696709787676) (lf 882793492593016864) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 94561892663336) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101173961) (lf 8855491109851092566092) (lf 15101173961) (lf 15101173961)) (node (lf 1957999) (lf 5903588682303826657288) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 954863185621057590) (lf 909828291610361904) (lf 14295408787)) (node (lf 34638307680279) (lf 1035951066443415592) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769429) (lf 9150621013826612281444) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056315) (lf 828753600028393480) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663780156267462668) (lf 1035940073810214988) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187618913386528) (lf 128654404042796) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 105784551419033653416149022) (lf 1130494775867523092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 720652910891106316) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3490139) (lf 111055641034774) (lf 1335443)) (node (lf 1035927981531652230) (lf 7379472334386467536924) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4899512329) (lf 123158187999296) (lf 4899512329) (lf 4899512329)) (node (lf 8121000009) (lf 138000118366250) (lf 8121000009) (lf 8121000009))) (node (node (lf 647185) (lf 1116978478555529244) (lf 111063023042596) (lf 647185)) (node (lf 7449600047) (lf 1035927976698888232) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 9150593983432754987092) (lf 5704933443) (lf 5704933443)) (node (lf 62129856946225) (lf 7231790284410349322248) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10256777044239291965446) (lf 116557292929082) (lf 118759604551750) (lf 10256777044239291965446)) (node (lf 1107989974220161190) (lf 15704342568) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368585) (lf 16845283350) (lf 14564368585) (lf 14564368585)) (node (lf 17249018081) (lf 855785093397463048) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228128799) (lf 1117009264881107028) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 112162400469046) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348640) (lf 16844898326) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260711) (lf 101164465569804) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 7453250302382673575962) (lf 10000343173)) (node (lf 58827831877675) (lf 105563585773596) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410282221763) (lf 8043744296414825070664) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261609002) (lf 138001461477438) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433759) (lf 119856096297000) (lf 7969786164642314584102) (lf 1433759)) (node (lf 35737416572945) (lf 963875879145439272) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400518164) (lf 8855446079352376918102) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023635) (lf 999873890375352328) (lf 2023635) (lf 2023635))) (node (node (lf 118759605141640) (lf 981890281211904064) (lf 909834881834991684) (lf 118759605141640)) (node (lf 94905178124558541550665754) (lf 8043645201829859950636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 138001058430984) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 8781532959386884407304) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732817) (lf 1026940570868416602) (lf 35736342732817) (lf 35736342732817)) (node (lf 46734412161093) (lf 126456051843126) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 909811795379175450) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 7453205263087864905748) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205152082650513412) (lf 3391869) (lf 8781559990880253329434) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 8265123215508996046876) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980237) (lf 131954818023496) (lf 13758980237) (lf 13758980237)) (node (lf 7584194661) (lf 1130522266879852612) (lf 7584194661) (lf 7584194661))) (node (node (lf 1319057) (lf 864785695783780396) (lf 7969903258232626429990) (lf 1319057)) (node (lf 8855301943827497320592) (lf 963886874261880872) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641372183) (lf 8855491117547673960538) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 7010483398720960593928) (lf 7986798679) (lf 7986798679))) (node (node (lf 981871590655615114) (lf 1026930675263766600) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11732417495893667069982) (lf 116559775957036) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241820701) (lf 1130491476795719692) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 828743704692031500) (lf 3211535) (lf 3211535))) (node (node (lf 15100813457) (lf 1117015862219309152) (lf 15100813457) (lf 15100813457)) (node (lf 125908377247941) (lf 13422362682) (lf 125908377247941) (lf 125908377247941)) (node (lf 15839568098) (lf 1130522264463933472) (lf 15839568098) (lf 15839568098)) (node (lf 3440961) (lf 972858889278636052) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 972874282441244694) (lf 1106053)) (node (lf 30239321546787) (lf 16107233392) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217821732469624815622) (lf 16643981370) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121016421) (lf 1130511269750145062) (lf 8121016421) (lf 8121016421))) (node (node (lf 81000834017453136196747268) (lf 963856091224653852) (lf 7969903254934091546656) (lf 81000834017453136196747268)) (node (lf 129753983303820) (lf 1035922479140667432) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101173905) (lf 8265105231896812109908) (lf 15101173905) (lf 15101173905)) (node (lf 62129856897103) (lf 6493884492663606050824) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1286293) (lf 981884783653765174) (lf 7453367408067613327408) (lf 1286293)) (node (lf 65425170161687) (lf 15033172008) (lf 65425170161687) (lf 65425170161687)) (node (lf 12691900403601495457864) (lf 9150666049822886068324) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056427) (lf 7453232278088559411208) (lf 2056427) (lf 2056427))) (node (node (lf 86322065875085) (lf 13691347020) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 981884780365168694) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195735) (lf 1130514567077117972) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391773) (lf 6494001588452941152268) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3342687) (lf 999910174259494934) (lf 1089541)) (node (lf 2751782949) (lf 8486322014807327686684) (lf 2751782949) (lf 2751782949)) (node (lf 14564270217) (lf 8855473088855513284672) (lf 14564270217) (lf 14564270217)) (node (lf 8121098281) (lf 1130522265135022122) (lf 8121098281) (lf 8121098281))) (node (node (lf 385055) (lf 94567060045864) (lf 909834881834975268) (lf 385055)) (node (lf 16040468655) (lf 12214255656) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 125358553464916) (lf 14698586323) (lf 14698586323)) (node (lf 17248952559) (lf 8191020976244990836744) (lf 17248952559) (lf 17248952559))) (node (node (lf 14563942549) (lf 123154631229498) (lf 999910180299456586) (lf 14563942549)) (node (lf 12953526455) (lf 8412535047308448284716) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 138001460928574) (lf 16711885001) (lf 16711885001)) (node (lf 17248821441) (lf 972878683709308936) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596059) (lf 981902375571374166) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 8265105215404137693238) (lf 5570650179) (lf 5570650179)) (node (lf 123710025179297) (lf 138004682096662) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195179) (lf 7453340366678639755276) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 101165405093914) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 7822338307344378200092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173263995018) (lf 119860189937736) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 131407411765419) (lf 138002266783818) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731789) (lf 126450682626059) (lf 909828290939273254) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 1080969471201902632) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510330671253) (lf 9150611998930776129622) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056371) (lf 6272586614173472079880) (lf 2056371) (lf 2056371))) (node (node (lf 50029725442067) (lf 1053947875249963072) (lf 999910174259494982) (lf 50029725442067)) (node (lf 4094124061) (lf 105564659515436) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029609626) (lf 909801899371872264) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 1071931485487415304) (lf 3178761) (lf 3178761))) (node (node (lf 10625756950164884652048) (lf 1053962168901124186) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926090784102505085681668) (lf 136351656640566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 1130534358689366042) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 7453232284685629177876) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106507) (lf 3506557) (lf 828753601639006240) (lf 106507)) (node (lf 59926403964965) (lf 8486511165991677591580) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758931085) (lf 9150539935839179931724) (lf 13758931085) (lf 13758931085)) (node (lf 7315693613) (lf 138002265882694) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 981879286095626284) (lf 7010555475006696325162) (lf 1812111379)) (node (lf 1499315) (lf 1035944469373550632) (lf 1499315) (lf 1499315)) (node (lf 1108007568621101266) (lf 8855464099248444571744) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16712130743) (lf 8191075019440519381000) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 1053952273296474184) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935550622) (lf 8265123224305089069100) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832853197) (lf 1130496974353940492) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 7453151215494289850380) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 1035953267949748324) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 14227767354) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 138000118136868) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 101165404733462) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 87965628104726) (lf 155653)) (node (lf 11476983971) (lf 1080990363735162982) (lf 11476983971) (lf 11476983971)) (node (lf 47833655337027) (lf 1117012562409111610) (lf 47833655337027) (lf 47833655337027)) (node (lf 65428391780391) (lf 138001863180324) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1269899) (lf 85771235426332) (lf 792721500045443104) (lf 1269899)) (node (lf 59926672416781) (lf 125354795368476) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214727) (lf 9150593979034708475980) (lf 5302214727) (lf 5302214727)) (node (lf 15906726061) (lf 1130525565817438282) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161240211) (lf 1080958477629521964) (lf 7453367404769078444074) (lf 14161240211)) (node (lf 1507506) (lf 1008923970718318632) (lf 1507506) (lf 1507506)) (node (lf 53332287348821) (lf 8855491120846208843872) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264583256) (lf 101164196855816) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 33537051025421) (lf 954875280248963148) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738356260913) (lf 8855464070661142249516) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832804045) (lf 137998105100300) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 909804095509020684) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1138823) (lf 3424597) (lf 130854232637462) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 85765799608348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 8855392024062220468288) (lf 4899528773) (lf 4899528773)) (node (lf 7584145449) (lf 1130522264866586662) (lf 7584145449) (lf 7584145449))) (node (node (lf 7527046280383705464964) (lf 1026906486007955484) (lf 909818389160312868) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 100059450884136) (lf 4228259887) (lf 4228259887)) (node (lf 123158994157712) (lf 8855419056655101018196) (lf 123158994157712) (lf 123158994157712)) (node (lf 132507192090799) (lf 7969624018563054534664) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537312389) (lf 1080963975456096310) (lf 104465953243198) (lf 10537312389)) (node (lf 105015777091751) (lf 15301640232) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930391) (lf 9150666050922397696102) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056429) (lf 7453250292487068925960) (lf 2056429) (lf 2056429))) (node (node (lf 990879889489084564) (lf 1008922874092453972) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 141300197695649) (lf 12214288438) (lf 141300197695649) (lf 141300197695649)) (node (lf 123160269340830) (lf 16844619798) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244321) (lf 6494019602851450667020) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 909811792090529818) (lf 1409392645)) (node (lf 3288670245) (lf 1053928081825677340) (lf 3288670245) (lf 3288670245)) (node (lf 58829040083011) (lf 131954281152576) (lf 58829040083011) (lf 58829040083011)) (node (lf 1925227) (lf 1130507971886301232) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 9328607272) (lf 828755801064947750) (lf 1187975)) (node (lf 16040452263) (lf 119852807700520) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 128657088397396) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 765686706262425608) (lf 974947) (lf 974947))) (node (node (lf 14563942537) (lf 136348770959418) (lf 7453367415764194721854) (lf 14563942537)) (node (lf 16711688377) (lf 981879282807029804) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905947) (lf 137997836271624) (lf 52232909905947) (lf 52232909905947)) (node (lf 3219847) (lf 7453340364479616499720) (lf 3219847) (lf 3219847))) (node (node (lf 12819112095) (lf 1035945568885194763) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 119858981978166) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961569) (lf 1130496975293464602) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391789) (lf 1071933684510670860) (lf 3391789) (lf 3391789)))) (node (node (node (lf 581639) (lf 3424633) (lf 8191210137324945391642) (lf 581639)) (node (lf 129204227498147) (lf 8265096193911231774748) (lf 129204227498147) (lf 129204227498147)) (node (lf 51132458688525) (lf 9150611991234194735176) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224435015574619766954) (lf 138001460543550) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 9731940489) (lf 136348502523944) (lf 7453340380972290916390) (lf 9731940489)) (node (lf 106114751766673) (lf 1080973869248479272) (lf 106114751766673) (lf 106114751766673)) (node (lf 990910679573102740) (lf 128657222615126) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 991349) (lf 7453178234893030866952) (lf 991349) (lf 991349))) (node (node (lf 85232590831888008332066826) (lf 12886040640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 8633995055385167888428) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869909) (lf 1130534357481406472) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 666609712141336588) (lf 3326217) (lf 3326217))) (node (node (lf 15100813471) (lf 14630871130) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311491) (lf 1053947873035026490) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 138001058627616) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 909828289731313684) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 855775192826560534) (lf 155659)) (node (lf 15235113123) (lf 15435874315) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 1053967664244621370) (lf 56630687899719) (lf 56630687899719)) (node (lf 135255904018658) (lf 138004682096676) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 24740957921293) (lf 85770967138332) (lf 1071957877122252832) (lf 24740957921293)) (node (lf 90673421238059478307602444) (lf 128653330300956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449731143) (lf 9150611993433217990732) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 5460866824533992112136) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182981046450943836164) (lf 864791193341919286) (lf 8191264189316566958122) (lf 10182981046450943836164)) (node (lf 1507476) (lf 1053962166686400552) (lf 1507476) (lf 1507476)) (node (lf 66526963769431) (lf 136354475212896) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315055288) (lf 999873890375467016) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 33537050976269) (lf 1008918476045942860) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779502624) (lf 9150620983040286703660) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332690034775) (lf 137998641578004) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 693631313126834188) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3277145) (lf 999903577189629974) (lf 1204363)) (node (lf 819750800901554310) (lf 1053928081825529884) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899528713) (lf 117660629778496) (lf 4899528713) (lf 4899528713)) (node (lf 8121098341) (lf 138001058709546) (lf 8121098341) (lf 8121098341))) (node (node (lf 139271) (lf 1053928084040663068) (lf 101166881308708) (lf 139271)) (node (lf 7449468971) (lf 963870381587218472) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 8486511196778003169364) (lf 1728595) (lf 1728595)) (node (lf 131957436235950) (lf 5903624711100845686792) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10256632915856606773254) (lf 12214951990) (lf 909834889216999492) (lf 10256632915856606773254)) (node (lf 1107989974287311026) (lf 15435874344) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711885015) (lf 136355146301546) (lf 16711885015) (lf 16711885015)) (node (lf 1941725) (lf 792708305905909768) (lf 1941725) (lf 1941725))) (node (node (lf 1302559) (lf 1053958870366240852) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119008) (lf 8265042165009354391606) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332690018337) (lf 16845832214) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 792710504929165324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 7453232287984164061210) (lf 4630683653)) (node (lf 32438747504683) (lf 8043645193033766928412) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 8265096218100487585864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801099) (lf 1130522265537675312) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433739) (lf 112159514787880) (lf 8781415882289246978086) (lf 1433739)) (node (lf 35737416605737) (lf 475176) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 8634058128869695373398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111830139851395718072385586) (lf 74771488489480) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118757994430600) (lf 918839886428602432) (lf 7969903271426765963326) (lf 118757994430600)) (node (lf 34638576050203) (lf 1116987273641410604) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961242) (lf 1130494775062216712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3285391) (lf 7453367386077380771848) (lf 3285391) (lf 3285391))) (node (node (lf 14966841503) (lf 14362402902) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 8855464076158700388406) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 1130511268944838682) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211569) (lf 81368558256148) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 972862187813519386) (lf 9740061023700435124228)) (node (lf 1053936882281627786) (lf 9150539909450900865052) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12249124504285601103884) (lf 126457259802696) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315742821) (lf 1130534361105285182) (lf 7315742821) (lf 7315742821))) (node (node (lf 11879456905) (lf 1138728) (lf 7969876236634862157862) (lf 11879456905)) (node (lf 864788446912544912) (lf 1053954470104891432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 123159932829786) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 6125039683181291503624) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407060603027) (lf 981894679258415176) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148511) (lf 8043735273822407524396) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 137998104707084) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 6124985642184786214924) (lf 3260685) (lf 3260685))) (node (node (lf 106113677893777) (lf 1035951068926492768) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377215173) (lf 981894675969933370) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 909815093511405600) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 7453367392674450538516) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3260747) (lf 101166478606358) (lf 548883)) (node (lf 10773096719422698307588) (lf 15704612970) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630687948871) (lf 1080992560946430010) (lf 56630687948871) (lf 56630687948871)) (node (lf 135255904018598) (lf 101166210834470) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 81000833945388945089052676) (lf 918820095219302428) (lf 7453367399271520305184) (lf 81000833945388945089052676)) (node (lf 96768634470540) (lf 864785690750451752) (lf 96768634470540) (lf 96768634470540)) (node (lf 16174915785) (lf 128656551526476) (lf 16174915785) (lf 16174915785)) (node (lf 62129856929895) (lf 630578717038575624) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10537312403) (lf 954863185889493046) (lf 972878686393663536) (lf 10537312403)) (node (lf 30239992635415) (lf 1053965465221333032) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 126459138850916) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007723) (lf 7010510420318724866056) (lf 1007723) (lf 1007723))) (node (node (lf 85837127663781805736230924) (lf 1053954472319729740) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 106115691389105) (lf 9150666019036560490540) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 1130496974890811412) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 7453205258689818394636) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3211615) (lf 118753161953302) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8043555121041219354652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286921) (lf 8855464081656258527296) (lf 5973286921) (lf 5973286921)) (node (lf 8120999977) (lf 909820591069544490) (lf 8120999977) (lf 8120999977))) (node (node (lf 253963) (lf 1116978478823964700) (lf 122058139484196) (lf 253963)) (node (lf 11879702699) (lf 1053942375476805672) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 123159530176596) (lf 6107619411) (lf 6107619411)) (node (lf 7584210993) (lf 666607516339306504) (lf 7584210993) (lf 7584210993))) (node (node (lf 84023517546408279781031942) (lf 117656804573242) (lf 122058139484230) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 1117024657037197352) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 137999850315814) (lf 16711885013) (lf 16711885013)) (node (lf 17249018049) (lf 882806691161735176) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375612447) (lf 1117009265149542484) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 8855392018564662329398) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098144) (lf 138002265882646) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3309863) (lf 909828289194442764) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 7969759136447480545306) (lf 13221568645)) (node (lf 58827831894059) (lf 7527172387765978988572) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314784459) (lf 8265105225299742343240) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288176133265261412394) (lf 16845832262) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 783713206245867654) (lf 125353386082344) (lf 855785095410728998) (lf 783713206245867654)) (node (lf 62126769446953) (lf 981890277923356712) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307530437) (lf 9150593984532266614870) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 1071931485487022088) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1008911878976176192) (lf 972885277557702724) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 8412580083304722071596) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 120410684874907) (lf 1130507969201946632) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 909801896486158344) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 1026940571136852058) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 8855491097756464660534) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 1130514567479771162) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 909808493555646484) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205152083120300038) (lf 3416479) (lf 747685501624156192) (lf 9740205152083120300038)) (node (lf 26941055131661) (lf 8855419025868775440412) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 136352864600136) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 1130525565414785092) (lf 7584194637) (lf 7584194637))) (node (node (lf 1450129) (lf 954857688331354156) (lf 8191264187117543702566) (lf 1450129)) (node (lf 1080969475564880016) (lf 981901273039798312) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804653084887) (lf 128657491050586) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798647) (lf 7231844327605877866504) (lf 7986798647) (lf 7986798647))) (node (node (lf 981870491076804746) (lf 1026930675532202056) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11732412989545260630046) (lf 8855401020266358947884) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241755165) (lf 137998104821772) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 7010429357724455305228) (lf 3244303) (lf 3244303))) (node (node (lf 15101075617) (lf 15033491552) (lf 15101075617) (lf 15101075617)) (node (lf 125907840311429) (lf 981896874993221690) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369781444) (lf 1130525562998865952) (lf 15369781444) (lf 15369781444)) (node (lf 3473729) (lf 999880487445512212) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 12348604438) (lf 1138821)) (node (lf 30239724216359) (lf 16107266160) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768226848774) (lf 7527172407557188288576) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913040457) (lf 137999849930790) (lf 6913040457) (lf 6913040457))) (node (node (lf 95118293082253) (lf 963856091493089308) (lf 765703198936973348) (lf 95118293082253)) (node (lf 129754184654988) (lf 1053936877918584872) (lf 129754184654988) (lf 129754184654988)) (node (lf 16174915729) (lf 8486466160781729382484) (lf 16174915729) (lf 16174915729)) (node (lf 61030076833871) (lf 828739306377019400) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14295474325) (lf 1008906381418037302) (lf 909823886718713904) (lf 14295474325)) (node (lf 65424633159703) (lf 1035953265466703912) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900407449987498056) (lf 131956697071716) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056411) (lf 7969741112153366380552) (lf 2056411) (lf 2056411))) (node (node (lf 88521223348365) (lf 963886877550231636) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744817) (lf 1026920777309962294) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025162911) (lf 1130525562193559572) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490077) (lf 828753600296828940) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3408225) (lf 720660607472500762) (lf 872488965)) (node (lf 26940786663433) (lf 100066027552796) (lf 26940786663433) (lf 26940786663433)) (node (lf 118760746287240) (lf 126456722931776) (lf 118760746287240) (lf 118760746287240)) (node (lf 7583899689) (lf 1130525563669954602) (lf 7583899689) (lf 7583899689))) (node (node (lf 647199) (lf 94567328481320) (lf 972885277557686308) (lf 647199)) (node (lf 11745452199) (lf 105557411708968) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 8855473099850629562452) (lf 14295916739) (lf 14295916739)) (node (lf 16175194289) (lf 693629111150755848) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416360585) (lf 128649974464519) (lf 1071967774337515594) (lf 12416360585)) (node (lf 136902151184567) (lf 8855256905078282829868) (lf 136902151184567) (lf 136902151184567)) (node (lf 9150593986187843240136) (lf 138002266234954) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1157561459784024256) (lf 999900281473581064) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 4228112407) (lf 1008923973335646294) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 8855401025763917086774) (lf 6644392003) (lf 6644392003)) (node (lf 17248821471) (lf 1130491477735243802) (lf 17248821471) (lf 17248821471)) (node (lf 3244331) (lf 882782497476739084) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3391859) (lf 909828290133966874) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 8043699236229295472668) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058123378647646346) (lf 9150593976835685220424) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207851638955) (lf 138003206307928) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 126453166161960) (lf 972878685722574886) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 1116998268757737512) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 990910679573217476) (lf 125358687682646) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1859795) (lf 6493947543058389352456) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 1080969473014235200) (lf 999917870841004102) (lf 50031738724379)) (node (lf 4362575917) (lf 8486403088396713525292) (lf 4362575917) (lf 4362575917)) (node (lf 9224362949183415074970) (lf 909801899774525448) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 7969903241739952013320) (lf 3211529) (lf 3211529))) (node (node (lf 87046201075363972919820304) (lf 1080983766665396314) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681079912863791333380) (lf 900825483422728250) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772459235) (lf 137999446999072) (lf 15772459235) (lf 15772459235)) (node (lf 3391803) (lf 7453250299084138692628) (lf 3391803) (lf 3391803)))) (node (node (node (lf 221195) (lf 3539325) (lf 747685503771656224) (lf 221195)) (node (lf 33538124898317) (lf 8855446047466539712540) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832738445) (lf 116561923440716) (lf 14832738445) (lf 14832738445)) (node (lf 7315497005) (lf 138003205521478) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 1008900883859898412) (lf 7453277332776530870314) (lf 1812127763)) (node (lf 1466531) (lf 1053958868151468072) (lf 1466531) (lf 1466531)) (node (lf 135254427492562) (lf 9150612004428334268512) (lf 135254427492562) (lf 135254427492562)) (node (lf 16577781975) (lf 8781370829800298774536) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 1080973871060746312) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935485086) (lf 8634058105779951190060) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832853149) (lf 1130500272888872972) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 7969660049559096819724) (lf 3178773) (lf 3178773))) (node (node (lf 2885984291) (lf 1080989263955099748) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 981902372551442490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 96765278027812) (lf 7449927751) (lf 7449927751)) (node (lf 3457347) (lf 855768595756695574) (lf 3457347) (lf 3457347)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 909815090625380374) (lf 286725)) (node (lf 12013854883) (lf 1117019160485757030) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 14630469690) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808136231) (lf 16844898340) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 774704907143184412) (lf 7453277327278972731424) (lf 1400971)) (node (lf 90673421238059478307651620) (lf 8634112140179386712092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6375989323) (lf 123158993305676) (lf 6375989323) (lf 6375989323)) (node (lf 16175177957) (lf 1130534361910591562) (lf 16175177957) (lf 16175177957))) (node (node (lf 945853788618653843) (lf 1080958477897957420) (lf 909820588183830570) (lf 945853788618653843)) (node (lf 12349489300) (lf 1035945568885194792) (lf 12349489300) (lf 12349489300)) (node (lf 48934106603593) (lf 9150639026026098540640) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956054201) (lf 74771488604168) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51129237069837) (lf 954875280517398604) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738356260897) (lf 9150611975841031946284) (lf 35738356260897) (lf 35738356260897)) (node (lf 14832803997) (lf 1130514566540247052) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 6125012663782550487052) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3490133) (lf 104458302767126) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 918820090991149084) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 116561118134336) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121016393) (lf 1130525563401519142) (lf 8121016393) (lf 8121016393))) (node (node (lf 7527046286980976582794) (lf 1026906486276390940) (lf 792726996127137828) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 864791188308672552) (lf 7449485359) (lf 7449485359)) (node (lf 131955087179920) (lf 9150566961834990714964) (lf 131955087179920) (lf 131955087179920)) (node (lf 131957436268774) (lf 8190984947447971807240) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14295474325) (lf 1116992772206690358) (lf 909831590682116158) (lf 14295474325)) (node (lf 135802505322663) (lf 1053968763756265512) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272279) (lf 131956831289446) (lf 15101272279) (lf 15101272279)) (node (lf 2056413) (lf 8191120055436793167880) (lf 2056413) (lf 2056413))) (node (node (lf 990879889489084556) (lf 1026937272333533268) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197630113) (lf 7379562420672666271798) (lf 141300197630113) (lf 141300197630113)) (node (lf 122610177982622) (lf 137999849668630) (lf 122610177982622) (lf 122610177982622)) (node (lf 3277089) (lf 828755799320117260) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 972862187813240858) (lf 2483134469)) (node (lf 2751766537) (lf 1116978477548388380) (lf 2751766537) (lf 2751766537)) (node (lf 58829979623499) (lf 136352327729216) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084363) (lf 1130511270421233712) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1302673) (lf 105562176487464) (lf 7010528451209908797478) (lf 1302673)) (node (lf 16040583343) (lf 123151745237032) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 9150666041026793046100) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 101164196741128) (lf 974931) (lf 974931))) (node (node (lf 14564139169) (lf 1105978) (lf 909831583300108350) (lf 14564139169)) (node (lf 34638710399003) (lf 1026915279751823404) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909840411) (lf 1130488177992351752) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 7969849198544423469064) (lf 3227907) (lf 3227907))) (node (node (lf 14966595743) (lf 1053959969877868630) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 8855446061760190873654) (lf 14161633475) (lf 14161633475)) (node (lf 15101304993) (lf 1130500273828397082) (lf 15101304993) (lf 15101304993)) (node (lf 3457325) (lf 7969903243938975268876) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122439) (lf 3449251) (lf 882790194058133530) (lf 1122439)) (node (lf 783720904639398026) (lf 8412670146501176623132) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928551710733) (lf 125357748158536) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444022773874507946) (lf 1130514569895690302) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10805715085) (lf 136348770959400) (lf 7969849215037097885734) (lf 10805715085)) (node (lf 132504104607917) (lf 1117002666804314152) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 136353804124246) (lf 1761367) (lf 1761367)) (node (lf 958565) (lf 7969687068957837836296) (lf 958565) (lf 958565))) (node (node (lf 85232590957989897477251082) (lf 918844284206678088) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244527) (lf 8855355984270085161004) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869901) (lf 666609718516678668) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 5682263784414951669772) (lf 3178765) (lf 3178765))) (node (node (lf 10805813393) (lf 1026943869403299936) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182403) (lf 1080969471201902650) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 1130507970812559392) (lf 15772442819) (lf 15772442819)) (node (lf 3244351) (lf 972878684514615316) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 91264163037206) (lf 286731)) (node (lf 1017911383730471075) (lf 15436177510) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 47834057990211) (lf 15301640250) (lf 47834057990211) (lf 47834057990211)) (node (lf 1108016365720846502) (lf 1130496976098770982) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42334217707533) (lf 85771235573788) (lf 855771894828744736) (lf 42334217707533)) (node (lf 97318390292621) (lf 136349911810076) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 8634112166567665778764) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 630578716099051528) (lf 15906676909) (lf 15906676909))) (node (node (lf 1243039678052057092) (lf 900819990360948790) (lf 855785096081817648) (lf 1243039678052057092)) (node (lf 1499191) (lf 14630469672) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 8634112179761805312100) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905708208312) (lf 6272640657369000624136) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85837127663781805736280084) (lf 1026932874287022156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441187619047702576) (lf 126455380754476) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690034767) (lf 1130488178797658132) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326231) (lf 7453178237092054122508) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3359067) (lf 107756837699606) (lf 1335435)) (node (lf 1035923583015338118) (lf 1080949679992406044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 8634058116775067467840) (lf 5973286981) (lf 5973286981)) (node (lf 7584129097) (lf 1130507971483648042) (lf 7584129097) (lf 7584129097))) (node (node (lf 253969) (lf 1080949681536499740) (lf 909823886718533668) (lf 253969)) (node (lf 4228243495) (lf 1008906378532012072) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 8634085149367948017748) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 6124985639985762959368) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10256777031044682629126) (lf 105557411708935) (lf 972885284000301124) (lf 10256777031044682629126)) (node (lf 1107986675685277862) (lf 1080992560946429992) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709622493385) (lf 136355548954736) (lf 123709622493385) (lf 123709622493385)) (node (lf 140754267504860) (lf 7453277314084833198088) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 2214846491) (lf 1080980467862077524) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231053472) (lf 109963377180726) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1585320401457348696) (lf 138001460477974) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211559) (lf 7453277316283856453644) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 6494019610548032061466) (lf 4630814725)) (node (lf 58827026571307) (lf 8633941003393546321948) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385855918090) (lf 9150539933640156676168) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801067) (lf 1130525564072607792) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1302663) (lf 116557292929064) (lf 828759099599880230) (lf 1302663)) (node (lf 62125695672361) (lf 918839882200645672) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632852) (lf 119861129461846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056439) (lf 909801896485765128) (lf 2056439) (lf 2056439))) (node (node (lf 118759605141652) (lf 954868683447631936) (lf 8781560010671462629438) (lf 118759605141652)) (node (lf 32439015923739) (lf 11543199788) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 1130496974085505032) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 7969876220142187741192) (lf 3293443) (lf 3293443))) (node (node (lf 999903581619609754) (lf 14362435670) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 46734412128323) (lf 125356540198966) (lf 46734412128323) (lf 46734412128323)) (node (lf 17248821409) (lf 137999044624410) (lf 17248821409) (lf 17248821409)) (node (lf 3244337) (lf 909808493555531796) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 7969903251635556663322) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 116558702215196) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13758980293) (lf 128656283091016) (lf 13758980293) (lf 13758980293)) (node (lf 7315742797) (lf 138001863196740) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187977) (lf 819749699509993516) (lf 909818389160575014) (lf 1187977)) (node (lf 1080969475564880044) (lf 1080976068271767592) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 47834326425623) (lf 8634112174264247173210) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 6493974564656153624584) (lf 8121147479) (lf 8121147479))) (node (node (lf 711654513434574986) (lf 1008916276754251848) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96111964126363120197550110) (lf 8265096202707324796972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321693) (lf 1130488178260787212) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 6272559594774731063308) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454621) (lf 1053965467436007520) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111478853765) (lf 1035937872303685690) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076771388835266596) (lf 909815093914058784) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375425) (lf 7969876226739257507860) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3293515) (lf 909820588183601174) (lf 548899)) (node (lf 88255274378863047984037892) (lf 1117024658043895920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 15704342586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 138001058676774) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017446539126980612) (lf 954848891969896476) (lf 909815090625691680) (lf 81000834017446539126980612)) (node (lf 129754184655018) (lf 954857684640038952) (lf 129754184655018) (lf 129754184655018)) (node (lf 13758963857) (lf 9150666036628746534988) (lf 13758963857) (lf 13758963857)) (node (lf 62129856929871) (lf 6124949611188743929864) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117108525670547) (lf 963870384875814966) (lf 7453340386469849055280) (lf 117108525670547)) (node (lf 34638307581975) (lf 1080987063388209192) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 8855491123045232099428) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007707) (lf 7231871349203642138632) (lf 1007707) (lf 1007707))) (node (node (lf 88521223397525) (lf 1080976070084001868) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 136350985551916) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393488019486) (lf 1130500273425743892) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277083) (lf 909804095509135372) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3277151) (lf 122052099489814) (lf 1597603)) (node (lf 26940786663461) (lf 8855211860285916020764) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270277) (lf 9150611986836148224064) (lf 14564270277) (lf 14564270277)) (node (lf 6778593321) (lf 909820591472197674) (lf 6778593321) (lf 6778593321))) (node (node (lf 385035) (lf 10470088732) (lf 130854232637476) (lf 385035)) (node (lf 11879702695) (lf 1080963973643681832) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 8855464092651374805076) (lf 6107586627) (lf 6107586627)) (node (lf 1657386792662171696) (lf 7453151213295266594824) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10805747849) (lf 119855827861562) (lf 130854232637510) (lf 10805747849)) (node (lf 1515703) (lf 16107044904) (lf 1515703) (lf 1515703)) (node (lf 15101272265) (lf 138000118751274) (lf 15101272265) (lf 15101272265)) (node (lf 17248952545) (lf 101164197134344) (lf 17248952545) (lf 17248952545))) (node (node (lf 2080595991) (lf 14228185172) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 116560447045686) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 138003205521430) (lf 15101321437) (lf 15101321437)) (node (lf 3326247) (lf 972878683977744396) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 7453277323980437848090) (lf 10000375941)) (node (lf 58827831861283) (lf 8043681221830785957916) (lf 58827831861283) (lf 58827831861283)) (node (lf 981896882577490058) (lf 9150548940839411433544) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407411962059) (lf 111063023394890) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 125353654517800) (lf 882806693175001126) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 1035933474257109032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237829) (lf 123159664394326) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056419) (lf 5903651732698609958920) (lf 2056419) (lf 2056419))) (node (node (lf 32437673631771) (lf 1026926277485690944) (lf 1071964470836248644) (lf 32437673631771)) (node (lf 4362575931) (lf 8855301941074556616748) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675210) (lf 1130511267736879112) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 972852292208869384) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293649) (lf 1035947770391609434) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 128655075131446) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 1130522264061280282) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 828753600833699860) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900799099506311300) (lf 3441021) (lf 87965628137504) (lf 900799099506311300)) (node (lf 59926672416811) (lf 119857237147676) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832738501) (lf 8265096220299510841420) (lf 14832738501) (lf 14832738501)) (node (lf 7584194605) (lf 1130534361507938372) (lf 7584194605) (lf 7584194605))) (node (node (lf 1204243) (lf 963864887317676076) (lf 8781559997477323096102) (lf 1204243)) (node (lf 1080969475564863632) (lf 1008922871206674472) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1108007568621101266) (lf 131956025983066) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16712130791) (lf 720650711867850760) (lf 16712130791) (lf 16712130791))) (node (node (lf 981871590588432522) (lf 1035937874518523976) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 864796144030826654) (lf 9150548925446248644652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305051) (lf 747674511809495052) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 7231790286609372577804) (lf 3260687) (lf 3260687))) (node (node (lf 8265006124671624773776) (lf 15033524320) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182341) (lf 1053954470104891450) (lf 125908377182341) (lf 125908377182341)) (node (lf 129757741859012) (lf 1130534359092019232) (lf 129757741859012) (lf 129757741859012)) (node (lf 3506497) (lf 1071938082557181972) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 111063023042582) (lf 1204357)) (node (lf 56628540153895) (lf 16644104312) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768159698950) (lf 9150485886046581620800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040425) (lf 909818392046288934) (lf 6913040425) (lf 6913040425))) (node (node (lf 112711552966797) (lf 981870489734168604) (lf 792724797103849508) (lf 112711552966797)) (node (lf 1433647) (lf 1080958476085461032) (lf 1433647) (lf 1433647)) (node (lf 16175079625) (lf 8855401042256591503444) (lf 16175079625) (lf 16175079625)) (node (lf 110620845065368920025317422) (lf 7231754255613330292744) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220741) (lf 1026920779927552054) (lf 972874282441424944) (lf 1220741)) (node (lf 11437512784544503578662) (lf 1053967664244621352) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441764553) (lf 136354743648356) (lf 119311441764553) (lf 119311441764553)) (node (lf 761917) (lf 6494019600652427411464) (lf 761917) (lf 761917))) (node (node (lf 121506840682637) (lf 963886877818667092) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197744801) (lf 1035927976698921014) (lf 141300197744801) (lf 141300197744801)) (node (lf 123160269373654) (lf 1130534358286712852) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522845) (lf 7010510422517748121612) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 7453205266386399789082) (lf 1409359877)) (node (lf 3288670247) (lf 900805692213379100) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 8855491103254022799424) (lf 1663051) (lf 1663051)) (node (lf 8120770601) (lf 1130534359763107882) (lf 8120770601) (lf 8120770601))) (node (node (lf 647215) (lf 100059182333963) (lf 111055641034788) (lf 647215)) (node (lf 12819226795) (lf 109955995090984) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 126458065109076) (lf 14295916691) (lf 14295916691)) (node (lf 16175177905) (lf 720650709317632008) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563844233) (lf 128652189450298) (lf 999917876880851032) (lf 14563844233)) (node (lf 16711622839) (lf 100067101294636) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 138003608412254) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 1071957875511640072) (lf 3162371) (lf 3162371))) (node (node (lf 6375596055) (lf 1008923973604081750) (lf 6375596055) (lf 6375596055)) (node (lf 97322144410151951708749891) (lf 9150548930943806783542) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321377) (lf 137999044345882) (lf 15101321377) (lf 15101321377)) (node (lf 3260715) (lf 7453367388276404027404) (lf 3260715) (lf 3260715)))) (node (node (node (lf 73735) (lf 3252619) (lf 972878684917268506) (lf 73735)) (node (lf 90068884532266470469812234) (lf 8265060165114212745244) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053962173196812426) (lf 123158724870216) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234498250) (lf 138003608961118) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 2214731785) (lf 128652189450280) (lf 999900283486847014) (lf 2214731785)) (node (lf 106114751783085) (lf 12885426216) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679573217428) (lf 8855473100950141190230) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1859763) (lf 828747002958528520) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 1116998270033264704) (lf 8191327257303536304202) (lf 50031738740763)) (node (lf 4362575901) (lf 7822338316140471222316) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956382669815962) (lf 1130514566271811592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 8191264170624869285896) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516225552) (lf 1117012563415990362) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926681115941660810297348) (lf 918839882200645690) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789635) (lf 1130494776672829472) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 792714902975676436) (lf 3440955) (lf 3440955)))) (node (node (node (lf 352267) (lf 3383707) (lf 7453232291282698944544) (lf 352267)) (node (lf 59926403964941) (lf 123155772080156) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906480269) (lf 9150548943038434689100) (lf 15906480269) (lf 15906480269)) (node (lf 16175177963) (lf 138003608223814) (lf 16175177963) (lf 16175177963))) (node (node (lf 5570256915) (lf 1026915282369413164) (lf 909828291207708714) (lf 5570256915)) (node (lf 1466515) (lf 1080980466318344232) (lf 1466515) (lf 1466515)) (node (lf 135254830153943) (lf 125359358771296) (lf 135254830153943) (lf 135254830153943)) (node (lf 16577781943) (lf 747672307484622856) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537319477275) (lf 1117002668079775816) (lf 33537319477275) (lf 33537319477275)) (node (lf 864796144030826654) (lf 119858310889516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 101164466003980) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 8191020978444014092300) (lf 3195157) (lf 3195157))) (node (node (lf 2886000675) (lf 1080989264223535204) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 1080981565829988410) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 138000520839204) (lf 7449927719) (lf 7449927719)) (node (lf 3178821) (lf 909811792090447894) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 111055640756246) (lf 548869)) (node (lf 15235080355) (lf 1117019160754192486) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 15033172026) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 138002265882660) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 819740903148535836) (lf 101165807747104) (lf 1663115)) (node (lf 90673421238059478307651596) (lf 8855473069064303984668) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731147) (lf 8634103159368411021388) (lf 7449731147) (lf 7449731147)) (node (lf 16175177933) (lf 1130525566756962392) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 1071950177185087530) (lf 1220629)) (node (lf 12349489300) (lf 1080981565829988392) (lf 12349489300) (lf 12349489300)) (node (lf 66526426882133) (lf 128657893703776) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754200477912) (lf 909801896485879816) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 18143888187405) (lf 963882479503720524) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 125355869110316) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832738461) (lf 1130525561656688652) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 6272586616372495335436) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3178841) (lf 909831583300042774) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 954848888546983964) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 8265105220901695832128) (lf 5973286983) (lf 5973286983)) (node (lf 8121016361) (lf 1130534359494672422) (lf 8121016361) (lf 8121016361))) (node (node (lf 7527046286980775231620) (lf 1035913685262712860) (lf 101166478606372) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 918834384642424872) (lf 3154468903) (lf 3154468903)) (node (lf 131956429389968) (lf 119860995244116) (lf 131956429389968) (lf 131956429389968)) (node (lf 1080995317913796782) (lf 666607513118081032) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295408773) (lf 1116992772475125814) (lf 972881985465417790) (lf 14295408773)) (node (lf 855785096552530086) (lf 1080990361923141672) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 136903762043081) (lf 136354877866086) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105581) (lf 828759097586614280) (lf 2105581) (lf 2105581))) (node (node (lf 990878240020267148) (lf 1026937272601968724) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 869299194036617376) (lf 105565330604086) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843297) (lf 138000118136854) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 7010528436916257636364) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 828753601236353050) (lf 4630618117)) (node (lf 3288670217) (lf 10469457948) (lf 3288670217) (lf 3288670217)) (node (lf 58829979639883) (lf 8265060189303468556360) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084331) (lf 138000521019440) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1433745) (lf 105562444922920) (lf 765703200816054310) (lf 1433745)) (node (lf 1450033) (lf 128649974464552) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 131955623329876) (lf 1744981) (lf 1744981)) (node (lf 974899) (lf 855758700152012808) (lf 974899) (lf 974899))) (node (node (lf 14564139145) (lf 1138746) (lf 972881979022819390) (lf 14564139145)) (node (lf 33539064422427) (lf 1053936877918699564) (lf 33539064422427) (lf 33539064422427)) (node (lf 50033349713947) (lf 1130491476527284232) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 8191210127429340741640) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 1080981567373705302) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 123157516910646) (lf 15235375299) (lf 15235375299)) (node (lf 17248821465) (lf 138001058578458) (lf 17248821465) (lf 17248821465)) (node (lf 3522861) (lf 8191264172823892541452) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1368199) (lf 3506553) (lf 7453367395972985421850) (lf 1368199)) (node (lf 8633859947400709554314) (lf 8486457122796149047324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 8855473093253559795784) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1130522266477199422) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 1105960) (lf 882796791127900198) (lf 11879456909)) (node (lf 132503030833297) (lf 13422362664) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 8634085152666482901082) (lf 52232775721031) (lf 52232775721031)) (node (lf 958549) (lf 8191047997842755108872) (lf 958549) (lf 958549))) (node (node (lf 85232590957989897410068490) (lf 918844284475113544) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 9150503889449974857772) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241869853) (lf 666609718919331852) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 5903624713299868942348) (lf 3195149) (lf 3195149))) (node (node (lf 12953329821) (lf 1026943869671735392) (lf 12953329821) (lf 12953329821)) (node (lf 117111747322053) (lf 1116998268757737530) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442787) (lf 1130511269347491872) (lf 15772442787) (lf 15772442787)) (node (lf 3277119) (lf 7453340371076686266388) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 909818389160312854) (lf 548875)) (node (lf 55528088969251) (lf 1080992562758418538) (lf 55528088969251) (lf 55528088969251)) (node (lf 56630151012419) (lf 1053968763756265530) (lf 56630151012419) (lf 56630151012419)) (node (lf 130857387704486) (lf 1130500274633703462) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 42334217805837) (lf 864776899690758172) (lf 7453340377673756033056) (lf 42334217805837)) (node (lf 130303739125901) (lf 819749693805658152) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339946054) (lf 8855473095452583051340) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 15906480301) (lf 5682227753418909384712) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220755) (lf 918834388870463542) (lf 101166881488944) (lf 1220755)) (node (lf 34638307680295) (lf 1026943867054456872) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332425) (lf 8855473108646722584676) (lf 53332287332425) (lf 53332287332425)) (node (lf 140754200232120) (lf 6494001586253917896712) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 85837127663781805736280076) (lf 1026932874555457612) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1441187619047702560) (lf 8855491092258906521644) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 52232909938767) (lf 1130491477332590612) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 7969687071156861091852) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3391835) (lf 972885277557686294) (lf 1597579)) (node (lf 1035927981061849222) (lf 10469310492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 119859653066816) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584129065) (lf 1130511270018580522) (lf 7584129065) (lf 7584129065))) (node (node (lf 385041) (lf 1080949681804935196) (lf 12348604452) (lf 385041)) (node (lf 7449468967) (lf 1026920777309929512) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 8855446078252865290324) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 828743704423596040) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044238822162438) (lf 105562444922938) (lf 111063023042630) (lf 10256777044238822162438)) (node (lf 1107989974287311014) (lf 1117021358502264872) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15101272277) (lf 137998105485324) (lf 15101272277) (lf 15101272277)) (node (lf 17249018097) (lf 7969786148149640167432) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214846487) (lf 1080980468130512980) (lf 2214846487) (lf 2214846487)) (node (lf 1153027619828400288) (lf 8855355989767643299894) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12986944728738600517664) (lf 138001863180310) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227943) (lf 882806691430170636) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 828755800259641370) (lf 9463472261)) (node (lf 32438613270563) (lf 9150449837458353291292) (lf 32438613270563) (lf 32438613270563)) (node (lf 99740291233317385788735498) (lf 116561655005256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 1130534360165761072) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 117656804573224) (lf 7453277330577507614758) (lf 1433735)) (node (lf 62126769446957) (lf 954868679756480552) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726246480931749908) (lf 8634085150467459645526) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023651) (lf 972852292208476168) (lf 2023651) (lf 2023651))) (node (node (lf 118759605043336) (lf 963875882433953856) (lf 8191327250706466537534) (lf 118759605043336)) (node (lf 94905178124558541550665770) (lf 7379562415175108132908) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066955) (lf 1130500272620437512) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 8191237149027105013768) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1008926172627337306) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 8855473083357955145782) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746397716005191840) (lf 909811794976522266) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260721) (lf 7453178241490100633620) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79791760605864921497911300) (lf 3375485) (lf 8191264180520473935898) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 9150548916650155622428) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 9150666034429723279432) (lf 14832738507) (lf 14832738507)) (node (lf 7315742765) (lf 1130514570298343492) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879587985) (lf 94567328596012) (lf 972868784883286054) (lf 11879587985)) (node (lf 1080961229026328720) (lf 1117004865827602472) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 65427317907527) (lf 126458467762266) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147447) (lf 828750301493461000) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043492070650799079562) (lf 1008916277022687304) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893935505438) (lf 8855392013067104190508) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6241820749) (lf 720652914447876108) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 6493920523659648335884) (lf 3162383) (lf 3162383))) (node (node (lf 12953329809) (lf 1117015861950873696) (lf 12953329809) (lf 12953329809)) (node (lf 125907571875973) (lf 1080973869248479290) (lf 125907571875973) (lf 125907571875973)) (node (lf 129757741859012) (lf 1130514567882424352) (lf 129757741859012) (lf 129757741859012)) (node (lf 3408193) (lf 909808493555925012) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 909823886718533654) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1117024658312331376) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 16107044922) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584145509) (lf 1130507971215212582) (lf 7584145509) (lf 7584145509))) (node (node (lf 81000834017453136398098442) (lf 954848892238331932) (lf 972865486348402720) (lf 81000834017453136398098442)) (node (lf 1062946280693907596) (lf 1026915279751708712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16175079629) (lf 136353133035596) (lf 16175079629) (lf 16175079629)) (node (lf 62129856929839) (lf 6272523563778688778248) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295408787) (lf 963870385144250422) (lf 7969849220534656024624) (lf 14295408787)) (node (lf 65425170161703) (lf 1117015860944044072) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691792317210438565960) (lf 128658162139236) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007675) (lf 747672309632122888) (lf 1007675) (lf 1007675))) (node (node (lf 88521223397517) (lf 1117004866834595916) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744825) (lf 900819985864540214) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913148743045081579550) (lf 1130507970007253012) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293467) (lf 6272640659568023879692) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 972888576092618774) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 9150359765465805717532) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495625) (lf 125357211287616) (lf 13490495625) (lf 13490495625)) (node (lf 8121098313) (lf 1130514568553513002) (lf 8121098313) (lf 8121098313))) (node (node (lf 647179) (lf 10470121500) (lf 909831583300042788) (lf 647179)) (node (lf 12819243183) (lf 1116992771199516712) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 9150611997831264501844) (lf 14430150867) (lf 14430150867)) (node (lf 16175194349) (lf 7969660047360073564168) (lf 16175194349) (lf 16175194349))) (node (node (lf 12416458901) (lf 119856096297018) (lf 972888582535184458) (lf 12416458901)) (node (lf 16711622839) (lf 16643981352) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 138000521404464) (lf 16711950553) (lf 16711950553)) (node (lf 17248952513) (lf 909828288926007304) (lf 17248952513) (lf 17248952513))) (node (node (lf 4228112411) (lf 14228217940) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 8043744286519220420662) (lf 5033746499) (lf 5033746499)) (node (lf 15101321433) (lf 138003608223766) (lf 15101321433) (lf 15101321433)) (node (lf 3162411) (lf 1071957875780075532) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 882806692369694746) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 9150485866255372320796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053954476615417994) (lf 117661166649416) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407411962027) (lf 111063023444042) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1140957193) (lf 126452897726504) (lf 101166210400294) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 1053947873035026472) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 8855464093750886432854) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056403) (lf 6125012661583527231496) (lf 2056403) (lf 2056403))) (node (node (lf 32437539397651) (lf 1035933476740448320) (lf 972888576092618822) (lf 32437539397651)) (node (lf 4094124077) (lf 9150449846254446313516) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 137997836664840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 999873890375745544) (lf 3383707) (lf 3383707))) (node (node (lf 10625612834976808796176) (lf 1053962166686400519) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042086981) (lf 131953610063926) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 1130525562596212762) (lf 6913024067) (lf 6913024067)) (node (lf 3522871) (lf 747678906701889556) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3473789) (lf 909815090625413152) (lf 1138699)) (node (lf 24741897609229) (lf 8412724189696705167388) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480325) (lf 8855392030659290234956) (lf 15906480325) (lf 15906480325)) (node (lf 7315693645) (lf 111058526748742) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 981879282806915079) (lf 828759099868315690) (lf 1543675923)) (node (lf 3959873587) (lf 1026937269984591912) (lf 3959873587) (lf 3959873587)) (node (lf 122060287959250) (lf 136354072559706) (lf 122060287959250) (lf 122060287959250)) (node (lf 16712130775) (lf 7453205256490795139080) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 1035937874786959432) (lf 1286173) (lf 1286173)) (node (lf 105565935550638) (lf 117659287601196) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832853205) (lf 1130494775330652172) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 666609715362562060) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 1035953267681312868) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 1080980466318344250) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15839568068) (lf 137999849668644) (lf 15839568068) (lf 15839568068)) (node (lf 3522881) (lf 7969903248337021779988) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 118759604551702) (lf 1335429)) (node (lf 30239724199971) (lf 16644137080) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 8121098343) (lf 909818392448942118) (lf 8121098343) (lf 8121098343))) (node (node (lf 6346382602072256233604) (lf 981870490002604060) (lf 101166210138148) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 1116987273641295912) (lf 3288719403) (lf 3288719403)) (node (lf 16174882961) (lf 9150548947436481200212) (lf 16174882961) (lf 16174882961)) (node (lf 13503521126143398363182) (lf 630578719320277000) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295408773) (lf 1035927979182309430) (lf 7969903263730184568880) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 1080989262411497512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762043093) (lf 8855491124144743727206) (lf 136903762043093) (lf 136903762043093)) (node (lf 14020074998952721350716) (lf 828755799051681800) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 121506572181645) (lf 981901276328181844) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 1053942375476838454) (lf 106115288670369) (lf 106115288670369)) (node (lf 1008928926708973726) (lf 137999044263958) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178785) (lf 747674508655378444) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 747682203089272858) (lf 2483101701)) (node (lf 2751782921) (lf 918820090991296540) (lf 2751782921) (lf 2751782921)) (node (lf 58829174317131) (lf 128655746220096) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282160192310947151912) (lf 138001058758704) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 81605370723245044590002182) (lf 100064886702120) (lf 118753161953316) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 116553870164008) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 8855491114249139077204) (lf 14698602707) (lf 14698602707)) (node (lf 17248952497) (lf 74769206788104) (lf 17248952497) (lf 17248952497))) (node (node (lf 14564139157) (lf 131950455947322) (lf 1071975470918910040) (lf 14564139157)) (node (lf 1581241) (lf 864785690750566444) (lf 1581241) (lf 1581241)) (node (lf 52233044189211) (lf 1130480481410842632) (lf 52233044189211) (lf 52233044189211)) (node (lf 3187075) (lf 7231979435594699227144) (lf 3187075) (lf 3187075))) (node (node (lf 6375858207) (lf 1026938372113596502) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 117659958689846) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 1130494776270176282) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309867) (lf 909804095509413900) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3375481) (lf 999900282681540634) (lf 188423)) (node (lf 90068884532267569981440010) (lf 8855355975473992138780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 8486529204579442917448) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498218) (lf 138004682702958) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 3288473609) (lf 131950455947304) (lf 1071957877524906022) (lf 3288473609)) (node (lf 132503030849709) (lf 1026930672914726952) (lf 132503030849709) (lf 132503030849709)) (node (lf 972894631594852500) (lf 126458199326806) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1728691) (lf 7010456377123196321800) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 12886007872) (lf 8781623067663315697738) (lf 50031738707987)) (node (lf 4094009373) (lf 8265060173910305767468) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1130522262853320712) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 8781559980984648679432) (lf 3260681) (lf 3260681))) (node (node (lf 10805829789) (lf 1117012563684425818) (lf 10805829789) (lf 10805829789)) (node (lf 117111478853827) (lf 981890277923356730) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 1130496975696117792) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 7453277320681902964756) (lf 3506491) (lf 3506491)))) (node (node (node (lf 614411) (lf 94567060045835) (lf 828755800662294560) (lf 614411)) (node (lf 26941055082509) (lf 8855464061865049227292) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 8634058123372137234508) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726117) (lf 138004682096710) (lf 15906726117) (lf 15906726117))) (node (node (lf 10403094675) (lf 1035922481624170540) (lf 972878685991010346) (lf 10403094675)) (node (lf 12282388643) (lf 1117009263874179112) (lf 12282388643) (lf 12282388643)) (node (lf 135254830145746) (lf 8855473106447699329120) (lf 135254830145746) (lf 135254830145746)) (node (lf 16577650871) (lf 765686706262540296) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 13422878792) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015575691422) (lf 123156845821996) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305037) (lf 138001058463756) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 8781316788803793485836) (lf 3227925) (lf 3227925))) (node (node (lf 6644097059) (lf 1117018061242564708) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172895966150788) (lf 14362001466) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 16845832228) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 999883785980035094) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p37949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x496e0fb826ca4b307f411151df81021c6c38c91dea4af1c8436c86cd065a0ebc1bb52559c8e494e1db84f108394946018826ca49f0af41364743a42a3782226c48b1c8d0026004920b23ae47843a1844d1c5549363c3812aa4871c6c246917b1c75471e07a80fb23de370a226d1e100121d0c160872100fa471c92183af06ee0dec18681ab0396071c2265243a38e4784004874324160b040e192431afd492e5968251159149260358003025548de91b80bea487019c1399243248f03c4069524589e2394a921c719010e24043278e58a45b21b43e551c7a3c200243a18e3e9467021c0694743a416475c16080670e4a1c6c38c832323e60dfc11580c90356072c0e3803503ee069422e922d0e8637846e28d7b1bfa38a47268e4902f6151413b8a328e87017c9139243238e1d0c13882731ae5471e1528def1b0a374c74180e102f612348e352438e4a069438d8d791bf2370c6ef8e371c7609fc0bd8545146548b606491d7245a369a920d23d017d1d2e3a580bea47f21743c3444d854a36ac6f18dc700be03ec070812b089a48f63c3923b90ba1dca3a5c74b0ee948e61238d50a46f1ddc16c92358e9e1f42919c1b5037236da917c007082d48ae15291cd00be48a60318db0a44f01ec03e8dc2a40702040cd91c4a3e321ac3c1400980120b0403386d9245608aa8e3c05f23e146ee02f803f01ba2dee03580bf238e1d6247bc4f1026511366d58e5d00be123405f40098e460b040409227052a4784392871b0e32007c018803523de23dc8dd80c50356072c0e180a3013e11740d1845f02ee48a401891ef03ee1c8c1609227052a01f4155922f00be00245bd8dc51c9a392407d848d0a8a193c226920302c548c6427879496f7090413887431cb204ec6ae4743855601f438d8719090e193c5bd82590f721d0c3b880bf01c236ec2a28df2801337f46de8ddb1c12381c07d80e1001146ee39182c10102489c14a872106f60dfc19191bb075e079c04f522f8e460b049138295245a0dfc1918daaa45b00c48f780350e361c640e5845d1b52368c6cf8db31b6e09c4327854516f548a69148da691ef478436c88f724570c8c18151bb8e42031407291ba9c07380c6a484251c0946fe1288aca91ef00c48f78035003e1c8c1608081244e0a5438d871906ee46fc1bf83810146027c0d581cb0386117c0bb845d245636a46d38da11b6e368c6cf8db3054a01f4070848d0a8a09c447b91cca457017c914922b055601f47248e071bde3a0c13880e1091a4732915c7190c9e2cc2914cddf1c52370c71d8e3701c20a9403d80fb001312342a28008a44f1c64101826ca44b17e420e52238702075a910c393243f0c8c1bb5213861a0e04909474b8e961e24095521d8542018405f91cd0ee60e043a383770f5e0c34110521b870248661868376a3cf479c3d55217836a04aa90ac19723f5484e16a91930441484643587aaa41f21b43c8520d81f615140b1520b8e460a6a904c86b1005481e43687708013058c3c887950e861d2c3b88813017e0024224520583860adc1cc837aa4071e544278812a4031e7c0ec51ff83ae47f605f91c70f3d47ee38d91f9810605c28e0c6d90d9a019c19691c0a3ef031417551f58e7e1d6403551f383860e541bd51f181f602fc3b787710ee61cfc3a187470f3e1e443c381d902c6162c09651ef838e46da8e8c23b01c2474403081d70f3e1e8c39f87470ede1eac3ae80bf044601cc2048e7ea3db1e2442787b0a3d704ac03591e98f06479e4358758a3cb0cfc1bb51e390da1df28f0d1e1067e397a8f0c377066a397a8ebc719010a475a8efc47108b14776043845ca3b71d3c3d951d98f6602fc3a78776a3af0af413451d58ed2474e3a3877f021147460d78db8a39f07f411051cd85aa472e05f91c98f92471e435876ea38b015404f51c3891239fa8e0c0cd019e0dfa8dfc0c5018e0dfa8dec3370e1146ee1d7837aa373014c8be51b78e360de6041817486ef0de406883768faf0f9c2c184da8eab1d543eb51b5840a081c37047538ea6219a8d9c7ed071d46c60ad818c90bf217c3ec51af85f20c128d2c71f0b62469443851ad8e5e1c1a8d5c71d071d1d5e3ab87eca35312dc8d047d38fda21f43e951a78b5a20848d2c8731075468e25b85212343161408d84dc8e071b8c38148318af21cb2411c86510451f7e41888410fbd20b643e882c90bf21f442f42e185d20b84069519f857a09928cec5ad2337218c432883ca333007401983f8a32f1cc4387519585ae464e3d5919190d61f228c7c809231b213c3c448438e3e210c4328874a3171b3c36d84f8a31307142cf51878e661c3a8c2c6f50e19460e06180cd03e9173638c8c1489fb0ae43554455810e115227bc4fd0da213da2e2c5cd0b8a1cb28c0c5bb0b6a1cb28bfcd5d0a8a35828bcc087077e45e28bec06501da10dc03a517b838a16f42d0517988da11528bbc71f071a21c443987eea2eb161c39651738aca1c54222866d0a9245c638f882d22df21f4437516d84060992329c7150cda11143294285850a45ae38f87c510ae21da8b4c57f0e59459e398833d19a314dc3854c9d993a32bc2838cd0993b142c2888c9ca2cb1b8c37787028d2f1a5434b80bea2c71c5c17b836306aa0d3a5dcc203057608ca5d5c5610e2a162c259854897532eac5d4851517712eae285850d1755) (ReplayFast.packedGroup 6 0x3604018809126ab05dc0b95353838e072473481ab00ba4d4c6cb80f7025a13c47315353838e07046f280dd039239a40d580c900ba1c6c96c80ff1b0205cc03c8177017e121424492af1cc94d4672183151b51488e0d580c501a21c8c14c8ddb24460baa9a7c2b725c14d3607d81b500fa0d2c18a8161264648fc3c9534ba5da2f8a903c017017e481c3a05349906e1efa9a3c2b90d594d0e9a18dd8a68b11747035343869638f29a0c45d1c91200642e8800a67f0acc706533d8ef2106c406c7eb10194cee0408719051a09a2935d26b017d4ce63b880bea66f4b5408452dd81ba035c6ee92dd1aed4cd607b8da4a5831c6c960812b010603d40b953339c520d2c7215331810a4bf2997d30107214cb695081d6a6570d2c0b0532780ba035c993532981ba376a993c09100da4c9694e8768a64703ec09553218696095a98fc5610966162c2a5531b81de4c6a98ec1c7056e0dea98dc1c1236e009404186d90d9a48141989319856a034a98bc07d04ad338e67180be82e3020c392871b056a0bac06280e702e246dc07f81a8a62b0d6c1658390a6234c1404187d50e361b6498881c102e2065419a8304a6270acc13652fd8e324bf2988c7d5260a01a419a86d90d9a05248f7832a8fb721cc3ed530f80ba03740d781d702564c3691f87a2a617213c3de53098e361692417c7250d9a1c8438c86d7105d4c1e3df88370ed94c163ea83351b8d4c0e9028dc4a603218c3f852fd84060aec13652fb884a372a97cc7bf002e20dc3a64e87856a08aa683c71f10c221cc43847d58faa1b641844cc3803a013c0d481728fab1f5438d92f9010603fc0b991b7032a07246614ce3909e1dd2661d2ed25d61c841b083ab0e4a1c6c36687190dae046c1a1813f09f2173c6798cc31a56338c68385070b163a1a97cc7d525da4bac19f8dc6a5e71c8409a813b07554b4e35d86a88ea71d4c412519ba33616ba941c2411b79333e1c983768fab1f542e648658db24b4a417c5ab09d2162427c85cf199d1fb69478e0e8fbb0cfc18147d990e620ba3eac7d50e3230fc19f86d925e639423ead2f90e220e041aa83771ca24a0c17b83510fb21f7443e88650fda1f5497d834125f94bfe169838ca5fb1c6469552fb8dde0c7411e838ca5f31c6459851b38fb221f48d9486390ca218a97bc777017d20864398820a5eb046418252f3860a47bc6e352f188ba3992977c26d1c594bb61c092e50b9946463db919105a94bae38c92e517c54ba60308719239e088492d8dc2a5cf0e4c6e352e58e324a0c1b18c3e8eaf0e343ab87d8a5c74a3473252df81061c6496f52e1838e0dfa96fc26b04d200c406891b6a5bb070490a52d981061c6c96c52db81061c6c01d803d1b02365c96cc0ff033205ca901c0e524054b5e23c80a2a5ab1df4436875a85930b2455052d3a3de0c128bfcdc30c9e374a164c2c7059200248f28e15046a37fa5bbd17f1a890b2616282c906f6479439082c7075e1b3436b92d109fe36ac72e924516ed4b4638d917a859347948eb82c70e4206ac0e381cb0386489c1d78377061a2d647298e5d1542122416482d11b56371c27880fb25314b3e14f82a11c1923de02f8e3b1c62471c0de88f6a59b017c6a68e31085601ca965c4891c354b261208df6a58f038c93451ef81fe47ba8e2c0c5019247126c6d2c71b1a35a40bc8d6c9b1b061c0bd8d8ca58f363c6dd817f1ae14b166f781af1b654af695e837ea50b4a146cf81ad1b414b0e6ef81af1b4d4b0609580fb01ee363295fc0bf240e1ee2951c86b0f6d479619a91e49ae74a8c6b98d78a57b0ccc1bd52bb8b6e13ea95cc48b256f4a343a852b587020dda959d28d007601aa90ec71903fa48748df8b30a563021415e871904d209b413781f724394abe38d871908b24a3422f92ad8076024a955c1fd0c0a08a2954c85d0f5d4a9e06f80db1a7d4a9611a823b1a914a8e13f82731bf14a863d1929d90ba1d7294ac17903ad4a06030823b25014a3e9478009048637da947c0091b4a017c8f09297054a1c649478e0d010a0af4134826d24fe09bc0188ddd23de03840d78dbf00f61acc8e5528f8012369494791e1252e0a9403e92951bba03840d7929d061a0ddc1c0922b253f09c46fb529d80be01f40d7874b252f122c70d529580fa002494791e1054a1c6c0e1839506ee0c3494a9297253a4a64246917b1c494a7638d81b5037a36fc71291fb253707a42d0529980be02fc91e8132a52f4a4c70d529581be05046a5528f81ea03ec94752938e36139427885a51c494a4643e87d8a51f47bc6df528d8e361c64043845908e2360a945c5fb1a3d4a2607080df1a8d4a1e38c8c3ea50b06bc0da8dbaa45b1ee491682d69ae709c46b952838e322f52940c03d00d549fe36c86cd038647cc196837ea4fb38843028e78a4f721b43b351cba3960b5a93cd1df1aed49de18691cea4eb36fc3028dcca2df1b2c38f916f10b149ce03e806103fa496412c87ad24e321b43dc523ba4761eba937c06124b146567108d5d24b2037c8ca526d835a05ec05f809324d71dbc4358764a4d30204027809ea4cf1c940278051034d1d46243848b1cf11d3e40680bf0ea21de239fc7ab0f661cfc3a78759101648ba3a3c74724cb1dcc05f5263817e1dbc3b9873f0e8e1d64403922fa45e01ba930c85d100d497e3d988371015497603080631c35)) (q (ReplayFast.packedGroup 6 0x9bc048424da44602dc9b481c703560174126800325b604ac1549240849b488c09480b726d2071c0d580d1019a032402e871b0e3209340b98031006603d422e812b0f12213c3ba8809017e0aa41168e650bf2494c7315223838201a406e928901ae488c6f0424d838201a41269367038e09349c88177025202dc0a993110356017405f87752702213c9c687e704e609441b98e42a7230aa414f8e42849b04a40e381ab01a2017438c824d24464e0405f82a905564e3e9698e6aa70302dc9b481c1038e06ac02e871b0db21b343b9877510ba213c3c3812b01ee4e049ae8bc3066a0caa9c0cd7125b2363a911c15326220704068871901ba35c48ef93811bdd09360bb933102a64c440e081ab00ba022406b938d049a09dc05f876f10d61e7c911538d81ae04a405b9369038e06ac02e80910ed21d9c42e886d0f0e1dc409880bf09e24e1e1548e6282534cc405b9369038207240e381ab018a0344064805d0e3639a46f98e3b01ba01f41548129017e1dbc3b9886b10ba1d943cf8787088604ac1c0838701ea000c07b8e4d02e6366c175817725b209bc0488d8682534cc40e48e3b00fa0344064871b0e324e2c741845d1cfa00cc1df848b02e639cc7448177008210948ef86a91b0e1aec99382731c9902de9b480b5038207240e381ab01a20334064805d0e361c6418680b71c4a39a46f9933101ba38ec03e82a91c1200fc0fd9387237601ac3ac886b10061cf49c58e8308ba39f401a83b1077e08cc00b8e730bf204a42128418a717120c73e5387816e07241228e08816f02d40e081c703560344064805d0e361c6405b92dd1c2e3774965937d1c06383496f826d04de00c401a817308ba37dc0bb8e2100fe4e1c4368767012235dc99d8e0f070e0a8c9c4c24123994e1e3b887a1017e0d9c0eb4e03816a4df496581c71c2e4b740a993110356034402e871900fa0aa405f876f0ee621ac42e8759100e380c710864f1c4e1aa403582470d76383a9bec03b007a35dc96c8d90a6eb0174020843100d9380e05a92cb26d2032402e871b0e32117470d83b1077e13c420a84251c3102de06880c90e361c649988e03016e12142468489238638c43548e7908b21174946846d0d7600cc01d8e6d1c8e05cc218827302ee4c9a701c1c1038e0174701880310d61d649be803f26ea4e1c6f25375a6fa00fc701880310d61d6499881c100ba4dd46ef938781ba4e16122806aa7070ac471e5375a6fa380c403885d0ee6054c98881c10356034402e80690e3201f415480bf01ba4a246f093752703193c9bfd2d31be94df6701880710ba1dcc0e081c7035601749bd8e011bb601f415480dd017d4de699886af1c62391c6f48e630552037c9b9c38705b5380e9b4937326f2032402e80690e361c64703845d1c0a0ec41df84f11c0610529bdd3311bf14de69b99374a44b034406680c90e361c64732845d1cc600d41d884f1244a08ca9bad331061a4da40e081c70356034406680c90e361c64115803508ba37bc7328e3700fa0aa49ba537789e22ffa9b9d33126d2054c98881c1038e06ac03f93730c9e38b46ef82b11bf24dd612291baa6e70c349b4805d26e64dd49bb85f924a638129bbc0d10e321ab4705537580fe4cc49b481c1038e06ac068871926ee1ab403f933100ba17e49298e631bd24dd471853779cd637d471e9375855246ea9b9c0d1019a017411885f924a64dae1228e04a6d302d40a99311038207240e381ab00ba36946d08dad1b6e4cc406e93531b4e01f415480bf0ede1dcc435885d0eb2201c9b5830d26e236cc3278db926d248ba9b8c0d1019a032402e871b0e3211746d8803507620efc1198daf0bf24dbe2128416a6d707246db9353038e36b405a8da52662369c15481c11b4203740d5805d00fa02fc3bb883710a21dd442787e70ee62174403876f10d61d640a9931101a20334064871b0e324da49178db90c9e0dc46d9838708ba36a401a936b26db17e4116522f81a2017438c86ad0bf236c4215922ea6d706ac06280d10d3e0dc4357838105e54da61228da2a4b703440648719239e088492d8da6a6cf03749448de0a6cb03440648719239e08849b1d25b1bbd47ae02e9249106e1ecc1108011000a47aa924c05d0ec21e2c9245361891a470a05ac23f016a071c36c86cd042e0cc455c523ba476089a9afc71b17854d763d287890356032402e871b025604c407a858b02e605dc0ec53558eea258642787e6888706ac064805d0e3604ac0eb80f526a902d60e38443062a02d411b8e008887054c98881c1038e01743908da11b5a03741568443075a4d4411d838712c207046d081c71b5a0e1c0e48db726a606ac8e6826f25be369c1288be8a6b34b4c6dc4443a6ba35ac01d81c91b6e4d4c0e38dad055a07046d080dd035601740689359017e1dc443687410ede21ac3cf87590eca054c98880c501921c6c0358219088605cc0bb81d701220e0413782ea888707046d080c90e361c6401980f501fe117400b8d8b1b66110c0c38092a6bb07246db9353038e36b415681c11b4203740d5805d01a24d6405f876f10d61d6496c8d8b007a01ac9adc2371b454d6603e80791b4e4d5e99d8d6aa6a712246d840b58382071c06880c900ba1c6c38c831525b6379406e806b0eb21d6c435886d0ede1e0c3b39353016a0a841538e431c5a4b7c99d826d04de) (q (ReplayFast.packedGroup 6 0x385c05a8dbf043238341a581e117d1366e27f8bfe843302dc6ee81c51c4a034493f8e1705624b2c05a8dbf00f606ac064805d0e361c641368269006a09bc22e8df71c4215146178e15073e383c06f9388816f493405b82191b36380c1868ccf1c29366e05b924d0432073c06886d50d9a1c647079257251e1f3e30886ac844b1d643ae886b10ba1e0c3d1812d255a077210cc1cb01ba02d40d580c900ba1c6c38c8225248a366c9c287a30f4a217442787450eba1e1c3d787750f9e4744035823b043608646e28e4d00f603ec05f8017090a0ec49a051d181ba06ac02e8001000600ec09691d10476086c72680bf09e212149468e48a3a337f401d8005000200e406e81ab01a2017438c82a127260b6c05f822302ee1abc34c86a923a14e1692280dd035601740eb8177270a1e0c3c4886b109e1d643e487750f6208fc03580390002001401d8041271a4e4e0d580c501a2032438c82a105aa0b6c05f822304de1abc34c809f0d5236229c6c0c5019235ec9b48e44a70b06ac06e81d703ba1c84112830d06ee073c92283af039602d49c2823b1b8a39340bc85ab1b2a04fc7255385835603740ee8d9b039602d402e8dbd01f604b49568e089b37491406e80b503560344064805d0e3208dc6c887590eba21ac42e87830f461f340ee81d71b36371415082d504de09c41348dc29b3705dc0e581ab01f605e40bd812d255a39346c38d9b05420b5413791c4a55b1c6c2c58b0ca48b089418681cb01ba02d40d5805d199e371c72e80fb1bfe36443ac886b0f0649140964d9180ba08dc01f806a816f493406e80b50356017405b8d911b9203ec991930f0f0605dc43592ad0eb24e140364d91835602dc6c880dd055a08fc8f54d91816e073c05a81cd249a03740d580d100ba36fc70b80fb26464e3498787871aee05dc0bc885d1b221f948e293971c1a0aa4711c34b06d902de0e780b5039a493406e81ab01a2017405b8dbf1c2e01ec07d8e15271a35dc9c9817702f236448e2826f272e3834154834b1bee04fc01f81fb1c46095c3dd87b910ba21b43ae87870f4201b4096850903b94e5e137805d2676383c6fb82a3048200fc16a806b272b4a743e65393a71a35dc05a8dbf249a03740d580d10192017438c81d726ce1e941b4834b109e38343e78269267609bc7078df704820b529c6c0b51b7e01ec92680dd03560344064805d0e3205ec0eb93670f4a0d2c4278e0d0ed609a4137803b01214d9e07d807b26ba058205bc1cf016a03740d580d100ba1c9439083151b9201ec07d936702ee069405b81d7075a1e8c3d2933b10ba213c716875d0f0e1dd4153812d017e4e1403684071cc54e1601f8e00a6cf0c549b3524d8702380c1868377249a0c5405b9367a5de4ab405a8dc901f601ec0e781cd01ba06ac064805d0e361c649c0806d0eb221ac39e8783002e04b41d884e508ba167473285a726cd4e0606280c9007200ec0208d8126d239829b3c0b51b9201ec06e81ab00ba01b43ac875d10d6217439e87a3002e07641da93811cc14bbe06880c90e3207dc0fe92eea55b107c9568e61084a398a956c0b51b9203ec03d81cf039a03740d580c500ba4d9c096878310d61d943cf938103b2169c251845f08f24ab46c05381818a03240bc817b1b2e360402a936988f202829b3c71b26cd02de05a830d06ee0c546e480fb039e073406e81ab00ba1c6c0bb80b703b21e8c42e8787025a4d9e272859d0b6e399c2758e62816f1c940e780b5034a0c341bb83151b9203ec0e681ab018a017438d85a70b3a1394096878310d61d6405b841f1cc6109425184791cc102de39281cf016a06940bb830d06ee0c546e481cd0b12037402e806d00e600fc11d80b726a14d7638d87930f22217443687870f4204b499ac1d925bb13942d3859ca49b0e04701830d06ee03740e780b5035601743928dbf1c2e01ec07d83631c2a49340bb81a302c2046c09f87930f222fe4711885d10da1e1c3d0812d25b7140c0ec524d816a36fc06280c9148e05e40bd81d31b2235dc6038055027e02847118479092238642178bf09c07037405a81ab00ba08946df93230f0621ac3ac8df7007e4e12126c03b0499089605a8e031b7a037405a81ab01a2017438c823703f247ac92482af106e37643d98224a483037411d82a123d5380e02e81ab26461e2442787b10f0621ac3ac80dd01a21c6411f91eb00d60abc002803f1c16089611285f90d5909360bd80908253056c54540b781a24cec7048df903964d3470040b583560344064871b0db21b3438c81c70392070405a9369016e04a419892dd1c2e38946ee937d1c06383496f826d04de00c401a817308ba05dc710807f049a0e1c9af8e0f26ba4cec4278d770ed60242126d37d25ba075c98787a5266a213c6c8876b25b202446bb41298382071c06880c90e361c843918719266204a4920824d090a123424491c31c621aa46f48e631cf21aec22c928d23be11b41d682971c8e124c736838704e610c45a7524180fa01e403f8d790887477c71b424da66202dc9b481c1038e06ac02e824d1c5a377c06e9241017e1dcc221885d00064932920d33101a21c6415882a31c7a488e9698e2888874da40e093311bbe03740e38e2d025202dc0d580c501a2032402e871b0ede1dcc435885d0eca1e7c3c3812b088603d41c0838702e638a40bb82eb2702) (ReplayFast.packedGroup 6 0x2cfc1c3834b246e0b645ef8be30f9a1f2c223885d10da39e43ae87b9048e10ac12b800500dd487e05b86af039e4cc439082c9075a472459f8387048e2a4a59fc05d1cc6091c21582d70fa201cc41b876094630e1c1a58b3e844b073c05b9331016a0324392871b0e461c64112848509124d547188e7908b2477c8bc928d0926069414b8e6d02f609cc2188a30844b1abc05a80b72662489c0d5805d044a00248e480bf0eea213c3f3921f048238041c38dbd062637e290fd33110b5089605a80b72662489c0d5805d048e089442d91c9a7220a8c716485b817e472c3b7886b0f924dcc42d4225816e091c05a9331244e06ac02e922f243e0e04112829f238f472405f4225816e487c1c09331035601740348da7238e0894966522f816e073c12393310e420ebc1bb830d245e0a7c715522f816a02dc99892270356017405f876f0ee621ac42e8759100e1e1c91793231b8d4d5e9138dc303fa37f29aac4891b994d4e06f86bb1bc147268e482daa6831c6406892d2a5d3122473152b3a5660abc1588e16a567389c1568e6aa4b7477c6c451d9a6de39ca1ddc545185d0e2e2a28e48849b01ec70c8d77008205ec04942198c0a4dba05bc219016e02d40d580d100ba367c6d28db700f609349a9838b1b4e368c11b83bb1b720abc2fe8dfd01be035c9ab8da8877702dc05a8d9f043236dc38c80d11b4a368c11b9353049a01ec0d5805d0d5a1aa42fc86971bfa0a841dd4dfda3b2088a1c5c0b7043236dc9a98da5049a02d46cf807b0356034402e8719054e0e2c6dc86ad0d5217e411f82230f6620dc3bb80bf0d2f037c1ddc6bb1b510e2e05b8da5054e08646db9353016a367c38d8719071636cc1dcc5450c9e33ca1c5c24d016a367c03d81ab0192017438d871908ba36c41d883bf0c0a36bc0208425082e2014403886d10ba1d043b98017017e03e406e8d8b1b4204dc6d54219816e36949ad80b71b4a072c6d681c51b421b64366833101a21c6410c838725da380c6d49359049a02d46cf807b055a03740d5805d07161ecc41b87770ec202fc223848b256636ca1c5c2ad04420d8c5654219816e369412681cb1b5a0ab4068805d0e32086411185f90d5a36e43028db0849b0344064871903ee07f41368da68433017405b81cb1b5a02d46cf8da5038a368406e821900f60ab436c86cd066206ac06887210e321ecc3d5883710d61ddc3e4824d26a20eb416d92eb0d5e1a5c3548db8849b02dc05a8d9f1b4a072c6d682ad03561ecc41b87af10ba1f943b6824d1b4e0c4e1a5836e849b02d46cf807b038a368406e80d101921c64134933b04de09346b5421980f60ab40d580d101921c6c38c925b0f661eac3d7883710d621743bb87c90fca02fc1b6834b1b4e09b4134803504de117416a8db31b52121c9ac40b78db21b3405b821906260e2c1b0831506620ee46fe8315055a0344064805d0e322e8c1a583bb044207dc0fc826d1bf10eee0d583baa55b122c6f44dffa6aa02fa6fec2ad016a06ac06880c925d20eee3d7885d0fca0dc21dcc2371bb608dc11d83151bfa37fc1cf8ba68717086411f80b50716372405b8de50432034418d934106264d7c72883b9077639ac38c928781a234e635686d50d9a18421ddc0b51b9201ec97781ab01a2017438d8719055e123469c9351250e088c3d988370eee202c05f83bb01ae39946c08545267630b4947c64f1c594a1e3028e629a730abc02e80df017e1dbc3b9886b10ba1f243d782db04461a4c94343b9816a372403d92ef03560344064805d0e320e7c9a880df05420ee4735848d239a09bc134885b9c5a09c470043b98542034438c86ad0d5217e4357822323260b6a1c5c0d1016e0c6c9a08313043202d438c927f1b764a3c9b2838b05420a9c1578de11bbe37d48eb82e50d510e2e05a8dbb00f606ac06880c900ba1c646f183931bc2037c1c58df50d5a1aa42fc86af05b61f3442e87af044649649b1438b9bc21234958921d1bbd0c4e05b80b501a24ab418d83131b9249fc6dd431b838a072c6f24313843208fc06880b7255a4d041c082190e324d949af831305420abc9c7935086274d7c18d831325de03ec02e83b904461ecc41b880b07763994242854507150eee064871b0e32117473183b109e2122420e43b981a21c642fc86ad0bfa39aa1c5cd3900f606ac02e87110eee1d343cb80bf02c6037c0bb835d27020e2c00b87ef07720eec439885b0d954d7e97781ab00ba4dfc9af8220a6ff034438c82a1055e4e3c7215365843202dc068871924fe0ddc186936505420abc9bf8de0a6cb01740d5936526bf1ecc41b878b26454d06734927f1be54ab610c86d90d9a0d8418a8331047e2ae2947c2371bb5493642e8787264549166eb81c51b75086605b80b501a2032438d86d90d9a1c6436b8dbf1bba49fc0e283311c2e389410c8e030a8a388422e8e1b09fe00d4278826d1c1a0d2c5ff4e038e364d7c1b18c04843302dc6ee81c51c4a4b2c068927f1c2e02d46df807b0356032402e871b0e32086471386a90d5e380c706826d04d200d4137845d1c4215148e882e51c1e037c1519236a3a31c6c6174e03816e3774068927f1c2e02d46df834b17d2034405b8ddd24fe385c15487190432389c35486af038a38949658e031c1e0e7c70a4e03816a36fc03d81ab00ba037c94f9236843302dc6ee80d124fe)))) (q (q (ReplayFast.packedGroup 6 0x4ab40d5805d055202fc3b9885d0f0e1dbc435875901a2033497d8dcb267b0104212806ca5f74c8c971c30d04554ab694180b7266202d40d5805d0916122416c8dd91c7a478474491df1cd607146c4834b1bea36e40bd9366a5074d0411252638e324b4a925c45d1c6d48ae18d8e69038637ca8e1d2211cb90ee69108daa844b02dc05a81ab01a2017438c82251b8a0ee472181cb001236a472686ad01f617e4723842b091213c4096918f08350ee605b9331044a38a405a8dc501a20324392871b0e320d2c1dc844d1c9e1aa4723842b0912120c7268e49038a11648ef8de1092606946bd8a3d82f628f21dcc2250772391a61fc64f18290ee605a80b72662489c1128e29055206ac02e80bf0eea213c3f380b5044a371405b93311c520d2c0d580d1019a032402e87230772378461f8e4d1b524d9c0bb817902f636546bd8295238930fe9988e2905520d2c38d8719180a0dcc2a2830d1c921174259c03504550ee636686d7038a36a427f93771c99089605a80b72662489c0d580d10e3208941dc86ad0d5217e435784b30546470c0e28c3f245648de123842b0e9d48ae05a80b72662489c15181ab00ba02fc3b8886d0f22373473e8e311b620d2c07d824702ce472c2a28273251a39e261fc723016e4cc405a80c90e361c6461f8dcd1cfa38c4242834b1cf2116494691df22f2124c13982971cda10c45a04c3f8e4602dc99880b501921c6c38c84890906491471d8e83069610ac22c91df0926361c14b8c3ea38712cc151871901a20ee43548723016e1ab42fc8225016a4cc491381ab01921c6c6dd8ddf1bd20d2c123842b0e9e120c6f7845923be124c14b8d71187f09cc5a0474f80ba498a259c3b9016e034438c86ad0bf2089405a9331244e06ac02e831b0966377c6f48df3053e10ac2448da1017e13c499e44b3844a0c6c1dc80b701a21c6435685f9016a4cc491381ab00ba070c6d691c91cc639a421584f109121d3c20d43b9844a02d405b9331244e017438d8719001247241dc84b3016e4cc400491c9044a30fc90f91c2a44b0d2c5f451c3816a02dc9989227001247240d5805d017e1dd442787e709660dbc3b7886b0eb2089461f91c326f600fc120806aa38702d405b9331244e06ac1a5931104a24a0c9154c3f816a02dc9989227035601746fa8e3d038a3a248e180bf0ede21ac3e48e0b048209c416a44b3816e4cc400491c9044a02d491381ab0192017438d8719187e12cc6ec8df5268607146dc8e8901f6470c05f87710ee621b442e8791100e059c2a28e8508ba39fc1d883bf09e210542128e748967017405a80b7044a002499891c9187e0e0c91381ab01921c6c38c9225246e191c327864d243e02fc3b9885d100e12cc9228dd308ba367c6e683b1077e13c497d8414a3b3032402e871b0e323a0c22e8e7d07620efc8ec521fa55a123490f44b386961c6c6028225016a02dc99892270356017436687110dae02fc3b887730eea21b442e884f0f22201c3f38373061a492c9a281c525c603ec0b0856725ae12cc6cd5345a6621c8c6ed829504e22d32971c0b726e236ca96bc319062245ba925c0c90e361b5439187190dca34ec606845908ba490e1f185f4a46f489c0d586cd0dae377c6e19243038a02fc6d38e3b0ee603ec42e87871c6213c427f813306c62ffa912d22703564c14976830d244a377c92181c51b4e38ec07d929909e238c2912c34b0b99487e24581c51cf930fe99892270e361c641dcc31b1b9239ac7168e691b5a03ec1dc8a34967f09d48b74a3583564ba405f877310ba201c912830d1cc613c494c4751816e4cc471680b5244e032402e871b0e3200fc0fd801704b20ec41b8c64f25e1089605b80d10e3208943548009146a0dc41c386b31cd50dc611280b70e32034435480090e42073c1d68a35167e4cc48e480b50e461d441b88dd91c7a0a545184371816a02dc99892270356034406680c900ba1c6c38c8c3f239a09041b8822b26f64bac01a864f26890dc605a80b72662489c0d5805d187e02fc3ba884f0fce0c341b84751816a02dc9989227035601747358c3f0ea2473261fc7190d2a30fa59fc2cd059e2b7251ac721039e02dc38c80d1044a1aa400483ad146a310c9988719070e0b2c9258e2c946b02dc998871901a20894354800923921c840e783ad016a1c943918c43070e2cfc6e4808902f6069414b8a34967f0e1c7358b3f090e122c9714b3f870e02d405b9331244e06ac02e91cb0ea3090470042d98ea239fc2418e84844b089405a80b72662489c0d5805d05b209bc59f829f04e648dc0e582471b0e487c8ef87591d0621ac9c592cd8ede02fa91bc24705b22cfc139826f243e0b6459f8273053e02dc35781cf016a4cc491381ab00ba1d643ae886b10ba1dbc3e680bf26f24dcc2418d81245f477c732521f818a032402e807326ea01ac2158e6d00724b5c6c14b3f816e0894357933100d238ec0e58247239238b46d39373272a4b3216cc723016e089435780b52662489c0d5805d243e0a5c8ef82d91c7638c471b81cb048e120c8e491ca85b31c8c05b9331243e0a5c8ef82250d5e02d491381ab00ba0a7c91781cb167e0b641c38dcd1ba6120c91b522f816e02d49989227035601741238e7d1d06120c8e542d9853e1c8439180b72662487c14b91df0e321abc0e780b5244e06ac02e871b075a) (ReplayFast.packedGroup 6 0x2fd290dd37717f7477c6c34bf5a6de3a0a1dcc0b72662083c06b8225038a110c0e1875106961a5c07d838b015e02d491383b70a8a3a2432783b91c111d467348d810a8a48ba34bca3523be35aa221ce3b1af21514221438b8dae08940e286cd09fe070c10780df016e4cc4068871b0e321aa434b838b0d764ccc72684f117f50e2e10780df0e3203443548225038a035c35d8d7b1c9a477c1c544b38d7638a2112c20f01be037405b8de1044a48846f14225841e037406b8d7123be37bc05b93311bbe08946fa864f0e361c646f284b306960ed46008de7088211e45fa44b3841e037406b8d7123be37bc05b93311bbe08946fa864f015e02d49138de50696368407d93290773017401f81fb25f2097a112c20f01ba034438c93530d51083e05a820f1b9a083c11280b5016e4cc491381ab00ba12cc3a881c3038a486c1dc80bf0ee221b43c88db11c62398c07d834b02cd38167028de8a55b001c03652838e36498e1a58c04a43f1de405f44b3841e089405a80b72662489c0d580d1019a032402e875103860714731921b077202fc3ba884f0fce12ca8e2c34b0e3230fa51acdb70a8a36ca259d3311c620d2c38d87191cfa151473c837308ba0c3425947518ea228d40e5820f016a02dc9989227035601746f48db1238a03ec9ae521ba70e47669988e30a38b36c47188e6301f64caa51aca352506471490f8df4a38b083c702c17b256e39fa6d7c85d0e8928d63a881cb146934d699e9358946b083c05a80b72662489c0d58de91b6238c473182a926d646ec7024751844a02dc05a81cd2442083c72943b981a2498c9b08e7c841f02d405b9331244e06ac02e9283255a083c6ec8dc31a6a0aac05f431b8c9e3992107c71b146a0ee46028a350772083c0d5805d0ea236bc0e5831b26ce36b26d7ca35255a4a0c05a80b72662489c0d5805d039a47846d780bf05564cd407d8da69b5f1d4451a8dae8ea328d4956928302b21d440e59335238928d61079283016e4cc438d86cd0e321b5c0e781c3038a48ac7168e6b268a36b427f84f11cca193c2a28cca877328d410792ad250602d405b9331244e06ac02e921b077202fc9ad871b0d9a1b5c27f81cd23b247821dcc20f044a02d405b9331244e06ac3b8886d0f22058c07d83b91b59486e51a820f255a4a0c05a80b72662489c0d5805d02be486c05f933526b7072c9acce2d055639aa99ac0b7266202d40d580c900ba1c6c38c81cd23c20aac6d38e3b09e215142c98e370f12117442783b1077e202420a84251c5d486e10781ab0e361dbc3b9886b10ba1e7c3c38daf03960c6c6d693350b2536be3b9885d0f0e1dbc435879f044a02dc05a81ab00ba07349108de31b5e075c90d93229b5f4ab405b80d1019a032438d87191b6e15146d9845d25f60efc6d75345816a02dc9989227255a06ac02e820f250639ac71682ab017e034406680c90e361c6422e92fb077e398251ac20f250602d405b9331244e017438d86cd0e321b5c0ad8157268a073c0e181c5245636b427f8e2d1cd613c41558ccb0c9e28d29a2c75103964a0c3a891e1016e4cc438d86cd0dae13fc8e291d9855633366d38e3b09e233328e2c751044a02dc91092ad016a4cc491381ab00ba02fc3b9885d0f0e36ac2c984f11cb91d460bb820f255a4a0c05a80b72662489c0d5805d1c5a39ac6f282ab02f205ec05f8d971b021dc48e2886d1c0209bc3a087b90ea134d69569283016e02d406880cd01921c6c38c936d08ba4bec1df8dca8b53117c22c45979bbe05e46c9459380ba04b2277c0c501921c6c38c8459014236142a28d86841f02d405b9331244e4ab40d5805d25064cf405f8775109e20d43b9885d0f0e1dc443688110f221dbc435879f0e361c448ec936d26e238f469a8e37076e4d146ef935b041e4d6471d8545089e164c60281630b2e192c32285a906920d1407e84ef22dd083e1db877110da20443a0876f10d61ff43ac92ad016a02dc9989227018a032402e817702f2364c6fc8055007e4d7c0508e2f08be109422483db00de05641078016a6e34a0c8ec936d016a02dc9989227255a06ac02e933d017e1dc443687b906964de412b826f26e14de694180b701a203340fb86d50d9a182c1165371a50647649b6834b016a02dc9989227255a06ac02e933d017e1dd442787e7044a031406880cd0daa1b34305823105d60c341c0836ca6df1b5c2c486cd09fe1c6c6028bff0a8a13c46d9536d816e4cc405a9369a6224d968bf8dd8a6c7193c227535f818a03249b45359816a02dc9988dc3035601749ac535b816e4cc46ef80b51b8606ac02e87251af206940bd8a751c764d666d3932326ce4d561b181d694eb1c6c2a28a74a68b06ac0e28da71c7613c49a0c5450b2d4cf61549382a3b34ab494180b5016e4cc491381ab01a20334064805d0e361c6421e845908ba11b48ef845f23b238f471782b125f602fa8ecc035255a02d405b9331244e06ac06880cd00ba0aa405f91d925f6372c1a585890d9a1b5c27f93771b5d4bee3b9885d100e0ec401a805d084a4db420b51d9816a02dc9989227255a06ac02e82a9017e1dcc42e880701a2033497d81c526da476297dc0b5016e4cc491392ad0356017415480bf0ede21ac3ac92fb267a379a97dc2a9255a02d405b9331244e017497d8daf1ad6367c020926ca5f702d405b9331244e)) (q (ReplayFast.packedGroup 6 0x1dbc43587651ae6025229fc4b3010e1c6c38c864708ba00d414e864d056609ac29f8d2fa3be4ba229fc26f02ba1b3438c871b09661b5430a808708ba0efc22c853f0a864d840dc807b00ba1b5c05f876f10d61d6473a91df1a5e30546088693182e125c603858b1b3534be03d805d017e1dbc43587650e32021c38d845908be1c440ad8349068a025c9578d771a5e35ec302823b03fd39d602e8e271cfe393c73a823b00821094037464d82ba38f432680d70885191e259808702ba4d840dc807b00ba1c6c38c932b0c8e019c9988e31267a02fc8bc8e2f25f61172995c087016a1c6406a80d7088609b401380d28c8f05741b092b30e321c6c259808726c206e403d805d017e1dbc43587650c8e1934917c26d006a117269dc03b012919360ae936100f606e41b092b300ba02fc3b7886b0eca1b3438c871b09661b5430a80871c6238343028c1102b6110c01d85a90125191e043807b0e361c6471e826904da09bc01a845b1c16117c238803f012a3622259c54502ba4d840dc807b096648bc71b86471cca0b0415b92212655191e2a2922f1c6e12cc14e815d1d0a34ec29f854326c206e403d805d0e221c641a58c150c8e19349a282b51c92037c05f8775109e1f9c1b9836f07064b5c51a53458a8a48bc71b834b1c424d141b086d90d9a0cc45d1522f89660a74065815d0a8a4d840dc807b00ba0af497e82b31cca388472480df017e1dd442787e7245e0dcc9a2c315146948be0ae936100f606e4259829d00ba15141598e4901be032c97e8e2104763a1415e8e651a7614fc2a1871106920d142fe81ff817e1ddc41b88510ee621743d78dfd044e1a7c0ff83170d6245ba259c15d0a8a3a149b081b900f602d402e84b31c6e0aac6658e6506fe0c3491080bf0ee621743c3922ea443037406f92211bdd332e71b834b128e251406980f3199512ce0ae85451d0a4d840dc807b0966037c06b8e4926763612995ce211c92487611d921c8967017438c808525fa09b471081f7055e381c11b927d1bf9057603d80b500ba1c6c38c815d09664cac04383b908ba39f471d83bf1ce6010421291df1b0e035c1c5829d05720b0c7268e2504e607f411d825700de4cd694e87ba8717021c38d871908ba00a41c586a8a65712cc03d805d1d064cac14e82b905860b1415f8e4d1c4a39a471d80df03fa08ec0db8e7d090617fc6fe532b89663a0c03d80b50e321aa435d8e4d02be38ec919829f0e321ab42fc8e7d2653037c2419236a32708ec16d9193239d4ade1c98e5ca45f4c8c51a44b380f606e4259829d05720b0c162922f1cc6390c9258e16a45f12cc15f82c305720a7406585450372057403d871b0e324adc22c91df08da11741d880b725d248bc2498bf1085610c4736522f80ba1c6435285f925f2386c723823b245d4be602e84890e8e3862974c0df01ae35ea70cc05d100e1ebc20b84251c3239140fe823b044502de0dc807b00ba110c7148e311c1a38bc06b803b091208ec05b52b785860ae414e8e491c4239e4925c0df091217fc91b522f83fa1c6435285f904461ebc42e8c170f761f9412b82cf06dd02de21280b7017d488e212874e8fa308ec6fe44b38a8a06e403d80b500ba1c6425986a90d5e1aec0af91d91cca38dc724837b01be0a7c123838105b61f4441b8777017e122473c51d98e361c648ec5221a40a3922259c54502ba02d438d87190d521ab435d85f902be12cc66691d9810e1174014838a999b02d438c86a90d76057c7248ccb048e333446080d2999b39243918ccc896706e403d8e31088612cc24480d7054648da0afc719010a09b4013815e999b02046c2829704e623ba665ce491c6e0d84390872301e203a46f783ad1b0a0a5c34bc27314610e2e38d8719010e333422c415f8e461c6404282690d2e034a0aec15b02be05741c580cf058a332c734438b9b6e02d41c58e6906fe0dec1868381261e37cc8f98e5c87171c641a58ccb1c76009c011826c82bb056c0ae807b00ba0e2c8ec829d05720b1415f87511c5a4ba472180d7007609cc9358090a3b302d438d87190d524764043845908ba126c90dc02901a5476638c86ad0bf21aa435d838b0a8a057c0ad815d00f602d451a8e651c920dfc1bd80df061a0e049878def24fe4cc471b8e79053e122491b438b8a8a1c6c38c834b0716009c0118029019e09b49254ccb816a1c8c38c834b199638ea666c49b01a50e2e05a87230e320d2c1c58e311997021415f82690d52034c35d869781d20a6a1dcc0850e320afc13680350e3611721c5c34b0a8a056c0ae807b016a017438d871909120e2c078820f1c6e110c043845901ae00ec069845f01260a74935438b8912151403d805d0e361c641078e371bbe110c043845901ba00ec22f926d053a0a8c911420f8daa1b3438c808525fa0afc3e740b78ee64a7403740b58e32034405a820f01be035c05b8dc51ada477c969936c816f0ee438d80b718090896272812c816f08940e1838b016e0d2c73140b7816e0e2c8ec43b98716083c06b928d1cf20e2c11281c50a8a39f21c5c225038a070c10780d7016e4cc438d838b07721a5c931831a97eb3a242788db886371b5c36684ff0e361c647348dad1cd6360427891df0636332a34bc6d70d9a13fc38d8ccc87731b5c11281c50d9a13fc0e1820f01ae02dc99884430d2e1d441a5921b0772) (q (ReplayFast.packedGroup 6 0x2dc05a921aa44703cc697521b8e3647662d085a50d9a1b5c95d51c3856e193273ac71b0e324772739d1c101a539c611d8b2a973f193c5cf4d2f80ce4c625f7c6d50d9a1c646974b4185860e2a51ec0870e361c6422e83bf005202d42d08459069609241b087210e4638648ef917b0b6e125c2488297075a28f47358bef16820b3c5ed4e6b885210947384a3d8e4a054c0d28e451af637842128a3c9c5f0e1c5f14e1985721dda704c71b016a16842d3834b036e017424182d91a7a45ec6668def05720b0c7248e2104760e1c0398d9ba54207720aec1b700f6057269ec4290b6e3a02697c2b90f9d2926043871b0e3211741df80b50b4211641b081530e4a1c847188e2f0916109471e91df071645ec2488d79034a0ae46ef83ad02f638a41c38a48982f00140354bfb856609b4013877781e6034a3a8c4e50b49180e3b7886b0eb238f404292fd1c4e36447054601847614fe18a91ea89670a041078e308503120c140449585460ab470743498e36169427281b700f60c3c706815d1b4d0c3e15f815e8503083c71b42198e320ae4969415d81f6056618a9298816f057405b81591cfa086424a82811cd248cc74483490556122c03d805d03fa0c3c30284b31bf90a0624a807b036e0a0224ac0d717f50a0674482ab0e321c6c73e848b010e017405f876f10d61d941408e4d23be09346c34281892a3a2473e848b0556017405f876f10d61d643b9885d100e14fc7448e7d091601747128605255a105a10cc15d016e3a240ac8e7d0916021c03d8e3b25fa389415786050c020a0473481b70431180605b8e3b02b2037c99582b31c99086604392fd1c4a125473e82190e9e12ce11d8e4c892b1c6c73e842522f239ca10cc0b5056619320acc15d016e3a24741815901ba037c06b8df31c9a361c9028e69062e0862220c5fb181d0e0e3028c0e862f0acc99d415982ba02dc7448e83090e056473482811c76193c18b83499c4a470c0044317816e1c641878e4d04762cc2187c0b5056e4adc1bd428180f602d402e8719010a4bf415e91d71c4a09b41bf837b04de0abc0fb830d0702382411b82210f661eac41b886b0eee1f2405f82d5035a39349028df282b3057405b8e8902b24cc410cd1c51c7507fe12f801102c105660ae80b71d12121c03d81b700ba0ac405f877110da1ee471281591c76193c1a581fd04bd056605b8e2502ba3a24243807b036e017415880bf0eea213c3f385410a8e34f438881591c9a08ec10c86b103fe0dcc1b785cd062e0c3c1c1864b22dd07fe358807b036e0ac41a4834503fe180c300916e8433021415880bf0ee621743d7876f10d61f2469e87110e320b6c8e5838304de09ac0fb8dfd044238243018601061e0a048b74159810a1dc443687410ede21ac3b280b700f6017438c82b3267609a41368d8704de07dc01d8d3b012211040ac8016816f057405a84b3016e086424a8c1701ae1d44160864d0011305e05b815d0966086424a86470556021c9b081b900f6017438d8719017e1dbc4358765182e0024721824d0ea1305e25982190a7f02d415a864c892b06e403d834b092a0ad469780870e361c6424a845d077e0ec401a82b5055209249b0805d0e4602fc29f87730eea1ddc42e884f106e201c3f3885106e60dbc8ef8297169a366c34f8c17059e391a6cdc30d00ce17e41174c1780ba1a7c20b82cf084a391224ac067010e02d424a85a981aa034a24ac2a900ce092438c871b010e4d8405a805d0e4602fc3ba884f0fce366c1b791df22f2476414b845901a6305c5a68495059e39145f884251c8d14fe9b082a900ba02fc3b7886b0eca393c043871b0e32496c126c2730b5234ea10cc0b709660574126853f0432035c3a882b71a5d08660ae84b3016e093429f8647010e1c6c38c845d077e0ec414e9361037201ec02e80bf0ee621744038219056e39d497c86050fd908660ae864700ba398c70b82191cc114fe14e86cd0daa18549b081b900f601741a5853f017e035c946925b1822181493c453f853a1b3436a861503721dd442787e70a7e0dcc6088acb043a1d1e2fd8e1a8a7f1dd442787e70d9a1b5430a853f1c4d093625980b5049a1934697424d816e05743a3864705561c6438d84b3010e4d840dc807b016a017405f876f0ee621ac42e87651cd639d48ef917908b2117422f80290762034c70c80f10c0a09346ee47ed8fda385273ace631c3648747234e6b8966366e05a864d810e1c6c38c864c8e8f0574366871909661b5430a80b7037201ec05a834b0e8e304460a869323b2305a3a3c74701ae496a3a3ce2705521b3436a861526c2017405f8775109e1f9c29f464d81e6486c22e453f98220dcc10e8aca816f057405a86cd0dae14fc05b93311c6238b4160837f06f600241868381240a369c27f8ddf01f613c4987815b17fd02de0ae853f0c8e12cc0439361037201ec38d8719016e193414e82bd056611747318e171c860efc30280df0476488c730464d816e12cc38d8719010e48ba323d1e11cd502de29f84b302ba4d840dc807b00ba38f47068e2d055e02dc99587470c8d02de0ae8e3d1c1a0abc29f8e2d0966021c38d8719056e11741df80b68c8f1e1c05a837f061a23dc6d3453f8966021c0ae9361037201ec02e871b0e32191c14e845908ba117c1df853f26620ad47178e290082037c22180bf0112) (ReplayFast.packedGroup 6 0x1c6c38c82e71b02191c70b91df1cca1166327823f16150e2e70b86470e361b5436687190c2a398c3028cec85cf394c140c0b7041e037c38d82e725d238a404092fd0502383a173c0b5016e0b9c187c067056a4d7a173c20f01ae35dc05b871b050308fc586424d841e037c06a80b7016a1c6c10c824d25d2390c040834b126a034c1618e0f047e2b0a107c0b705ce083c140830f23c20024226929f252d0c3e140820f05ce02dc05a80690e361c8438c8691058a0dec1bf86a907020c34357830f07162fcc0338323075e03c48bd80d308b248e44684bf386c202f49568459147a4b2c7124a3d80ba464a22cce49090a3932187c2c50d220d8405a830f071638dc24292ad1c750a0605b871b0502498c107845926c2191c734848b1c091166140820f016a116403382c3071628f473184831cc928f638c86a9016a0e2c05b871b069633346008937087e034c24d8bf288b3116473182e7016e1c6c36c86cd0e4228f48bd83ad14ab0cc45694a3d947a1c6c05b828106963014712823b158528f61078c05259608ec140834b016e1c6c5614459980a0a0410780b702a602d4392871b0e32120c2448a3d1cd239942d0927922f6021c8ef917908b216dc24881a51b0239ac0bd8a54947b083c244848305ce02dc1a58e03147a3822701c2490e361c8c74191df052e361c1398b4295a7380c8e84281841e0b9c05b828126c211343f6848b1c0a39f2524c38723a11fb638d87210c8e38f4744808525fa45ec71383ad1bea08ec1c38ad2889b11347274281841e0b9c05a830f1c5a38c42448281149238ea126c30f1c51083e17380b71c7e083c12680090fda1c6c586424d841e38fc17380b7016a01a438d8721058a0dec1bf824d00ce0c8c1d7923911a2491a126c719041e0b1417380b51c7e093414f91e50d521abc1bd83810d220d8403d805d255a389412381b9238d479671f824d053e02d41078d83858a0dfc186837b0702017438c823b239e1eac43587c905b623de35786a8849b02d410782c506fe0c34173805d07164dec90d8e31085623da107c0b7246e083c9418e62841f48dc6c191e500f6017471f82e7041e4cc48e480bf0ee221b4408876f10d61d9405b871b0e324bec323933f1cca021c8ef824d1b014bee72992379b0638fc173820f266202dc38d87210e4638f436086b319e9360e8f2807b00ba38fc173820f2662472405f877110da1ee43c8871905864bec6c186ad0bf248dc7314d838586019c05b807b016a1c6c38c834b126e059c008825704e60e2c35680d3199a17e407493291b054bee16193310e321ab42fc92371c61083e10782e7016e1c8439192fb26de389a97dce3f016e4a7e38d823b1619083e8f2820f253e394c731529fa3ca083c17393771c6147960db81ad24f24702107c20f05ce4e4471f80b700f6017405f877110da1e443dc91e51c2e0d2c0b38011253e095a8f2c77310ba1ebc02e823b0f9f17fc92c420f9c7e083c3e78e2d036e10ac9b84e3f85ce4bec8f28e3ea6f70af40af52fb85ce4bec723536f8d821c6c38c8cf30daa1b3467a86930c1a33ba97dc2e7180a02dc97d933126dd301617380b7016a1c6c6024b9986960c545cc47ed84761fb29bcc2691c594dde05a830e980b0c3c60252fb8d9a1b5430a871b1c1e4bec727537180f6017405f877310ba1ebc3b8886d0f221dbc43587c90eb202dc38c8e0d1c5a08ec995806f0bf2000c00286a502ce0884357836305b54dbe38d8c05a66630129b6ce4d09e236a247bce3b1c6e369c1db88f709e21e349b5c80d08294d9e38d8cf4a6c74a0c72152cfa59e0a9c70742e785ce0ad403380b7016a4d7a5f5c64701e619345f580d2a6bf1c6c079935e97d72fac732535f93c6034a9aed30d03b94cfe1db9362a6331c6c602528f89e204b28e0c1b7037239a2729c0b725050b9e17382b7016a0dec1c991c1016e1c6c38c8e5301e6193410c80d31c42478404289d90c9e3832729c2e7056e02d41bd83931ca60b9c15b80b506f60e4c8e080b70e361b543668bef23c2185430289d50eed48ee05a82b706f60e4c9028de29cf748ec05f4603854e473a173c2e7016e08643018e6297d71c6c38c8085251e2762301c6472632385a173c0b7016a180c173821917d63812736c3151785381638d80b50b4202dc0a987250e320b64043845923be45e48bd85b7092206947368e051cf610bc52a4beb8e3602d42d080b702a61c6424582d9010e116432691790b6e12441598e6b26862faa173c21926c23a2424582e68c0702dc05a871b0c0603cc60289e113c6034c1a5933e8c0706dc03d805d04324acc30180bea6b703cc9a24a7582f629d2301c0b7016a1c6c36a86cd0c2a0b9c97d80b70e36498c30153198e361b543669318a6b320149a9c86d10214d1604282b301a54cee043845885cf1c6c36a86cd0e3239fc30a8cef180a33cc4f08693069633d471882b305cd4cae02e80bf0ede21ac3ac806f000a37f2173c719010a09a417380d29aef383418b8d76a633185497dc60519dd4be66c083171c594b4e3cf81dca56f02d436c86cd056e0dec1bf92af87260cb2956c647058a02d41bd871b0e4245ec95e83aea47b02fc91e812ca51b02fc3b7877310d621743ac880700da001c20a52798e36496a3e7c6d50d9a1c6414e87cea4b745ec6f252338daa1b3438c87ce816f))))) (q (q (q (ReplayFast.packedGroup 6 0x4c4499887ed0c9e38c23f6c76f10d61d6402e8d9d007a091c035444d8c9a093405a871b256624d48fd844d037606c4107929b1b411136126864d0fa24acc49a8743089a394c723444d8c9a4acc1268935016e4c44600824917e611342428487088e1fb25f9d2df00fe1c6c04180b502ea03d43a1805d017e1dbc3b9886b10ba1d643c38ccd17e6362c9be92c900d5362e03f805d017e1dcc42e87af0ede21ac3e4826f016e4c4411d82d70d2637f411381f91a7b0c546d14bf380ba36a45f98e0e98031c6c04180b502ea03d4735917e926b02dc6ec8dc51ba636fc03f8487126a06ec6cf493581be017405f876f10d61d6406f80b71b2236f23e8c64d049a02dc98887d1266238143a18c051c0a1c6c04180b502ea03fc99e82d900ba24d46008e371b3201f401e80bf0ede21ac3ac806d1a7a1682600c71b010602d40ba80f5267a02dc988805d00fe270c05f877310ba1e1c112c2250b492fae1c381d6926b381438d8083016a05d407a82d9016e4c4402e893500fe02fc3b9885d0f0e270c5f5864f17ea04b25f5c05d251e38ea4e1cc011b7124d602e8e371b663a0c03e84f12479200e7248e290c9e393a3e8ce090e3602d436686d710061934959824d1ce2020c3a1871b016a05d407a82d900ba270c05f877310ba1e1c6ca864d049a4acc73889c30e36020c05a817501ea1b6436683310e860b643e8893525be09bc5f549c38dae1b3427f86d50c2a01fc7428db31d0649f427889c297d708ec36686d50c2a017471f91cd0c0a30441b18e7a926b39249a88da926da01fc94c47d19ce21d0c16c805d1b1624d45f58e4900fa07f493e87d09ce31b3436a8615016e37646df8605016e39c46e2464d816e02d438d864d2392019c1618dcd010647ec0ba80d301fe471a8e4c71b239206ec0d8820f22f636828e4c24d2392020c05a91fb0e861c6c0ba802501fe479415f80f5092a01748fa85a509ca47cc7068da51c4201f40968789109e1dd405f86d90d9a0cc412680b726221c6c390844715a645ec1d651f5849a472404180b523f61d0c38d8175004a03fc8f282bf092a01748f98e0f1c1a4df4712807d259602fc3b7824723e947ce126864d23921d0c24a8601049a391a8f2c0b523a3471c06946018c0236c28e3c725238d472624a80b71b8a36fc06f823b1b3e464e0dd853e8c9b02d4392871b0c9a020c8fd8175004a03fc8c982c301a6471e07880e90351464e3268e09049a1d0c24a9233057e362c7248e539c4218046d94e09816a1c6c36686d7037606c41078da10b4a16842dc84fa8e8702d406e80df0e864ba26c5c3b7090601fc24a871b010602d40ba80f500ba02fc3b787710ee621ac436885d0eb21d043c387af19be362c6cacda5252604b26c5c71b010602d40ba80ff01ea01740fe8017007a36546c5823b062a473a66fc71b010602d40ba80ff1c52364c9408e0c9007169470485a08c9b093405b871b0e3237146e982a300fe193416186ad0bf24ca40d8820f22f636ea326c3b70906093405b8dc501be02d438d8dbf047619342d088030b6e3752401c71b016a1694272805d08521054401886b0eb201ca326c0b71b7e01fc151820f2496375a1b8d391239238a2126c0b7262202d438d8719043219346e48647010605d401983710c9a09341598e2c8c9b086405a8cdf26620ad4173864c99bf02dc05a871b0e32337c72980871ce711746e6803302e9394e66f8219256602dc98880b500ba1c6c36c86cd1ca6020c0ba82e7066203d41598e730b4a13948bf91930c9e38846d981fd062a04bc3c4884f0f6217f411451939c6e369c0dd8e6aa2ff01746dc8e3d1c4e06ec18a8ccd0f12213c3d8823f239d39ce159871b010602d40ba80f5016e4c4402e820f17d639ac7188e211b6607f418a8ba3025609443c48b3d109e0b7c3d88bd70d2608a2735c71b010602d40ba80f5016e4c4402e807f090e193c7068da7062a04ac3c4884f0eea02fc06e80d71bbe48546bc4beb841e1c6c04180b502ea03d402e8e3d1d12333403e93610f12213c3ba8beb017d394e05b8dcc99bf1c6c05a91d919bd382629284fa99bf1b3410c86d50c2a4acc05b80b500ba1c6c38c820f19be021c22e803307620efc8db8dcb1bb249d4212848b082e282c403885d0ee602fc06b91df1ad9337e36682190daa185495980b7262202d436c86d705b23824173833109fe0acc49a807d1c7e193c93e8e8319be36ca71fc71b010602d40ba80f5041e36e45fa8e27062a4a645f5c0dd01ae2faa704c6cd0daa185405b80b51bb236fc70280f30c0a02141598a0901a50b9e392871b05cd381605b93689c0701f494c4d899b4e4c3c6ef464d816e4c4405a8dd90c9a45fa66fc4f119bd24d636686d50c2a2b0c49a4ced862a1d2a666c05d1b722fcc7134c05837636e46d98c018c9e369a5f9c3150255116622c8db297d737d490a8d88958738f43028e0c926b38346d38459862a2f42173c08323f605d401280ff01a6039c07781a8850348243ac424d816e02d438d87191b9238b4041925102e9083e0dd81bf1b6d02de05a871b0e3202dc10780d501ba037c126828125d2378404091df24420b9c8f080091c1e4dec22c8e2885cf0b148f98e728503093410780dd2475093610780df016e0a049b180b7049a0b9c05a8935056a019c5f54935850202dc10780d7049a) (ReplayFast.packedGroup 6 0x1c945bb8d611a8e4a0c6a68317034a29d469f42e780f602e40d5925d17de0b6495982e71cca385c3238e6325de0edc3028dad01f60e2c32792f91c02011400b874110da1dc440280bf24a60364915438b8d9a385c5f786471cc618140048d530daa185439287190716303c2a2815b1cd22a1472881c5070704ec0d142e78d9a2fbc36a86150db20b9c7108e8524fa1162173c0b917de4acc36686d50c2a0b6492e807b0356034406487250db21c641988743038a21941738249062e09a413681a504de07dc1c184411c3636946ee8d771bee0edc07d817b008a036400b86950121110618a8db11b42368c6b5860501b208e46fe438387061d1c2fe83838e362e745e0815b14710b9e36686d50c2a1c6417383831c3638341a5864f0881219636686d50c2a1c9438d8e271b7239fc18a85ff173a2f049a1815b062e069451c47438db21b3419880b917de07343a183b903c22b4a22cc33108b10e0e18a83830696369a173c71905ce1fb61a58b9e8fa317f4692478181d6034a3a1c6cd0daa185438d87431c4e386c71285450bf62f023a1c6d70d9a13fc38d874317822edc2fe8bf51cfd1d0e2a28e890bfa2f4205cc0b90e3202145fd46959b5e1da222ed26b01290ee62a28a35062a389205cc3b9043207ac36680090dae02e46a98e650c8e193c1c585451cd239440a3844d89f64c2205cc6cd04321b5430a83b903d61b64198834b017238846d98e8524fa0c545ce40b9877208640f5921b01710e0e38c83151b6236e44e183828773086436c86cd066238b47068da7062a0b9e36a86cd1c6218545618bd085930d2c4a3424d8db21b3419880090e36352c6a18d5316ee2e6205cc34b0e3230fc05c8e8883d74d9498240b98696151498c40b79cb202d62a28e5c8013093400480b505820dfc1918865049a1fb4004c0b50e361c640f5808708ba07ac043824d016e1c6c38c80091b860af49174009889a02dc6e28dbf047607ac12693110daa1b3400491e10c2a49d48df8a9923be482a004c009015a02e412680b51b0507ae12680b50e361c640f5808302ea00c492781eb016a113412680b726220b9c8f088030772485490582c90d2a193c1398d848d2b1c6c04180b502ea03d48fd8177049a47bc2268009015a364c66f803d266d180642787808773002405b93112586193c96242e7849a02d422683610d220b141bd837f24fe0e0418692ad0e36020c05a817501ea47ec0bb800905ce4c3c0de8df285cf36840d98db683d7113400480ad0172093405b80b500ba1c646df8dc5047607ac04291d7057a09b4137837b06fe07dc90941eb816e002405680b9049a02d438c8e051b860b141bd837f07020c3447b8a3c8013093405a81eb0c020ee41738b4100110b9e0f5860107720b9c05a81eb049a18043e883b88c03093405a869523861d0a1dcc1eb010e02d438d871908ba07ac226824d016e017436a86cd1b7e37346e2823b05420ee48f08615091618149ab88d9256107ae1268601016a0b041bf832306f6019c3908935010647ec17383af03d6034a173c0b5049a0b041734935849a18043f6c0b50fa30b041bf8323016e371a300c24d0db21b3430086950e861a6e98e92af269d1a5606f80dd049a02dc9818dba8c03093405a871b0db21b3438c8601053a0dec1bf8381061a1a5404191fb02ea49fc1968177006203d41c9826d259e362234ac24d016a0a741bd80b71b7e0a849738dc48c03093405a871b0e32180404181750062493c3e8844d049a02dc988805d00d21fb48f088030916121c94b869b0d2a38c411d8acb04a246523f6c71b0c02020c05a8175004a47ec12691ef058a47423e8c601049a1f4415e87ed00fa01fc71b47ed816e4c44226824d0c021f4415e82c51006478402e80bf0ede21ac3ac8cdf0c9e487471047d18e36020c05a817501ea00c48fd8177049a017438c837b06fe49fc1368381061a362403e80bf0ede1dcc435885d0f3e1e1c0eb812b1b411806226824d06c202dc6e28dd31b7e18042428487255a375a300c23b016e374c03f824d016a017405f92b10ee638146e1885d058a1ebc93b837e889b4adc126c0b7016a1c6c38c844d1b92020c0ba803325e202dc2268dad1b921c6c04180b502ea03d40128031049a1d0c988807f0c02385c9988e2d06e2193c32382c30f9e19340de81af24b639a2326c05d0c9a02fa3e7c4831cc5193602e877310ba1e1c971812a8c0311346d68601037a06bc93c8e688c0309342268e43016e36b46e4871b010602d40ba80ff1b2e1d0c940875910d61e0c3b782a100fe03d402e80bf025a121427285a51cd1113612680b5089a180499883711682382438c871b010e02dc05a8e730e321c6c04380b508ba02dc05a805d0e3637146cf92271bb2037c24580bf0ee621744038e7507620efc6e58425082a139427885a51bad1806704824d092a19347238e1b01be1802326c24d089a1c6438d8087016a193422ec17500661172326c495077202dc02e8dd91b8a36fc93a848b01be08ec73a83bf1b961094995873f001a088a1dcc0b7016a01741dc8e7500660efc8db8dcb1b8a37346df8dc30082109406f823b00de1d6443587ab0f9d113605b93110c9a11349988c050fa239e4326844d2662381438d8083016a05d407f824d0e8602dc9888803267a1f4402e807f0fda0b6405f47ed816e)) (q (ReplayFast.packedGroup 6 0x19c36a86cd0e420ee41d54441856a019c36a86cd07730ce4305823083a34afc12f415f83a2057c135cdc7001205046a241d182be36fc0308dd300fe02e46e484951b8a4c143908719075a36ec0d8838701c20ee40f58dd9010a121c05f876f10d61f240e891cd26e609bc349826b03ee37f21dccdc91b7e4c141dc844714910ee607081b100fe110435781d10771110607081b100c202fc3b7886b0f9208f49b943b980c21c6435486a5057e17e49ab41d1846a36f20afc1d10e86057a126c0090282354a0afc1d1017239940af86471c86385c36a86cd0e421c8c360860d0d661f420afce431bca038470b82a100c200246a9871902be03b41268e0103f20ee435784410192034435685f904461eac43587c905ae09bc1389378888303840d680091aa61c6c2d085a50b4e13946d680fb025a1e0c435879f0f92076416b817702f609bc9348d80877306b4030871b0e321aa435280d10bf2169411184e51b5a1ecc07d88370f1604b21a2c4fb0b39093611a8e0082bf37940d68721075a01ec73484850a8a093415f81cd02bd093672180e100c20a8405f877310ba1ebc716824d068a08f442d43458542018438c86af05a61a942fc9258849b38b438d87230e322f7c6168251052a2d420e8c71b03a245ec12642e78e320d2c34a424d83a20b9c004824c85cf0d140e8800907720b9c6b04385801235345bb9282868b1c8405c83a903a20504199844084d31a4c67741d181721b643668721075a07447108e491bde0e1c1988a3d1b65074647b80d101921c8405c83ad03a21b6436687190c2a162419887e704d21a5c1a28ddd1bc236846ed8315046a2ae21a2c26f0db21b341988ad30a82151c24a81b700f61c441c2838701c24bac22387ed0c96191449a8d331b4a2e9c96b834517d124d603091cd046a34f45d347ed9c4e382c030823523990e1636c86cd06622b4c2a38e0f1a6e4d445d3838525da45cc5d18ad302b628ec04e8bb08fcf1b6436683310e420eb424a8719126a1f9c6ee8ddf1bea368418a87ec8fcf2b4c0db807b070e038497584471386017c05f8775109e1f9c51c864f1c1a28f618a8ba6947306dc7138e3d062a388a49ac71910064ccc9a546158e4202e41d68615126924b638d871917be2f8c2a2864f1d1123de39080b9075a074424a81b700f61c6c47b8e211c923a146f78061070e03844968e83147202242d088d90f4a213c3ba92b9017d28e66f787251b0a06941a4492d9bde06dc03d871b26c202fc6178be90ede056c435879f03ad23de05c871b11ee476430a48d98b4e077230ac72101720eb40e888d90c2a0ee471248d98e420eb436c86cd11b237ca30ac721075a24b439083ad07720e1c36a86cd0c2a39f43028c3a925b3a242a28a4891ef1c841d6871b077247647264697810a1c8c38c829b04d10ee636c86cd11b10d260bd8a508653002438c8d631a9a351c327834b1c5d09361268d5c83a31c640e882bf1a71074638c928703a1076e39182970012353434b8d4e83a302e400481d11aba076c126c1411cb1076e71b834b1c921c841d68def070e2fa20e8c0b903a2076c12683290e3645ec2a282e78282397212bc72102820ea2126c71b22f609320edc71b22f638ec2a282e7001205046a641d1817212540db807b0e361c8438c83ad03a238347078ddd06960e1c070892d17c62f7c2238545017e38943b785a110d6169c96941d18e4202e41d684950e3601841dc85a10b4a169c2db84e504ae03a40ed834b03a20d240278a39148e37c447b8a4d147a0b445654a3d8e322f8c2228bdd08f2124451e8de6949b05746d04a4780ca1c641c38be3088a2f7424880748693002438d87191a8e4a241c38be317be111c0ae8d4283a302e403083b9092a1c841d6871b0b4a16842d3825703b60d2c27285b71bc2392c51c88f70692291c0e8934d1b51291e38c8be3088a2f7423c84911c8a28f62168bda91ef1b643668719088e2f8c19892ec869305746d441db8e3616842d38721075a125438c8e291bbe0e1c0708a3903b62f8c223834883b706dc03d86d90d9a056c0ed87a5109e1dd405f844706624b9212bc4e500c206dc03d87250e461c6414b81a5147a0d2c0fe8a4711ee29346b8827301b62d1c12b8447257d29361a588f70e320e1c0708a3117c609cc223815d1ad51a5e0048d470d2e34fa523c34b1bc235ec0bd8a46947b06dc03d871b0e3238a46bc8ddf02f6036c1c381db149a292c3d2844719c5110e3ba80be8773018439080b9075a12540db807b0e322194221834b126a28f42a28df3070e03845f18447017e1dd442787e70772388a51ec721075a28e636c86cd14a924d636c86cd1c9a23662a28a548887022439083ad1c52377c2218a4890cb1c943918297034a21941a588d911ee15146f986971b0d23de38d8bdf16860e1c1398d7091b31c6c6f08d7b1c9a05ec2a28a4090cb1c6c7148d791bbe38ec0bd83870a8a292a194c14105cf1b64366872106520ea456940b980121b6436687190dae02e406480d103560b9c6e48dd31a8a36fc03f8061055a08640f58dd9062e09a413684871b7a35b4137801f008a1d1c22e80d9248a36ec2c481430662367c6ea84f9062a13a45df474780123514230917d1b951d0e0048d530282394234ac64f26951166030934c8883002438d8d4b1a862ddc736438b8012) (q (ReplayFast.packedGroup 6 0x3841c383b8879312149c543b980be01fc041871b077205cc0bb91fe8653392c1948e4c8773017c03f8067006203d4115822d061a17e40958789109e1dd440480bf01c24954726438b815602dc39083ad26620dc413583450376017c126806701061c9438d91fb02ea06a407a80e300ea107c16c838b07720eee0968789109e20248be8de71bd20ed420a43b99be2139427493091be50b6603380d305860b621c5c0ab23f605dc05b8721075a4cc41b8826b068a06ec02f807f071603841c391fe871702ac39291fb0352038c04180b726621b3436b8e4b0716200c417844d1c990e2e03382c301a50d1603f80b726620dc40559229068a120c6d8426b80fe00246a792891a86351c02f81bb070e09ac6a080f7071607246b08485017e1dbc3b9886b10ba1e7c3c381dd025604b4186858b15a50e2e0048d4300be01fc38d91fb02ee075c3d187a510ba213c3c38775025a02fc27284850b4a3582135c0091a9a353c39192d91a7e0a5c1398b5884af02ac00482571b5a354c126813b028e09aa198c4e9247909ae39286d709ba399c6cb8e170012354c36a86cd22fa3984731861109f613242ff84eb1935095e05b86d90d9a0cc439083ad04ae09aa1a2cda11b5206c40708387017e1dbc435879f03ba075c6da85ab02ee36dc0e491fa84d700246a58d4f1a86351c18a8387254a2a920b8c0f7025502de05b80670156020c38d8171038205d4018931b1d0d05c605b933100ce02ac0a986d90d9a1c84391834507560cac0b887d51d0e0a64135801f25b2039c03a8385887205321a2c0b7056a019c36a86cd066a08c410c860a865316ac2748cd484d702dc998826a85cf020c0e48776816f02ac041871b016e07040ba803105ce0c6e38c931285cf02ac05b86d90d9a0cc40e091fb032a054c3ea86d905ce0c120e6c1cd15a5057e0af8daa861f00246a842e7828209ae0048d5d041b353432782191ac502de05580b71cca00246a980830e4a1c6c38c820d062e0acc136803102e606a409d8e50841b054c36c86cd06621f54716864f0432191a0edc1db15a507ae715864f1cbd02de05586d90d9a0cc405b824d01d601940a987d501061c9438d871900ea083418b82b304da00c40b981a925e604ec56982f3092607aa106c0ab0db21b3419880b700ca03ac126807501061b5436b826b041a45f421c814d079203fc01b424d80a20932135c0b70db2095e09d8308849b020c392871b198507ae72c81db888a36ac0af8bb0839b11145d8415f862a385205bc1530faa002438d8d4b1aba351c6a18061055a01fc0d883150432358c243864f1a9a4b7c18b826f1a9234fc06c804508ba11145e140ab82be02ac05b826b1b9236ec6e283870e420eb46e293311b861c8c6de829504e2090c54940b78156057c998821903d502ae05b8e51016e093405540b78156076c0e681410db21b341958ad325a202da0e6c0ab03b6073412b41db8156057c998871b22f60e120e6c0ab0db21b3410c81cd061e05041958e5f03b60b9c72c41db82be076c055430f801235748e28d6283b70e7c07780670db21b3419581e11d0e00b469741cd82be02ac00493311a9a050471540ab82be4cc491380ab039a399471681db0c8e193c3238e430daa1b3439087230e321b043058e630d664a2a0edce431bca03840d680091aa64cc41b8871905861f3c7318063076e02fc3b9885d100e1ab42fc8417084646e473041cd8e4202ac1d6815f266207347248def1c6e0e1c91241cd82be02ac39083ad03b60734187831b0102076c1a5832901da4cc4033871b0d9a1c8c36b807508720e2c14a80a309220d121c5c34b125a1734401864f070e37d218dd33106961c6461f8723052e393c6fa8d7314610c3e39083ad26620dc471e93311c52377c1c3830f1c76038424380ed036e489c033871b0d9a1b5c7188063017e1dbc435879f0636013c46c859d09f60d2621c8074863738a46ef83870e4a06941a48d78861f1c6c1dd41cd82be02ac39083ad03b606dc9988371244e019c38c82c30d521abc0e6830f06960c6c194c7250e361c8c38c8051009e499c0298d8d090229045218445147d0c6e076871b0d9a1b5c1c5430f9c52377c2598e3101c2018c05f876f10d61f249b982431bf1073616180ed0e420eb4998806710ca02040e680d283b74cc4004871b0e3235346a78d4703b60d2c194838705862f8c5ef86a91aae11145ee849308f22f6c2118d548157057c998806700121b5436687230e320ad410c80ab1aa6399471686470c9e398c305822d0bf6007c8be8e010be239842f58d0c815708640af82b52662019c00486d50d9a1c8c0558d5d1c6e3a141a58e790c1608b42fd801f22fa381c2f88e6f0bd63022055c2190156057c15a80670e361b5436686d7061e03ac18d860b045a007c1c5c075087212741a2431b81d60ad439082f308820eaa187d3310012358c8e28d4c8157057c99892270e361c648e080ab1cca38b46f28e69090a151410c86471a6a193c4eb8e63267e20444368771017e036418d40ab82be0ad499880ab039a332a055d1c102be0ad4998922704324cf41c580eb07720bac13786150a8202ac1878e891c76193c1a582e704b60c343dd924d1b6d185624284871d111506998933d2382489c38c830f1d1238ec327834b12764afc12d430f8a8a073418743b9856a) (ReplayFast.packedGroup 6 0x1e843f1831101c20c6418a91cf05a2388a18cd01d02824012188c1b7044a40740a09005070e075c0bc813b1f9908960db8061062a4c8a100d04b201e017c0db90c906960a8c1b787bb0f72217443687870fc64c8c05b8141065241f20bec17d21c6445483091011e860804813420f81f606d406f807b0eb21d74435885d0f061e3c3db87a30b26058412c81d9068e09d45d5856122e108060da80df03fa01ec11d82a100c2080493982590f761ee442e886d0eba1dc403980bf08124512100c271216d05f610790cf21923c64825900f054601f41a5805d01be06dc07d833106320c441a4816702c214f42b3822520fa0e1c0be820121e60d143dd87b910ba21b43c387a10b264b740ee434580fa0a8c1a2420181f601f470e8e1f0a86093412f825b04022cfa112c53d00ba01f4151836f0f7621743c3837121e60714112437181be0174151824c86df01f41a2424d8f761ee442e886d0f0e1dc4126812c86930d2c03e82a30f2a213c3de834584be07ec8514331836e037c02e834b00fa0a8c99187830f121e1c435884f10ba1d6419887bd0fca096c1658e228663017403e9249106e1efc60b825e84d3163c6ff8372841f0ab410780b7062a3ff480b8ecd202a01ec0db834b03fa097c3dd87b910ba21b43ae87e304d24014194c38706dd09a606f813704d10c5e07c8fcc84d34a047e6420f855a083c77190551ffa037c11d81bb23d5083e156807b036e09a40db82ad041e43ea16cc5c30b961cb2135c40f223509a61a581fd04be1ee443687e306e5095e0e285a4841f4054791823b041d09362c780be843307ac12f420f81be47aa106c5a10b4612fc2ad41eba6161e520edc8370fd1057e39483a8825302dc5ea81290ab22f0a094c72b0cc61b6c2ae8bc2816f436418a901c816b02ac36c86cd0d3602ac9028725016a0c5c0d280b702524c1205bc0ab016e0adc38c8377016a475c17286a903d6478438d815f01560adc05b837f0396333c0ed41eb8daa1b3430640b583d64c1405582b7016e333c38d871919e602ac1bf81cb016907ae05580b7199e371c05b80ab03d6333c15b83770e3238ac32791e10d520b9438d931904a22df20f5c0ab056e0dfc0e58ccf0169076e05a8dc6816f1b3436c80b7065904a638d871919e6173438c8128839b1fac40b415f84d24d9a05bc30d0156481415b807f0e4a1c641c9837b250a072c05b815f03b60c5c8eb81a504de073409d8d8d1515076e05582b707260dec06280cd0192481439281db05e607ac02780750276068c24980a083d702ac15b839306f6031417587230531076e186815f01560adc1c9837b039600246a58b7700121c6c38c8b0b047235220afc0b701560adc1c9837b03960324902928524ba01fc1b0872502be0c5c8eb831b034a09bc00f81cd066204ec9608d8d0f061e1c435885d0eca1e4c0ed8dbb241a48aa0edc26f00fe07ac6b6874703b507ae03f80fb02c613bc22281db81b2025a0e6c0091a8a351c5bb8d491a7e03ec022817b01b202440b1876502eb21ac3c7415f81560adc1c9837b240a057c0e581750c9e08648f041758e4a1c6c3908dc31bbe38ec2a281470276173c71c81a30b2e16ac538415f8012083205bc0ab056e0e4c1bd81cb0e361c646cf8a3502be02dc679415f801202ac6a182b707260dec0e58d9f146a34c49028da101920b1c1b087250e361c4418b831b034a35ac00f817b0662292c5208a5b06aa11942319176816f08644e140ab84ae396405582571ca102ae055825703b607040a986d90d9a0cac3ea80b726621c6c0418175004a00c411582c303d502de05581530db21b3412b832b0faa1c8405b83a915a6111c0ed826b0e36020c0e0817501ea47ec90a807f0e4a1c8c36b925d02be12540e6848122f6050c21b820f0e1613e40f48dab02561e244278775017e093406d8d7e849b393472584e917522ef20edc0ab016e095c18781530db21b3419587d50e420ea416c8e5103b609349988370849b02ac05b8257061e0b6412681530db21b3419587d50e420ea404187250e361c8c569844703b64cc41a491b702e6034406281c9052a028c0d4813d068a0ca46f1434980ca1b543668031045608bc161860a85b302ac126806504ae0b64062807506624b641c243318e4a1c8c8be848085b302ac126806504ae020c392871b23f605d407f81a9029a038c1a44257816e02ac0048257028235746a9826b80fe07048fd819502ee4854004871b1a9e350c9538d3f1a820a8c02f81bb008609ac048876710da1dc405f848522f63582135c00904de09cc96f8d4c84af02dc055800904ae4cc41b8826b1b5a354c7328de51c86017c0d7813b00fe03846cb80f7028e399c16c81c91cd20f2419842d9815636b46f280b71c860384732807f0012354c12681af00be4cc41b8806701061c948fd81a901c601d48be841f05b2398473180bf076a13ac9b5877884d71c8405b83ad0156002439286cd0dae09ac6ae8e491bde36cc09d80e1070e051c740838b03923a0c2e784f909d216ac613438b9d0236cc6cc80f700be37bc96291fb02ee075c3d1885d0f0e04b427284e926123a0a135c0b704ae4cc41b880670e420eb4055826b049a04ec0a3834500be06ec1c580d1018a072403a841f07920ca46c78df11be603dc27483ba86531b3436b84f90e421c942e781bb0652)))) (q (q (ReplayFast.packedGroup 6 0x4ec0a3900f1fb243c407d81792146038414f827103f6012412c87bb0f7a1dfc91f877102164b6c096483f821614140964839861a1a6c80748378e3e1ecc1c743c38afe07d21e0c3c307821b8241ac06b23d21a6a414c81f1e3220a4417c241214520ae162837c9053207c78c90a3104b0a7c01f827103f609643dd87a90425207e0a090d890371cbc38748198f521eea40bc17f100d204607884a2901f4cdc035480781f207fa197c6030f62463434d4327864e1b4c1974803a4be105a3ffc13721b11936033864c849b06f41264269837e09a21a6c29f0699080615482008ff701846fe47f980c239ea3fbc0d924d91fb603f93288fd70a84925473f80c61cfa3f4c1af237507fe15481fe8fcf01f499047e580fe4cfa0aec2ad02b91f8e03192aa8fc3121492947d180f24c9a0b8c1af02e1164e0d785928f9f06bc92047c980f234ea3e3c2a724e51f160048b7680df0174037406b80ba01aa038c05d00e101b602e806c80e7017403946518e2619422a4c7150a9117b637285ec82c301ec0b0422180c2088204ac0790129026603c809884bb01f412e425980fa09620b1c07b02c5059e03d81668833018c20c441780c6105a048c0790121112e03f844a882b018c20a441d80c6107220dc0630835059603d816484530184114422380c2088a113c061044d04ce02f8132825b017c096412f80be04ba098c05f026104ae02f812a889301fc224409380f2024a04bc079012d134637384d0899f1b9c26744cd8dce133212fc07d04bd113e03f844e869f1c5c1a7454b8e2a152a1a9c71706a50d4638b835089971b9c265474d90e61d323e1c8730f851e6643987988e8321743a047bf90ba20a23d4c85d0f511dfe42e877e8f7321ac966471190d61c423dbc86b101d1ece3fc87f68f5f1fe43f047ab8ff21f1a3cec7f90f391e9e420883e8f4b2104412479b9082206a3cac8410f35123e42b848e877b215c1de479190ae2062365c87d0d951e3e43e884c8f131fac42947878fd6212a3c1c7eb10711df641b88508ef320dc4244775909e20d23b9c84f10551dc642787a48e7b21b439e476f90da1ffa3b3c86d0f4d1c7e43d871e8ebb21e438f474d90e21c7a3a4c86f0e3d1d1e43b871e8e8b21d438f46cb90b21b2a247c81f091d0ef63fd83bc802f1d3400b47438e92005a3a0c745002d1cf63a080168e231cf400b446581ba0174232436d869606dc154836c8c070184301469b81f6017c90b445d835a117234bc0671d0d1a5638a931e8ccb02148cf40a78102029a051c081014508ae033822a88af021c22b445b810e116a32fc7190cbd08ce0338232845f019c117422d80ce08b2118c067046109b6042826c84cb02141324267810a099a331c08522d9155e38d85568cc31c6433145598e3615622adc71b0ab5155638d855481430204050409f8102027a052c0810149197638c86608c971c6433246478e32197203ac06500e905be041816e82db020c0b64173810605ca2aec71b0ab902d621e80b48637021418d46458dea46b230ac067177117960048d628b9b00246b045cb8012357a2e1c0091ab9165e0048d568b1f00246aa45438012353a2a0c0091a9913be0048d4a896b00246a144b38012351224ac0091aa5110616280d2869b464412c4275847603840d681fd00f60a8403080f902f2110401e928107121d643ad875d10d621b442e873d0f1e1eac3db877d0f46005c22e816324b2473c12c810b03b2175c25a834d0de609d42b4916e88cb4cb403543bb81be00f407c83ba88c71eec42e875d0705117603d80f902f20582223c5e5006d110606f8179265a4a021e4c03d01be0eee99b9280877321b43be81088717215c3e2438381be4a021b9c47d0b890dc639c916886df149c37b8706843308640bd81791ef108667c9817f1fa1080603e834b04be1efc41b876d03fe000c04841ff80fa06dc1a5821902c105f603e87a50f42213c43687bd0f2207fa05fc17d0402438c88a90612202409c150807b03fa096c84780e1017e3ee4139817b04b21efc41b876d0122010c1a4cfe7065304ec89240bfa24a418412d908f01f606d403d8329047a038405f4329809e038c040826f24d2028c2c38382817f07f4150806104b249cc3dd87b910ba21b43c38771025a02fc209914484b7050489242018402415486790fb202e01ec1a582ad03fa0d22100c20104b60ca482890151f52036c1989081070e05ec0db8225261a075a194c2a300fa07f41948ffd1f0606dc1a580db04e6097c3df88370eda1e5c80e8141200a05ec048800302c10ca60fe807d054606ec18a836f06e23e34139825906521eea1b8c315037607f403e806105460d2c12f87bb0f72217443687af0fc6473c7118235070e41da1b7c31103fa01f4151834b0693097c1a2c7bb05a321743c3822484b70a8c864904b201e3e8403e81b7069603ec139825b0f7e20dc3cb816102f605fc83e81351fb1080610082d120a240540db80e3054608943c1886b0f3e1f24198908101c20e1c0eb817724d209bc11e82d48663050487e42d185a23ff4188833101c240f2198c315037607f41518311207a0e1c198832990ba0ca482d433180fa038c3d187bb03ae09640bb826f24d10ca6030878702e20c6609d8fce8623050482d42d183fa01f403082a3036e0d2c12f87bb0f72217443687870f5e) (ReplayFast.packedGroup 6 0xa8401c826b20a23e3481e81fd04e6036c12c87bb253a0504414cee304760d3601d806a84d7060401c81851f5242040a08f230476036c80a803b00d61d6c8f180fb04d604dc7ed426b82fe04220c0d04b1052432201cc0bf069a0604867905521f63cb443c908513ae03740d6807b0072405c03d80fb04d500e607482a703fa018401c8041223211e4051826f04b21f1c3dd9271253a4ce40398409223509ae15381fd00c201ac3ac92110f721c44135926e90f343ec09b8fdf007a21e44ebc237215921f609691ed045121e61ca80e503860a9c040887d00e21d64908885b24de033c43c487d81ca107c21884332232447c23c85c9094506061a681812192414479182a100f608ec06f9015036a03ec854806103f2364401f87590eb61cf48f89211025a088c208910483030d3443e8181046a08ec783487181d2067c23d80a08b1b012c08444638f7621c491f830d0d3506061a6818108c50eee94887488303060443e858d077601540d680e9104a270c137809f014605dc23c9007104a06b407081fd00c20a7c03e80fb03d61c5c85c804100d61d641078711076639da4e1c0e101d207f4030829f00fa09643e3885d0f7649c4357929d267201ac0398041083e1024252847922a106061a6818108c73b8c4129042877720941dd81791fa50d361a690cf20aa43ec03081fd00f60504842813b028e3f7c88f817901f246e488c804b0992118c88d434d809e038c1a69051028242040d6813b028e3f6c884901502f203e449a8074927716ac27481d9261a04b249ac4372206441402584c909d6042c496c12d11ef47c43bd434d853e21f40fe88f7028240f409d81471f9e0d348368ffd01ee09640d787bb247e04b4275906891ef21f4034823d0b192366264804b08c521f6414904a90f713c409948798bfa110489048778f724802439c5eb04290d3602780e306992166027818501c2073c41481fd017e21641a6887290eb1324085487383fa0a7c12c87bb2552486411047cba30208322c6c0bf105206142c6813b01c206b40fe8061053e01f43e58f0703fa09c43e3885d0bf21abc34c8f5f10870b1435547cba5ee4d2442182588b1b163407187ca8b1b163475a88411e0d21c60d687bd0ee221be95a81d68b1b073c0fe829f009e051c2c68259069b09bc1a6458d81c206b4030829f00fa1eec3de9271247e48c43b8933910de05e407c81d902c6169c29e858d108221c40e590c090e3401c096887109ca167c8ae4871825a1394275859f22b121be7fb8fcd01f604b42758fee8f970314063837f0c030c341978ecc88c70ecc08586010e850d363e5809e830b20a40c0823520ee061411a90b0830b08ec11a81411e0d060e1869298830320a40fe829f00fa02fc1b0818101be06142318deb1bda3e4c139803b04b20d3442e93490eda1f2404886730ae6060c41b486d826e3eca435c06b00763eca42dc1fd24220884427c30d06e9118e0c2818101be20a40fe829f08c604dc7d982730076213a231c185030220a442d814508c609cc7bc8f831f8a03e41c181b50eb247c409684eb1f7d118e0fe829f04b21eec94e846290b707f414f8fb31fc609cc1c1933504b107ae0b081eb04bd06160c28181104a41da0c2c181030a20a23f9c0e500120dca231c0df070601cc7fb84291fdd061641290b1104a03940fe806100fa04dc1dd81851fa605dc13780f9070600f404f87590e22015c85c83b321790eee0c2827107763f4a0c2c0df03fa0a7c428825908c63f4a0c0c181015a20a40c28ef720ee07f414f827104b21eec844923f0276051c358cfd1200a426407c812d09d642520c2c829030a1ac21b9c0a106e607d2358c1fd0d62216c75a46b1853e3c1c13886b104b1061609a87f3030a20a2247c47d014506160fe829f04b21eec91f80ad028605047f1901d226e03e409684eb225d060641481fd053e01f405f8361091e06046f58ded1f2609cc1a6885d030a41da0c0c1fd00c20a7c03e81811d4209cc3e382590f764d2491f8ecd036a03ec09692f708263d4a0c2c2590f761ea442680450306061410a8671106d060609a8361028207f40a18fb304e621740fe8061053e01f412c818106992196021817f012106063dd9271269248fc3b68fe31f6606040218090891f123c4328ef702764222432c13510b704dc79b448f9052123c42d485d853e48b412c485b9fa241dc420c1fd053e09c4420825890b3013c071807d07020d34424c26f258e1f2e05185870345123e41480bf091e3cdc3e5884384e23c1a3e5c395038607f4030829f00fa1f1c12c87bb24e24d2495487cb04420b5c1868ecd036a4bdc34c882b1ebd21060fe86b18f761ea4358448f891e1fce0a087f2905f210c2f647f384e242c2247c0bf105207f414f825924e21f2c16b814100ca03940e18081091d1ac60248212891f1acc220913a83030d7414f807d071e395472b8fe3203a44dc3f787f301f206040da812d0e9a4ce427484eb0d62123a414c82920fa2124420882f1e31215e048800504b1214e07d81ad0ed21dac91f87710256075c186838106e91526416858d0a912126414907d10923c6442982712145083e07d81ad053e1d640ba816302c2093c1074853853e0384851885183f600fc427c259266a01aa424c8291091213602281fb109702449838258909341f4420d0d9035a)) (q (ReplayFast.packedGroup 6 0x96242cc1fd03fe116407c88399f9a04ec80e43138172025c18987ff9e86116476643138172025c18983499f7211647c143138172025c0a087ff0336057689281fd03fe03e47f140b98072025c15381fd017220e41a282a703fa05741898177009e0284179849300e90c4e0fe82a702ee4b1c13782590f7a25840e883810626423c0bc834886270a9c189483982ee025c15381fd068a1ffe04b82a703fa057415381fd258e09bc12c87bb247e05048928225203909a60db81b5204d02e60bb8097054e07f401c80b904d20d167a1834b04be1eec91f82251d9909a615381fd00c209a40aec15d1f7109a60e882b902ee01f4963826f05220b7c12c865d237249c42fb933904d20d2c8a6848b228909a66098ac70c5e302a0e8c1b7035a423a0aec34b04be0d147c1412982ee4b1c04f8ef700aa05e475a40b980720ae406882a703fa01f403087ff03ea16f405c8f431ebe3d741a581b7091a074205cc039057203440fa85bd01720a9c03e806102820c9c41c8fb91f923f1c7c1834b016e04a4246826902b920e60278075092202823ffc2dd073e3ecc9638f36812f00e48648859056e288404b80f31385025e01c80f3012d097622f8092812f00e482580971e3209747d08859107241f451081ad0ffe0adc06b803b00ba01ec49d90f505d609bc04887650f72123487981cb10a6403a510c39321b120e601c809704ba3e8441c885893af1afc35e872c93870aac87a893b8d760bca41cd04b1e321ffc06b81c3073203bc15b803b05d609bc0488769247e20e41ba4859812e3c6412e8fa101ae00ec864904b0072438c154834b036e21641e7817d0eca1d64049806d08be107c49d80f320fa07642d384a29277025c78c90c921c609747d080d710b200ec82583cf0eb201b43b28093083e117c710803911ef03bc25184a50d7a171242cd04b04ba3e843ffc17b02fe41f43ff8fd88d33171425144658b7a07d212ec0971e32097412290a284bb00e404b8f192096432434c907d01ba097442c90e3056e119401f90a288cb03740d6846500d60e043ac875f23e205d43b881d9201e03ec2c9869b02c6162c18690f310f3072c1ba4859879e1d640358003000a07fa1e7c34b055205d4951881f0022097a12ec0dd01ce017403d817702f23f64851805503f600fc04f80a100d609bc3ac875b10a247c495187670552097410a90e302b6055c38883cf201e486434d43cf852238841cd872d0b0615e423f8af3079e43a240fc34b036e058234cd0d92096025c78c90a3007e051480790f1036a03ec34c807121da1d6427591f102591a66219814521e1025e8258039012e207c83e90d91f4203640bd81ad01d6432434c90e307260adc175826f0276051c7ec90f1201e03e4021893b012243cc0e588528d331a6409d8fd88d3305fc02180f9069606dc0b091d30f25025e01c904b2192207c83e90d9012e1a6487141eb856e07aa426c68722e911060e58440903307ec12c88190429212e35586a91087178433047cb8766105234cc39301d60adc175826f00f60204027813b028e01d48518fd9201e07ec02480f900be1a6405782590f7610dc3a090ed076643a234cd00f1fb205e407c90f1056e06b4032893b21e607ae0e58776812f0d2c15481ad02763f6407c817908ba07ac3c9800523a500e601c809722210c662d581d8850707640498275a4f61e8204bc039012e43f2135c03b02f611920c2c5db0cc106063bf8768817f178430840978072416c0c081fd054202fc139825926921db43de877101b600e40c281ad02f6275c0ec8319012e011c2d3845f22563cdc076820f886e128a05fc03920b600e47d98185030200e405f8f37203a03a411d8e571caa09ac02a81ad01c2270c137809f014605dc107806b008211e4895426b9caa395c13a8fe2817f060411e826b0506000c0c281cf030200e405f813d24ae407402780e3035a038489b869904de4b1c0518177033e24ec3e591388d3307f403e82a100c2096442e87c724e21abc2fc93390d32210c89d426b807240741418185030200e4135826f02324b1a3e5c1cb08fa1f2a141c0e3030208f442c426b80c2038403e81ad054207f412c927126721eec91f80fb025a1d04206912e807300e413590cf20aa43ec7d682a7050642140bd80d9105242b2420c17502c520fe06c875b0ebe49ec3b8809303ae15948bb482984ee2132141d0551f5a05047968283026e3f7a141c23f0505209647b810887134a743bf923f107e01b218cc03b01ae212a141c17f01f200ec06b880e84d700e405f8181054209ac070828320a23e340fe827304b21eec94e8829054241447c681fd063203840c3804310f10a0e42088251f5200ec0bd8e331c6a08ec0d680e108ca01ac1c487590eb61d7c0ba927b0ee2024404981d9050615ac38f87af202a03ec3e7916302c1209615081fd104a00ec4eb4825847620947ca48419082288411a90a8944321047d4817b1e46073c09d81a1144242a2518c0fb035a24d2510c27f05262882420c23d01c2073c4208a3514623b3251ac84103fa0a844eb8f82908307f407081cf0542210451a8a3182760a8410c8a311472010c7e94a399ef2012c8dc8fbc946b0384750827302f6118c12c4a3184e221340248f78908307f415089d71d4204ec7bc88411f29275e070817b10f309cc425426b8302) (q (ReplayFast.packedGroup 6 0x5041a2c1fd06890b467d992c704de09643dd912505a2407218cceb502f23bda0b8d00502f23f32094cfe702f2423a084c315065d02e604b8039017204a418c90fd047e0e4c15b836120a238cc71a82c702123f6c80a81b501f605c47d4803b00d620d43ac875b061a05d493d83470122024c0b0816306ae19ec41f8375038642021a3c17b026e42020b8cfdb202a03ec0da8393056e039c02a90a903f200fc6c888350eb21d6c3af830d23e205d43b38771025a05c40b183750396070c88590810b1607620b8c17702e1042601e806b0eb6478c82880f9021200f41c982b702f2405484088350386213a18cc0b9012e04a418c823721510c668289101036e0ab429f9014842707e46c891e7044105c604f826f042504a605c905100723c8c09490fd056e03ac1c9813b02e20bac80a8fdb1f52050413781b501f6010c0bf908101221da43b2876b10a648fc0ba8771039604b40b181d90b16442a135c2f9060505c609d8fdb01d605048408179202a013c03a814714624422094c03901723c8c04b910121fa414409d81291fb63ea407c804302fe0ee43c28225202904a609d8fdb01f206dc075804f028201d480a8147210244240bc89348173025c01c80b9025205c41358f8d047e00ec035875920b607f415392a304b209bc15b839323ee216a135c17108c605c482d80e7056e0a9c1c990431b2209ac3ac81ab10b509ae15b82a700fa01844288d9104de1d6417887b910b60c640e5906e82e305c490284b082e308fc0b8426982f6075a0b8c171082607f4153826904b2102412f83610e2e0d1c435875f0ee21d6c93d82c71f66422401d826b04fa05ec0ec80930ad639548bb441382e2102415b82a70732070c42d875910d510260fe82a704d2096413782b707260bac062885b06ea1d64186806b065e00ec7c14171a40a08fc15384090eb207f4951825904de1d7c3b892110c060c3420990890a9205c47f1454981ce015404f817710dd104e2048759054e07f4951825904de039c15b839305d5102611f8d9100e642c407382b7054e07f403e806107260bac13782590f8e49c499c8409217904a605c8129012e418420984630bae1d642a445d7854e07f490892a30c060dac12f45499b22410a209c41308c708dc8214413a0c20a9c29f8ffc881b4c940494129812e02e411f8128877b3e0c40b8fcc825302e4094809684d30a9c03e80610f7649c494e92a9267201ac039926f007610247df425b8d0219820bec7d3071905c607c803d02f2203a094c2a703fa04a4813834b04be1eec94e8d91200d04a6153826923d60c5407d90b7054e47ac18a81fd00fa018401f8d910eb247c43dc8711025a10348a240b9812e00e405c81291dc63ff412d80eb056e0a9c0fe807d00c205f417582f304de09643dd9271247e4ce4188831920de072c07e903d1f9e0dd418681708633123435d907084b706bc126c311207905f61c9905a825304a406280eb056e0dec1c98f36825305f47668f37056e0a9c0fe839302523a8413d8ef702f60932094c393056e0a9c0fe827b1dee04a4126c463049904a61c9827b1dee170c15b812902f20a4475a805510e21cb435f82f2849b096c175417d82fa09340fe82a706320ef441490b0881f176c2f743bd82f6422218cc089056e0e4c09d82eb043209bc12c93490eda0244021804723723faa126c14107320adc15381fd026a0bac137825926921db44328fe282fb0ef415381fd00c212c40be8f831f660adc03e839305d609bc12c87bb247e1a6c186813b0432093443c8fc682fb12c418c817d203a013c03a808100ca0adc15381fd00fa018406981cb2272093412c826f0146124c177417d863212c415b82a703fa04a40be826f039609643dd923f203a03ec0969089227213a40bc9137027a3f8a18cc04f010212c403282b7054e07f403e806107260bac1798075028e09bc12c87bd081e1dc40bb841301a61f1c0e58549049a401418c9036849b1ef491880fb049a058a2a4c239218112c60d681b52009104e3de877100ca034c0e58413200a40dc18c9038882749c499c87bd24621eec91f80fb025a058c209824d22b1103e0278493014109ee0e18399056e0a9c0fe8375061a09ec34d43bd83860adc0a0817d1f6509ee3c282eb24e2096e137825882fb019404080d2817300e40798097017241847718ffd02fa3e34188903d036237446e782a703fa01f4030831501fa3f3c021818702e203dc3c2878b231a1d0c93d91e324e2476c22188570126042c114827b04fa15bc1e684b10bae103c1de874682fb3ff4188903d20860c540e8817702fa08060308171009203dc41241d1854e07f4963826f04b21eec91f8ffd00c20c540b8817d9f9e03f609d905a8173025c15381fd00fa018405c825b03a2216441c8d591ab63d0c77b834b03fe08041e7817d04be000c07e827b04fa1d940ec87bd24e2024c2b5923126721d242a4816490730a9c41490b703fa205c22c883890b30a9c0fe817b0fff423c1a5825f0f7648fc112900484b7212412d87fe86530ae4175425b84b607f440b84590651212615381fd02fe0d141a4c25b054e07f41a5825f0f7648fc1128329826a3f32189c0b70c0502e604b80b906261ffc04b8349012e21641948859204e0a9c0fe912501f6013c0e88147229621243dd923f025a13ac8a248499092) (ReplayFast.packedGroup 6 0x3ec0b0486b8f4e1d7212ec0d700760cbc2de84a302ee0972432c04b10e9217604282bd01a5216e2bd81a690af10bc264885700d9216607b80fb1ec9215e96a810a90a31cf43ad484980be48f241fc1fb04ee4c5a41ec6fd0dc120e614f81fb04e20962414c48b0bf6105a40ec1c7057a0dd22d6c2b505dd0bd62b485ad1076208421184d085db0bd406382ec9033161c04e81a8902f07ac1d7480f895a140c266480786824bd23ffc57d0e591fce2be83728f8f1be43e0c72f0e111ef625f85568f131e6441d47438cfa1cb2200c72f0e590fde1fb802108011b1607480a2860f0c1c358c6dd0be91a763d2875c8c031cc439645d78aee12e426e418588a606122a4c4b909c112c619f830a891f1bfc195446587d612dc26f4463896e137222cc73903da0eaa223c57908a61552209c83b0b5910462ef80368813208c2664405907620f441083cd90c613343628702877b177c2ee803687731e3c3a443a5a6020e3a1cdc12506110e6640e87ab05110e16431870286e71ce43964349857a4b821a3c061101649848ed9265001a088a1a2c07f090e1ee2198c5790ab50c6602b80a0837f06fc0da8318837f06fc7fd81bd20c506fe0dd81b7037e3ffa197c0f108c90c660dc81b720550c5e1db842b0627105c140806e8623071492342d180be13c43f0918f02650a4602080df048e10c4037427b8bc2191a13ac58103510936140806c844b013c05042198bc21aa2100c09104ea07620ffd187232e07d20eac1bb062a04aa0c2c4bf0aea16642aa410981fe07040ca816c81fb19fc0c240b984e207ec42e40a98b8e1cb204bc5e7088d00e604081a6802f00e404b80b901aa02bc00b8e3720a202a479180dd01ae42047d4810900aa08fc0cd887102e204a41b990a9038603f2084d0a91fb600f40fc8237220a10ac2ff807123ce088a07ec1f92202405405bc315044a47b411040a9802e02e405680d50152420406c8fa9016e04ec87e40b7a10241447ed80f902f243f40278075202a051c49a910881530cc400bc0b9015a02bc06a8097007207f400b800901ba035c054903d1f1a118c05b8fcf00aa480c0cd817110e209bc094825906e61eec0e1813725520c4c83040b788c600f405b82b70732070c42d90690eb210ac03840b7a0c23ff418a80f70c0647b409540a98172005c06b80dd015e025c01c80a91f2621b411f8f79016e3ee40e18399056e00f442d875900e23ecc21981451f8902de0fe834b04be1eec91f8225077902a605c801701ba025c01c80a9047e02dc07e9089072609ec80240fd80aa0e640e1819b0fe502de05480b9002e037404b81fd015e1ffc0fe920304de09643dd92a90c0604dc05b9124815302e400b80dd012e00e407e80a9046e481483b40a981ba02a405680af240a3f4401e80f9200a04243ac81d500e104260fe806123e24844388812d021249ba0eac42b21290426208909481fb02e400b80dd012e07f405480af00c203f48478fd1069603e401e825f0f764a74954874120ee08dc038926f080a425207ec017012e02e405780fd046e42dc0fe834b04be1eec91f8225200d03f605c8017015202bc04b803901fa3f8c07c803d021244920e8c19d03a204a61d2872c821307f4030834b04be1eec94e92a90e8201c49378405225d03f605780a901fa03e401e8109216e0e7c00480a90252015c8a181fd00c210c403887590e220ecc8a2412981aa05c409481d1833a1cb42e286bf05ea02742534129815e035404f80a104de11e440c85eb228504260fe80610696097c3dd929d247e4aa43a08071044a49bc202903081fb3f9c0848fcc802f02e404b8039002e3b8c07e9043047204a483090431f9e012482d9043056e02bc06a839323720bac833826f0bd62062094c0fd02523e3406c824c82533f3c188903d03a205dc8218ffd062a080200bc0b901aa025c01c8129002e07fc0ea813b026a08620ffc01703fe3cdc7838239072618041bb41ff827607fc11c90b083ff035409d805510e205c40ff901d04f7486419741ff8736396439641718522123a00bc0d502e2005c0eacea101b2075477b4017802e07fc10ccfb301b242220ffc01701aa09ec80e4017856e07f405880af01aa01841c9814105e60bac10c83170d5e09bc07c82590f761f049a4877f247e4aa43c481ff002e03647c1869b0d76087434e8fc8802f1db40548f93008602640858017079a46e484941ffa432180a0b8c0d502e23ad40ea83191e6e03540ea8ef707263b3478392190401075613d8ecc82e30354027817103aa0e1403a41d5809e019404082b703fa02c405680af01aa0e4c17582f3028e09bc14886af04b21eec3e0923f0f1207540f586bb03fe03ec34d812d043a1a748b084e922bd07fe11c900683ab07f405782b701aa0bac13782590f760bcc03a80ad03fe127435d865d15ae075458941ffa47e1ac20b8c06501020adc0aec1c301a504a60ae8129012e02e405783450276449422c901c82bb025c05c812902e202bc083815d10b205dc1684171815e04ec1a2415d86920d1c79b4129812e07f405c80af025205c40ff815c862f3f4406c8f7883ff07f40548061028e07fc7f3914b01f246e48a188d9228907fe0fe8459062e07fa0b8cf43100e3ad2094c1fd077204a41a5825f0f7648fc1128170877305dc424834705a307f41688344868f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4115435389ca0cfc13e82878e661c2213ec0c9010e020c36885a30ab9005e4958b99067e242414383cd002e2d4445b835304fa1fcc4e7427d8dc6032c0408085005a020c2b3815b05ee0d5c38b904f1f123fe413e871f0f5e0d4418a822b208d0d4e484833f079a22dc17b83570102020c333836b0ace056c1a98f8904ee41021b5c287002e2d444e781f30e4e0cfc06580c1075e1af4177415f83e60eba00bc909050e0cfc1e688b7002e26dc128866f05ee0d5c04080850ae20d4c4fa8fa502f607cc83f401792120a1c5cc833f079a005c45b80cb010e02140af89ed06d6262c340865d0cc21cb42f087370d550dae4d18087010a27b407e89e7010200bc00d845f011e0f5a0afc739067e032c064837f03e60eaa00bc33f12120a1c1e68087010a244c2ba857f002e09440af889f121e224a0afc2f70dc60944337855f06ae1c5c51e871f06a60d843d5815f173d005e4848287067e0f34489857f0aea157c39582f70dde0d5c371871706d6005c2e88993167e2f7a2e8c33f010e021433085478dba0c0a1b5c087010a1f5c44b889f115612bc33085d122dd005e17b83570e2e0204041801713262cfc1b540178dde1b8c065808701020214016808301fa19842e885e10466005c48b867b011e45bc7c4854713b618ac4e94917968226148b784af1311244e2af872b05ee1bbc1ab86e30e2e021c04288a11346244c2bc89cf095e056c48b89ed01fa19844f385d10cf245ba48bc2f706ae19bc5ce4913867e22844c5808f1346021c040802f003602140418fa51f12094449080fd13ce0f5e1ff83d71f5d243e22290fc921b15bc1c246cb8d0a1cb2143c2870d951f5e04380850cde19e445580fd11491b2e45b83cd8102020c52543bb8cf62d02143c90906ae1b8c38b833f0ada0f341438a7512261c7c3a48b510f3a20b448c815b0d2a245c25b83bb0102021404185211f1e414c13b9044877715b42808515121a1f5c487808f0322063c0838369839e0532143c3cd136e2d441dd8b5113c60cfc48483cd050e15b41ab86e30e2e0da433c8749105a1a544e68b510b4e032c0648087010a12dc2d0852109f2462c37d864b8cc2192c33e86aa850f1b8c2b683570e2e0da433c8749105a1c7c3d782f70dde05dc2d3828716a21b2c4ec8b3f0d2a0d444e28521149a14544bc46cb86ae19e417b825107760d4a143c3570e2e19e438f87ab0e92021c04189ab04a2175451e83530d960d840ad84ab133e0cc42ad898502bf057c04782c7050d0da6377856d0b4e0d5c3718717010e020403b80850106247c3ae874d0f4e218438185010a2a142c1b4897901fa269c4b989bf16a212dc4e987d702b6263c1b5c08f1f110da617b856d04a228f482790131f4a43f41b58369011605ec51084850b6125e628081770102020c52d89c512f22d4425b8b3f0fae2ea47c4491f810e020404286670cf619bc5a08a0101fa26ac2c183f109010f362b6890906ae1b8c38b833f1732144448f83cd0dde1c0c430874d0cf228021e6c5110ada1b8c040808314ea24743a683cd10c2041c3818a430dda18c448b85291219247e043808501fa14442b6817706ae1b8c38b808101062f8c48f916510c21d34333866f15a61cdc3968921209e09f47c4491f8c72189c491891f17df1a145f4c5d90be12f8e2b6851106ae1b8c38b8be30e9a21848b288be97c7021c04280fd0cde23725efc087010200bc00d80831f12416c2309057093a0fe2480c087010a24025eec4050b5d240633b866d11fa03f44804bc18ae6159c4c44bb98102021434682989687020404282e516852ede04080830b0a04940d34b7d8102020c5be4bb18df613ea5d4c08f13252e9e5d388d50c32236a5d3c6270c6627e25d1c71f0f3a0642490c55f06ae1c5c3718921167e1bbc2bb85750af2296c4c9867b070b0e143a24b9f9126056c4c44a8b8192021c0418a8b0b4615625cec25106a52e6606580c9010e0dfc0554b3f967e22aa5bec58103da06921e6c5690dc614443ae87450f4a0f325a0c087010a19bc33c8b4096a3021c041857716a12dde0f381a096a312e42ad4b47916e0eee0ad89e286a71c5c042808306a637041dd4b438d120a5a552caa5125519461b1890e862f120c18b43b984a20ee43284a3d8e2e0d5c51e4b41932603f44c74b3f82b62762585c6dd06112b4e5698a0f0cea2402569c6690cde2412563c6330c562382561c71714792a961b18962949b0d845264a75810e0214337867914ea2482545c08701062a1625f855a8f9300ec03693250f91292e0f38a4a94eb03f448e4a71933e14444e74a5b935614444f64a5583ce0eaa528c081010616040f481a4949b0214041905d21fe0d2c8934a4b82320682524c6f70e15102620487448d3b1a742654a478dee14ac399870a94873f9482e817f1f69290615d8203045928fe02b80a2947b19bc128874925220d3a104c20904161b8251dc07d053e4bda51cc483076e10749ac844e946b16e42d14a3181e6129a243c487076e181420e4a2181f621224e1c07f090a1ee24c6c0db01c23a424b8c0e7051a028a4b2c1c702d903be077815c92c3071406949358c6218ac63348d98c3e189430c8c6090f30d6c1c743d590f225941ea898c90f30f5c1e8897090eb45941ad8d06849b093420a4871853e0a847cb486fa4621dac049486d836a) (ReplayFast.packedGroup 6 0x11dc23c846d08be13cc19789e90b7a0bd44fb876d230221c603289830a851db61c082c705362e74032898d019e016c013826510fe21c45f9876d1e0a3afc7748f07035e305c24191fc8edb019c0328045012a1dac3b68771246a0b5411a8eeb1d82305e0d781dc97e7019c03282a1053e3c32438c065131a019c02d8e9f1d223a4c7508e951d1a21c40d78235090647325cec0cf00ca009c137826516823a4c1388e9693ef11dc23684f3065e27a44fb9180968309cc13f8efe93ef033c066837b015527a60328f61084e3d5a309c029003211d426c83f8865f13cc19780650c2616dc09f8f3a93cb033c06182f2934b1cb44c1c06700ca00a473a80b5816a170a1eac3d513060f4c4d2461389e60cbc2db8612924b00a400c83fd0d160fe2309c42b027e44ca291c4231e6513ce17a89f2865f0bd419780651d663fcc06684331fe216dc4e089ef0c4a18c44f489e5187e168a197c42b065d086e0bd821a865f0cbc27989c10dee148c398870689e70cbc03280671d5a3ae417a84f313de17fc31889e9187e2792279c0650b7a14940a5432f80ca3ae47538eaf05ea0cbc75581451d6e13ac2de89ba865f019475c81cf029616dc0328bf31d710bd620f80cd018601942d3832f1382184c4928eb91d6e128c22f82f50a76167c2c184b909c211b41f889f71d690bd60328eb700ce3ab475c8eb3083e00a400c852109e6108c2ff8eb107fa2d0417a49f780ca019c7568eb3181626a62ff89f71409249630985a7065e01944d48f35027e3d52309c5a713820cbc066806700ca140428a850f0a12184c4d889c9140a13dc5ce85a10dfe175c49289a91e2e087447149a99382305c4d44cf388463d424d4c9a9027e33cc19780651e1126a620f8065065e3ce40338f11138200a400c84230bfe3ccc26b853b07fa30fc17ac2f5135133ce197841f13822ea42138d31047233cc471863117d2234a698c06700ca3c6c09f8f1099e717fc67949f78c4a18c44fb4d0d8db61b3c27d4cf38472235a3fbc07b0fed338e1a2875899bf4d4c3d64c9b855a14fa60bc5150a1e04844d846138a2a143c28489c913621bec5ce432f8c26326c2158433065e04fc09b9096865f04fc06e84310866107c061806722b643bc8a9823f0946117c23c8fc1007601ac3ad927b012605dc19f832e8c2710ac3094c0b876e120c06685f90b461684272853d182e1072309c41f1816030c0338fd70952128c5d48431047e3fa423a86131fea1ae4396461380ce3f5c34885fd11ae183e30986cf0c1d33562c184629937326c668c42b1fc1326e64d8139199b10cc2159130993701940a88c9b083e270429d84d7199710c421591289937107c2158c0b226613cc64d4cc380ce08fc86b4c9b819a168406184a30952019c86b857917be275c35c861314ea44d42fe88d6843701e401d80930ed21d9494e923f0f7201ac10d812a8303061c0c04c6798ce40ec0bf8f9098cf061c0bc8f8a987f1bec5a04c2f89ca168a616c5510b41309e01480190d0e1a141fd4c17a6b21122609c3b70891303e066802522ea05ba605c0cd00ca1c6c2d085cc98133024748817f1da930260c381791d1d0606049818102152146428806c862700540028312980b168c77c4c01839e05225fdc6850bdd2fd617283ae97e703342d1433b8df20cec143496d8d1a1cb24b4c94f05a6271a440c8810a06143c4b4488192da14144dd432f918a0334197888103a6425a5f1c0cd0b462f8c2d04b9d896e13ea10cc6110432184a4e0c341173a2fcc27b8067227a44cc81090dd09d61c3437a86f91382245410e88ce97e703342d185a10dee2f8e25f84fa97bf1c6c06184a310622ea606184a90d0e128a5cfc0651e752e761a08b9f019a14ac2d18539173a44ca5cfc0cf00ce1bd438486110c261cbc10c4b9d92fe282420589ca9277033c061893a9733469c2654b778d1a1ac41814b4780ce0be41964b4180ce2cfe2ec861094eb019479a823b221d296e150834694ab0a843fd473f8e7e088a526c3b308421052525c2af0445291e23983bf08a9290e8da822a944315140b349f5836a03ec09949e3854e08a24e2c1bb026519560718074878f19541e38456937f1bfc37049b7866a46ba4d5c1c310b911ae1af846a934f1cac0d281a300aa028a3cdc5d90bdd1e463cd884488d719ec04787470f2211aa08bc2fd022e0c224c9c3e107de00da4c7c52f0bad25e602b80a69087021c042884292e73c44490d0d5084a435a48bd0c321b2193c86f490f940e188c47248ab9156005c5a1833f122e238450186270c52285c487897a922f22ac48b891f8c72187c46d4917915623ac19f863b0c46281c4bb890f8a72461a455c017168622ac37a8a1b143e18e447548ab802e2d0c19f82871156285c4708633177227f2455c017115618ac31c8bb911a922ae19f8287002e23943178bb913fd0d4e040808316ed005e4a38353002e24245be88b7067e1ce4455815b0a6e1c2c325890f12270944509490f810a020c82748ab867e22aa325c0cb010e021436786f50c9522ae39c89e30aea021c041855b0da233421a9c353002f005c50f47f38a8e17c23ebc27f1f490d4e1a9833f148e27321a9c353067e1ccc06580c906fe29521ebc6f50e110d4e272833f0192020c1a9859f07ae2d1c82f45d1876e481a1ebc9f50b16278a1e6c0cb06d7)) (q (ReplayFast.packedGroup 6 0x3c12496c0651d9603dc4a78ee1036a24b4226494f819a00941bc48e38a02175c4cd84f70b1216644e086c5934214544d8444d808605fc08543d5805200642be844c8507061c14142f585ea169c0328ecb0b2e0024083841f005200644a78ef5035e27442e085c70a5e14dc471849707f21b147a48e9f00961e941ea818701b217bc0ec85db0f42115c93d8f53140b118404948e391c618f431b88de91c7285431d88e293bb03640c049d1929e261e032814a929f019476585bd0b923d5c2748f5485eb107c5d480c30952128c0328f351d960bd47aa84e5068214ec4a788e30c62189446988d707e21e6a4a7c06500ce3c5c31e8629047a281479586bb0c1d0bd627485090a1a086e4e089ee8013019410d800905ea253c4c3813f1d65265e2ff823d054203841a3841d001e005452a494f85ea0024032894e930f0194211813f1d61253e2918f3491eb171c3968727018611f436284a48f8b019c37d86108f4b107c06184a50d0a0f5620f83d48daf162406680650052009436b86cd0e3612d473a91b709fe13c43e289b88e4b0194309c4231d91134e18a87ce85eb10c417a427f84fe0252202c5c917510bd62158009043644a409f8fe8815302a41fc40098436107c014801900120fe406180a98a5e128a004c0a9043604fc00482f50152086c215806508be1224066806700b600947538ead08ea11b423c8eb5076e17fc3f0880526a6112429e85451d5205bc0a281a8874309448b142f58436107c17a85c100ca165c20242f593e6086c20f80090b1202a406184a3027e3f2c0de846d1fde121417a8c2708ea134c2aa83a10a420fc426a89d10c62277226ac58b13950e8603285970e0a1cb217ac0650b2e030c251813f08f23ddc03c8475184e1cb47e580671fae019475980c30952016c38286bf0a763f742728b9c8153107c10d80c300ce019418782f5184e0e8479a80a90952330c396872f0d72238c3078c168153019418780a88743107c1d08c2705ea0194187821b001210ac75780a900ca00a400c83f908da3cdc23c845f018612a41db80651d8a06f40338f1109120c3c066805b004a17fc3f0880526a6112429e85451dba05bc4eb81951e4e263411e8a5a880b309c05443a180ca086c26b8cd11d5d0bd620f821b0052006426a847507f1086e20f80c30052006417a821b0742101423a83f90afa128a202c065080a3cd42179128880b10a42108f328743086c17a841f00ca3f9479c91310c261094896421b85ea086c2be89b50012162427b82f50abe086c2ba857f0afa107c014801907f20e841a08335080a019c03284ad099a1e94433846f132e238c1e88f4d21d608dc85d446f8dda1c0a202c99b1372272448a8987095e45941e8875309950e861a08bf31336144c4e4421b85ea00242c484f7083e030c03284a308ea160c2c3821b080a0e840a58343230510160328eb71fe210947f6421b85ea1c94395841f0186128c3948bdf181e11bc23d85870b0611d422f855f0012162427b8065026e0d0419f83a1043610142788ecf084a40ba202c9bb133622644e4894f080a16ee0e985b28743107c4408bf31335086e033806500b63d5481990ef212e3f048ab906b037a037424280fb04350bd61d0842b0012162427b806705ea43bc2dd900c85eb0e8417a85b5886640ca17ac00905ea162427b85b5223a16ee27489ca8b6b0a841d0823b01be00240de82f50b762d042c484f723d614fc18685b51fe2451c47a80cf019a1ce41be4b9d81be08ec15087b910921d64001806a968310ac219841f0186128c25486af00ce016c88e903321de0cbc06f81bd04760a84236847922ae3f0403f8485239609fc85f45bb87420bd4004858909ee019c2dd9131203e436c8898a7589e208ec46745bb8012162427b80670852406c86b8a750b6b13a446743a180ca0e8479a84271e710e862da82f50012162427b85bb168204dc213806507412d0620f80c30946019c032805b1e5e3d547678f1b091206f421185ff047a3d3423684791eb63a8c3f080db14b516ee004858900ca16ec7aa8ecf09e225a627b89ca8b7700242da82f50b1216ec39a88f5826e173a2ddc58909ee107c06780c300ca009c25289690b2e3cac76584e90b761cb4347868108fa23d41338b411d3d25a62c484f709ce272a2ddc73909e516d603285b489e725a446742f580ca0bd427985b59d66109c75b44f385ea10ac2198ff087433b2c77a84e90b5626ea17ac983083e030c03282f5199a3cd479c842113ae3ccc2548c270b8a054217ac00905ea0e844c180cf0186275c179432f886210cc8a942f59306162420f872d026e173c5d4400985ea10ac279832f05ea2e742dd8009083e16d46988431187e454a699c2a724dd34c621982f4987f1cb4613c0c308ee309c2524213846e084a462c8df059e23125f9c50d0a0a26c22ddc42b0b762e76219915a93d30df41868212889b15fc1fc42f589e60cbc4f4844d083e030c03282f5094a2e74213842d17e63d2260bc62511ad2fce6139180973b030c20f84a5089a16d42dd80651eaa107c3968c2713ed1b1600c86c510ff1a2439642f589e60cbc4f482f500ca21fc7aa89f788463d3243fc497089a109c8c080651e0a019c78b80cf0186009c347868108fa0bbc1338e9f1e562d0411a88b88edb08d452a444d819a1b5c366844c85eb) (q (ReplayFast.packedGroup 6 0x25a21cfc41f0186128c1cf89bb0a2a0d044e4439f89ee33542c489c10d8a143c28989ee83ab041c4c340998012041c032814b04360cfc20f80c3001201241cf84a308be019407b80cf019a07d40bb83c31d46010c20284e503aa1e1493d8099012609bc06d82eb1e5d075603280671e36033c06681d5025e213c7a2440580ca012406680c300120e7c0fa83c31d4605dc20285a31ec11016004804301ee0124412825c87ab0e442d987a70fe90f0e03285cb083e0d144fb439f81ee03340618065004a00642d385bd09ee3d840de848909e209743c681e90f0622642c8853d02de3b940bf85451d463d6c1c1c4710141086e024806504360cbc291421b801201941978ec501ee019c788830f0092107c06183451d36010c1cf845f08da11d479b83b7043612a41e18785070606f479d89d718163c9c2ff823d11ad0f0e03c806700ca3c4402d873d03f23c0a1c1c32f00ca016c00480671e223b1420f830f068a3a6c1cf845f009211b479b8483076e087c77780f7019a04b427284eb09e23ce451a8f3a843f010c03c80f7035e0e8c06c87690eca48fc3a087b9043e04aa10dc21b0012041c0328382873f0024083841f01860194251821b070717240a74345984e030c23c84a3094a1cd41ea872c865f10ac024428d8b8e1704396425d837a0606278812c8093012412e8ccb051a0124004825d00ce435c0c0803d083e03340618025047e1724251845f08f23ec406b806b0eb649ec049817702fe05b482c428d801209740328107029d09760c08049068a101412e843322390976202832f03020024024825d00ca165c20f80c3051a0e7c34c425d8b6a041c20f8705110210cc06f80cd0186019c02d90ef0786455c1508383072a1d643ad927b04ba164c8ad488180520064429c46d22f2175c1fc470588663f022c9c1bd138510160a28180865f06040248145065d0f26167835b07210f0e06f8067206643bc8a3823b0542464a1a2c345083e10141cfc41f184e0cba1a2c0650b2e107c47b839f068a01942cb841f018617144eb84a8868b0334061858707850a3623c832e830301240048181210e0d14841828d079201942cb841f018610cc84b838985ea128a146c03d1f22035c1c485930ed2024413780cf01860a322c9cf9101ae019c83d803d253a08fc035438982ee319c01280cd02d90d16004818100920334012834502ee0e240b68c66871300240248181068a05dc80180f700ce41ec1c1875923e207548468761246a0a8411d80df0186006404f826f05aa0e041c443c9886211e4848438980ce41ec83a80cf019a27a21a2d00301ee019c1e4907a851b0cfc175421b8012041c0328148830306040d781b3206a01240048065020e086c2db814a8437019c80680dd007a107c06184a308be10c411f902d00d611e43ad8f8124f60e8a0c0c0490012037401e841f019a030c012821b09462ea4254845f03020a341a285870af211d40b78c670862033c0668fbb205a41941d180f710a61da48a0923f03a90d1622f80dd007a01942cb805b0e5a275c35c8431047e01ac3ac875b24f60e8c7d58fc31f760a8423683451f7d0a36061841f09522ea4251847908e211ec06e803d00ca165c02d872d0d720a341578431047e4544671806a8303030c20f84a30092002403390d703023e7c23c843121cd0606033900d01ee030c251845f1752037401e80650b2e061c1d181810ed21dac263923f07121dc42c990ef03b2139429d89c10e0a162c3968bdf0b0e22722c6c18723aa0e8a146c43122a9086e004828d043601942cb8107083e052c17ac5c111e9086e024800901ba00f43d1929d00d6041c03282750436052c29b863d11610a362d3804901ba076410dc0cd02ee009400480490436319c0b78575030e041c20f828d184e10c47dd428d80ca165c39685c70295086e0bb80650b2e030c00c80a10afe041c20f806511ea052a024c0650b2e002420f8f351d9603dc17a80491eaa086c77a81af025a48fc3d1828d0b82220406c858c910317042d380651d9606bc2cb81d9030e163647a8e9e851b019476580091e6a0bd410d8ef5035e03dc096878b246a1e1420f80651dea030c25184a90d5e1634146804300963a7c23c8f48851b117c93d80651d9603dc0338f1700b60e8c74f84791e9211c41468f531e420ed4440428d8186006404f826f00ce019478b828d1e0a3cac11a82a101c20b5a1d1c1870745163622f91e324f601947658ef501ee05dc2df8e9f08f216347a4488180fa07f439e45bf80860e8e06c80928437019402481451ea90126032841f019a030c01480190a020124263850f0992144c7a483f90436253c1d1857f03ea0d0c4f743a3924a01942cb872d0746460c2df873109ee272210dc41f0092131c014801900ca13247a483f9124a144c287858711c6086c08381a88437140403285970e5a086c2c484f703d2220210dc0651eae16fc10d48e3883e00a400c847907f101260328501020e033401288e3125a3a7c0248ee102de065c0a5404980ca3b2c08388e3125a3a7c28080f70b2e030c00c81b5025a1e1490780490142027c347894f13a211ec50a899b1372138c0ad8a471ea628843968f570b7e462250ac68f09ee1cb41d185bf2305274644c8cd51129253e0328501020e052a024c0651d9603dc0da812d0f0a478c0bb810b0092) (ReplayFast.packedGroup 6 0x253e3198b30926b077c06944f58df613d2496c6f709e9082e10585f0924b0fa43cd49018a0e0e122d9c7a70b6523de0e9819291eb03cc17948e38dea182a46cc50b0a2a3122458c4c10dc10e961d29164913b0fcc2fa48818382034a3c4c1d30b661e240c6487184060aec136486b8a1e14442818c54905707040fa481d8a160e12235c57308d5080606c82008133036404c444d81ba0762168c1bd05a102de15680b6868b0d641a2427f81f21132022c04504fd203e0dc8a208ff3186449a40ef856e03ba3f3c1c514691f9615487e68fc7120c3f247e185561f8a3e8c0630fc11b5e01d87d08b9b0724616439f83920e7a1d1c0430745170e39b8bf484fb1bdc13e45ad81d616b225ac1cb105512ce2b4880e82e303a40b841838e3605cc019871923f247740e380aa804f009c38c80cf04da009406691b7244e019425a84b301f6165c014871b23ba170c241887100ce13bc15086d70b9a169427281b5015649fc944818306fd1e9633d89008f0704644db476d8e2e251a32ac04f0ca9198e15d86628e7f181418947258a5213da126d28d0002003c12647058dba1842378c5db0cfe17c2362c0df06251afe1d984188d4f03a40524699857e1964353431386261cfa310c1cb0b41184e0fe89e28bc7178c30986730ce2321a309c5e31a2a19dc64845e38cd219b43358c888b7f15f426e45b58de21bb469344038c5a100a2c6c62d0c4218dc688447b98d61a4c63644338dfa176430544058806318c31c8ade880718ec31b8b208783185c316862b18d10e2663188d918bd08960718224868b159c8d8432f8dc20f042f1803685eb1cbc141c3410e11087e2c0873510fd086e15a822c83ab01ec07d81b5240d012602489a10a16266a024c5110a0e26ea00cc605149500260248019001210ac03284271d9d0026032801904360124004842b028a3af2004c0490856075420f80c30946002400c8065043e3a340c381cf03aa0124083841f01860a0c5d484a905ea11d430942f580ca019c76084b50e5a1ae430785ff114d0a0e2c381a8843f00640248065096a107c1a2861283ab01242158065003212d4024828d083e309c392410d832e0282054c12d0f0a478c086409980860a0a02dc1f90ed9006604c80090436012419782f50712107c2198145015200a400c83fd0a5e14cc29081d5043e0fec22f80f7019a019402d83451d423a4403f8483076e100c0d78e9901c20a841cb840509e24d4c752847b0891087e0338065068a3a520eac019083e00a41fd845f07fa131c07b806700ca010c0ea89dd1dd507560448019083e00a41fd845f019a030c032805b043e3bdc254848303aa1634776898d0b7e06f4602458d80ce1aec30789a883ab0a841578eed0d763bea054c5b50866107c0a280a908be11d41f881d50b19172e43585b28b1b010c07b806700ca172c2c68eea8b97010c044841f00ca016c10f8eed1dee26341508483076e16fc0de81b503763be476a8ef10b6e270429d84e50b9620142ff841c8b97009493d809302ee25922dfc05b043e010c044807901ee0194012874b080a0c5493d8ef1012605dc4b28c08843f010c03c80f7035e036410f83a28b6b10cc0a280f7083e0334033806500b60d140548ea11d223a5422f807f09060edc0d784031d3203841508397080a139427893531d4a1124291c5b708f714f42cf4403883e02a423a81d593ae07521c4c2f50132107c1c4421f8ed249ec91f8405025a02f4201821e873f15440b7438988da02a217ac32f0132086c0a2800901ee012420f80c300ce019402d839f07120bd429181af08f6128c22f847108463c547948e9d054203840c385bf24f6101223dc1450712148c0148e7501ee169c2db852f0b6a0ecc025847b0f4a0a3223dc1af00ca117c238847b016212241418ea488f7019c032805b08f63c3c10f8e9888f706bc07b806700ca03841418e9508f63a922dac1af00ce019478a8f291e9e0a8407084f109122122291c06508463bca17ac04901320cbc1c4839f0436051400480f700ce019402d82f50a46120c2118f151de63ca479f82a1035e038467645938b6e168a291c0650a450bd60248099065e0e241cf821b028a002407b806700ca016c17a8ef71e323d2c79681af0766012c07082a1080a1cf40fc8f06872f06bc070884885eb01241db8483043610cc04c832f07120e7c0a28009083e030c17a83970b26128a1cbc433028a01942e085b70b8e14bc1cb81af037a3be21cbc72d076e120c1cb859388be108c033806500b63c54779821f1d390e5e03380650f4a3c547798f291e9e13c44cb42f5883e0bd41cb447b837a13c407082a110910e5e241841f0186128c5d4847b019e0334033806508463c547798f290e5a17fc0d780e1047a0a841cb884f0ff110ce06780cd257a02aa1c4c065005201fc1c48e750b850e26219807f00ca0e24238852388463d2a1c4c41f01860e22219c07900ca108c74e44058f0a101499c4407861a2072202c40702590e7e1978099043601241cf800887870e4c1be439f9306051420f80c300ce01940ea86bd0d761afc3078cf3073e17045ef84a3181e161c23d8c090bf6229a1cfc1d51306275a0eac41f0186129425481d50b82171c34789a483ab033c06182ee8153030c014801901510266024842b0012026402484eb0436041c0ea839f0b7a)))) (q (q (ReplayFast.packedGroup 6 0x6bc6bd4dc7a72a0b526e2c24100d5370e27585169b830edc24184169b7f00ec0364dbd818a12921a8c2f706a136ee0e4816c9b7306bc9ae812a9b6f0a7c16d4db584060aec1154db3868e105c6d8c00f002a1fea6c4c67f1b1136be22983309b5b0b0c1184dab82420c2a293c6f70a4d36a619b87c09b4f048429884de9b4b1c6c2bd8400906704645d545918b22058c90788329b4717843064da1866646ba418c33304d50eb6172873707591f7e38d88308a971f7c2a54d9f80d23342362c2a10d892bae3398aea9b3b19a43368aec9b33070404192469aa700f407c817901ba058c6a9806c9b2f06f42748d429b2b12245264d9381da01940e580d29b23021415d80d29b1f120c1db8414889b16ac0d9844c90af00f442b439d873a1cb243dc1bd10f5363621c80ed0b6e128a6c5c0e908e2028401084549b13176c32f4d8781be01ba6c2c809231a04b26c1c6ff1395360632c84568d2b056c34a4a158b0a046c50a4d7f8a62175a6bdc0dd03ae4a840364d7987d62fea525c5690a22292a6bbc4f121b935ce17b8363063935c6344873705ca1b026b6c6fd168d35ae34283eb0f3527be27280491362140c4f74c838cfa320a44ec68f1139011606d80448f7b15d43de416b8af605aa401c68d1a9d1d2e02f874a83a303a40e840198c0a200c00c4d63835e350a4f1c6e513c5358616991769abf01641fc4d5d8a5e16fa2d7c1d30ada16ba16ec29b05320b741364d5b8102021c24044f9a2b610ac7b0448f89f21b7c2474d5985861b026abc6d10da60412071c0e3014517be2ee83e50bdd35562b1856f131131ee63d85f69aa7483c3ad4d518c121b823ecc56b0fb1116e22d80aa9a9f177c2f84d379a6e311269ac29905360b7c13647bd8b321ef260ac7170e2630525b2c56116c933a61fa8ce889770f9425d84e099071a8432f4c79990632c42b58c78990715a42b78c828faf43dc3eb90a6990b1a1469a85f08a2b1454659856f190935160438d449a9b15a45804c5d98ba115a669c63d0c4a2caa0b5c16b19a526fe25f89be9a970acc15c865e9a9303142514d47818e128a6a2c3bf006d338e19f8ce29a8703dc0964c758db231d26a0ce75015534fe1e284549a7b3ce4889823b21b534ee06285a49a7304640a74cf199e22e5269bcc1906c62f62144c251051134d636e8c7e82d305a42ab42ff8dfa0bfc3704d318cf60a2a679cc6b0c4e2b9a5c1cab915960d8c56e477997061de2678cd2b04a23062458c6ff116133b62f886dd0bba177c1848113006d2e7617d82fd006d0e1637186eb07090bfe17f8301006d01860308b9c99d7189c5984ce987ca046c673c11706120bec01b4c7b87f231762ee85f08a2b15a42b58c7a89ab27cc26a89e083bf06a40d381df06f1144e62e85130a29338e08c830a98bb31cc664850f1a15144e289851118b90936031824c99ab06743964935838a168a0f2c1e51269334666890cd047e3c9a504ca1d11ce189c5044cd3898a155a668c23d048e3c42486c6e30a0e2432666c09d0531332e951879e99870acc1774bd78dde2f5a653c61b1a452b8e31886330c562b8a56cc63315b1126624c80d28fb31b8c3ec4ca58c662c62579c56915e5328628e8462993f18cc550444388861dd42c847798ef232ca5c1c5690ac2329a293c5270e19296652c86690cde19ac5c14c998ad227a2649c68708011eae3d5884699231c543898cf093770f9c5b544d1820e13424dcc9b91375321e1618a42969f0b4c5a74c7f82320c2263ac33f25e931b634285f098cf041c1844c55a3c62012629c12306110d0e29c8343230d313e19e870c989b0fbc2f94c4b8e2634aa624c5d912fd2d060a98b40987f0b0c1154c2d8bb217ca480c6ed1201305e34285f6981f46743814c0b803e00d41fc483d8bb220f228accb30a2a313a46cc5690ac633a2435c0c109511436286886b11b2302a286c50d182e303a613c5611949143664c8cb10a1a312a60bc5070a26314a209c5610825303e62d850519a5302e64f850918991bae37786eb17a1104e34a858b08253026371838497eb04945fa4c058186129a5fac58517e713845efc6df061100e60418038975707940d480e302952ea61df845697032e043368b8f8cde2da25c0cb910cf6324a5b2c58b08262eaa52dca5b0cda19bc3348b6496d7161408d853109c52d8e3428400924b1a2c4924b6185861aa25a0c1cf0345298e29c918487231d343f7839094bb15a42b08ca094b7296c648867b171d296e339867516c5147e25b851e94b3296433a86711701296668a8679171d027e02a809e925b15ac2b08c7e8f1315b43c4451f8a3e24b2525d19b0e0528d63198a2e94431a143cd4a158a6213724fbc2cb22ed27a65b5856116d9278e33c874c93bb177c2fa49d18ac615a467347798ac615a467544118ef2202a1f9c5f70be20fcc208479183a60e4234ec6e70d3913e637f84f888d311a43c885ec937319ac4dc49c3811e11a24e0c08f051126ee4dd86790cee2d8a4ddcb810cf6321a4dcc66f0cda2d824d4c9a9137229642b58a62937315b42b98c74935315bc2b4857114b92696535857318f126860e98836932f0b1c14a498d804202824bfc6fb0c15207631e862516350e961b183a4801300244bf47d98dda2072209c7d90825261e0768074834b054c0d24983858e0e424b4d32f0e05) (ReplayFast.packedGroup 6 0x55c508808b047e017406580c900460304043808100ee0214041895d005a0dac493894306ea0d8c86290491f3a438c80590e104aa094c06b803b036a03ec24185d0805b1e0c4a188b311ca055c508808b048a091c11f80cb005a0554115820d10622ee406580c1010a0bac483825121490836065802d045623940ab8a110116091c4ff86e50c6a18bc335897d142e12744f881bf106225720dfc56d06b21c5c0e9839082af021470b89ff0c3a18bc5038c83142d055645990a102ae0554042909a82af021c85141558c92022c0df8081010605547cc8f851aea0d2c0ad8f9d13be0e4c5a8895d136615c46f64155876e120c12a825300ba01dc04180d7007640fc0aa8157240d06fe02e8087010201dc042808321b23e6c82390d72186035c01d815502ae120c1db825304aa481a045c0cb010a00b40458e17037e083411683390f8e284450389431772241c12886ad06790ce610681bf01160ce437c91670df20ff41e6872923790f3634583cc87fb030425343fb9226251a1e6c86b07d2356a1b7c93704a2276219ec33d0bfa17ec863433da20e17fc8654333893a07d2106c1bf0116032c0608433066608345f7808a86670cf41b78bb91c2e02143e38a1111ca250c48382511e3a0b2c4ae83331e3d0dbe70b80cb0d510cf670b80cb0d5246e4510420d97720bba0dfc1bf041a2ee40454339921e285a106c0cb018222ac17541bf837e032c064837e837f022c0df89471256083414bcbb9121108361b18e171426021412890f9059623aa0dfc9630102021400b868d052d022e04581bf041a287a195c6d30e090836060801b041a1cbc03a853905930d0438742199ed217ac7ba420d8196032401180c106d608640b2820c84fb021c04186d104fa15d42ad42198dea08320dfc08b037e1be4060801b00ea14e4627420d9c5228320dfc9ff010a239430e862f140e285c37e8c83142206fc106895d16860ce44a1890704220944853420d819603241c0837a837f0cd417c832a811706fc045820d13f2281c3e38a030c5e236a106c1bf1402187430b88e50df236a450d41bf81160cf40df80cb005a08cc064808501063c3476b837f05923c4a0dfc5ff1419059606582188117022c06580c906fe20c41bd40bf82f60762045c33d00c6021c0408077005e006c0428083143e0dbc10681bf017e3aec7468ec31da23b342a28489076e022c3f1844f08923b4c321845f08c21914764843507f5022e15485450696205440981cd269248c490f880f02ca022c00887e4817f151c1b785f90102021404180bf1d4a3b9c792834b05520f344029271107e3c2a1e6c0871eba0edc241802f0036107420b84eb083e108c27c8f4f0a660ff205fc6f50bf2021c017801b010a020c24484f1017e3b8c791834b05520f3420e841b0766107c7a583fd0a3e27321e6c087010a3c8c0408ea1100a49c441f8f06817f17e404080830fa2201490783cd017e3a3c1a580fb101d0f363e888090eea13c424481bb010a020c9a08ed8817f17e43e89261091206ec03180cb00ee020c154884b24ca036c76d83cd0c1e1aec05f436f8bf2021c0418f431dbe0834763884b1e8d083637a820d0e6216dc383420d810e00bc6a080c90182020c10685a10b461ca42bc836f0945212e0da80fb09e236143e845478dea032c0438085066e1c24393872f1096151c4714843920a283c1288940867b0cf450f80831dc2021479080871ea6165c06580c90dea0d0438487270e521cc43978843109608347ac8dc90ab2389219eca0d1c4e388c48e861d0c36032c064802d045a232478b833d117e3b2c18a8f4106860df248ece23019600b446a822d1e2e087419b891c9c5338a430e861711c138a64fe862311a9389e4ff861d11c9157625f855c9c47020c77080851e42021c7a985970196032471187090e4e1ca4398872f109608342ac8f590cba3724712c64f13b1388e065802d0c961be435682331eb217f478b464581961aa432286ac87e71a2c1f94e218da60c0a70fc68908013876389866d0ae61d3270dc03309860cc46dd855494cb15b42b48a649c2f021404380fc81cf039c0504e0f8e2619a460447ab8cf20a2c3d585ec9c1b2d0c00b4e0b8aa24622097c0f7025d3826904882685030a046c74e0783da173a702d27b074538063ac806a9bff0a040384dfd8b4e129a6fcc43b1bef03a423c83189beb06ec6a14df3809227226f8c5e10cbd1f1e19b87c6873f03fc1cf499786aa0d8c8b1838d0492265a6f7c3631bdb1c5c1aa91768a9f0b0452143c5878a153c8ee4deb85f60c0a6f4c68d17d1379e34685f09a7f12fc69f4dc79b8a09046e340e3809e038a641c5e11905379634585f69bc71614270427b8d4209ea6f0c085057e491a113c2ad044d1cfe245873e9bbf035c0374ddd857e09b2379c6f3043a35ca6edd16306c61d5a6eccdd9048608e48664dd9a15608f484f4d238b06138a355c6e70ae21d3205fc6a9017e1aaa00ccf751ed63ddc24581f90766108400c4b279636348c5908b330c2e2ca258dcdd9164e2c7c30f8b1a964f18643158b269bb3189c31986391a1d348e6918d190c463442691c61d0c5e348a6ebc6351a310dae1b580d29b8b00fc6e24dd5848e01ca6e9c03f00d9024601d80909ba30cfc0a84dcf81f604b26e6c6331459372e07d81629b933d5c2a28f529af7)) (q (ReplayFast.packedGroup 6 0x91411c8f0e834308f477e40cb8cfa352c35186c0811b03ec3b487650ed648fc0ba87710d364d540b0407780a601d201cc5370a561672011c94701960f3414b8023007209f41448e17011a1c5429e80c906ae0bac4ac8957118e19bc510863d07960dec03b894905de068424e83eb095e1a7419a825285d7030406583cd052e09bc1758023007209f41448e17011a23ac31e82cb1426021c042825121f611145f789770926264214bc29704f90bbe4ab89491ad62532144c0230c4e23aa12ac1d30689094e28080c90b42123c38741a1925e1b8c48582f7154a28f203bc53d0102020c2b1856109f2113c03b849302360e440f481a080ef14cc19b40398046094c04680231c2e00e45dc807708be09542c188af0dc604643c183530e09095604687150046385c5dc8ad300ee159437182550e921e3c14486390196030446182ef004618e4178825111750bc60468445010e021432986b321f5095601186391772095408c8353118e0d54325407785e2265417c892500ed0be620d802285e30bc401186370c3e1a2c6f28be907d225da178c3bb004501de011891f11c2189c501403987e2385c046853d01960324060808701062ee409085d10c920bc41ba82890c9600e417c807716d223b4442844506c6056c83042f98c2e23c201cc58500710a2670b8023141e18e43684077810e02141288077132a248c2228363220102360468b5107fa02345a888d1011a2d4401186330c7a189c4e9896b1ad62752046c08d177209f601188eb0c662802046c0c101960f3401183310eda0cec13e825505d6023213ec6e302321e0c528872d12320e4447c8a7110ea2542046c3cd12c6242445b808d04fa147c1e6833106761db401186e30196032404380830eba1e5419e82890aea0dec2ad86df1332023c1fd8081010a3e9c7d1838718ce064a144c937011a1db428f80230dc61d249488081010a0cf41b791630512246213ec331067602343b6851f00461b8c3a2886304fa227c37c88970e36459417c888884fb023428f833106761db401186e3079a1d249488081010a0dac13e8953086624e4128916312360a2619a87d684fb0cc404683cd0a3e0cec011827d06d60204042828903a6252c19c808f1f46090c46342898eda157213ec331011a147c1e6876d0676008c371874d107609f447988f1110a23ec28885ba84fb0cc4046851f079a1db419d80230dc61d1c1c58289087e09f42aec6e30e9a20ec04380830b62172c2c4870f0aba29c221fc331011a0cec3b6851f00461b8c3a28863113e1be48b2843f11110cf670b833c887f008c37c86408513262c21989391142023c144427d83a6252c19c89c0811b0cc401186e301960324060827d1c2e2ee41e682f10c920dd438286390da2230c46388bb00ef0944043808100ee021404182cf011a194487c408d84a243ec82690111f4643e421f81b501f602341b283630e951c164d7899512b625044918a0f120a15bc1aa82f706c62b0a324c0c101962ee41788e170102021419a87830c9226544578843120a023c7d24649866a008c0428639118e1b4432482cf1186094487b46d19c2e23721e6c8311155095612a888d06ae2212198c6d107fa09f42bc833107991b4638280228663020c0438579010a0cc436d825b0da11c1638387048da3020c043855b0db61b4401180cb09221aa430589810c4a18dc501479b8dda2432396c0810106216a387c70f0a0e14444de470f933a142c4d147078af2125c5454705892625ac31e88d08df32d4444b80830a0e144444d87bd11411bde25685070999192e01189410c72230a324cbb91175160e48288430b0626521f8c68b07e119168b2885f22c519065a888970e360be644182f90eda008c319863d0c4e229444888a90d0a2ee441e879b124a12ac1e5833b0d3917466d088aa867324bc19c8e171772256412888f0867324bc04283390ba21904641825112b1185e447895912a2252c30b892e8673008c5a183388c83008c47e86331175185e12885828ba3008c4aa861912ad0cf60428c830679160e0438081010a020c0478fa91f0e11140ad893c8a8f1cd43ff425586ba0d7c1ac892f04aa23ba227c44f113e159424988928a3f147c2b885730ada2614299c4971345147e44b856f0ad2224c24b88a089f315942b08967092e25ba227c56d0ace2f0424b89ce8867008c04289ed1c2e320c4f3861913d50fc62c183f11ab5106e4bd863d11c10ff601189db0c7223421ddc9950c72232a1c8c391131615844c443918aca15ac4e7436b804622ec319862711fa2fbc47f433d974e008a19dc3bb0f4a2da219cc9550c66231a19bcd55133e15944c2427d84a6008a12ac02316862ee4129c25311aa18e44fe4253958e008a106c5691ab60f2c5cc41d58e3615d439641658da61b74305408b807619046ef87870ec500b6338866913fe385c5084023811600b4011815785f20cdc18140238682008c06480c101960dac0ab8087010605940ea87090dee192c13e85a50d5a23ac11f90dd2012436482390d721be17ec42541d58196030439782f31b3e23aa0b2c6f50f8205920abc33b1155055611f8247048a4272016c9430116239411f8157142200b4418805d0196032401180c1010e0204042808306d60cfc86c8f9b208e435c861900901ae00ec24183b704aa094c0ea402d91ca) (q (ReplayFast.packedGroup 6 0x3a2a116c025005600fc2d4406f853a00c4149806f0455086607980ed1ede3a2c2158dd480df0ac47bf8f7700de0a4c07a802b007e35a41868301045a17e430382a7116213147b185a51efa0b447bc865904323db2116c293053a00c411642b185260a74018822b05620be47b9432381da034a17cc3d5052501be149829d004a00ac018803f01a609b47b6822d00de3da2153c6071aa10a4e0128f6b048700fc21f42198b620a9c7b54215855e13c43028214842708ec6c34207807e0ae401184f883c700fc1e141c381ba01b2003c7b5242220343ac8417000e01c20c0c39101da3ddc0a08f6700ca00fc011842701a606047b780e103860dd416182bf1ee63dac7b681b1070e147c2ff8d330f624aa43b887cd03ba36dc2d386af0951070e7b78f771efe1acc8dc8f6904860fea0c0c06501da00fc01180d31eee34bc15c8f6b0bfe183c28f8ae08193008c032803f01da46e46c88d2f185a086420d40b7a3b6184a01fc03f1ed6147c05b8e8b02823d9c0e18f7b01921e347b18f77007e3dac17c81810525070e05b8640819302dc745803f1ed646e40d5880d03861e1c7ba8219085a18fc35780c8838702dc745803f1ed6107c21c84371ef63ddc7ba85ff0d7e13ac7b141ab8bfe3dda064c0b71d16031403a8021003a46e410c8f75019a03242548dbd07e62b7c58f842d080614dc7bd419384263da205bc03f1ed608fc0d580dd1ece07040e18f631eca3dcc18a8193016e4634002875f03c506ae103803f1ed608fc0d58f770bfe10ac6d982ad1ee606048f48072862f0d546ed4207807e3dac11f80b1040e3df42448f76840f00fc7b581ab0396081a149c3151ee509e67bc82458cb209b2103cf7319363d8a102c0e101be3d9c0a08e8a830306ac0e381cb1ec621640c08f7c83cb037c6e241e380e210ac7bb419383820f347b1403f83c63d8c01f819283c70e2c1024193840e0c5c7b381c31ee607047b2820701a203340648d651ace080c7b48f6d0696078c0f281e1158a288c55d856d06ba064c3ce87950e3e1fd413c8a9113060a4a01fce8b040e03747b4803f00d61d648f882450356071c30b8859025908c601f8f68840b05040a68f7b1ec608141868f671eee13ac17c87850f161e3490781db101a08c47be8489082108c61028323061a05047b38207039221641188203062d08c60e48f651ee63db41a5836d103e2b040e9859b1589081e7b18595078a3da410382431ede03446da86bb0b5a0a6434186a8840f3ddc068822b078a081c118897f1ee2051c7bd84eb237208646168cda8b2b0cd47b843c587e23a2a18bcf77062e3d8c1e284f11efa072c0e28f67071609121e2c0d104563d8c186822d0bf206ac098878d231a20343af838b1d1610ac038800708310c5e068822d1eee08ac18685f903563dec2138f6309d604c43c6918d101a1d7c20c86bf000e3dd403891b91d150aa62738d950b2a1dd4404420581a20814115425f801e3db420e85f91481091674583f1048a3dfc74580dd1ee606ac068805d1ad218541868f69007e36b41158db500d617e430481f71eda1d6494e91b51eee0aa422292a3062e12247bc8f7d078a0724321825f1ec9185674580dd03563da401f883500d63d943ac81c923e23df409884f11eed12368f883cc84cf3a2c1238f73070e0a8c06e8f69007e371c13782711eda080c30a82671eee17e432c83171ef1091674580dd0ca23d940e4824507e21232329cdb500fa3db2246cf7d091a23a43f48f688ca309140d58e8b00f63ddc2fd848b08560fc43a7424581a23a2c05782ab05623db47b98203038e3d8c7b28f69007e091441a864b861a08aa324c7fb0f720014700464187163a2a30bc4e51eee13c42758f7d1ef6180e0e585928ba30a7c2e5c0f31edd16c614f92231edd160e6da8f6c87f73dd41d983fa8abb0c5430187b5101a13ac35f42298bf20aec7b682b51ede0b0c7bf805f053a28ec3be86b30d3d00460dd805f062a0034932929925520044114400d8016003443e405b80b63da229fc29d056a0adc7b58f7303fa0c5410ac22923da27d2037c06f01da3a2a037c1fb1eee17e406a803f0856091403783170eb21d6c7bc92a301e61d9c7b7827110720854321837b043112d61c984b4802b004c00a812d23da088a299c809101646348ed812d0022088a28fc2391ed113e60328780891f05dc0b6444f83620a8c3dc444580fa0aa4932443f85420a9c7b7935b1ed910ce8f38072840b0814184441b9eda3da47b7829304e2090c54b436f89120dbc7be4411949a46e47ba43fd857e196435643fb8bf63dd410c84231052104431f43f1848a3da21eac3231ee10f3634d8f64877706bc7b1414182823dc211ac2351ed10e467bd838b828e3dc21bdc46d17510dd603280ed004611021b7c4831ef2021c6c9436b8a7e3d8a1a9c2411ed106a630283b30916107204dc09b03510d1634389a6867b30ec608836317a10cee5e68c3706c6303219ccb59167a0d8c5a641d781ba075a19bcaa10c4e2e320b4c57b02d1097e1a5825e86630ecc41442f9835e13ac09842f181ae1f22177c35d0ada0f52175c6a11b450a5e009841484a7094c11f82391e05094e84f82451e2106860d09073047e3ba20d0c24504723baa0aac25302aa068412981551e010a265da8bf906c6309213ecbff177e0d8c61542538486) (ReplayFast.packedGroup 6 0xad41598f7f1ed63db42fe823f1a663ddc21580068057008c0694011885620a2007cf671d1602c405d80bd0022019c0078f6b1ede3dc40158f73047e12d418691ea805702c405e80671ed60c540c94011804600fc70c802a801f003c01f806700223daa015cf671d163dbc05880bb00563dac02d8f73070e02dc186806f0b4e36e40ee80030f464a747bb842b038501be1868f67070e3a2c00780bb007e35a42d185a100de139437f84bf1eca04c48da878b03b60db47b6826d0cae26fc1908f70816f3a2c007826680b73d9c745802b00b63daa037c5cd1ef2120c7bb405b807e003c1ea837e8057003c01f80118f9e134c186837f1ee5003e16182c51ed6134c7b9400d807e00ac01280331ec63ddc02d8f65001a122c24484831efe3df47bc855108aa45ec2e68f670932124416182b9058a3dac7b78f730302134c745400d80b63d947b1806f01ea0094015803f001a3df40818011001e3dfc10d80d301e20b9c7b383971edd003e0068f7d0022016c7b28025001e0b9c7b7400f9eee003c7b58605001a3df4008822d02063d8c0378025005608d408281af06223d9a008c103001e3dac7bb8f6300de040405b81471efe18140088f73056e0af47b78f6d046a34cc3da880d090e06a47bc91791ee902de081800f1ed600347be8f771ec603d405682051ede0dd415c82b302663dfc7b6878b0c0a02da0a3c103001e3dac7b1806f01ea0b1415f8f731eda06ec18a8e028203040c0078f6b001a3df402d8f651ec601bc07a85511ef201fc08081471efe0b147b981bb02b1051e080805b1eca00347be85511ef214f4081800f1ed63ddc7b1806f0c0a004451c8f730c9e0af47b64101820600347be8f6301ea02b41028f6f06ea0ae415981331efe3db43c293530201040e0078f6b001a3df47bb8f63007e13942758f7b020608141168f6f0b6e0dd415c82b30b3e3dfc7b686050c26337c08041039eee3d8c2758f7b09ca00347be8103035e1f9c7b34103801e3dac7bb82151ee6040c15b82bd058a3dbc7b68f7f00fa07f4302823514a9040e27281cd1ec6003c7b581031ee20c3410a8f731eee13ac7bd805f00de00fc932929d044207e41c8823b028d07e60078f6b00de1fec0fc8f688443087420580730c81040e2728102842b3d8c272800f1ed60c5408141cd801a3df402d8f65004a00ac01f807f1ef2154469d80d2820700347be805b1eca00fc081807f1ef215442d24103879a3d8a007c00f001a3df415d8f6d05863dfc03e806f056a3dbc1028f6300be0b047b981bb243e073408080f5007e1d44424410180b63d947bb853d0aa21f8c7bc400f801a3df4116805b1eca3ddc7b1806f01ea00940158031007e0c447b380d3035e03b4745800f09ca13ac7bd85b70b3e15447bc807f0c99003e0068f7d00b63d947bb8f6300de03d4424824d00fe10947bc8f750aa245e2006c031001a3dac10a82c10c9600347b5821505823d8c0de8f7709e2016c7b28103020201bc07a80311ad221ec3c6880d045a4a6403e807f001e3db47bc841d0bf221c4119865b064a1b8210acf731eee03d47b1821510f61e34406923f001a3dac0de84f100be01bc1109299088a097a110c2051ede0ad41164215801a3dac1688f6f040a0c347b181bd006208bc114822a801b3d8c006831504f23dca006c2151ede3ddc1108f7f0c0a09147b181bd09e201bc07a822d001a4a6213cc2151ede3ddc1108f7f0c0a091401f830d07863dc2122cf771ec603d415982b71eda3dcc18a82f910f5088610a8f6f1ec606f47bb84f100de03d415c822d1092086e018807d00fe09e47b642159ec606f47bb84f100de03d4102821b1efe21240188214843708147b181bd1eee13c403782198c0a08d4082421580fa01fc7b68f79057e0912082c3471b62107202dc05b0209051e0a38e8a80b7016c7bf80250056059e01f8e18820b3d8c0828f6b042a0c547b9830d1ede059c01f837e842b3dbc0b381051ed63ddc7b18025005600fc10a8f7304320dbc06980f11d161f3c7b342199ede08141f9421582ce04147b58f63004a00ac01f80d301da03c474584d31ecd059e102805b1efe04147b581531aae3d8c0da8f7700de03d401f82c5057e3dcc7b68315069608841f98167091214f47be85a50b42130495d405b820a3dac7b181b500f63ddc245805b04323ddc0828f6b0c0a3d8c0da80f5007e0acc15b8f6d1ee607f429f834b062a085427284eb0fc23df47bd87ad241e148c0b34219845a3ddc24581051ed63d8c0da807b0432016e02d8f6e84333d8c0828f6b04363dc418a8f730432078a10dc3fb1eed08667bb848b1ec606d403d806f01ea0c34116874a820b00c410c8105040a086c7b7410582a60864082803105620fca180c5b70b3d04167bb8025005600c401f848b09123dfc7be82c30466034c1808105098a130469d42198062086416083d504550fee24583f39ec601ec0da83cd81ea01bc3a5421982a63ddc7b18025005600fc1e682c3045a034c078821901e603b47b387591ede47c434d830d04cd0f366ab81650c160f1636d810487230f0c7b743759ec60094015803f03d603cc7b98d2f062a3daa17cd1ed0c250b4615a80310c950ac6186822e84431e5c0ed93490f264aa40fe83150fca0884165836c80b70814302805a854f03c47b34293807e08f411f8f6f09f2))))) (q (q (q (ReplayFast.packedGroup 6 0x21c46ee860c823f1bbc5df41118222047c01b40bf835a02fa156c0f10009057637d815c855706b46a941bb808206ea153c4511c350a8e2418c12845b14c4116421b8e72086a150c68f0fbd0a4e07983288523035c6df428b89ce365213dc51d08c909e633e827a84e31c6436686d50c221a92136c6d50d9a182a133c6e71201097e3448d34849b0d743c442478cee11a2122c5a71931090e318881c821b039408640b98aa202e205fc0d9017d09060da8dce812309cc0484239838e217211ac423066107fe0ff81508137048404d423383a60bba118c74925220d42116c11f07da137a114c5d9167e2d8430542278dce1022111c739102e1162110c3cb09a1086e2c08e0684330d746b040b78e6e02da10acd271a5a1a4c695421386be023c2b9916b0515081e2e48810840b0c0c369870a84071f4c18e41fd8cfe103a0fcc00d0db636ba0f1c50b08dd07760d781d883b70fa46f241d786be0d645a540b18a2e209c3df92090f46105405d80b103b1073624485ab09ce1054704851683870d8c60f41bb885e113495081c2835703e442b41a9877a00a20b7c0ff02dd064e02a80a083032b9c3198c6480e71cac03986b10611059e39a813282bb14a427d4003800616340ae86310c4a343a0aec58d1a3217a42c68ca682b3011c06c817b10de058a0a3c68906890506343873522d104ce38c874282631a8c06941279c421c32089cb9d0611041658585f2820717646264101866a09aa07ac471267503260438960817307242cf40b785ca0ea2059c0f30951026e290846280e70f941fa84d919cd018617e81130611016e1f38d22807f0fac26f86db17f500a634685f480330d6c4f1400f994a33f2006c45304b5002e0938308800f23646138cb0800b0b140ae400387121fe41e08c6e80030014186800b1ed6000400185d10b0500160058f6b1ec6006474580050002000c06a800d007e001c7b7829f05463db47b98f77040610ac6ea800f091a1d62007c9650cca0de42bd809a8017000400180c3048500060008f771ec6000c00c848b091203c47bf800f1ef90006000800300323a2c7b482410b9500060398000800b03c40014001805200147b580010006035400c8e8b00ba08c45bd40019ec6000c06a80c700323a2c006803f1ad201f403f807b016600040058f6d1ef23d94035820312ca1d64332887106f247c4341854d0256026c1ce884e800b147c0148f630006035400c8e8b00ba35946b380071ede016c1c080050eb21d7c3b080610ee248d47b382d505b606bc0eb81dd0cea1ee42b6835f00f62e8a002c51f0006035400c8e8b00d601cc000800480c30e547b8405b8a3e00a47b1800300b60184002407380063d8c030c1af054d00160038f6f0a3e3d8c00180d500323a2c02e87b924ca2dec030875925520014039822308163dda02dcf630006035400c8e8b00fa01ec0598f6d1eca101c8f540298006172c00c8e8b06a6006474582311ec63dcc0dd80191d16017400180d516f63da40148f631ee60064745824100b63dac18a88bc80b7194c014c0291ee500ae2dc8e0a8053000c2e5802900f63d94005830d1ec6000c00c8e8b001a00fc0788f67070e123c9874029861a3d8c0dd800301aa0064745805d0f7249943cf923f1ec606ec00180191d16003401f80f101e63d9c7b7869b070e3d9424781d6800f03cc001cf77000e02ec00140079ec6000c00c8e8b000e00ac7b5823b054217fc102831308523dec0d7805b1ecd000e003802b1ed60a8400c8e8b0476081401f8f631ee200a42fc80b71efe008c215810109123df400785bd0172000c7b984410b46051468687c4800708ec18a82270f6248448c68759138a000c10940b989d605147bd40b780323a2c003802b1ed63d8c150823b040a00fc39f848b043210a427284f11ef6164c7be4029800e00ac7b582a100323a2c11d820500ba00a47bf86050916282c32440299ec6001c0158f6b05420064745823b040a00fc2ff842b14161b143f687eb1ef23df400780291eda10cc69940299bc21a6432c802912ea124c22b402b80560aec7b682c31efe001c10280191d16091c3598f69017202dc321864f0f9a3de494e837b05223dd205ec45f089500ae033803f005502de14f80c8800f001c7b7406f894a01bc254868f06e500566da8298800f008c05e81ab00323a2c00380671ed608fc46b800700ce0cac00a80b70dfa0cb41c980671276183a05bcf71000e005406781e2802b006474580671ed608fc00a8f73055a02da003c0191d160fc40118007017b02f47b5400781ea3dfc01180191d1600fc15780d3000e3ddc245810188560c4a07ac02302cd00660768f7701ea3dac2ff80191efe008c032803f02023dbc11e91b901a63dd415f82c508463db47b9838b1ef615747b141018032081c7bf40f580323dfc0118065007e0b0c1914019803217ec7bb40c984e20b5a00cd1b907163dec0648f6b1ed208e400c40c98192282c7bb848b23723dd421183b3082e20340768063004605047b3803f14823db415583bb243e08146978f6e81931a44064860e817b00fc91140b79ec606ec1b5406f894a15fc25440159eee03747b38f63002a13ac7bd805b828a3dc200acf63004608147b7803f00d2001c7bb842b016202b4057877700ce3dac14985ff002a14cc20b40079d1608147b780b10572) (ReplayFast.packedGroup 6 0x73c15e8928804f0684024833f06c2009c09f872500922f8c032c6d30fb9009e024833f00ce019486d823f1e7100960f3836100920cfc01381a103ea078c0668067004a168c181816d0dbe155c26a90dd046e42ca013c1ff0092019419f80271ddd07fe0fa81a103fe078c0668065004a04e40a2830502da1b7c2d1855709aa3cea0ffc1a103ea04fc0328049067e3ce209fc9ef1be5009e0fa81a1019a168c0e7804900ca009c19f8148804f073c0fa81ff027e2e7c1f889c907e2009c033806519a218e44eb89c683ff01240328dd083eb1c940d0858913e60124294833f17c6102437481cf143a292c4da41e380920cfc0f1415582aa0c220d0c1a103cf0cfc02441a18a6a06820f1c04900ca079c20241a1809201940f9815082ab1b7c2df40c38aee1522024c049066a030c0044137871240aa061c0c302aa26d4032853103c5030e0ff8049026e033406181f505b606840aa89ad0092233431c8341136106864af81ff02aa0c5444a806700ca233424e89f32306074c0d043158a6207fc06680c300ca04840a581f505b72f7c6ae42c78a6208868d086df073507fe0aa811906121b7c50a89b482ab24a411081ff05b60c5408c83090dbe1b4c0aa85010a0e13ec27941558dde0b1c381832b0bd20552195c8690f6621843ed895f0666231446088d3065622e2199c8690f6621843ed895f05a60b2c49f89fb12060cae3468996862b0b6c0ff82c70442046418486dd18da0556033806502aa0cac469861911ad0bce04e868f053507fe0ff89290442287437782f3039e07a44f985690a220fec38142f38dde257c08c80650296140438188690f660bcc1c6836312890bce4af835512890886494822105b60ccc1be88b5062a140406780c300ce0194179815511be233c30f8d0d0f8a235a18ac95f06ba1bbc06780c300ce45944b4886903a61ecc4f9838d0a6a0bcc868831520310df6199895f05b60884494850722ca21a43d9837d13e60e3c1ae8790871f22b4602862b0c3e228c49288a686fb0b6c49485070666088429a89e5019e033403390d120320c541be911686670884473895f05a62862193c0ad00d90b6e0ff8a1c844307fc50e88b512520884288849d13e508862b882db22ca21844108065064e088421d42db85b622d2193c0cd01860194199814a85b7257c2b885010a6a45944f9886703a616ca15ec3fb22c907fe1a0804883c704840a5414f86aa0af2024c2db12be07fc19389f3079a053c4cd80490dda078c43387a7071e22540e984030b5d0e3e032840513e6266c0f188690f66073c3c18911071e24c20a7c3270012033406185290812053c08c81f4879b002406680c300ca14c40a78151023607d2193c2db136a002429a832683ff0b6c00481ff13620d8629883278242053a16dc1ff143a0f344f9895f098e002403380650a6a053c0a881070232073c19382db0a0e11bc1f4901f21b6218418a882107ce221a16dc0090a6a053c08c836105b61c944e542db92be272c2c4859905b50d8608c895f06ba0d54445432780ca00241e689f30a6a05440e7814f020e257c0338327168e0d846c183e98a0e11bc430886910421ecc8d586f6879b257c00480650ad214441e681cf03a610240a48407020e0fa21e6c3cd0a22169c00484170f062d1c3748a4b0807460c843900109e2106a1e6c51112be00242018411082e0f3448a870310d21ecc499838f86aa0d8c1c7441b92be019c03291831132400484390791dde0d7453a8968882f14442b485290e4a053c2c4810717b91046201895f0012073c0e98407081301942948150880f019444c840582320522201c5110ad2019423784ad10c220842668107180215a4288846f07f716cc43343f3836607621f8c0651d8a13c479a43e988de1d4c37b43e78ae21bda1f2c3e5215d07fe00480cd0186019429c8d3903fd0f9630290b487bb0e2481443d58242263a1e6c6ed0dde24521e2c3c5079a344431a8c68879b18a430e8c62878b2b94590861b1651059636e86d30db21b7c3088c8702c9053e032814e8787048425843c18b0a138a1ddc05100e90e76041888085bb191c16e4397872e2b8c2028c610c7a2c7a1cbc39718de375c5994397880610143178ae4872b0b2c62143938a0e33721c8c2cb05a62e4a1c5c6e50dce32da08fc6ed023d0e261c484f109d2451a1c4d14909d6453a1bcc4c900960f721b9c4c506e50dd60f4858103450dce261803686df144457e436d8a0e1444581436b867e0e9a1a9cb33153e0b3c56d435198662b64620434f88fe0c621a6c71718310d1e34185e704c6197a1a2c4e904810cc602983fe865326942b8856f14c10a7e212832880fb01f414f9264865b2ab455b851115510ca63e580411bfd0c9615193591b1d0c8e34685f71006264a190c4e709d2409218ec6d30dba1832189c313191619ec5c243138cf219dc5b3405b8a62016a101c203071d05f61b1817d0de50c461b191b3057907f61f481fc85f328d454142db928a24a44da88b513c20d8c16d42ef84c21972173c6dd07890b6e2b8815b095e0b6a16bc2d70f450b6e2a5835085af48fc12042d581ae0d32168c56d13410b066968b3705a6311215ec36306a10aee536856d19650ade66385691a110ad6694866b1a350ac6619866b18790abe1a8834f048247b469942098dba1b4c36c86df0412)) (q (ReplayFast.packedGroup 6 0x60424f84930d12040405b82df0d7609b4072825f0142005430740e58dbe1b4c521831c816f127c2498689052a082412f80e4803b0604007801d06fa02dc080811f82ca31fa08ac37d003b008c00e40b7801e0604011801d03021274007803f016d0396050829a816f0be41f4835d074900fe19f80b6803b0c8c088810f061100660b286db0c2236d4184830302760a62007c181093a060401f8019003a148c5c08515182a003c08080e5070a101c3138aa106ae2b2a00ec685004635e41f5801d0db6045419741118dba0bec17e82af17f500fe0c0849d0296060400c803f0a02047a01fc0230d0a35e42f78111007d052e08f800f01c9047e0078181055a10b42b68493055a047c1af8336823f2e0408086eb070a10ec675849a81cb10b4288841c80330df4007c181093a06041d48019001e1404249812503be047c07180e50295047e1e08a3f03bd003e1d480190b0a06046b58101079a0494650811f082e1c0c43087db137230540c084c1001e0fc427c83e90a7e155c60483a112590f361d480191376060200ccbef0302127400c43ab986215a461240198032003c2b4840283970eac0e584fe8033152400c432d86060c2c0918304803300645f783cc8033105c00c8bef182a26e42a5832d0dde3024260c3f106ae14fa20bcce307510f3626f800e80330f340c089250032105c26a835709c5105e1ad83550a6500661e68181124a152c19683e90032003a196c6e3082e138428f8a3d06ae1b1c19640198806144400c43cd8d0e0ea439b8c7522e90e961d282f887532fbc1e640198dde3054604916510c20ea400c866b17210f3617c8181093a148426083cd03021b8c2a5855d0242016c4dc83e905a2003a2aec4c10749155e0908d7e89830d7c1ae84c10c662d4a2a5c101067618cc1f4853f06c62ae22a4c49d0301135655d863317c10e9608083e9001e100c0e985110a7e0e9426a453f959618cc606432d879a0404380841709c219bc5e68c090c660cb2299ca910c662d12291c4930301148619f810102ca0c0a28fc101154618cc5cd44f982021352243c71317a911fe243857108fd13ce37d8b3e877b29941de8ca889c72d4c3198a9289c3040459c8633151d057625b815c89bf144420144d5957218cc5e643cd8e26253c1e6441782022f243198ab28303060420b43b98d220ee221dc6e30e0610ec43044d38ad23022268c57d0135132e2658a5f0aca29ca265c5730ace32020c0c181099631c431c8ae6899b13341aa835b169113365aa835717c9132e0c086370c7a2cd2262c5710ade297a261c6c9099513061af835d152512f62b8856914f906065f78180875330dc68b8b87181a094432241f582ca1f720f0c73707520eac0f081f4848b09144f4856316f1123e2478627197512d61ad8355152218e45a4445988b218e43138c38895f12bc313861f1b3a2cb2257c4af1a3e19b4647436186c21552257c6690ce6323224dc7131a4112663898d28891f2be430f8afc891b123430f8af90a0e2c12246cafd0a0e2c1a243cae90ae6289a23fc56f1449104656b8acd159e104456842298de208a2234c62717111026234836f0c3e1024588436f86de2c52234c6390c4e33fc2888cba88cb008c2f981050bba0442231c6271a49116659a861f15a911163898b308883110431c8627197615a467f4441887e187c588856915f110fe58a856915f90fee1ab8a9286db327431c836d07f50ab651786271511007600e82ac88771c4c3a68e1d171d045608a8de288670fac5b5442d9a02189c58c441d997a189c58042ad804617dc2f883f5065d02de2e180231ae20ab405b41118bbe044220dc49b01a5105e6698cf288231c4c3cd44098a222be2203cb8d06ae30421bec37d1646189c689437d8c3218cc5954243806a0992067c243019e090c1be8ade880b05340a88051130d0bae64186a105d635c4331413b827637e2201cb010c6632e21fdcaf10a162bd212fc01f0612015412f43f1993e2e1a1f4cadd0c6630da0c0c1810c7a18c459143e78396034a1e4c3c90c6618ac59a42138cf6084a1e6c7131a2d0f2668d863916450ef6532857114ed0e7665a863915ed0e6e1ae86aa871f060463943898e362132111c73b22e9086e6da860e82bf1ce40af41ed83da2df4111821a83870e245d2838903862f6a1c4cbf106c62eb21bec62718bd0dce09089b683bf16142eb84dd097a077a1b8c251062d0026004839c86c300241b9411180120442191c00906450ab600482ac8473002411c42238012088a089c009022506a600481a8819300240644073801201ca098c00902610d0e0048a328667002470c40058012001217fc00905fd0cbe00483bc865700246cc431f801233b218ac0091a890c160048b9c85c3002467442db8012339a15ec009065d0abe0048992847f00244d5420380124d12077c00901dd07fe004844083d700240f541f580120b82069c00901a500de004803683cf074c1e441e3823220620d0c21d040505b63478ccc827f0d5417b83630dde35cc13382af063d033e319861915c103362a28c50814f029c4bc805509c1025e004809680931a043ef4025808203744284009804a00241a1804880cf1a343f940278d160dc2012c8e70012012419f80251ada2822012c0cd00920cfc0138a1d0a0200942af8729034227cc067837f0756) (q (ReplayFast.packedGroup 6 0x47409e80e71e7a408c7db80dd035e366c16a4229840a34b208bc33f16ee1a3408b82e312da0fe41df834f18160b72102c33f0e7214dc1024209841231cc696863b166d08863168d1c80cb0cfc032828684131ccc19f820901660eba104c1ef0951039610a80e483d30f44235411782262ee45bb8303023a045a0f3c1190225021604280810531077e32a8f1083b7124c1c741138d1e0c2408986dd2485044e5dc830902261b7444e41a983d2078a005c12100150606297822082970d8c97f413f89762fcc1fa82da827715bc5af410397722ddc18183e107de0c12005c1031772002c18484bb07ea0c1208bc3e306090396352913e80532ee434685f10dba314c18f400b822e039401486dd0015033e06783c48123035c04840b7816e2fd2092c579054d048e371838a823f01745bd408d836e023208dc1b90b210456070844e820b12241544103977201ca072cbb9035102de5db82e080c31a242a3401d997215a467e401993a22974656400f80320074007833f00cd005611e9112801f007400a800f00c202dc1af8ce304d9018608081650fba007600c8015001e060400e868d004637a422c85f706ba0fbc030826c816f0c8c30f86391531007600a800f099a18e425a83fb1575006612a8122802b040400c861f0c7200545588101002a121c0c080e5001e006430f8639016e007449282ad15522a9c3cd8aaa81cb0af405b4015802a02de12a8018802b00540c080b707d630b200ac101016e059400a8c7f020502de0c0829b003218e400781810c3e007400a8b250e261bbc09d401d8cd22c944928294802b060414d80190c72187c0c08015003a2caa030c80300c20abc0d4401d8b0207a408c8275020a14d44928de91066028a00ac0190c72187c00a8b2a8033003c00c825f0202003c08a8019030202dc00e843305f22f144928baf0ad6039200ec115057a040a00cc11f00320454007818102961c4c15a801d0dde076c08d91a300b604943ec813e83b7007415884d303cd047e00c86ef030204040ed82c7023e045400782670e2604ee2208409181100663778115001e0604371820903be0064090855700b6324426585e30e9a2184381815d0275077e0ef8209822a0af408186e303b6099c389800f04da045416f856d0e9a218437784090e05045608a84d1001e040438082fd0412047c5934209801e0454114820885fb0054007820988c62cd208ac1150247003c1048b34822b04040078bd7030214d40ed8115023207a42c0822104ea04145d58123124a37a405141238302003c17e848f04ce1c4c3cd8491065d045600786e303b60af400a811504da123c13387030ae21c4c68340e5801e076c6f484991812003c24c81010dc61b0c37780e517a62cec5d083b9189104161f7812302090cbe5768627191d0c8e2348a9c85bf2c543138cfe857b060414dc3eb08c9099e0078b2d0c4e347a0edc00f0302099c0ed84ae84cf24946f48a5a827f2bb43198c88824b2c1c3198cd6802b17e4007818102021b8c0928de9124a296c0fa8229002a18e4222847f0e3e1ebc208813f15522bec54a83a1157d04fe371871f0f5e1d541338aab027e2b0200ac1010302003c092822903ea37a44928bd70932005452d86e30e3e30243d7829a84531bec114429b8536141c65f8bb318462dbc1d08bf685372eec6708c2916e60e845fe4125824a095631c862b16450496080800f03ea049416f857103cf32d43198afc824b003c08181810932097c2fc87010dc60d44092871f0eaa1ebc68d863315fa04fc56441258922178a081c00f030204043718023024a0a6c6f4892514b6040c12a863902ca079c37d8c4909e61a44161822b0062353c0fa8c2d0e460f2c15e83090956041c22287450e9a208c42a84cf0d6a2a541678ace83cf04040b287dd001e060414d836d04aa18e44928de914b6049437183230fe21d143898b1314562b5c0f38a9a86470404431846f22ca2aaa12ac181053624946f48103001e296c09281010dc6008c19186fb189213cc0b282c3045600c46a781f5185a1c8c1e582bd061212ac25f810719221c7c3a2879d1046133c5fb8caf14d2308c12a8ca28647040400780e5193a060414d89251bd2296c092849918110a6e092800f0202006431c862b161e2c741ce8aaf0a220a6a00cc125001e097c377814b0e260ac400c8c08856300741b785110c6632d200ec01d19f1052e0078d150c662cb200cc00f04be1bbc09281810202199c52c8323073a33e40a585110df614a400c84f50b12303a0a5c00f04be0c8c67c839d024a327466b916510c2219c41087a70966041c0a584b105610c8e00786330cd62cb2136c26d0c3e18e451442fd99ba189c583418f82a6063a17ccbc50a222eca16fcdcd14fd0496007818113520b7c09289250c560ef216fc1250c3e0b7c2b4857114f10b7e655856d14cd00562628014855b31245b084f285371bbc70742958cd22baa136ca2d0c4e2a1a05bc101016e2ad212fc101179618cc55a42098c66346a09dc13b0c662c542858b0683bf003c58d414b99f216ec53f413b99f2142c66b4125824a29a42b68cae824b15a42b88a7a822b123431383931975039637686ef177502de3138bce803b18cc58a401598ee15cc534400f8302005408a800e802b00740c08023002a16140928bf307da0f7c16d4015801e) (ReplayFast.packedGroup 6 0x14ec70a8c93095108f600c823d027a128c272825b21ad097e09c907884b73c4423c8f9b08da436421580f2847b139486b90db047a3c44122825188f211b47cd816d21b1091600c84a2847b016400c807483b7315c21481da844701dc0a842059c1214620edc0751e2105b621480f282bf0904823413b885213ac079c281052103c609a907881d303ec80440d582f6411a00cc0f301da4334788801903ca427a00cc0ed003201f6788842b21ad006600c80ed01e2054201dc5ab21b900660789079003a435c3af87710eb247c400c90df01da3c4402e80f120f203a47cd80f3219a035401d848304ee43642db807d09ca402412085cd208d01f62db86030172434c823838704d100ee3ac9209253a01e408a807d21a6430c01d84e50c06047e86e80fd850e402201dc4150f96363c1d890d521b211b46c0401981e241e400c801d835e402200cd0d7091603cc86682a501da3c440748f9b007601e406a811f01da03cc668400f9a9e30fa003c0fd0446001c00c8251027605b418b82cb001e057c21f400f803a003c12d415f8a2a1a1c003822302da006412883170596057c6d28204803304ec00e800f0a2a057c00c81db04da1a1c6d2413b844605b4357800704de0074186813b001e0ddc07e82cf06c60c5c128826d05da082e1a0910c81fb04ec1d5401d8a2a1a04003826f047a1de4229801d0bb603f41058096847b1de428a8453047a09e4122861d04cd08f611182b702da145409d80070e3a0eac167811786c61d5c08b416d82da08f2122cd010ad232f2111cc070ad22fe20edccbf0ad2340a003c0070277338c0af40078276097c0af825518f2079c0038cb70ad233ea003c25502be31e434781e7000e1c6c111825b0c6a076a09dc13b04bd05b63c1815e827704ec28a816d02bd08f65da8569178d04ee397813b02be157c70f86d9100d04ee0af8245071204ea115ce411bd906460c68191039e023c1d68b8a826f339409b83dc842f139c210828b10121dcc28d40ab8aa2115201ac53d0b3900ce0108987042e02ac0108033006a0c542cb84230b1d02ae15780aa842f00844c38035042e31c436a86cd0e3208ac13885e50c1a11ea115c6970456150c16186b30bc9085e0108987061e00844c38035056213bc11e8217055908f60108987006a0ac427786d50d9a08f4667831b092a15042cb81c3069618442ff82e50faa09445ad423d8042261c2a1823d15cd0ac639087230d2e356411542178daa1b3410b8610855f000c1bb42ad972e2af410e8bec85531bd417a4001800201b2153c6850de2317214bc06300fe120c932429586b627da03ec0db00f90a1e8f8920909e2122414b825c826f0c8409b4277a1ae122486e42758d1a2772136ccc10ad2341212dcb170ad22bfa102c20515ea158c58442058ac22bca0b6c16d05e60acc47a404984b6012209dc20502762db2133cd4d1631097e5bf856916e108be38c822e84b7114c2bc8a8b097e2a1422381c90d021ae4177841a84ab003c080820906fa033c1e4422f8bc20bfa012c05d004905660d6815884530c541b0421b9042086a113c27d0386102c19e422183a6306a10dc4c30e9908562b989c283ab1cd40ea42098de2003a08ec11d06a507be1ae82d0823b0e44620839103dd043e087811d006d08162b5856916b907e61aa831083df0b345ab41e99bd608ba0f0c67f1a9e08ba0e5c1cb149e0d645f341d78dca20ba0e5c35d06aa29120afc4bd0575045e0a791630492054c0fc40c181822d5c0608116827f0d543a6871f0fde1ebc4cb40eb81d60d5c1ad8be681d72d2c1aa8b56816702cc0758d18824b301c6188363178d045e1ae8a3681d719c433b8c94812f1a0412d80970c8d03061af835b149d02ce3398671191501be38a87171805009e6858cf70b163392001c33f004e338c03781f300de0cfc001852502a101be19f830f10620cfc037873701d61a1c3ef800306160c0c36f86d3022e13fc0e585a080df01bc075833f00060c2c18186df0da6045c08e84ff060a04940598621074d01be06080171c1a01ba075c0eb0941045e09c84fa81d703ac17484a281d71cdc19f83af03de128a073c3090dba379a072c35f011e34c2054c0f7015101ce039813e8007338c1e18002819f1a8410d8c82816b02d42fe85ff226902d686b85fb21bd000e05a80030fba019437886d305d6033a05ac00300ca1bc41cb4097857e0992002c65f0cba021c04b4003867e009c19f800310620c0c36982fb05ea02d40f7833f060620c470686dd18da1b4c17a86d90dbe033c0f0854f000a0c7205ac737075e054434b853b092e1af4146871b267602d2063d09f1f3609dc86140c587760c2a001c0c500060cfc41887dd05f61b4c1438165045e094c0078b2e818b0cfc0134003801e0e04001402784d60c2c028813500ea031c06280eb06fe0daa000c03d00760002001c209040a000c6398205004e045c6644027867e1ce40af82050452088472d80e5004e17641948cc9151a33941858107023a039c0eb41178a0a3392001c209040a31cc1048229040a000c11085d9151a1404102833f02be1ce4389830b020e047409e830f004e0ca466486e701ce075c63e81e916e9039e073833f16ee1a3408b8c0b1bba0a620ebc4ad0cd21c4c0eb822680070cfc0af81f30b4e08543528e5f2116000c013863b0616)))) (q (q (ReplayFast.packedGroup 6 0x430a026c0251faa03e424484e7023614f48bc90d5008b0a2c62a8864808313c4804402f82863c42012d0d720120134012802f21b6010486a842109d601142488c56808b00bc0268019008a01547cd809f0d1e009470a918109ed0156026802f21b6010486a8421008a00942d38491201213ac62b84f70b32166c2de816f20f20154823404da012013486c8483003201140c98f9b00824354230802f21b6108427587cb064a202429e918d0482411c07f8172809b006402281931f3600bc86d80250b4e4024275804d04ee16f483c8055073e411a02ac2d7017d013601790db0082435421080250b4e13ac3e588090ee6095428d4047838e434a020c02f21b6011486b8df71f36010486c808b1e2205b427590088083435c01790db23723c4421491b91e220efc236837b008a37dc7cd90d700b20a443af87730082131c37883fe808300bc86d80250b4e370c804402f808e435c0128045027a17242e085b720f2437402090d500b237dc26b8f9b0a4a14dc80484f104b6357c8cc8c0b005e08a412a817301aa29ba020c0250b9241e42db90dd027a3c4406e90d7084a010403680fd0eb1011e29a8024808b025486a80451f36066c83c8199208e06b401281770b4e013478880dd008e0762026c13d21b6025486a80451f36066482380250b02385486b8421009a11c4248847d21b2460486e855909ee139c066404d812a43541d9813d21b6018c0228f9b033641e40cc9047035a01ec02a8177004a006470a80a3016a05c44b89181213e430c86e804d03f60a2c40280e90e7902d613785a71c2a433407081d90f4649843d4828b21ba460484f828f009a430c6ec81fb10e502560228f9b033641e40cc9047035a01540bb8025012a46e47884095a1ae169c70a80dd03b21e8c94e909f1ba6079421490cd21b605c414640458172411c05a9079012a3c4402290d5004a160400c8e15017a436c26b84350b8e0a3423b83f70d96129205ec08301ae05dc2d3801921ae10a4148875b0ebe49ec3b881d9089a06c486e90d3047207ac048d0c30122433205cc0b5011200942c081a4816b011486a8177004a06548239009036a16f42e490dd21b60d143c2920f1b9614f42a2917921b1025602290d50117006409e8437026a088a022c04501ae03640788f10808b009402290db201204f40bb85a71e22172483c81dd008f099c3d14045a01203ec012850103da05dc0238809008a435a023c177004a169c8c6877104820774823819520f101161d98421008e169c1458419082a363c86e85f90176122c86c85bd21be41e4100826f0526433413983fd218500ee14880d70819009608c803b003200942388192804b00ec04380b921aa009420f8121000e041c7088e131f360114788813d21b6435c80484eb026a41e406c909f0bd6022c2498c17103609546458b2119b233ec54084671bb234fc27b81d302f606243ae86bb03d62ec461a8795016a0642045d09f0bd60ecc7cd80470032129c22f83db0ffa200490487691052106404a90df0bf21a64063404580d2094c05c90d5004a107c7cd82910eb649ec00c909f0bd6022c22f849305e2011413780c719864332045c4a704aa1abc045403ba012436405e803b21b502f605c90d5027a3c4486b8483017a094c14f40bda1ae017c27284f1017a4372079c0410046017c00c80dd035e35ec9ba875902ea1ee4301829d21a6034c1b281c910da411a05ec02521ae120c05c90d5027a3c4402083b500fe107c00c80f30eb248243db8dc10bf202d430190d3027241e408a90cd268e1aec32180bd094d00ee804803b01f713ac86b403ba012436405c90d5004a107c07d90d71b1e2014404927b231a0904823803b02ee06540cc90791f36011c06c8a048077009420f90d71b1e20248c68241208e02e486a813520f200ec22f8461044a3e6a01dc025083e363c4048773064a14f412a816f0a36072401d40fb8a02402405c90d5004a107c788804101e61d648f88241208e04240a840f39e2201c612980708173009420f812100b210d421b90db1e22435c80484eb017243640798d8f1f3620246fb918d0332057a05ccf1121ae436c80484eb04a200641df84a7054e0ffa009d20923e21054009812c804b085c12f8217027a3c440ed90d5028e02e421880248173076c86a801908be064c1268f9a804b085c0a38003201208f42958c57004a311c1108a52804b076c86a802500730ecc86b402589ca435c10b813d1e22076c86a804101ba01b43ac87b7047a0a1c86e80390a7a15e41518a8b21b202e42289047021e01ec07d81f70049051e0e7823d042e006470a813d1e2203741368269033e12a40a3840084d3076c86a8217027a3c44020817704d109b60ed90d5042e04f4788804102ee0664134cf9b049a024c3b48267a53a4dd2126c01908be11846a48d470686436211ec2170a02076c86a81210a7604e4272813d20f23c4480480dd008208f4036875923e2090408381190006095460e8c5b049a295a11ec217027a3c440ed8920842f048410b851321b5085e10b823d04d1085e86e8217047b292439780190951085e38090db03b6435411e821720f108f609a8f11201210bc2748c56842f076c86a85ab042e435a0edc01900b2435c11e826721b609b486e84e703b509b6133823d04d324d420242678242091423a8019047a) (ReplayFast.packedGroup 6 0x358a000c0251faa00dc86a804b000a006470a80011f3611c42e48207094e435c20f84390022034401790df005608d2017c471010e1ae435b813119aa263422b402b9e2220343b18070802300140008f9b08e2081c20f90d7006e43540128fd50032032419590dd04ee411c80484f101f200e412e4001800a050c00880891e22035c78884e5006e43540128fd521ae25cc0008759241247c43e580bb008d004601b8005028625cc0128005006e3f54015904702fe050c78890d50096021c01d86d708be09bc008402b80f200140128fd5201203dc01590dd037a0cac14e90d704ee13c401788488087097427880398f1a20343e54037812200160218f9b0072013c00c8383000a437486d90d7004a3f5401b904701f2010c7cd8177008a02f486a4039800a437401b904700863e6c86d80191c2a3c4403580df01ba433483c847121ae10a401c8177033a01344eb8dfc8073139c0128fd51bee095486a84c9040a0a2a002c0431f3611c40128fd5006e411c07c80431f36436c00c808b21aa001405280a301c605dc0108f1110ca06ac22a877b015a14f44204005804a3f5404590d5009600dc82380f900f6010c7cd90db003209bc0028021009e115422b8f11213e14f4321805d085e0aac83c80c9053a098486181fb04b21eec01c8740800b022c86a80251faa00dc82380f900863e6c86d8019014205dc432877b02ea014c83c819d000a4cec29e8163036a4022002c6830c8605dc8238087004a00640d180c904c2430c1e790d303fe197c17380048117010c05e8f9a806f010c7cd80191c2a11c404590dd0126153401b8177044a02843538f1100d6008406f80dd08ae433483c86830252171441540378126154c70a801900863e6c04590dd08e2436c01b8169038208946fb90791e2206ec86a40378126153401285d71c2a00640218f9b0116437423890db1faa0d0c01b822501421a9c6fb8f1100d6008486a825501be115c2648a6b219a1a0c3008e1f146100de0498e150032010c7cd808b21ba11c486d8087032e05ac83c81b3012a115c01b8f1101ba01aa01bc643053a013c071803704de09840fb83472186096466580b4812b16ac0128fd507620efc86a90d70992108427380b08127385400c80431f36022c86e847121b600947ea8d8b148e11540cb90d521ae0ec483c84c908420732045c4710aa2072405580f50042028c34191810b41010e021907900a7025486d4043a1b6021c0128fd500863c4406b90d708520a44029904702fe06ac045809f21a9014e0218f1121b6435c21482910ebe1dcc3ad876f0eb2482404990dd004a3f542a8917904ae435427284c907661afc28c861906f1010e012805321ae436c804842121ae0ecc0128fd50992073c0218e111c2603dc27580bf018e293405d80a8818f1324021880510121dbc8f1877307b2219428b856b08ce062c8d240bf9b2e463c14540939e22035c035402f81ae00ba035d0db004a3f54788803d04a601ac3ac91f11b2e4022046c05f004a3f54021801901261fdc046829d07ce434a05ec01908e60c6404383bf0659024621a846d0012081c83c408b804a3f540bf80f90eb21d6c0ba927b0116058a008c0251faa411c0bf8f1101ae00f402e80f900f6006486a81ab21b6172425390d712e60ecc36b82910eb21d6c90481750e2249ec00881f70116437c0b18161078e1ae429e824f2676032c13290c2811700947ea817f003206dc869823f01de0242034c0251faa061c021900901ee06bc02c80690efe042c045845f074602643b285030f6e104c15190d68117402402c81cf201200940a690d71b1a35da034c0251faa061c06c80190ed21e8c1d181dd08be11842d3820f21a901660128fd501ee061c02188251ac5015622f843d08da11c405e90d51f361da43b5923f0ee2016402a904680b300947ea850101f202fc0ac8b65018d01560128fd500aa07242a8830109ca358c8044055a1ae00947ea90dd03660162023cd432011002686b80191c2a01540238f110872363425284a321ba00247cd804f0146087c112404780aa435c0128fd500d2037406687590ebe48243b8804702ee061c7cd8d8b1bee15444b9811e808f006406a90d501b6129c11a90df0d76007405a90cd0686022c02340db8b4e16dc0ec81b321b9035600c83bf086a02ac25190dd0b4e0fca066c0dd004a3f5401e90d7085601b202ad0d7039e00947ea904701f205e40d680551e2200f406e80cd0f461e8494e920f00da058c04f8972819b073c86b80551e2203740128fd5007a411c0d681790a0210f400c81d90b4e128c20f806d05561d645b291f1018f09048044055a08e009400c84391b1a128c86e85c100aa3e6c02781a30141014e02990d4817b00947ea845f08e202e61d18f9a816b0ae416290cd0116434a029c3bf00a610dc429409f8a7a45e204ac1cf004a14040a6408b81c22faa004c5a70032022c83c85c90382002414e8095037a402204ad0db00f2021c0128019012a035c06d8f11219a0ccc101810521aa0efc8bc837b08da175c6c48330812b139c244806324ca110c930853d051645e486a408b804a3f540d980d9030e07643d1923f00b340242788d4280ab00947ea804300f2122403185a701f206e40bf804d21b6172483c80d9017e080443b87a104de0a74907816308ba14f412584550486)) (q (ReplayFast.packedGroup 6 0x954678408384aa312a040c255143d01fe12a8bbc80fb0954610407b84aa325203cc255166d01de12a8c4480eb0954696407184aa325a037c255183101b612a8ce480d70954685406984aa2f62031c2551991017e12a8a8c80bb0954577405b84aa2bfa02cc2551989015e12a8d2a80ab09545ca401d8d160f8c00e405389720022028c0c30011012e2aa8008801b00340044049809602742c38c4502321e0c0d38bd902a607e460c4023988a2cdc546835d00460a842298c1900a2004439d804904f2339469385b502022f6469b82f70341014660c8c4506ba1a3c0ea82c1022e0142011cc45151a2cdc372800900de159c029857f02ce34b433880230431014e5468009188a004460c815b03f201460808bd8804315e4004400f8cfe003c010404f87a6127400c404b839e078a01bc12100b500866da8df0803300dc00c80210e620d0429b870b0dea31aa010c1010006307c02780190dea0bd4025802118ca1b945738bad18e20b4c3388def17e10086027802117d1012e0258006809f00dc635404d8dca19e414a40378bf204045738bad043a0404002801880432b9c010868d00321c8c3958e1f18e218bc632402180422b9c01b8c65003218741548c6a809700cc00c40218006008201bc0030e561c8c00c8b6300430bb401b8101000600640e18020803300641c74049830a0122023cb3704223472022cd6f028a35f2021c80301ce17c42ee810e80770d04397803a80830f5c3938be88013095467b8157161a2f0c12a8cf7008231641a08a630011010658680410c7a33da020c0410dea0bd467a863b16190106586862919dd00ce1a08daa800b0d040024009801233ba013c53d007201040138121006501060ad853d00720f0c09083731a6e0ddc019859d20c500f63988537059100ee7108708807312dc6d3809b07be12dc116872b09b2021416d403795ce31c41668b4e806b056c0fc40338a5a0552017c67b042900ae373821a804b1c6438d803308b500861bb820a801307a4004401f8baa075a00dc6850be2006c36a86850519006e34280250042006c00f810f161617c2012c025093a1cd401585cf0afa125c3428c7a80571a1463686d5230100960128c6d0e6a1b3c14140258d0a00940a18145061e0b62012c2090b7a00940f9802b066a13dc1bb81368057082424e8c73004a07c4342802b00ea01dc0288306805707cc015810106ed00ae893912308523cc2012c20903e6008e0808d36803b17742fa4019841231ca009c23707c900466228d0b03a62a32004c21d000100160f48001a1ae001483c900900220004275814321b5000600880092012000486c90d70026363c00290790286109c86d4013804a3f5407b800121b20edc2418019100a20249a9918d089604bc12e82411bea0c3486e904721a6020c0ff8349122d004680490d7000243640128fd51e2200f4008807d0026363a008d00921ae139427884eb21ba436c00287e720f100260128fd5201203dc00090d921ae120c002907908be002486a84611f3600447888973008643740e285bd185e012c3e58013901220348c68763064e350a008c0251faa03dc00090d90906001483c804f044a04340a18177208e436c0da842109d62194009877a8013402422f90d7000a41e400c80091f3600447888437004643740de801c804716f4251401d800a41e40088f110286436c27580251faa000486c8d430f1a20342138d8e8023000486c80110276436a008c00520f210d42e482448013402422f800121b2435c241800520f200947ea8e151bee065c82381b5001243348dc8f11007a037c00890db086a081a008c42909d601b40098758801337dc02b817103a1001600281b3000243640128fd5003a4354025802300a6002420f84391e22435c06e806d253a0a5a004c023003a435400090d9000a12140d9807f00123e6c01580111e220174133926480230024008402b81ba077a004c023003a435400090d9000a12140d9807f004a3f5406c846100560022011c02321ae01040024023a012007486a80251faa00146b180231e2201647cd8655004a3f5407b800121b2121420f804321ad008e8c6875f015e00749ba90d4803b073c01291b902910016012800506d100267029338800b002486b800508464352008c6551f35001686e80050b6e006425184a90d0e117c004800121b2435c2418501004a3f5423a84791f3603640c383a30ed21dfc91f8011003a026480480691ac613b4046820d04fd00462158f108013437400280251faa006400480111e2200f406e806d0eb649ec2db84a308be11e405c40118012001400c80768013001400480d901ba077c7cd40098002436486b8483076e001400485b700221e843c280251faa018c03f8019003a4ce414e900901ee04ac011808101a60f9c0e490d3208e0d9c94a4023803200240128fd521aa012c00090d921ae120c1db80050b6e00443ad806d1e22402425184a90d0e117c7cd8481030e01a42c38891011900469a9800121b20064251845f006a1122004d0d70002436401280091fa9001686b800121b200947ea841f086a0014004c4e51b1e00448044005883e000486c90d70906018c03f80251faa006486a84391e2203749ba80230eb200743dc829d01a60724823900902f203ca000c00120f2001402a80088057017c8044011a31e) (q (ReplayFast.packedGroup 6 0x2c0048007000600e414d800d001e006c02a807700da01e402f806b0596031c119400f8006002414d8075018201e2006c003016e0026004806b001a017c003809b0142027c00780710cee000c01c806d01b21b94048806f0e9220b434a80bb00a6004429884da8023000c003806f001a017c004806b007201b4050809f0dca026c00780710cee02443a4882d0d2a1d743ca801101b2005c0c681070a6200c200bc017001e01c404f8677001a017c004806b0142001c04d86e5012201bc001803900da1d2441686950176014c06c83df07da004441b80870102054c06d822f0059003600182c701b10026004818100050026037800f00e2017c0068009003e000c00e802b00c2060c013401d800e000c04f86e50122007401080a2801b003c004801f000e024404f86e5003a000c006810106ee009403080a2803f003c00b8007013602540508003003e00861b98086803f001c048809f0dca022c8bb4017800e01da004c00f00120154003809f0dca0234176805f00e2034c06e4009802e003c04480070132028404f800300ee01c402f805501a6023c011801f004202742e9824703ae17b43d5843d0e2a21141c380bb00a60022011c05f00aa01c404780d3000e01dc04f86e50796013c008802304260b2c03c402380061c5405d8053014e011426d4017801e022400380990142027c3728003002e01dc038805f00aa023c06980230796013c035801103de21e438a87ef00a21e6408380ac8047027c00f8021005900263ca818f001100860478279190610f41248399005d005e0078007013201dc038805f00ea0154167838d0fde1f0c06980e4801f027c00180370095003605480078786000e03c80030c46027400381f51062001a001c075001a01e40038003007e20c400b83030222027c0b2861d0139003619f8007804201d4031800700be01dc1ae800f01220e6c3f78101010e4bfc03c40078f0601bc03b8069001a008c0038355010e008408c837502a6053c3ed87ef071a01742b78059015e016a011c377010e008403d800f0046046400780350052048a01ac3550e2e02ac5a08836801b0ddc0438021001e00340248023811a0bb4115400d800e06a4010808d00c6015403c856301620dc418b809d00ae09242f0800c804301bc080803500460084091800f010e010c050809b00d2025c02f404380460084091804300ee001c00780bd010e02441aa88370e924a440e781190346054c0a7806880870ddc10f81a9093a009201ac03500c500863448020806b1b9c011802b000e0244344800f020201f403b402d813a187403c402b81661cd405c887e804701dc0118093005615fc00d87350246015403c80470596018c048800f026600b4042828480570154015808300ee024c003800f00c601e4373874d052a1fbc98a80d7002100ae00380770046024c007805500c601e437382cb005609e464180bf04921c541428bef008d00ae03c80770046024c04e802b0c3a027a015c06300aa001c343800f03fa00d428987ef00560f2c2074035990a07f403c80a5262900b62b1800701660502011c02300f2015402f807100c61b9c03b82cb001e024403781bf00d6006c0238212804701e4038805500c615bc642809f00ee024406b804c801f003c00e807080430204021401d8cee19b404f86f100ad003e00e8021007e003c04f866b00ae01240114021801e027c33c8054801f007400d802d001e199c2498003020202040218073004201dc02f801100d200d403740738102199c021807300ad00862ed8020805b079c64280d0801f199c00780570cde02040218054803b007403a400f803a01d400d81fd0a7614340808003019e021c00780cd06ee02748729147043a032403f401d8ce601c4333802d0ce2027c334805701be035400e4021816a008206fc6af01a10076089801d021d03562ed827504c6035206ecdfb0425036e22b800880e719bc02a401f80ae020c00f4039807200cc03980d98096027a06ac29908e61982039c121006602040394039853612dc28e8bb1006600e406980d5093a14748d48033013e02742e980370072022425b83c301b20f2c6d340d98bda211c3d9807900aa01dc008931481ab0484019827b02ba2c9a03dc0bd01aa19dc03d809e81ab161c03840bd8abe02f42c2806f00ee035438a806300f20154373829501af1e0c04340d58abe02f438a85850052048c395878300fb04fc034407b8cf600a402a405d80f601f4169805c81a7011c02a40d180aa19d403a409782b602aa025c0cb00f100c602980bb09b9008605f8021012e002402580311b75033601d8078803310ac00c40cb8c6a0062064c40b0031031e28480188187143c00c40c18c760062004c55b001102fe2298008817b15ec00440bb8aee002205cc575001102d625f800881671c6c00440b186aa05f2057c355029502b62b680ac801f003c0f040ad86ba23da055c717046102a60808086814302ac054805f0ace0282055c05f0ae2018a054c06b0ada017a052c0030021028e035807703de017a050c3d50011027e12a8d1c80930954024402384aa008a023c255008d009e12a802680230954008409d84aa349a04dc2550395026612a80c0812b0954059409384aa03aa048c2550699023612a811c81170954160408984aa0c4a043c2551a6d00b612a802c810b) (ReplayFast.packedGroup 3 0x60d041358003000214e40934001855e000489182af0002001c00c8f308003000c0328101000600240208003001e003401d8b83067a000427e801300090006001800b024a00cc1448b830012003c00880c3001a07a400180011a7a08ec2958227221d0046001803b0206298c17681e919a1003e00180330512002401d8b830016049400381030a4e003c29c82ed04fa07a428180150001003e0208002801b0024033800300762e0c1768339001a3c9a004cb830676032c001800914c60cf2006c2cd0729002e01e8002800f001c07680c480130cec30e8b82800f0d04001c0030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37949 : (runProg 6 (evenMask 217) (s37949,get4 s37949 0) p37949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [34, 36] [57] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h52 h63 h64 h75 h76 h82 h84 h90 h93 h94 h99 h103 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s37949 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R (R Z7192 u28 28) u75 75),(R u1 Z4 1)⟩,⟨(R u1 Z830 1),(R (R Z4692 u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1764,(R Z5562 u93 93),Z1764,Z1764⟩,⟨Z2626,(R Z6368 u82 82),Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4050 u84 84),Z7428,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1089,Z5045,Z1089,Z1089⟩,⟨Z1975,Z5729,Z1975,Z1975⟩,⟨(R u126 Z2806 126),Z6660,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4240,Z7654,(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R (R Z5846 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3071,(R Z6795 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z659,(R (R Z4512 u63 63) u127 127),Z659,Z659⟩,⟨Z1606,Z5299,Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z6068,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3417,(R (R Z6910 u75 75) u99 99),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3708,(R (R Z7254 u28 28) u75 75),(R u65 Z23 65)⟩,⟨Z938,(R Z4904 u84 84),Z938,Z938⟩,⟨Z1820,Z5606,Z1820,Z1820⟩,⟨(R u52 Z2672 52),Z6428,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z295,Z4096,(R (R Z7494 u82 82) u99 99),Z295⟩,⟨(R u7 Z1135 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5764,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z2852,Z6725,Z2852,Z2852⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4356,Z7722,(R u90 (R u76 Z482 76) 90)⟩,⟨Z1369,(R Z5181 u84 84),Z1369,Z1369⟩,⟨(R u76 Z2272 76),(R (R Z5865 u63 63) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3195 126),(R Z6822 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4562,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1650,(R Z5428 u93 93),Z1650,Z1650⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6176 u75 75),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3470,Z6965,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R (R Z7310 u28 28) u82 82),(R u1 Z39 1)⟩,⟨Z982,(R Z4971 u93 93),Z982,Z982⟩,⟨Z1876,Z5650,Z1876,Z1876⟩,⟨(R u52 Z2692 52),Z6497,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4134 u84 84) u93 93),(R Z7554 u82 82),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R Z5106 u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z5784,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2926 u116 116),(R Z6751 u75 75),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4412 u93 93),(R Z7769 u99 99),(R u76 Z589 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5223 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2304,Z5960,Z2304,Z2304⟩,⟨Z3319,(R Z6849 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z733 71),Z4602,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z5483,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2491 104),Z6245,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3525,(R Z7018 u99 99),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,Z7364,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,Z5010,Z1053,Z1053⟩,⟨Z1931,Z5695,Z1931,Z1931⟩,⟨Z2769,Z6572,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z342 7),(R Z4180 u84 84),(R Z7598 u99 99),(R u7 Z342 7)⟩,⟨Z1217,(R Z5133 u84 84),Z1217,Z1217⟩,⟨(R Z2187 u122 122),Z5811,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6772 u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z620,(R (R Z4467 u63 63) u127 127),Z7841,Z620⟩,⟨Z1553,Z5262,Z1553,Z1553⟩,⟨(R u62 Z2351 62),Z6020,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,Z6878,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z4646 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1741,(R Z5515 u93 93),Z1741,Z1741⟩,⟨(R u121 Z2544 121),Z6308,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3596,(R (R Z7130 u28 28) u99 99),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R (R Z7217 u28 28) u75 75),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R (R Z4706 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,(R Z5572 u93 93),Z1771,Z1771⟩,⟨Z2657,(R Z6392 u82 82),Z2657,Z2657⟩⟩,⟨⟨Z247,Z4064,(R Z7447 u28 28),Z247⟩,⟨Z1101,(R (R Z5050 u63 63) u127 127),Z1101,Z1101⟩,⟨(R u7 Z1995 7),Z5740,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),Z6708,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4252 u63 63) u127 127),Z7674,(R (R Z461 u12 12) u26 26)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5165 u84 84),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2247,(R (R Z5851 u63 63) u127 127),Z2247,Z2247⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6802 u82 82),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z666,Z4524,Z666,Z666⟩,⟨Z1620,Z5304,Z1620,Z1620⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨Z3427,(R Z6922 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3727,(R Z7261 u75 75),(R u65 Z27 65)⟩,⟨Z943,(R Z4916 u84 84),Z943,Z943⟩,⟨Z1827,Z5622,Z1827,Z1827⟩,⟨(R u52 Z2676 52),Z6452,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4104,(R Z7506 u82 82),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R Z5092 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R Z2081 u103 103) 104),Z5768,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6732,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨Z509,(R (R Z4366 u63 63) u127 127),(R (R Z7741 u28 28) u99 99),Z509⟩,⟨Z1389,(R Z5185 u84 84),Z1389,Z1389⟩,⟨(R u76 Z2277 76),(R (R Z5870 u63 63) u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 Z3202 126),Z6831,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z704 u94 94),Z4570,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1654 u94 94),Z5445,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2458,(R Z6192 u75 75),Z2458,Z2458⟩,⟨Z3491,Z6976,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,Z7323,(R u1 Z43 1)⟩,⟨Z1023,Z4979,Z1023,Z1023⟩,⟨Z1893,Z5663,Z1893,Z1893⟩,⟨Z2729,Z6512,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z324 71),(R Z4144 u84 84),Z7572,(R u71 Z324 71)⟩,⟨Z1187,(R (R Z5112 u84 84) u93 93),Z1187,Z1187⟩,⟨Z2151,(R (R Z5788 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u57 Z2943 57),(R Z6756 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),Z4424,(R Z7779 u99 99),(R u76 (R Z593 u75 75) 76)⟩,⟨Z1459,(R Z5232 u93 93),Z1459,Z1459⟩,⟨Z2316,(R Z5976 u82 82),Z2316,Z2316⟩,⟨Z3323,(R Z6856 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z746 71),Z4614,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1706 u99 99),Z5495,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u104 Z2498 104),Z6260,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3545,Z7026,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3864,(R Z7377 u99 99),Z141⟩,⟨(R Z1073 u93 93),Z5018,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1949,Z5700,Z1949,Z1949⟩,⟨(R u62 Z2774 62),Z6592,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4187 u63 63) u84 84) u127 127),Z7606,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1228,(R Z5138 u84 84),Z1228,Z1228⟩,⟨Z2196,Z5821,Z2196,Z2196⟩,⟨Z3018,(R Z6779 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z629,Z4478,Z629,Z629⟩,⟨Z1564,(R (R Z5267 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u62 Z2360 62),Z6032,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3375,(R Z6887 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z797 76),Z4654,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1750,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1750,Z1750⟩,⟨Z2560,(R Z6324 u99 99),Z2560,Z2560⟩,⟨Z3611,(R Z7145 u99 99),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R Z7227 u75 75),(R u1 Z15 1)⟩,⟨Z877,Z4716,Z877,Z877⟩,⟨Z1779,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1779,Z1779⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6409 u28 28),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨Z268,Z4076,(R Z7461 u99 99),Z268⟩,⟨Z1118,(R (R Z5059 u84 84) u93 93),Z1118,Z1118⟩,⟨(R u104 Z2067 104),Z5747,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2825,Z6716,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z470 76),Z4330,(R Z7691 u28 28),(R u76 Z470 76)⟩,⟨Z1353,(R Z5173 u84 84),Z1353,Z1353⟩,⟨Z2254,Z5855,Z2254,Z2254⟩,⟨Z3124,(R Z6808 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z677,Z4536,Z677,Z677⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5309 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2423,Z6120,Z2423,Z2423⟩,⟨Z3443,(R Z6939 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R (R Z7272 u75 75) u99 99),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),Z4925,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u52 Z1834 52),(R (R Z5637 u63 63) u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2680 52),(R Z6468 u99 99),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4114,(R (R Z7525 u28 28) u82 82),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R Z5097 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),Z5772,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2882,Z6740,Z2882,Z2882⟩⟩,⟨⟨(R Z518 u12 12),(R Z4382 u93 93),(R (R Z7750 u28 28) u99 99),(R Z518 u12 12)⟩,⟨(R Z1393 u75 75),(R (R (R Z5189 u63 63) u84 84) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u76 Z2283 76),(R Z5886 u75 75),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3302 126),(R Z6839 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4582,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R (R Z5463 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z6208 u75 75) u99 99),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3503,(R (R Z6994 u28 28) u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,Z7337,(R u65 Z63 65)⟩,⟨Z1032,(R (R Z4990 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1902,Z5672,Z1902,Z1902⟩,⟨Z2741,(R Z6536 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z330 71),(R Z4160 u84 84),Z7584,(R u71 Z330 71)⟩,⟨Z1199,(R Z5118 u84 84),Z1199,Z1199⟩,⟨Z2162,Z5799,Z2162,Z2162⟩,⟨(R u121 Z2956 121),(R Z6761 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),Z4440,(R Z7797 u99 99),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1470,Z5239,Z1470,Z1470⟩,⟨Z2336,(R Z5992 u28 28),Z2336,Z2336⟩,⟨Z3328,Z6862,Z3328,Z3328⟩⟩,⟨⟨Z772,Z4626,Z772,Z772⟩,⟨Z1723,(R (R Z5502 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2507,Z6271,Z2507,Z2507⟩,⟨Z3550,Z7076,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3874,Z7387,(R Z165 u12 12)⟩,⟨Z1077,Z5029,Z1077,Z1077⟩,⟨(R u104 Z1954 104),(R (R Z5706 u63 63) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u62 Z2783 62),Z6616,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4204,Z7619,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1232,(R Z5148 u84 84),Z1232,Z1232⟩,⟨Z2207,Z5832,Z2207,Z2207⟩,⟨(R u57 Z3032 57),Z6784,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4490,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1578 u63 63),(R (R Z5276 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2367 62),Z6044,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3384,(R Z6891 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z802 76),Z4668,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1755,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1755,Z1755⟩,⟨(R (R (R Z2608 u82 82) u116 116) u122 122),Z6336,(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R (R Z2608 u82 82) u116 116) u122 122)⟩,⟨Z3616,(R Z7154 u99 99),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R Z7244 u75 75),(R u65 Z19 65)⟩,⟨Z919,(R (R Z4726 u63 63) u127 127),Z919,Z919⟩,⟨Z1789,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1789,Z1789⟩,⟨(R u52 Z2668 52),Z6420,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z272,Z4086,Z7475,Z272⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5068 u84 84),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u104 Z2071 104),Z5754,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2831,Z6720,Z2831,Z2831⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4340,Z7706,(R u90 (R u76 Z478 76) 90)⟩,⟨Z1360,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1360,Z1360⟩,⟨(R Z2266 u12 12),Z5860,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6812,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z683,(R (R Z4552 u63 63) u127 127),Z683,Z683⟩,⟨Z1640,(R Z5423 u93 93),Z1640,Z1640⟩,⟨Z2428,Z6148,Z2428,Z2428⟩,⟨Z3452,Z6960,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3757,(R Z7280 u75 75),Z35⟩,⟨(R u52 Z974 52),Z4961,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u104 Z1862 104),Z5644,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u52 Z2684 52),Z6480,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4122 u84 84),(R Z7540 u82 82),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R (R Z5778 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u104 Z2912 104),Z6745,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4396 u93 93),(R Z7756 u28 28),(R u76 Z585 76)⟩,⟨(R u76 Z1426 76),Z5216,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2288 76),Z5918,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3306 126),(R Z6844 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4590,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),Z5474,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2487,(R Z6232 u75 75),Z2487,Z2487⟩,⟨Z3519,Z7003,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R (R Z7355 u28 28) u99 99),(R u65 Z70 65)⟩,⟨Z1046,Z5002,Z1046,Z1046⟩,⟨(R Z1921 u103 103),(R (R Z5686 u63 63) u127 127),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2761,(R Z6548 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z336 7),(R Z4171 u84 84),(R Z7591 u28 28),(R u7 Z336 7)⟩,⟨Z1206,(R Z5124 u84 84),Z1206,Z1206⟩,⟨Z2180,Z5805,Z2180,Z2180⟩,⟨(R u121 Z2960 121),Z6767,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z606,Z4456,(R Z7820 u99 99),Z606⟩,⟨(R u62 Z1510 62),(R (R Z5246 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2345,Z6005,Z2345,Z2345⟩,⟨Z3351,(R Z6868 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z780 u12 12),Z4636,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1734,(R (R Z5508 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u121 Z2535 121),Z6292,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7101,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3878,(R Z7413 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1083,Z5037,Z1083,Z1083⟩,⟨(R u104 Z1963 104),Z5715,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 Z2790 62),(R Z6632 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4224,Z7634,(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5152 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2238 u75 75),Z5840,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u121 Z3048 121),Z6790,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4500,Z653,Z653⟩,⟨(R (R Z1602 u93 93) u127 127),Z5285,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2382 126),Z6056,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,Z6895,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1760,Z1760⟩,⟨Z2613,(R Z6356 u82 82),Z2613,Z2613⟩,⟨Z3620,(R (R Z7178 u28 28) u75 75),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R (R Z7195 u75 75) u99 99),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4700,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1767,(R Z5564 u93 93),Z1767,Z1767⟩,⟨Z2631,(R Z6372 u82 82),Z2631,Z2631⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4052 u84 84),(R Z7437 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1092,(R (R Z5046 u63 63) u127 127),Z1092,Z1092⟩,⟨(R u7 Z1990 7),Z5736,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2807 126),Z6664,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4242,Z7661,(R u65 Z431 65)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5158 u84 84),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2243,Z5847,Z2243,Z2243⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6796 u28 28) u82 82),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z660,Z4514,Z660,Z660⟩,⟨Z1608,Z5300,Z1608,Z1608⟩,⟨(R u126 Z2391 126),(R Z6076 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,(R Z6911 u75 75),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3710,(R (R Z7256 u28 28) u75 75),(R u65 Z24 65)⟩,⟨Z940,(R (R Z4907 u84 84) u93 93),Z940,Z940⟩,⟨(R u52 Z1821 52),Z5614,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2673 52),Z6436,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z296,Z4098,(R Z7495 u82 82),Z296⟩,⟨(R u7 Z1137 7),(R (R Z5088 u84 84) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z5765,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨Z2855,Z6727,Z2855,Z2855⟩⟩,⟨⟨(R u90 Z483 90),Z4360,(R (R Z7734 u28 28) u99 99),(R u90 Z483 90)⟩,⟨Z1372,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1372,Z1372⟩,⟨Z2274,Z5866,Z2274,Z2274⟩,⟨(R u126 Z3197 126),Z6823,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4564,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1651,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1651,Z1651⟩,⟨(R (R Z2452 u103 103) u127 127),(R (R Z6180 u75 75) u82 82),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3471,Z6971,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R Z7314 u82 82),(R u1 Z40 1)⟩,⟨(R u52 Z983 52),(R Z4975 u93 93),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1877,(R (R Z5651 u63 63) u127 127),Z1877,Z1877⟩,⟨Z2719,Z6500,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4136 u84 84) u93 93),(R Z7568 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z5107 u84 84) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R (R Z5785 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2939 57),(R Z6752 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4416 u93 93),Z7770,(R u76 Z590 76)⟩,⟨(R u76 Z1439 76),(R Z5227 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2308,(R Z5964 u75 75),Z2308,Z2308⟩,⟨Z3320,Z6850,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z739 71),Z4603,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R (R Z5487 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2493,Z6248,Z2493,Z2493⟩,⟨Z3528,(R Z7021 u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,Z7367,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,Z5014,Z1056,Z1056⟩,⟨Z1933,Z5696,Z1933,Z1933⟩,⟨Z2770,(R Z6576 u99 99),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z361 71),(R Z4182 u84 84),Z7599,(R u71 Z361 71)⟩,⟨Z1222,(R Z5135 u84 84),Z1222,Z1222⟩,⟨(R Z2188 u122 122),(R (R Z5813 u63 63) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6773,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z621,(R (R Z4468 u63 63) u127 127),Z621,Z621⟩,⟨Z1554,Z5264,Z1554,Z1554⟩,⟨(R u62 Z2354 62),Z6028,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,(R Z6884 u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z4648 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1744,(R Z5517 u93 93),Z1744,Z1744⟩,⟨(R u121 Z2548 121),(R Z6312 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,(R Z7131 u28 28),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z7218 u75 75),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z4707 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z5573 u93 93),Z1773,Z1773⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6400 u82 82),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨Z261,(R Z4066 u93 93),(R Z7452 u28 28),Z261⟩,⟨Z1102,(R (R Z5053 u63 63) u127 127),Z1102,Z1102⟩,⟨(R u7 Z1996 7),Z5741,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),Z6713,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4320,Z7675,(R Z462 u12 12)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5168 u84 84),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2248,(R (R Z5852 u63 63) u127 127),Z2248,Z2248⟩,⟨(R Z3120 u122 122),(R Z6803 u82 82),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z669,Z4528,Z669,Z669⟩,⟨(R Z1627 u28 28),Z5305,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2402,(R Z6104 u75 75),Z2402,Z2402⟩,⟨Z3428,(R Z6925 u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R Z7262 u75 75),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z4917 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u52 Z1828 52),(R (R Z5624 u63 63) u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2677 52),(R Z6456 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z303 7),Z4108,(R (R Z7512 u28 28) u82 82),(R u7 Z303 7)⟩,⟨(R u7 Z1145 7),(R Z5093 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z5769,Z2083,Z2083⟩,⟨(R (R Z2876 u103 103) u127 127),Z6733,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4368 u63 63) u127 127),(R Z7742 u28 28),(R Z514 u12 12)⟩,⟨(R Z1390 u75 75),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u76 Z2278 76),(R (R Z5871 u63 63) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3207 126),(R Z6832 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z705,Z4576,Z705,Z705⟩,⟨(R Z1655 u94 94),Z5447,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2461,(R (R Z6196 u28 28) u75 75),Z2461,Z2461⟩,⟨Z3498,(R Z6985 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,Z7326,(R u1 Z44 1)⟩,⟨Z1025,Z4983,Z1025,Z1025⟩,⟨Z1894,Z5665,Z1894,Z1894⟩,⟨Z2731,Z6520,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z325 71),(R Z4148 u84 84),Z7577,(R u71 Z325 71)⟩,⟨Z1193,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z1193,Z1193⟩,⟨Z2157,Z5792,Z2157,Z2157⟩,⟨(R u57 Z2948 57),(R (R Z6757 u75 75) u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z4428,Z7783,(R u76 (R Z594 u75 75) 76)⟩,⟨Z1461,(R Z5233 u93 93),Z1461,Z1461⟩,⟨Z2318,Z5980,Z2318,Z2318⟩,⟨Z3324,Z6857,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4618 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z5496,Z1712,Z1712⟩,⟨Z2499,Z6264,Z2499,Z2499⟩,⟨Z3546,(R (R Z7046 u75 75) u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3866,(R Z7379 u99 99),(R Z162 u12 12)⟩,⟨(R Z1074 u93 93),Z5019,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z1950 u40 40),(R (R Z5701 u63 63) u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 Z2777 62),Z6600,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4188 u63 63) u84 84) u127 127),Z7608,(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),(R Z5144 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,(R (R Z5822 u63 63) u127 127),Z2198,Z2198⟩,⟨(R u57 Z3020 57),Z6780,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z632,Z4484,Z632,Z632⟩,⟨Z1565,Z5269,Z1565,Z1565⟩,⟨(R u62 Z2362 62),(R Z6036 u75 75),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3376,Z6888,Z3376,Z3376⟩⟩,⟨⟨Z798,Z4656,Z798,Z798⟩,⟨Z1752,(R Z5524 u93 93),Z1752,Z1752⟩,⟨(R u52 Z2576 52),Z6325,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3613,Z7146,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R (R Z7228 u28 28) u75 75),(R u1 Z16 1)⟩,⟨(R Z885 u26 26),(R (R Z4720 u63 63) u127 127),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1782,(R Z5581 u93 93),Z1782,Z1782⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6411 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨Z269,Z4080,Z7462,Z269⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5060 u84 84),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u104 Z2068 104),(R (R Z5749 u63 63) u127 127),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2826,(R Z6717 u82 82),Z2826,Z2826⟩⟩,⟨⟨(R u90 Z472 90),Z4332,(R Z7693 u28 28),(R u90 Z472 90)⟩,⟨Z1355,(R Z5174 u84 84),Z1355,Z1355⟩,⟨Z2256,(R (R Z5856 u63 63) u127 127),Z2256,Z2256⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6809,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z678,Z4540,Z678,Z678⟩,⟨Z1637,Z5310,Z1637,Z1637⟩,⟨(R Z2425 u63 63),Z6124,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3445,Z6940,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R (R Z7274 u75 75) u99 99),(R u65 Z32 65)⟩,⟨Z969,Z4929,Z969,Z969⟩,⟨(R u52 Z1838 52),Z5640,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2681 52),Z6469,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z308 7),Z4116,(R (R Z7528 u28 28) u82 82),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R Z5098 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R (R Z5773 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u52 Z2885 52),(R Z6741 u99 99),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z519,(R Z4386 u93 93),(R (R Z7751 u28 28) u99 99),Z519⟩,⟨(R u90 Z1421 90),(R Z5190 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2284 76),Z5902,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3303 126),(R Z6840 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4584,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z5470,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6212 u75 75),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3505,(R Z6995 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,Z7339,(R u65 Z65 65)⟩,⟨Z1038,Z4991,Z1038,Z1038⟩,⟨Z1905,Z5673,Z1905,Z1905⟩,⟨Z2743,(R (R Z6544 u28 28) u99 99),Z2743,Z2743⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4166 u84 84),(R Z7588 u28 28),(R (R u71 Z333 71) u103 103)⟩,⟨Z1200,(R Z5119 u84 84),Z1200,Z1200⟩,⟨Z2164,Z5800,Z2164,Z2164⟩,⟨(R u121 Z2957 121),(R Z6763 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,Z4444,(R Z7799 u99 99),Z599⟩,⟨Z1472,Z5241,Z1472,Z1472⟩,⟨Z2339,Z5996,Z2339,Z2339⟩,⟨Z3337,(R Z6863 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z774,Z4628,Z774,Z774⟩,⟨Z1724,Z5503,Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z6272,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R Z7089 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3875,(R Z7398 u82 82),(R Z166 u12 12)⟩,⟨Z1079,Z5033,Z1079,Z1079⟩,⟨Z1957,(R (R Z5707 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u62 Z2786 62),Z6620,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4216,Z7620,(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1233 u84 84),(R Z5149 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2221,(R (R Z5834 u63 63) u127 127),Z2221,Z2221⟩,⟨(R u57 Z3033 57),Z6785,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z650 u93 93),Z4492,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1579 u63 63),Z5282,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2368 62),(R Z6048 u82 82),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3385,Z6892,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z4670 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1757,(R Z5534 u93 93),Z1757,Z1757⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z6340,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,⟨Z3617,(R Z7155 u99 99),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R (R (R Z7250 u28 28) u75 75) u99 99),(R u65 Z20 65)⟩,⟨Z922,(R (R Z4728 u63 63) u127 127),Z922,Z922⟩,⟨Z1790,Z5587,Z1790,Z1790⟩,⟨(R u52 Z2669 52),(R Z6424 u99 99),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z287,Z4088,(R Z7489 u82 82),Z287⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5069 u84 84),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u104 Z2072 104),Z5756,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2837,(R Z6721 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u76 Z479 76),Z4344,(R Z7712 u99 99),(R u76 Z479 76)⟩,⟨Z1361,(R Z5178 u84 84),Z1361,Z1361⟩,⟨(R Z2267 u12 12),(R (R Z5861 u63 63) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6814,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z689,Z4554,Z689,Z689⟩,⟨Z1641,(R Z5425 u93 93),Z1641,Z1641⟩,⟨Z2434,Z6160,Z2434,Z2434⟩,⟨Z3456,(R Z6961 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R Z7300 u99 99),(R u1 Z36 1)⟩,⟨Z976,(R (R Z4965 u63 63) u127 127),Z976,Z976⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5646 u63 63) u127 127),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u52 Z2685 52),Z6484,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4124 u84 84),(R Z7542 u82 82),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R (R Z5102 u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z5780,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u104 Z2914 104),(R Z6748 u75 75),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4405 u93 93),(R Z7758 u28 28),(R u76 Z586 76)⟩,⟨Z1427,Z5219,Z1427,Z1427⟩,⟨Z2289,Z5930,Z2289,Z2289⟩,⟨(R Z3315 u127 127),(R Z6845 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4594,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),Z5478,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u104 Z2488 104),Z6236,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3521,(R Z7009 u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3835,(R Z7356 u28 28),Z88⟩,⟨Z1047,Z5004,Z1047,Z1047⟩,⟨Z1922,Z5691,Z1922,Z1922⟩,⟨Z2764,(R Z6556 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),(R Z4172 u84 84),(R Z7593 u28 28),(R u7 Z337 7)⟩,⟨Z1207,(R Z5125 u84 84),Z1207,Z1207⟩,⟨(R Z2183 u122 122),(R (R Z5806 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2961 121),Z6768,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z609,Z4460,(R Z7827 u99 99),Z609⟩,⟨(R u62 Z1515 62),Z5253,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2346,Z6007,Z2346,Z2346⟩,⟨Z3352,Z6870,Z3352,Z3352⟩⟩,⟨⟨Z782,Z4640,Z782,Z782⟩,⟨Z1735,(R Z5509 u93 93),Z1735,Z1735⟩,⟨(R u121 Z2538 121),(R Z6296 u82 82),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3591,Z7112,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3879,(R Z7416 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1084,Z5039,Z1084,Z1084⟩,⟨(R u104 Z1965 104),(R (R Z5716 u63 63) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 Z2792 62),(R Z6640 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4228,Z7637,(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5153 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2239 u75 75) u99 99),Z5841,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨(R u121 Z3058 121),Z6792,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z654,Z4504,Z654,Z654⟩,⟨(R (R Z1603 u93 93) u127 127),Z5288,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2384 126),Z6060,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,Z6897,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z817 1),Z4682,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,(R Z5551 u93 93),Z1761,Z1761⟩,⟨(R u52 Z2619 52),(R Z6359 u82 82),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3627,(R Z7179 u75 75),Z3627,Z3627⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z7196 u75 75),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4702,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1768,Z1768⟩,⟨Z2632,(R (R Z6376 u82 82) u99 99),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4056,Z7438,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1098,Z5047,Z1098,Z1098⟩,⟨(R u7 Z1992 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2809 126),Z6672,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z436 u75 75),Z4244,(R Z7667 u99 99),(R Z436 u75 75)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5160 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2244,Z5848,Z2244,Z2244⟩,⟨Z3116,(R (R Z6799 u82 82) u99 99),Z3116,Z3116⟩⟩,⟨⟨Z661,Z4516,Z661,Z661⟩,⟨Z1609,Z5301,Z1609,Z1609⟩,⟨(R u126 Z2393 126),Z6080,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,Z6919,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R (R Z7258 u75 75) u99 99),(R u65 Z25 65)⟩,⟨Z941,(R Z4910 u84 84),Z941,Z941⟩,⟨Z1822,(R (R Z5616 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u52 Z2674 52),Z6440,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z297,Z4100,(R Z7501 u82 82),Z297⟩,⟨(R u7 Z1139 7),(R Z5089 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R Z2079 u103 103) 104),Z5766,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6728,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u90 Z485 90),Z4362,(R Z7735 u28 28),(R u90 Z485 90)⟩,⟨Z1385,(R Z5183 u84 84),Z1385,Z1385⟩,⟨(R u76 Z2275 76),(R (R Z5867 u63 63) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3198 126),Z6826,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4566,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1652,Z5431,Z1652,Z1652⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6184 u75 75),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3472,(R Z6972 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R Z7316 u82 82),(R u1 Z41 1)⟩,⟨(R u52 Z986 52),(R Z4977 u93 93),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1879,(R (R Z5652 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2722,Z6504,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z320 71),(R Z4138 u84 84),Z7569,(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R (R Z5108 u84 84) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z5786,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2940 57),(R (R Z6754 u28 28) u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7776 u99 99),(R u76 Z591 76)⟩,⟨Z1450,(R Z5229 u93 93),Z1450,Z1450⟩,⟨Z2310,Z5968,Z2310,Z2310⟩,⟨Z3321,Z6852,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z740 71),Z4608,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5491,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2495 104),Z6252,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3531,Z7023,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R Z7370 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u93 93),Z5015,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1934,(R (R Z5697 u63 63) u127 127),Z1934,Z1934⟩,⟨Z2771,Z6580,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z362 71),(R Z4184 u84 84),Z7601,(R u71 Z362 71)⟩,⟨Z1223,(R Z5136 u84 84),Z1223,Z1223⟩,⟨Z2189,(R (R Z5816 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6775,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z623,Z4470,Z623,Z623⟩,⟨Z1555,Z5265,Z1555,Z1555⟩,⟨(R u62 Z2356 62),Z6029,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,Z6885,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z795 76),Z4650,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1746,(R Z5518 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2550 121),Z6316,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3609,(R Z7133 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R (R Z7220 u75 75) u99 99),(R u1 Z13 1)⟩,⟨(R Z859 u82 82),(R (R Z4708 u63 63) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1776,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1776,Z1776⟩,⟨(R Z2661 u116 116),Z6404,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z263,(R Z4068 u93 93),(R Z7454 u99 99),Z263⟩,⟨Z1105,(R (R Z5056 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z5743,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),(R Z6714 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4324,(R Z7688 u28 28),(R (R Z464 u12 12) u26 26)⟩,⟨Z1341,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1341,Z1341⟩,⟨Z2250,Z5853,Z2250,Z2250⟩,⟨(R (R Z3121 u116 116) u122 122),Z6806,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z675,Z4530,Z675,Z675⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5306 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2403,Z6108,Z2403,Z2403⟩,⟨Z3430,Z6926,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R (R Z7265 u75 75) u99 99),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z4918 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1832 52),Z5628,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2678 52),Z6460,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4110,(R Z7516 u82 82),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z5095 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z5770,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6735,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4369 u93 93),(R Z7744 u28 28),(R Z515 u12 12)⟩,⟨(R Z1391 u75 75),(R Z5187 u84 84),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2279,(R (R Z5872 u63 63) u127 127),Z2279,Z2279⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6833,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4578,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u94 94),(R (R Z5453 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6200 u75 75),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3500,Z6986,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,Z7332,(R u1 Z45 1)⟩,⟨Z1027,Z4987,Z1027,Z1027⟩,⟨Z1895,Z5670,Z1895,Z1895⟩,⟨Z2732,Z6524,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z327 71),(R Z4150 u84 84),(R Z7578 u28 28),(R u71 Z327 71)⟩,⟨Z1195,(R Z5116 u84 84),Z1195,Z1195⟩,⟨Z2159,(R (R Z5795 u63 63) u127 127),Z2159,Z2159⟩,⟨(R u121 Z2954 121),(R Z6758 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),Z4432,Z7786,(R u76 (R Z595 u75 75) 76)⟩,⟨Z1464,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1464,Z1464⟩,⟨Z2330,Z5984,Z2330,Z2330⟩,⟨Z3325,Z6859,Z3325,Z3325⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z4620 u63 63) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1717,(R (R Z5498 u63 63) u127 127),Z1717,Z1717⟩,⟨(R u104 Z2500 104),(R Z6268 u99 99),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3547,(R Z7047 u75 75),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3868,Z7384,(R Z163 u12 12)⟩,⟨(R Z1075 u93 93),(R (R Z5020 u63 63) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u104 Z1951 104),(R (R Z5704 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u62 Z2780 62),(R Z6604 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4196,(R Z7612 u99 99),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1230 u84 84),(R Z5145 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2204,Z5828,Z2204,Z2204⟩,⟨(R u57 Z3021 57),Z6782,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z646 u93 93),Z4486,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1574,Z5270,Z1574,Z1574⟩,⟨(R u62 Z2364 62),Z6040,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3378,Z6889,Z3378,Z3378⟩⟩,⟨⟨Z800,Z4660,Z800,Z800⟩,⟨Z1753,(R Z5527 u93 93),Z1753,Z1753⟩,⟨Z2585,Z6327,Z2585,Z2585⟩,⟨Z3614,Z7148,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3668,(R Z7232 u75 75),(R u1 Z17 1)⟩,⟨Z887,Z4722,Z887,Z887⟩,⟨Z1787,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1787,Z1787⟩,⟨(R Z2665 u99 99),(R Z6412 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z270,Z4082,(R Z7468 u99 99),Z270⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5063 u84 84),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u104 Z2069 104),Z5750,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2828,Z6718,Z2828,Z2828⟩⟩,⟨⟨Z473,Z4334,Z7699,Z473⟩,⟨Z1358,(R Z5175 u84 84),Z1358,Z1358⟩,⟨Z2259,Z5857,Z2259,Z2259⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6810,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z679,Z4544,Z679,Z679⟩,⟨Z1638,(R (R Z5312 u63 63) u127 127),Z1638,Z1638⟩,⟨(R Z2426 u63 63),Z6128,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3446,(R Z6953 u82 82),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R (R Z7275 u75 75) u99 99),(R u65 Z33 65)⟩,⟨Z971,Z4934,Z971,Z971⟩,⟨(R u104 Z1855 104),Z5641,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u52 Z2682 52),Z6471,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4118 u63 63) u127 127),(R (R Z7530 u28 28) u82 82),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R Z5099 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),Z5776,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2902 u40 40) u64 64),Z6742,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4390 u93 93),(R (R Z7753 u28 28) u99 99),(R u76 Z583 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u76 Z2286 76),Z5906,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3304 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4586 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R (R Z5472 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2482 104),(R Z6220 u75 75),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3506,(R Z6997 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,Z7347,(R u65 Z66 65)⟩,⟨Z1041,Z4994,Z1041,Z1041⟩,⟨(R Z1919 u103 103),Z5678,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2757,(R Z6545 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z334,(R Z4168 u84 84),(R Z7589 u28 28),Z334⟩,⟨Z1203,(R Z5122 u84 84),Z1203,Z1203⟩,⟨Z2173,(R (R Z5801 u63 63) u127 127),Z2173,Z2173⟩,⟨(R u121 Z2958 121),Z6764,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z602,Z4448,(R Z7802 u99 99),Z602⟩,⟨(R u62 Z1504 62),Z5244,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2342,Z6000,Z2342,Z2342⟩,⟨Z3339,(R Z6865 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z778,Z4632,Z778,Z778⟩,⟨Z1726,(R (R Z5505 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u57 Z2512 57),Z6280,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R Z7097 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3876,(R (R Z7404 u82 82) u99 99),(R Z190 u84 84)⟩,⟨Z1080,(R (R Z5035 u63 63) u127 127),Z1080,Z1080⟩,⟨(R u104 Z1961 104),Z5710,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 Z2787 62),Z6628,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z387,Z4218,Z7622,Z387⟩,⟨(R Z1234 u84 84),(R Z5150 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2236 u99 99),(R (R Z5836 u63 63) u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z3046 121),(R Z6786 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4494,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1600 u93 93),Z5283,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2377 126),Z6049,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,Z6893,Z3386,Z3386⟩⟩,⟨⟨Z808,(R (R Z4672 u63 63) u127 127),Z808,Z808⟩,⟨Z1758,(R Z5538 u93 93),Z1758,Z1758⟩,⟨(R (R Z2611 u82 82) u122 122),Z6348,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3618,(R Z7157 u99 99),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R (R Z7251 u28 28) u75 75),(R u65 Z21 65)⟩,⟨Z926,(R (R Z4730 u63 63) u127 127),Z926,Z926⟩,⟨Z1791,Z5596,Z1791,Z1791⟩,⟨(R u52 Z2670 52),Z6425,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z293,Z4090,(R Z7490 u82 82),Z293⟩,⟨Z1129,(R Z5070 u84 84),Z1129,Z1129⟩,⟨(R u104 Z2073 104),Z5758,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2848,Z6723,Z2848,Z2848⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4348,(R Z7714 u99 99),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1363 u28 28),(R Z5179 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2270,(R (R Z5862 u63 63) u127 127),Z2270,Z2270⟩,⟨(R u62 Z3193 62),Z6818,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z693,Z4556,Z693,Z693⟩,⟨Z1642,(R Z5426 u93 93),Z1642,Z1642⟩,⟨(R (R Z2448 u103 103) u127 127),Z6168,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3458,Z6962,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,Z7301,(R u1 Z37 1)⟩,⟨(R u52 Z977 52),(R Z4967 u93 93),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1871,Z5647,Z1871,Z1871⟩,⟨(R u52 Z2686 52),Z6492,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4131 u84 84),(R (R Z7546 u82 82) u99 99),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R (R Z5103 u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R (R Z5782 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u104 Z2920 104),(R Z6749 u75 75),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4408 u93 93),(R Z7763 u28 28),(R u76 Z587 76)⟩,⟨(R u76 Z1430 76),(R (R Z5221 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2295,Z5942,Z2295,Z2295⟩,⟨Z3317,(R Z6847 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z723 7),Z4596,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1680,Z5479,Z1680,Z1680⟩,⟨(R u104 Z2489 104),(R Z6240 u82 82),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3522,Z7010,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R Z7358 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1048,Z5005,Z1048,Z1048⟩,⟨(R Z1923 u103 103),(R (R Z5692 u63 63) u127 127),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2766,(R Z6560 u28 28),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z339 7),(R Z4176 u84 84),(R Z7594 u28 28),(R u7 Z339 7)⟩,⟨Z1210,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1210,Z1210⟩,⟨(R Z2185 u122 122),Z5808,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2962 121),(R Z6769 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z615,Z4464,Z7837,Z615⟩,⟨(R u62 Z1516 62),Z5258,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2347,Z6008,Z2347,Z2347⟩,⟨Z3353,Z6871,Z3353,Z3353⟩⟩,⟨⟨(R Z783 u12 12),Z4642,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1736,(R Z5510 u93 93),Z1736,Z1736⟩,⟨(R u121 Z2541 121),Z6300,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,(R Z7121 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,Z7417,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1086,(R (R Z5041 u63 63) u127 127),Z1086,Z1086⟩,⟨(R u104 Z1966 104),Z5723,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z2800 126),(R Z6644 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4232,(R Z7646 u28 28),(R u1 Z405 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5154 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2240 u75 75) u99 99),(R (R Z5842 u63 63) u127 127),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨(R u121 Z3059 121),(R Z6793 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z655,Z4508,Z655,Z655⟩,⟨(R Z1604 u127 127),(R (R Z5291 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2386 126),(R Z6063 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3413,Z6898,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z823 1),Z4684,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R Z5556 u93 93),Z1762,Z1762⟩,⟨(R u52 Z2620 52),(R Z6360 u82 82),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3632,(R Z7182 u75 75),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R (R Z7209 u75 75) u82 82),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4704,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1770,Z1770⟩,⟨Z2652,(R Z6380 u82 82),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4062,(R (R Z7446 u28 28) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1100,Z5048,Z1100,Z1100⟩,⟨(R u7 Z1993 7),Z5739,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2812 126),Z6692,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z440,Z4248,(R Z7672 u99 99),Z440⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z5162 u84 84),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2245,(R (R Z5849 u63 63) u127 127),Z2245,Z2245⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6800 u82 82),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z663,Z4518,Z663,Z663⟩,⟨Z1614,(R (R Z5302 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u126 Z2394 126),Z6092,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,Z6920,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R Z7259 u75 75),(R u65 Z26 65)⟩,⟨Z942,(R Z4911 u84 84),Z942,Z942⟩,⟨(R u52 Z1826 52),Z5618,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2675 52),Z6448,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z298,Z4102,(R (R Z7502 u28 28) u82 82),Z298⟩,⟨(R u7 Z1141 7),(R Z5091 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R (R Z5767 u63 63) u127 127),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R Z2874 u103 103),(R Z6731 u75 75),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u90 Z486 90),Z4364,(R Z7737 u28 28),(R u90 Z486 90)⟩,⟨(R Z1388 u75 75),(R Z5184 u84 84),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2276,(R (R Z5868 u63 63) u127 127),Z2276,Z2276⟩,⟨(R u126 Z3201 126),(R Z6829 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z703 u94 94),Z4568,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1653 u94 94),(R (R Z5442 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2454,(R Z6188 u75 75),Z2454,Z2454⟩,⟨Z3489,Z6973,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R Z7322 u28 28),(R u1 Z42 1)⟩,⟨(R u52 Z989 52),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1885,Z5656,Z1885,Z1885⟩,⟨Z2723,(R Z6508 u99 99),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z321 71),(R Z4140 u84 84),(R Z7571 u99 99),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5111 u84 84) u93 93),Z1182,Z1182⟩,⟨Z2136,(R (R Z5787 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u57 Z2941 57),(R Z6755 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7778 u99 99),(R u76 Z592 76)⟩,⟨Z1455,(R Z5231 u93 93),Z1455,Z1455⟩,⟨Z2313,Z5972,Z2313,Z2313⟩,⟨Z3322,Z6853,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z745 71),Z4610,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2497 104),(R Z6256 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3534,Z7024,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,Z7371,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,Z5016,Z1072,Z1072⟩,⟨Z1943,Z5699,Z1943,Z1943⟩,⟨Z2772,Z6588,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7605 u99 99),(R u71 Z363 71)⟩,⟨Z1224,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1224,Z1224⟩,⟨Z2194,Z5819,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6776,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z625,Z4472,Z625,Z625⟩,⟨Z1558,Z5266,Z1558,Z1558⟩,⟨(R u62 Z2358 62),Z6031,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3373,Z6886,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z796 76),Z4652,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1749,(R Z5519 u93 93),Z1749,Z1749⟩,⟨(R u121 Z2551 121),Z6320,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3610,Z7139,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R Z7221 u75 75),(R u1 Z14 1)⟩,⟨Z868,Z4712,Z868,Z868⟩,⟨Z1777,(R Z5577 u93 93),Z1777,Z1777⟩,⟨(R (R Z2662 u99 99) u116 116),Z6408,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨Z267,Z4072,Z7455,Z267⟩,⟨Z1112,(R Z5058 u84 84),Z1112,Z1112⟩,⟨(R Z1998 u40 40),Z5744,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u126 Z2818 126),Z6715,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4328,(R (R Z7690 u28 28) u99 99),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1352,(R Z5172 u84 84),Z1352,Z1352⟩,⟨Z2253,Z5854,Z2253,Z2253⟩,⟨(R (R Z3123 u116 116) u122 122),Z6807,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z676,Z4532,Z676,Z676⟩,⟨(R (R Z1629 u28 28) u64 64),Z5307,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2412,Z6112,Z2412,Z2412⟩,⟨Z3441,Z6928,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7268 u75 75),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1833,(R (R Z5631 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u52 Z2679 52),Z6464,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4112,(R (R (R Z7524 u28 28) u82 82) u99 99),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z5096 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5771,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,(R Z6738 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z517 u12 12),(R Z4372 u93 93),(R (R Z7748 u28 28) u99 99),(R Z517 u12 12)⟩,⟨(R Z1392 u75 75),(R Z5188 u84 84),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u76 Z2281 76),Z5878,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3301 126),Z6835,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4580,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u94 94),Z5461,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2477 u64 64),(R Z6204 u75 75),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3501,(R Z6993 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R Z7333 u28 28),(R u65 Z62 65)⟩,⟨Z1028,Z4989,Z1028,Z1028⟩,⟨Z1897,(R (R Z5671 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2735,Z6532,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),(R Z4154 u84 84),Z7582,(R u71 Z328 71)⟩,⟨Z1197,(R Z5117 u84 84),Z1197,Z1197⟩,⟨Z2161,Z5798,Z2161,Z2161⟩,⟨(R u121 Z2955 121),(R Z6760 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),Z4434,Z7791,(R u76 (R Z596 u75 75) 76)⟩,⟨Z1469,Z5235,Z1469,Z1469⟩,⟨Z2332,Z5988,Z2332,Z2332⟩,⟨Z3326,Z6860,Z3326,Z3326⟩⟩,⟨⟨Z758,Z4624,Z758,Z758⟩,⟨Z1720,Z5500,Z1720,Z1720⟩,⟨Z2503,Z6269,Z2503,Z2503⟩,⟨Z3548,Z7062,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z164,Z3873,Z7385,Z164⟩,⟨Z1076,Z5027,Z1076,Z1076⟩,⟨(R u104 Z1952 104),Z5705,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u62 Z2781 62),Z6608,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4200 u93 93),(R Z7614 u99 99),(R u71 Z368 71)⟩,⟨(R Z1231 u84 84),(R Z5146 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2206,(R (R Z5831 u63 63) u127 127),Z2206,Z2206⟩,⟨(R u57 Z3022 57),(R Z6783 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z647,Z4488,Z647,Z647⟩,⟨(R Z1577 u63 63),Z5274,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2365 62),Z6043,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3382,Z6890,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z801 76),Z4666,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1754,(R Z5529 u93 93),Z1754,Z1754⟩,⟨(R (R Z2607 u116 116) u122 122),Z6328,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3615,(R Z7152 u99 99),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R Z7242 u75 75),(R u1 Z18 1)⟩,⟨Z917,Z4724,Z917,Z917⟩,⟨Z1788,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1788,Z1788⟩,⟨(R u52 Z2667 52),Z6416,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z271,Z4084,(R Z7470 u99 99),Z271⟩,⟨(R Z1126 u94 94),(R Z5067 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2070 104),(R (R Z5752 u63 63) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2829,Z6719,Z2829,Z2829⟩⟩,⟨⟨(R u90 Z476 90),Z4336,Z7701,(R u90 Z476 90)⟩,⟨Z1359,(R Z5176 u84 84),Z1359,Z1359⟩,⟨(R Z2264 u12 12),(R (R Z5859 u63 63) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6811 u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z680,Z4546,Z680,Z680⟩,⟨Z1639,(R Z5419 u93 93),Z1639,Z1639⟩,⟨(R Z2427 u63 63),Z6136,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3447,Z6959,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7279 u75 75),(R u65 Z34 65)⟩,⟨Z973,Z4935,Z973,Z973⟩,⟨(R u104 Z1857 104),(R (R Z5642 u63 63) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u52 Z2683 52),Z6472,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4120 u63 63) u127 127),(R Z7533 u82 82),(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),(R Z5100 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z5777,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u104 Z2907 104),Z6744,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4392 u93 93),(R Z7755 u28 28),(R u76 Z584 76)⟩,⟨(R u90 Z1424 90),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u76 Z2287 76),Z5910,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3305 126),(R Z6842 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4588 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5473,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2485 104),(R Z6224 u75 75),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3517,(R Z7000 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R Z7354 u28 28),(R u65 Z68 65)⟩,⟨Z1044,Z5000,Z1044,Z1044⟩,⟨(R Z1920 u103 103),(R (R Z5679 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2758,(R Z6547 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z335 7),(R Z4170 u84 84),(R (R Z7590 u28 28) u99 99),(R u7 Z335 7)⟩,⟨Z1205,(R Z5123 u84 84),Z1205,Z1205⟩,⟨Z2177,Z5804,Z2177,Z2177⟩,⟨(R u121 Z2959 121),Z6766,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z605,Z4452,(R Z7819 u99 99),Z605⟩,⟨(R u62 Z1509 62),Z5245,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2344,(R Z6004 u99 99),Z2344,Z2344⟩,⟨Z3341,(R Z6866 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z779 u12 12),Z4633,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1729,(R (R Z5507 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z6284,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3579,(R Z7100 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3877,(R Z7405 u82 82),Z194⟩,⟨Z1082,Z5036,Z1082,Z1082⟩,⟨(R u104 Z1962 104),Z5714,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u62 Z2789 62),(R Z6629 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4221,(R Z7633 u28 28),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5151 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2237 u75 75) u99 99),(R (R Z5837 u63 63) u127 127),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R u121 Z3047 121),Z6787,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z652,Z4496,Z652,Z652⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5284 u63 63) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2380 126),Z6052,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3388,(R Z6894 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z811,Z4674,Z811,Z811⟩,⟨Z1759,(R Z5548 u93 93),Z1759,Z1759⟩,⟨(R (R (R Z2612 u82 82) u116 116) u122 122),(R Z6352 u82 82),(R (R (R Z2612 u82 82) u116 116) u122 122),(R (R (R Z2612 u82 82) u116 116) u122 122)⟩,⟨Z3619,Z7159,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R (R Z7253 u28 28) u75 75),(R u65 Z22 65)⟩,⟨Z928,(R (R Z4732 u63 63) u127 127),Z928,Z928⟩,⟨Z1818,(R (R Z5597 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u52 Z2671 52),Z6427,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z294,Z4092,(R (R Z7491 u28 28) u82 82),Z294⟩,⟨(R u7 Z1132 7),(R Z5071 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2075 104),Z5759,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2850 u63 63),(R Z6724 u99 99),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z481 76),Z4352,Z7719,(R u76 Z481 76)⟩,⟨(R Z1364 u28 28),(R Z5180 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2271,Z5863,Z2271,Z2271⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6819 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z696,Z4560,Z696,Z696⟩,⟨Z1649,(R Z5427 u93 93),Z1649,Z1649⟩,⟨(R Z2449 u103 103),(R Z6172 u75 75),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3469,(R Z6964 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R Z7307 u82 82),(R u1 Z38 1)⟩,⟨(R u52 Z980 52),(R Z4968 u93 93),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1874,(R (R Z5649 u63 63) u127 127),Z1874,Z1874⟩,⟨(R u52 Z2689 52),(R Z6496 u28 28),(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4132 u84 84),(R (R Z7548 u82 82) u99 99),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z5105 u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),Z5783,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2924 104),(R (R Z6750 u75 75) u82 82),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4410 u93 93),(R Z7765 u28 28),(R u76 Z588 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5222 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2299,Z5956,Z2299,Z2299⟩,⟨Z3318,Z6848,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z725 7),Z4600,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R (R Z5480 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,Z6244,Z2490,Z2490⟩,⟨Z3524,(R Z7016 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R Z7359 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z5009,Z1049,Z1049⟩,⟨Z1924,Z5693,Z1924,Z1924⟩,⟨Z2767,(R Z6568 u28 28),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z340 7),(R Z4178 u84 84),(R Z7596 u28 28),(R u7 Z340 7)⟩,⟨Z1212,(R Z5132 u84 84),Z1212,Z1212⟩,⟨(R Z2186 u122 122),(R (R Z5810 u63 63) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2963 121),Z6770,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z618,(R (R Z4466 u63 63) u127 127),Z7839,Z618⟩,⟨(R u62 Z1520 62),Z5261,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2348,Z6016,Z2348,Z2348⟩,⟨Z3355,Z6873,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z785 76),Z4644,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1740,(R Z5513 u93 93),Z1740,Z1740⟩,⟨(R u121 Z2542 121),Z6304,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,Z7122,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3907,(R Z7424 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5044,Z1088,Z1088⟩,⟨Z1968,Z5728,Z1968,Z1968⟩,⟨(R u126 Z2803 126),(R Z6652 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4236,(R Z7648 u28 28),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5155 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2241 u75 75) u99 99),Z5844,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨(R u121 Z3060 121),(R Z6794 u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z657,(R (R Z4510 u63 63) u127 127),Z657,Z657⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5297 u63 63) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2388 126),(R Z6064 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3415,Z6900,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z827 1),Z4688,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1763,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1763,Z1763⟩,⟨(R u52 Z2623 52),(R (R Z6364 u28 28) u82 82),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3633,(R Z7185 u75 75),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37949 ok37949)
