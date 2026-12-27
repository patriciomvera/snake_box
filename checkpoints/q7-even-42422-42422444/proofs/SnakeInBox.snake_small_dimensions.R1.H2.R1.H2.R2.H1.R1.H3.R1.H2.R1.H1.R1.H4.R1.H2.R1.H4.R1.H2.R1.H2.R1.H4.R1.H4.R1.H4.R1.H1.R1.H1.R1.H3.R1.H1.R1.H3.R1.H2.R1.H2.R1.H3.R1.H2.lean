import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s38273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375437) (lf 7453277332776530870314) (lf 57349)) (node (lf 87046201075363972785569808) (lf 12482723864) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 97926681079912863791333380) (lf 9371900852629469298742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 5903624713299868942348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13490004101) (lf 3441021) (lf 13490004101) (lf 13490004101)) (node (lf 101166882259080) (lf 1117012562409111576) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410282221763) (lf 8633995070778330677320) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192058063) (lf 6272586620770541846548) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879587985) (lf 15435874315) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 9150566931048665137180) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 8855464095949909688410) (lf 6107586579) (lf 6107586579)) (node (lf 2040054) (lf 7231916392896497319958) (lf 2040054) (lf 2040054))) (node (node (lf 120407194837147) (lf 1026932874555457612) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251527134608856825886) (lf 119860995244116) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701915) (lf 7453151213295266594824) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 7453250305681208459296) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597573) (lf 3211615) (lf 7453340386469849055280) (lf 1597573)) (node (lf 2886000675) (lf 1008906378532012056) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 7379562422871689527354) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498697) (lf 6493929530858903093260) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5167620109) (lf 102263909990424) (lf 5167620109) (lf 5167620109)) (node (lf 2885984269) (lf 1117021358502264856) (lf 2885984269) (lf 2885984269)) (node (lf 13758980293) (lf 9150566955237920948296) (lf 13758980293) (lf 13758980293)) (node (lf 9372022478413690945710) (lf 6494019607249497178132) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161240211) (lf 954863185889493046) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 119858981978166) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112082825364) (lf 9150666047623862812768) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204243271870) (lf 8781541974282720559126) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1279039888305635340) (lf 1144030862041055243) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551833759) (lf 128657893703776) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070879) (lf 693629116385280008) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 8191264183819008819232) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1071967774337515594) (lf 1409392645)) (node (lf 15369281699) (lf 1026926274868150296) (lf 15369281699) (lf 15369281699)) (node (lf 127007083520195) (lf 8855392020763685584954) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545428901930) (lf 7010501415318493364236) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647199) (lf 131950724382744) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 136349911810076) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 9150639012831959007304) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 8781559987581718446100) (lf 679987) (lf 679987))) (node (node (lf 116558702747780) (lf 900825487650652224) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953526455) (lf 131953878499386) (lf 12953526455) (lf 12953526455)) (node (lf 6510256201) (lf 666609718516678668) (lf 6510256201) (lf 6510256201)) (node (lf 3383707) (lf 7453223280784909303834) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 1053967664244621323) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 136355548954736) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 7453232278088559411208) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 909828290805055524) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3359091) (lf 909835983359918150) (lf 1105927)) (node (lf 8486322024707295297670) (lf 954875276826345496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 8486457142587358347328) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856897103) (lf 101164465848332) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695919) (lf 12886040640) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 8486367050803601473564) (lf 12953460911) (lf 12953460911)) (node (lf 15101173905) (lf 8486511196778003169364) (lf 15101173905) (lf 15101173905)) (node (lf 8523800679) (lf 6272631657866327261206) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797335) (lf 954873081494143048) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 123158724870216) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 111058526994506) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 7453367395972985421850) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 1144042956669141003) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 8043681236124437119030) (lf 15235326147) (lf 15235326147)) (node (lf 13134604255219358924836) (lf 999900281473581064) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3522881) (lf 909828290939273254) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3539277) (lf 101166479114282) (lf 548869)) (node (lf 123705863938193) (lf 14227767320) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 8412724203990356328502) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 6493920523659648335884) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 106507) (lf 3359103) (lf 106507) (lf 106507)) (node (lf 7181131819) (lf 1080987063388209176) (lf 7181131819) (lf 7181131819)) (node (lf 129207314768067) (lf 8265096218100487585864) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773485287) (lf 7453178241490100633620) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1543675923) (lf 16107044871) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 8855491117547673960538) (lf 14295916691) (lf 14295916691)) (node (lf 3113076) (lf 855785094336987158) (lf 3113076) (lf 3113076))) (node (node (lf 120409073901723) (lf 1117004867103031372) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200686117051) (lf 128657088397396) (lf 140200686117051) (lf 140200686117051)) (node (lf 12913288357932669026334) (lf 6051207670890045292552) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3178785) (lf 7453277327278972731424) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3408225) (lf 8191264192615101841456) (lf 1204363)) (node (lf 11476967587) (lf 1080963973643681816) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 9150449853951027707962) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 6125012663782550487052) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918813498284261508) (lf 112159246352408) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 164929563033612) (lf 1144050653250650136) (lf 164929563033612) (lf 164929563033612)) (node (lf 112713499443340) (lf 8634085142770878251080) (lf 112713499443340) (lf 112713499443340)) (node (lf 1657386792662138928) (lf 7453277320681902964756) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46731190542357) (lf 1026920777309929483) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841255) (lf 128655075131446) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967005335) (lf 8855491123045232099428) (lf 14967005335) (lf 14967005335)) (node (lf 3162371) (lf 6051252716781923729434) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 1035947770391609434) (lf 88521223397517) (lf 88521223397517)) (node (lf 9371810785588751483038) (lf 126459138850916) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114587295) (lf 828750301493461000) (lf 17114587295) (lf 17114587295)) (node (lf 3375405) (lf 7453232293481722200100) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 882809987549134910) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 1116998268757737496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503777987) (lf 8855464078357723643962) (lf 15503777987) (lf 15503777987)) (node (lf 131407411765419) (lf 7305658327697637818380) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187975) (lf 10470121500) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 7379517370382741323804) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 9150539935839179931724) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 828747003898052630) (lf 2023603) (lf 2023603))) (node (node (lf 10256524826167014998022) (lf 1035933476472012864) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 116561118134336) (lf 1531963) (lf 1531963)) (node (lf 5704851481) (lf 909804098395127820) (lf 5704851481) (lf 5704851481)) (node (lf 3260681) (lf 828755800259641370) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 1117018060974129252) (lf 4228112411) (lf 4228112411)) (node (lf 12953526433) (lf 7822257256844736544822) (lf 12953526433) (lf 12953526433)) (node (lf 15772475619) (lf 7010528434717234380808) (lf 15772475619) (lf 15772475619)) (node (lf 3473723) (lf 7453376408669798318116) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 1117004865827602456) (lf 12416589991) (lf 12416589991)) (node (lf 13490512009) (lf 9150566950839874437184) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291535) (lf 7453367388276404027404) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731789) (lf 13422911560) (lf 2214731789) (lf 2214731789)) (node (lf 16174817457) (lf 7822320292945868685340) (lf 16174817457) (lf 16174817457)) (node (lf 16174882961) (lf 8486529211176512684116) (lf 16174882961) (lf 16174882961)) (node (lf 16712130791) (lf 7453223278585886048278) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677893641) (lf 1026930675532202056) (lf 1677893641) (lf 1677893641)) (node (lf 1532061) (lf 131954818023496) (lf 1532061) (lf 1532061)) (node (lf 1558295504352788506) (lf 5903588682303826657288) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277077) (lf 909811794104107034) (lf 3277077) (lf 3277077))) (node (node (lf 35736342749213) (lf 1144050653854679160) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235375299) (lf 8855337975369133785142) (lf 15235375299) (lf 15235375299)) (node (lf 125909249589412) (lf 7305793433487435923464) (lf 125909249589412) (lf 125909249589412)) (node (lf 3195205) (lf 7305766428382346068006) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3227993) (lf 7453376411968333201450) (lf 286739)) (node (lf 1008894837821505680) (lf 15435874328) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840344261) (lf 9371954895824997842998) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846534) (lf 7305577262904345001996) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1155211) (lf 3539327) (lf 1155211) (lf 1155211)) (node (lf 129205167022243) (lf 1053967664244621336) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058123378647646346) (lf 8855392028460266979400) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773485231) (lf 7010483405318030360596) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 16644104312) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 9371972895929856196636) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569923) (lf 8634103170363527299168) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 7305766419586253045782) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 8043618172539944263818) (lf 1026937272601968724) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200686117039) (lf 125358956118106) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862875) (lf 7305586267904576503816) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195173) (lf 101165808025632) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3391845) (lf 909831590682116158) (lf 1597587)) (node (lf 12013854883) (lf 900822184887795736) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 8412616119798322495546) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196226605860044900) (lf 7305604284502109274124) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 253969) (lf 123154631229464) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 112160655638556) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 8634103157169387765832) (lf 7449731147) (lf 7449731147)) (node (lf 16175186096) (lf 1071957876316946452) (lf 16175186096) (lf 16175186096))) (node (node (lf 10182981044251920580612) (lf 1080963973643681803) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802505322663) (lf 109963645616186) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577716375) (lf 9150639029324633423974) (lf 16577716375) (lf 16577716375)) (node (lf 3252619) (lf 7010483408616565243930) (lf 3252619) (lf 3252619))) (node (node (lf 10537361549) (lf 1117012563684425818) (lf 10537361549) (lf 10537361549)) (node (lf 35738356162593) (lf 139653278580836) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556818464) (lf 720650714149552136) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178801) (lf 7453250307880231714852) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 8191264200311683235902) (lf 13221568645)) (node (lf 11745419427) (lf 981894675969933336) (lf 11745419427) (lf 11745419427)) (node (lf 4899528773) (lf 8412616123096857378880) (lf 4899528773) (lf 4899528773)) (node (lf 130857655943338) (lf 7453250294686092181516) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1302667) (lf 1053928081825431563) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 8855256896282189807644) (lf 12819226791) (lf 12819226791)) (node (lf 16174932173) (lf 8855473095452583051340) (lf 16174932173) (lf 16174932173)) (node (lf 135255098540210) (lf 693636812966674454) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10671546515) (lf 1116998269764829248) (lf 10671546515) (lf 10671546515)) (node (lf 1414164371814629418) (lf 126456722931776) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120967193) (lf 101166210785318) (lf 8120967193) (lf 8120967193)) (node (lf 3195149) (lf 7305703371390492999706) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 1080990363735162982) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 9150422830154240180278) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 765686710423339016) (lf 15772442787) (lf 15772442787)) (node (lf 3211583) (lf 828755801064947750) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 1035944469373550616) (lf 11879620745) (lf 11879620745)) (node (lf 50033081294923) (lf 8634103152771341254720) (lf 50033081294923) (lf 50033081294923)) (node (lf 110621361578709332567638062) (lf 909804097522712588) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288604689) (lf 14630469643) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 9150485866255372320796) (lf 1466419) (lf 1466419)) (node (lf 1080977173958426768) (lf 8855473099850629562452) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 2089207) (lf 7453232285785140805654) (lf 2089207) (lf 2089207))) (node (node (lf 50031738724379) (lf 1080973870792310856) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 119860458373196) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 7305541231908302716936) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 7231862355198526914592) (lf 3227927) (lf 3227927))) (node (node (lf 35736342732817) (lf 900805692213133336) (lf 35736342732817) (lf 35736342732817)) (node (lf 46734412128323) (lf 8855355989767643299894) (lf 46734412128323) (lf 46734412128323)) (node (lf 65428391796839) (lf 891787499989942280) (lf 65428391796839) (lf 65428391796839)) (node (lf 3211591) (lf 7453367402570055188518) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 8781559999676346351658) (lf 1106053)) (node (lf 1008911880453062800) (lf 17046683672) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377247941) (lf 8634112154473037873206) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 8781316788803793485836) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 85771235328024) (lf 1155085) (lf 1155085)) (node (lf 1053944578863022218) (lf 1080990361923141656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 182524098199620) (lf 8412697192288196706376) (lf 182524098199620) (lf 182524098199620)) (node (lf 9372026984762366017710) (lf 6493992585651732906004) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10403111059) (lf 864791193341919286) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503480342) (lf 105565330604086) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12544308434414017740820) (lf 9150621011627589025888) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140204310388927) (lf 882787997316579350) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888236557) (lf 1080980466318344203) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866551) (lf 136354072559706) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862863) (lf 6051225685288554807304) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 7453367399271520305184) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3424615) (lf 108864000032838) (lf 872488965)) (node (lf 8338730055520019054755) (lf 1053944574500093976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736542807803314182) (lf 9371846811632964010042) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925227) (lf 7010483400919983849484) (lf 1925227) (lf 1925227))) (node (node (lf 385035) (lf 126452897726488) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 125354795368476) (lf 4228243499) (lf 4228243499)) (node (lf 1695947) (lf 8634112164368642523208) (lf 1695947) (lf 1695947)) (node (lf 974931) (lf 7453376399873705295892) (lf 974931) (lf 974931))) (node (node (lf 954848892909928580) (lf 1053944574500093963) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 123157785346106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254830104726) (lf 9372063010803357253738) (lf 135254830104726) (lf 135254830104726)) (node (lf 3416479) (lf 6272631660065350516762) (lf 3416479) (lf 3416479))) (node (node (lf 10537312397) (lf 1053965465221333003) (lf 10537312397) (lf 10537312397)) (node (lf 175926222913568) (lf 139653412798566) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 7305649318299359805448) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 7231916400593078714404) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 891820485338775620) (lf 11074183301)) (node (lf 15503581351) (lf 1053952271081603096) (lf 15503581351) (lf 15503581351)) (node (lf 4899528713) (lf 8855355995265201438784) (lf 4899528713) (lf 4899528713)) (node (lf 62129856929895) (lf 7453277316283856453644) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433735) (lf 12214951990) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 7379535384781250838556) (lf 1450033) (lf 1450033)) (node (lf 15101173961) (lf 9372062994310682837068) (lf 15101173961) (lf 15101173961)) (node (lf 2023543) (lf 828750302432985110) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768341) (lf 918844284475113544) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819325099) (lf 139650862661696) (lf 12819325099) (lf 12819325099)) (node (lf 1549304248150851608) (lf 1071950177655177258) (lf 1549304248150851608) (lf 1549304248150851608)) (node (lf 3211535) (lf 909828290133966874) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 1080992562489983082) (lf 14966595743) (lf 14966595743)) (node (lf 97322144410151951708749891) (lf 8412580088802280210486) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731139018789) (lf 792708308187611144) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 7453277330577507614758) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 1144030862041055256) (lf 101166882275492) (lf 101166882275492)) (node (lf 99739700883462732043010058) (lf 8043699260418551283784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735787) (lf 828744804740546580) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187981) (lf 15033171979) (lf 1187981) (lf 1187981)) (node (lf 3959840803) (lf 9371900838335818137628) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 8486511200076538052698) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 7231889371298733047830) (lf 2023607) (lf 2023607))) (node (node (lf 85232590831888008332066826) (lf 1144024264971190283) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 128656551526476) (lf 34638576148527) (lf 34638576148527)) (node (lf 120410617757850) (lf 5903624711100845686792) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162395) (lf 7305658338692754096160) (lf 3162395) (lf 3162395))) (node (node (lf 87046200935750735069642768) (lf 1080949679992307736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042054213) (lf 8486457137089800208438) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 8781559980984648679432) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 909818391173873702) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3440973) (lf 792726999885283370) (lf 90117)) (node (lf 106113677910173) (lf 12885426200) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115941660810297348) (lf 8265123229802647207990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526599) (lf 6051198665889813790732) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 13490069641) (lf 3473789) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 1144034160575987736) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 8855355999663247949896) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192058031) (lf 6493947549655459119124) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1319057) (lf 15436177510) (lf 1319057) (lf 1319057)) (node (lf 12550824099) (lf 8412724189696705167388) (lf 12550824099) (lf 12550824099)) (node (lf 1745107) (lf 8855473103149164445786) (lf 1745107) (lf 1745107)) (node (lf 16712122552) (lf 7305703369191469744150) (lf 16712122552) (lf 16712122552))) (node (node (lf 102814874558611) (lf 1053954472319729740) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251527134608588390430) (lf 123159530176596) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701903) (lf 666607518621007880) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391773) (lf 765699904562872352) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204359) (lf 3277151) (lf 7453367408067613327408) (lf 1204359)) (node (lf 3422871587) (lf 1026920777309929496) (lf 3422871587) (lf 3422871587)) (node (lf 7822338331541218279556) (lf 7822284280641524072506) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642343) (lf 7305586270103599759372) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000833945388945089052676) (lf 105562176487448) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288637453) (lf 1144042956669141016) (lf 3288637453) (lf 3288637453)) (node (lf 13758980237) (lf 9371927884122838220872) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 828755799856988180) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 981884783653765174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 123157516910646) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112082825364) (lf 9372063005305799114848) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204243140798) (lf 8191264178321450680342) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1279038238836817932) (lf 1144030862913814612) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7084410014100092207262) (lf 131956428636256) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140202699612367) (lf 6051252706886319079432) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244331) (lf 909815092638990368) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 122058139566174) (lf 4630618117)) (node (lf 15369281669) (lf 1035933474257109016) (lf 15369281669) (lf 15369281669)) (node (lf 13893181639) (lf 9371900854828492554298) (lf 13893181639) (lf 13893181639)) (node (lf 1630361895557480490) (lf 7453223273088327909388) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647215) (lf 136348502523928) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 139648446742556) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 9371999941716876279880) (lf 14966972619) (lf 14966972619)) (node (lf 13651122103079349665842) (lf 1071938082557460500) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1237015) (lf 918839886428602432) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 136351925076026) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967253) (lf 720652914045222924) (lf 8120967253) (lf 8120967253)) (node (lf 3178761) (lf 828753601236353050) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 1080989263955099748) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 139654083887216) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 747672311913824264) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 7231979450987862016036) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 3424627) (lf 999907975907491910) (lf 73735)) (node (lf 11879637157) (lf 1008918473160097816) (lf 11879637157) (lf 11879637157)) (node (lf 7047028745) (lf 8634031095177303195712) (lf 7047028745) (lf 7047028745)) (node (lf 69826572574799) (lf 1071957875780075532) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600842271574581133446) (lf 13422362631) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174686383) (lf 9150449837458353291292) (lf 16174686383) (lf 16174686383)) (node (lf 16174915729) (lf 8634085149367948017748) (lf 16174915729) (lf 16174915729)) (node (lf 8523800631) (lf 6493992586751244533782) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910025) (lf 1008916277022687304) (lf 1677910025) (lf 1677910025)) (node (lf 102816351084699) (lf 125357748158536) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275530) (lf 5460866824533992112136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 882790196339834906) (lf 3178773) (lf 3178773))) (node (node (lf 14966579351) (lf 1117024658043895920) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 8265042165009354391606) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 101164197412872) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 999900283486847014) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 7453340383171314171946) (lf 155659)) (node (lf 123708011454621) (lf 14630469656) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 8486511180285328752694) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 828743704692031500) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 1117015860944044056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 8412670170690432434248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994831) (lf 6272613642368306118676) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 16107044875) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 9371954881531346681884) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794259) (lf 9150666044325327929434) (lf 1794259) (lf 1794259)) (node (lf 2089087) (lf 891813891356016662) (lf 2089087) (lf 2089087))) (node (node (lf 120409073868947) (lf 1144026463994478603) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691372719) (lf 131955623329876) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913288357932668928030) (lf 6272568599774962565128) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211553) (lf 855785095008075808) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3490145) (lf 909823888732012592) (lf 1335435)) (node (lf 12013838499) (lf 1116992771199516696) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 7822320309438543102010) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454227529) (lf 6272586616372495335436) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 918820095555379338) (lf 116557292929048) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 164929965686796) (lf 100066027552796) (lf 164929965686796) (lf 164929965686796)) (node (lf 1695823) (lf 8855446071655795523656) (lf 1695823) (lf 1695823)) (node (lf 202317723713584) (lf 855785094202769428) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 46731190509573) (lf 1035927979182309430) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841239) (lf 131953610063926) (lf 105015642841239) (lf 105015642841239)) (node (lf 14161600663) (lf 9150639028225121796196) (lf 14161600663) (lf 14161600663)) (node (lf 3187075) (lf 6272613645666841002010) (lf 3187075) (lf 3187075))) (node (node (lf 10805813403) (lf 1053962168901124186) (lf 10805813403) (lf 10805813403)) (node (lf 9371810785588483047582) (lf 128658162139236) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371954918371161129118) (lf 7231844327605877866504) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391789) (lf 6494019616045590200356) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3506539) (lf 7453376422963449479230) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 1144019866924613656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503843527) (lf 9371981919621785370682) (lf 15503843527) (lf 15503843527)) (node (lf 129207851638955) (lf 7453232280287582666764) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302673) (lf 819740903416971292) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8264961085922410414108) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 8486511192379956658252) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 7010456384819777716246) (lf 1859795) (lf 1859795))) (node (node (lf 10256632912558071889926) (lf 1053947875249963072) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638576115739) (lf 119859653066816) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120868889) (lf 765696606900404250) (lf 8120868889) (lf 8120868889)) (node (lf 3293449) (lf 7453250302382673575962) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 1144039658134208523) (lf 6375596059) (lf 6375596059)) (node (lf 12953460897) (lf 8264979114614571089974) (lf 12953460897) (lf 12953460897)) (node (lf 15504007363) (lf 7231889363602151653384) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 8191264186018032074788) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 11879637129) (lf 981901273039798296) (lf 11879637129) (lf 11879637129)) (node (lf 13490495625) (lf 8486511185782886891584) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291503) (lf 7453376395475658784780) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473613) (lf 13691347020) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 8043681221830785957916) (lf 16174686353) (lf 16174686353)) (node (lf 16175079569) (lf 8634103163766457532500) (lf 16175079569) (lf 16175079569)) (node (lf 2040055) (lf 738672809240461334) (lf 2040055) (lf 2040055))) (node (node (lf 2214797321) (lf 1035937874518523976) (lf 2214797321) (lf 2214797321)) (node (lf 1581213) (lf 136352864600136) (lf 1581213) (lf 1581213)) (node (lf 12765570287405265141786) (lf 6051162634893771505672) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326229) (lf 8781559990880253329434) (lf 3326229) (lf 3326229))) (node (node (lf 18143888220177) (lf 1144050654123114616) (lf 18143888220177) (lf 18143888220177)) (node (lf 8338874188302428700867) (lf 9150485880549023481910) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909249589412) (lf 7453367386077380771848) (lf 125909249589412) (lf 125909249589412)) (node (lf 3227973) (lf 7453340380972290916390) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 891806191687614506) (lf 548883)) (node (lf 1008911880453079196) (lf 15704342552) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377215173) (lf 8486529194683838267446) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 7453151215494289850380) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1269899) (lf 85771235328007) (lf 1269899) (lf 1269899)) (node (lf 837765199679471754) (lf 1080989262411497496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634058124478159274122) (lf 9150539933640156676168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773452495) (lf 7305631310497920057364) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 16643981323) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 8855473069064303984668) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698569875) (lf 8855464099248444571744) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 7453340372176197894166) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 8043618172539877081226) (lf 1035944471588290644) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117023) (lf 126458467762266) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321423) (lf 7453160220494521352200) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 7305766425083811184672) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3424613) (lf 104465953521726) (lf 1597603)) (node (lf 15235080355) (lf 954865381221548056) (lf 15235080355) (lf 15235080355)) (node (lf 56630151012419) (lf 8633977048683239768122) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282160193960349040712) (lf 7453178237092054122508) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 385041) (lf 125353386082328) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 116558702215196) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 8855464086054305038408) (lf 6375989319) (lf 6375989319)) (node (lf 974965) (lf 7453340371076686266388) (lf 974965) (lf 974965))) (node (node (lf 117108525670547) (lf 1080963975456096310) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322647) (lf 112162668904506) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577519767) (lf 9150666050922397696102) (lf 16577519767) (lf 16577519767)) (node (lf 3260675) (lf 7305631313796454940698) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 1144034161180262490) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028272) (lf 128658296356966) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321377) (lf 6272631650169745866760) (lf 15101321377) (lf 15101321377)) (node (lf 3211569) (lf 765702103586127908) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 909831585313407038) (lf 10000375941)) (node (lf 12282290339) (lf 1008916274136809496) (lf 12282290339) (lf 12282290339)) (node (lf 57729259987013) (lf 9150485886046581620800) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207784521898) (lf 765688909446594572) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1433739) (lf 1053928084040663068) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 9150404801462079504412) (lf 16040452263) (lf 16040452263)) (node (lf 15101190345) (lf 9150621000632472748108) (lf 15101190345) (lf 15101190345)) (node (lf 991349) (lf 6051252714582900473878) (lf 991349) (lf 991349))) (node (node (lf 12282159251) (lf 1116998270033264704) (lf 12282159251) (lf 12282159251)) (node (lf 1414164371814629402) (lf 128655746220096) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120770585) (lf 909818392046288934) (lf 8120770585) (lf 8120770585)) (node (lf 3244301) (lf 7453277323980437848090) (lf 3244301) (lf 3244301))) (node (node (lf 10805829787) (lf 1117019160485757030) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 7379562420672666271798) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 7231916385199915925512) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244351) (lf 7010528451209908797478) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 1053958868151468056) (lf 12416491657) (lf 12416491657)) (node (lf 50032947060803) (lf 9150639008433912496192) (lf 50032947060803) (lf 50032947060803)) (node (lf 110621361578709332299202606) (lf 8781559983183671934988) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9731940489) (lf 14630871130) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 8855355975473992138780) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069697327248) (lf 9371981933915436531796) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 17114783927) (lf 6494019608349008805910) (lf 17114783927) (lf 17114783927))) (node (node (lf 32437673615379) (lf 1080973871060746312) (lf 32437673615379) (lf 32437673615379)) (node (lf 69823350956091) (lf 123158993305676) (lf 69823350956091) (lf 69823350956091)) (node (lf 122060489244874) (lf 7453115184498247565320) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277079) (lf 7305649331493499338784) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293661) (lf 954848888546885656) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505150531) (lf 8043735279319965663286) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616135) (lf 8781541966586139164680) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 7453376409769309945894) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 855785096081817648) (lf 1138821)) (node (lf 1335331) (lf 837769590141796376) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 9371981917422762115126) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 5682272791614206427148) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 15944059559941) (lf 1105944) (lf 15944059559941) (lf 15944059559941)) (node (lf 8633913991695749628042) (lf 1117019159478976536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 182524098199564) (lf 8486484168583169130568) (lf 182524098199564) (lf 182524098199564)) (node (lf 8855513644349823500462) (lf 7453223277486374420500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 900819985864507403) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 109963377180726) (lf 105015777091763) (lf 105015777091763)) (node (lf 117112149942421) (lf 9371981940512506298464) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310257855) (lf 7453376400973216923670) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15944730714125) (lf 1080980468130512980) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 139652607492186) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862815) (lf 828747002958528520) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 882793494874718240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 1071965575314260038) (lf 1409359877)) (node (lf 1351717) (lf 1080966172666970136) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347334) (lf 8043699252721969889338) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076604459) (lf 7305631306099873546252) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647179) (lf 126453166161944) (lf 647179) (lf 647179)) (node (lf 7449468971) (lf 126454307012636) (lf 7449468971) (lf 7449468971)) (node (lf 1695943) (lf 8855473093253559795784) (lf 1695943) (lf 1695943)) (node (lf 974899) (lf 891794097059708948) (lf 974899) (lf 974899))) (node (node (lf 116558702747794) (lf 1053944576715079738) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076626847213796245654) (lf 125356808634426) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135254024700054) (lf 9372063014101892137072) (lf 135254024700054) (lf 135254024700054)) (node (lf 3449251) (lf 828752501724708890) (lf 3449251) (lf 3449251))) (node (node (lf 720662262378037388) (lf 1053965467436007520) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575609) (lf 131957099724906) (lf 12953575609) (lf 12953575609)) (node (lf 7181475939) (lf 7453223270889304653832) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 7453277329477995986980) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 909834883848290372) (lf 13221666949)) (node (lf 15503646887) (lf 1080973869248479256) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 9150503900445091135552) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574827) (lf 792710507210866700) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695879) (lf 12482723851) (lf 1695879) (lf 1695879)) (node (lf 4362477585) (lf 8264979100320919928860) (lf 4362477585) (lf 4362477585)) (node (lf 16174915785) (lf 8486484175180238897236) (lf 16174915785) (lf 16174915785)) (node (lf 8523817079) (lf 7305631311597431685142) (lf 8523817079) (lf 8523817079))) (node (node (lf 13745439023113) (lf 954873077803057159) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325083) (lf 112163608428616) (lf 12819325083) (lf 12819325083)) (node (lf 1549304248956157976) (lf 111063023394890) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3244303) (lf 101165405372442) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 1080992560946429963) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 9150449851752004452406) (lf 13356277955) (lf 13356277955)) (node (lf 13134604255219359170628) (lf 855785093397463048) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3375425) (lf 855785095410728998) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205143286557491204) (lf 3375485) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 96768164659336) (lf 1035947767908483096) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291179273090748661770) (lf 8265060189303468556360) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090831) (lf 7453160227091591118868) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805715081) (lf 15033524320) (lf 10805715081) (lf 10805715081)) (node (lf 3959840787) (lf 8412697168098940895260) (lf 3959840787) (lf 3959840787)) (node (lf 6107603027) (lf 8855446081551400173658) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 7305676347593705472022) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897477251082) (lf 1144024265844047944) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576148511) (lf 131955086458956) (lf 34638576148511) (lf 34638576148511)) (node (lf 999919527894007962) (lf 6493920521460625080328) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 7453232291282698944544) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919820312) (lf 1116978477548142616) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 55531042086981) (lf 8634031089679745056822) (lf 55531042086981) (lf 55531042086981)) (node (lf 65428391780423) (lf 1071931485487693832) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162443) (lf 8781559997477323096102) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 855785095679164458) (lf 155653)) (node (lf 123705863954589) (lf 13422362648) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853827) (lf 8486484158687564480566) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526567) (lf 6124985642184786214924) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 900799099506311300) (lf 3506557) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959775267) (lf 1026943867054456856) (lf 3959775267) (lf 3959775267)) (node (lf 129207314784459) (lf 9150503904843137646664) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735759) (lf 828747003763834900) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1450129) (lf 15704580202) (lf 1450129) (lf 1450129)) (node (lf 12550824083) (lf 8486511165991677591580) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 9150621008329054142554) (lf 14698586323) (lf 14698586323)) (node (lf 16712122552) (lf 7453277321781414592534) (lf 16712122552) (lf 16712122552))) (node (node (lf 120407060603027) (lf 1080976068271767559) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 125358553464916) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451407) (lf 5682272789415183171592) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490077) (lf 7231916398394055458848) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3318163) (lf 7453376415266868084784) (lf 1335431)) (node (lf 6644097059) (lf 1035927976698888216) (lf 6644097059) (lf 6644097059)) (node (lf 8412634141899923931268) (lf 8265006138411358617658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243913) (lf 7453160222693544607756) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 702640716170477700) (lf 109960223064088) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 164929965735972) (lf 1117024657037197336) (lf 164929965735972) (lf 164929965735972)) (node (lf 112713566560397) (lf 8412724213885960978504) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 7453250299084138692628) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220629) (lf 1008906378532012043) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 125356540198966) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295793812) (lf 8855473108646722584676) (lf 14295793812) (lf 14295793812)) (node (lf 140203706269886) (lf 909809595080851478) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1279039888305586188) (lf 1008926172627337306) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9371810785588751548590) (lf 136354475212896) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202699612319) (lf 6272613635771236352008) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260715) (lf 8781559994178788212768) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3391851) (lf 130854232637544) (lf 2483200005)) (node (lf 125355399856260) (lf 1053947873035026456) (lf 125355399856260) (lf 125355399856260)) (node (lf 127007486189767) (lf 8486511182484352008250) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411962059) (lf 738667311682322444) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81605370723245044590002182) (lf 139647305891864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 6863008536317934354460) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 9150666034429723279432) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 6051225692985136201750) (lf 2023651) (lf 2023651))) (node (node (lf 30238650343447) (lf 954868683179196480) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711688377) (lf 109964048269376) (lf 16711688377) (lf 16711688377)) (node (lf 6510256153) (lf 101164465954828) (lf 6510256153) (lf 6510256153)) (node (lf 3211529) (lf 7305658335394219212826) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 1080989262411497483) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 139654620758136) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 6494019600652427411464) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 7453340379872779288612) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3473779) (lf 1071965570348154950) (lf 188423)) (node (lf 12416508069) (lf 1035940071326973976) (lf 12416508069) (lf 12416508069)) (node (lf 13490512069) (lf 9150539929242110165056) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324327) (lf 7305766414088694906892) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 13422878792) (lf 1187857) (lf 1187857)) (node (lf 132504104607919) (lf 9371810766343270563868) (lf 132504104607919) (lf 132504104607919)) (node (lf 16175079625) (lf 8855446078252865290324) (lf 16175079625) (lf 16175079625)) (node (lf 7986798647) (lf 7010501420816051503126) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 1026930675263766600) (lf 18143619751945) (lf 18143619751945)) (node (lf 855786745484361882) (lf 126457259802696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558297154224275482) (lf 5534653800828964536328) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 7453376403172240179226) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 1117024658312331376) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 8412616117599299239990) (lf 15235342531) (lf 15235342531)) (node (lf 15369781444) (lf 7305766411889671651336) (lf 15369781444) (lf 15369781444)) (node (lf 3457347) (lf 101166210678822) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 286731) (lf 3490133) (lf 7453367404769078444074) (lf 286731)) (node (lf 123708011454609) (lf 15033171992) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 8634085132875273601078) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 7010429357724455305228) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 352267) (lf 3408255) (lf 352267) (lf 352267)) (node (lf 102816082649251) (lf 1144037459110920216) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634004080183119200394) (lf 8486457146985404858440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994799) (lf 6493974571253223391252) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812127763) (lf 16107266160) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 8486529180390187106332) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728707) (lf 9372063002007264231514) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 909828289865531414) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6862900449933387776138) (lf 981901276328181844) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372703) (lf 136353669906516) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357382577569822) (lf 6493929528659879837704) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244321) (lf 891813892027105312) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3514795) (lf 8781560002974881234992) (lf 1597579)) (node (lf 15235063971) (lf 1144014369366392856) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 8043681238323460374586) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 828747003226963980) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918820095354028164) (lf 119856096296984) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 9371954905720602493000) (lf 5302214727) (lf 5302214727)) (node (lf 202317723664432) (lf 909828289731313684) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 10182728842672787832836) (lf 1053942377423388726) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 136351656640566) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716423) (lf 9150666049822886068324) (lf 16577716423) (lf 16577716423)) (node (lf 3195139) (lf 6493974574551758274586) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 1080983764853276683) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371806279240076607646) (lf 131956697071716) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1843297) (lf 7305631303900850290696) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 828755800930730020) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 891817186803892286) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 918844280247222296) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486430125394151096454) (lf 9372062984415078187066) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857656139978) (lf 828755799320117260) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433745) (lf 864776899690758172) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 8412535038512355262492) (lf 12819226795) (lf 12819226795)) (node (lf 13893214409) (lf 8486529206778466173004) (lf 13893214409) (lf 13893214409)) (node (lf 1859763) (lf 7305604289999667413014) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856673923078) (lf 1080969472745799744) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576050203) (lf 123158187999296) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967241) (lf 909811794976522266) (lf 8120967241) (lf 8120967241)) (node (lf 3326217) (lf 765696606027989018) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 1053968765702455398) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 8412553067204515938358) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 7305676339897124077576) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 909817291662245924) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 1008922871206674456) (lf 12416508041) (lf 12416508041)) (node (lf 110514207752328) (lf 9150593972437638709312) (lf 110514207752328) (lf 110514207752328)) (node (lf 110621361578709332567834670) (lf 891789699013197836) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 2214731785) (lf 14228185172) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 8412616103305648078876) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069697327304) (lf 9150611997831264501844) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16712130743) (lf 828753600967917590) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1035937874786959432) (lf 1269787) (lf 1269787)) (node (lf 12886425756) (lf 139651399532616) (lf 12886425756) (lf 12886425756)) (node (lf 122610245066955) (lf 6272523563778688778248) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 6272631663363885400096) (lf 3162391) (lf 3162391))) (node (node (lf 35736342732825) (lf 10469212184) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 9371846809433940754486) (lf 1613893) (lf 1613893)) (node (lf 15369535652) (lf 882780300735184904) (lf 15369535652) (lf 15369535652)) (node (lf 3342661) (lf 855775195645329446) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 8191264189316566958122) (lf 548899)) (node (lf 8265006124671624773776) (lf 16107044888) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111478853765) (lf 8634103147273783115830) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071983720075411622) (lf 8191020978444014092300) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1400971) (lf 100064886702087) (lf 1400971) (lf 1400971)) (node (lf 1053937981793255562) (lf 1117018059967332376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1679437) (lf 9371900862525073948744) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 7453205263087864905748) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 16644137080) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 8855491083462813499420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 9371972933313251541088) (lf 1744981) (lf 1744981)) (node (lf 1720444884026638398) (lf 7305793441184017317910) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1286173) (lf 1053958870366240852) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 128657491050586) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114603743) (lf 675614717875765256) (lf 17114603743) (lf 17114603743)) (node (lf 3211559) (lf 7453340377673756033056) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 909834889216999492) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 1026922976333217816) (lf 12013887651) (lf 12013887651)) (node (lf 12027628456416746422278) (lf 8855337977568157040698) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13282196226605860044872) (lf 6272613637970259607564) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 647185) (lf 125351036649483) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 119857237147676) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 9150611991234194735176) (lf 7449731143) (lf 7449731143)) (node (lf 958547) (lf 7453367392674450538516) (lf 958547) (lf 958547))) (node (node (lf 117108525670533) (lf 864793392365174842) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 116560715481146) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254830104774) (lf 9372063008604333998182) (lf 135254830104774) (lf 135254830104774)) (node (lf 3318163) (lf 7453205266386399789082) (lf 3318163) (lf 3318163))) (node (node (lf 10805813397) (lf 1144034161448697946) (lf 10805813397) (lf 10805813397)) (node (lf 175926223028256) (lf 131956831289446) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101313184) (lf 6493992579054663139336) (lf 15101313184) (lf 15101313184)) (node (lf 3244337) (lf 828759099465662500) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 8781560010671462629438) (lf 11074117765)) (node (lf 15503515811) (lf 1026930672914726936) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 9371846814931498893376) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071985919098699946) (lf 828759097855049740) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695883) (lf 1116978478823964700) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 9371765730346996776988) (lf 16040583343) (lf 16040583343)) (node (lf 16174932169) (lf 9150666036628746534988) (lf 16174932169) (lf 16174932169)) (node (lf 958565) (lf 6272613643467817746454) (lf 958565) (lf 958565))) (node (node (lf 12282224791) (lf 1144019867529101376) (lf 12282224791) (lf 12282224791)) (node (lf 1414164371814563866) (lf 131954281152576) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1549304248956256328) (lf 792727000757698602) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3260685) (lf 855785094605422618) (lf 3260685) (lf 3260685))) (node (node (lf 10805829783) (lf 1117019160754192486) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 7822284278442500816950) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 7305703361494888349704) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 7453250308979743342630) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 1080980466318344216) (lf 12416589961) (lf 12416589961)) (node (lf 58829979623499) (lf 9372062987713613070400) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361574202983892762670) (lf 5903633724897170210836) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715085) (lf 15033171975) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 8043735265026314502172) (lf 3691405347) (lf 3691405347)) (node (lf 1080987069697294480) (lf 9150639019429028773972) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2023655) (lf 828755799991205910) (lf 2023655) (lf 2023655))) (node (node (lf 50031738740763) (lf 1117002667811340360) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956087) (lf 125358016593996) (lf 69823350956087) (lf 69823350956087)) (node (lf 122060489244826) (lf 630578721601978376) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293463) (lf 7453223284083444187168) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293657) (lf 1008892084880637976) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412161093) (lf 8265096208204882935862) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 8191264170624869285896) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260743) (lf 891803992664358950) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 909828291610361904) (lf 1204357)) (node (lf 2617548835) (lf 864791188308672536) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 9372026953419035902006) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 6051207673089068548108) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1946296333) (lf 1138712) (lf 1946296333) (lf 1946296333)) (node (lf 3288686629) (lf 1144040757645852696) (lf 3288686629) (lf 3288686629)) (node (lf 1495237412451287052) (lf 8634058121173113978952) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9372026984762365821102) (lf 828753600833699860) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161207443) (lf 918834388870463542) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 112162400469046) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295908548) (lf 9150639026026098540640) (lf 14295908548) (lf 14295908548)) (node (lf 140203773386943) (lf 8191246163922941165590) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888187405) (lf 1117009264881107028) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866527) (lf 125359358771296) (lf 140200551866527) (lf 140200551866527)) (node (lf 14967070927) (lf 7305604282303086018568) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 7453376406470775062560) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 999910180299456586) (lf 2483101701)) (node (lf 6778298403) (lf 1144016568389681176) (lf 6778298403) (lf 6778298403)) (node (lf 12027736546106338197510) (lf 8265096210403906191418) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630363545429098570) (lf 7453205258689818394636) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385031) (lf 128652189450264) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 128653330300956) (lf 4228243495) (lf 4228243495)) (node (lf 1827023) (lf 9150620998433449492552) (lf 1827023) (lf 1827023)) (node (lf 811091) (lf 8191264177221939052564) (lf 811091) (lf 811091))) (node (node (lf 116558232961156) (lf 1080966172666970123) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 126456320278586) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254830006422) (lf 747672312786239496) (lf 135254830006422) (lf 135254830006422)) (node (lf 3482023) (lf 7010501423015074758682) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 1117015861950873696) (lf 1302559) (lf 1302559)) (node (lf 12953575601) (lf 136355146301546) (lf 12953575601) (lf 12953575601)) (node (lf 7181492323) (lf 828753600028393480) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 792723701350400036) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 999906876395864132) (lf 13221798021)) (node (lf 127005875298467) (lf 1117002666804314136) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028805) (lf 8043735284817523802176) (lf 7047028805) (lf 7047028805)) (node (lf 62129856929839) (lf 855785093665898508) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433759) (lf 12483387450) (lf 1433759) (lf 1433759)) (node (lf 7583834161) (lf 8633913981795782049820) (lf 7583834161) (lf 7583834161)) (node (lf 13758963857) (lf 9371927890719907987540) (lf 13758963857) (lf 13758963857)) (node (lf 8121147495) (lf 7453205264187376533526) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 954873081225707592) (lf 1677910037) (lf 1677910037)) (node (lf 12550824091) (lf 116561655005256) (lf 12550824091) (lf 12550824091)) (node (lf 1794139) (lf 130854232694894) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7305766421785276301338) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 1080992562758418538) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 7527172402059630149686) (lf 13624713411) (lf 13624713411)) (node (lf 13134604255219359170596) (lf 891813890416492552) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3408193) (lf 882806693175001126) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205143287027277830) (lf 3391869) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166211170440) (lf 1053962166686400536) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291233317385788735498) (lf 8412634141893413404744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090799) (lf 5903651739295679725588) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456905) (lf 15301640203) (lf 11879456905) (lf 11879456905)) (node (lf 12550856883) (lf 8486484144393913319452) (lf 12550856883) (lf 12550856883)) (node (lf 5704933443) (lf 9150593986731289870426) (lf 5704933443) (lf 5704933443)) (node (lf 8121147497) (lf 7453250300183650320406) (lf 8121147497) (lf 8121147497))) (node (node (lf 85232590957989897410068490) (lf 954875280517398604) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 136353133035596) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 828743704423596040) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 7231889376796291186720) (lf 3244315) (lf 3244315))) (node (node (lf 87046201075363972919820304) (lf 1144000075715018776) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505150469) (lf 8855392018564662329398) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029808136231) (lf 5534689831825006821388) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 828759099868315690) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 909828291207708714) (lf 286725)) (node (lf 123708011454623) (lf 13690830872) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 9371927874227233570870) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 6272559594774731063308) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 7181000739) (lf 1035951066443415576) (lf 7181000739) (lf 7181000739)) (node (lf 129207314800843) (lf 8043735289215570313288) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735727) (lf 7010456383720266088468) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 15704612970) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 8634085118581622439964) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916739) (lf 9371981937213971415130) (lf 14295916739) (lf 14295916739)) (node (lf 2039992) (lf 792716004769005590) (lf 2039992) (lf 2039992))) (node (node (lf 120409073885339) (lf 1080976068271767563) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405495) (lf 126458065109076) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393756454942) (lf 5903633718300100444168) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522845) (lf 7305703374689027883040) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3342687) (lf 891809490222497840) (lf 1597575)) (node (lf 11208532131) (lf 1053942375476805656) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 8633941019886220738618) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 5903651734897633214476) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7526974222789667537028) (lf 109960491499544) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 164929965735948) (lf 1144046255204073496) (lf 164929965735948) (lf 164929965735948)) (node (lf 13758931085) (lf 8486511190180933402696) (lf 13758931085) (lf 13758931085)) (node (lf 202317723713640) (lf 828759098391920660) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 46731190509587) (lf 1008906381418037302) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669463) (lf 126456051843126) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967005383) (lf 9150621013826612281444) (lf 14967005383) (lf 14967005383)) (node (lf 1148553160883421374) (lf 8781559988681230073878) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88521223397525) (lf 1026940571136852058) (lf 88521223397525) (lf 88521223397525)) (node (lf 9371810785588751548574) (lf 139653010145376) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 17114587343) (lf 6493974564656153624584) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 828753601907441700) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 7453367415764194721854) (lf 4630683653)) (node (lf 1368103) (lf 1080969471201902616) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 9371954898024021098554) (lf 15503794375) (lf 15503794375)) (node (lf 131407411962027) (lf 828753600296828940) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187979) (lf 10470088732) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 7084369465202851627036) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 9372062992111659581512) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 6272586621870053474326) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 981890281211904064) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136352328261814) (lf 112163071557696) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120868937) (lf 891789699885613068) (lf 8120868937) (lf 8120868937)) (node (lf 3227913) (lf 7453232287984164061210) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 1080989264223535204) (lf 2080595991) (lf 2080595991)) (node (lf 12953526449) (lf 7379535399074901999670) (lf 12953526449) (lf 12953526449)) (node (lf 15369789603) (lf 828755799051681800) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 7453367401470543560740) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3539315) (lf 8781650089261079969866) (lf 319495)) (node (lf 11208532105) (lf 1080976068271767576) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 9371900858127027437632) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324303) (lf 7453340366678639755276) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1140957193) (lf 13422362635) (lf 1140957193) (lf 1140957193)) (node (lf 12953460881) (lf 7527172387765978988572) (lf 12953460881) (lf 12953460881)) (node (lf 15101141137) (lf 9371954912317672259668) (lf 15101141137) (lf 15101141137)) (node (lf 17114800375) (lf 7231862349700968775702) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797333) (lf 1026930672914726923) (lf 2214797333) (lf 2214797333)) (node (lf 1581243) (lf 128656283091016) (lf 1581243) (lf 1581243)) (node (lf 1558297154224209946) (lf 5682227753418909384712) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 8191264180520473935898) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 1144046255204073483) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 8633977046484216512566) (lf 14161633475) (lf 14161633475)) (node (lf 15369781412) (lf 7453340364479616499720) (lf 15369781412) (lf 15369781412)) (node (lf 3178821) (lf 1071957877524906022) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3178841) (lf 882798992432857130) (lf 548875)) (node (lf 864779649745649808) (lf 15301640216) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747322053) (lf 9150593966940080570422) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805189808295) (lf 7231790286609372577804) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 614411) (lf 3441023) (lf 614411) (lf 614411)) (node (lf 129205167055019) (lf 1035953265466703896) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478226456714) (lf 8634031099575349706824) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773485263) (lf 828750302298767380) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5570256915) (lf 16643981319) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 8855464061865049227292) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 8486529217773582450784) (lf 1728659) (lf 1728659)) (node (lf 1720444884563640414) (lf 101165136936982) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 8043492070650799079562) (lf 1008922873824018516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117047) (lf 139652204838996) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321435) (lf 828744803935240200) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 909828290536620064) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3375461) (lf 891817192172601406) (lf 1335443)) (node (lf 11476983971) (lf 864793387331960856) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 8265042167208377647162) (lf 56629748359235) (lf 56629748359235)) (node (lf 66528037642313) (lf 7010456379322219577356) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 139275) (lf 123154362794008) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 109961632350236) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 8486529204579442917448) (lf 6375989323) (lf 6375989323)) (node (lf 16175194289) (lf 101165002719252) (lf 16175194289) (lf 16175194289))) (node (node (lf 83418980732527781374738436) (lf 1053942377691824182) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642742935) (lf 139650191573046) (lf 105015642742935) (lf 105015642742935)) (node (lf 14966907031) (lf 8855491124144743727206) (lf 14966907031) (lf 14966907031)) (node (lf 3227907) (lf 828750302701420570) (lf 3227907) (lf 3227907))) (node (node (lf 10537361557) (lf 1080983766665396314) (lf 10537361557) (lf 10537361557)) (node (lf 1581121) (lf 136354743648356) (lf 1581121) (lf 1581121)) (node (lf 6510338081) (lf 7453205256490795139080) (lf 6510338081) (lf 6510338081)) (node (lf 3522861) (lf 7231889378995314442276) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3244399) (lf 8781541996272953114686) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 954873077803057176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 7822320312737077985344) (lf 1646665) (lf 1646665)) (node (lf 130857656139946) (lf 7305676342096147333132) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695889) (lf 954848892238331932) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 8633895967397272535068) (lf 16040452267) (lf 16040452267)) (node (lf 15101190349) (lf 9150611993433217990732) (lf 15101190349) (lf 15101190349)) (node (lf 1728691) (lf 7453178242589612261398) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856606773254) (lf 1080969471201902603) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 32439015923739) (lf 125357211287616) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510157849) (lf 855771897982861344) (lf 6510157849) (lf 6510157849)) (node (lf 3178765) (lf 828759098794573850) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 1080990363466727526) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 8855274924974350483510) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442819) (lf 7453250292487068925960) (lf 15772442819) (lf 15772442819)) (node (lf 3162431) (lf 8781559996377811468324) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 1026937269984591896) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 9371954901322555981888) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 8191264172823892541452) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473609) (lf 14228217940) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564880016) (lf 8633977032190565351452) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1008919579920498832) (lf 9371972926716181774420) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17114783975) (lf 7305658333195195957270) (lf 17114783975) (lf 17114783975))) (node (node (lf 32437673631771) (lf 1053952273296474184) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 116561923440716) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 6493884492663606050824) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 6493992592248802672672) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777241) (lf 819740897712504856) (lf 53328528777241) (lf 53328528777241)) (node (lf 42336097181763) (lf 8486421108292781178934) (lf 42336097181763) (lf 42336097181763)) (node (lf 1892455) (lf 7453376393276635529224) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 8781505954281794551846) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 909820590197129258) (lf 77978150488493595035746308)) (node (lf 1008911880453079184) (lf 16643981336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907571875973) (lf 9371972910223507357750) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108012517094375590) (lf 666609717644263436) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1663115) (lf 85770966892568) (lf 1663115) (lf 1663115)) (node (lf 1053944579064422538) (lf 1144039658134208536) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 42336231399437) (lf 8265123239698251857992) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762366017742) (lf 6272631656766815633428) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14161191059) (lf 17046683659) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 9371999917527620468764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5704818709) (lf 8855473106447699329120) (lf 5704818709) (lf 5704818709)) (node (lf 140204310388959) (lf 7453367393773962166294) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143888236565) (lf 1080980467862077524) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309471) (lf 131956025983066) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321375) (lf 5903651732698609958920) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 7305793446681575456800) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3506533) (lf 909835988728627270) (lf 1089541)) (node (lf 15235113123) (lf 1035930175722176536) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 9150485882748046737466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860028488) (lf 828750301761896460) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 253963) (lf 125353654517784) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 123155772080156) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 9371972920119112007752) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 882786897804951572) (lf 974947) (lf 974947))) (node (node (lf 85771907383428) (lf 954865384912748602) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 119859250413626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122059885166742) (lf 9150666053121420951658) (lf 122059885166742) (lf 122059885166742)) (node (lf 3326211) (lf 6125057707475405668378) (lf 3326211) (lf 3326211))) (node (node (lf 10805813389) (lf 1026943867054456843) (lf 10805813389) (lf 10805813389)) (node (lf 1441187619047604256) (lf 136354877866086) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 7010501413119470108680) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 7010555471708161441828) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 1071961172301643838) (lf 13221601413)) (node (lf 12282355879) (lf 1035937872303685656) (lf 12282355879) (lf 12282355879)) (node (lf 7047028807) (lf 7822338327135587500096) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 7010555458514021908492) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 12214255627) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 7084387479601361141788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16175079631) (lf 9372026965513663807564) (lf 16175079631) (lf 16175079631)) (node (lf 958549) (lf 6493974572352735019030) (lf 958549) (lf 958549))) (node (node (lf 819742003734659206) (lf 1144019867797536832) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414162721943142426) (lf 136352327729216) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1549291054011318296) (lf 909820591069544490) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3162383) (lf 891813891624452122) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 1144040758250029158) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 8265006136212335362102) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 7453277314084833198088) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309887) (lf 828759099599880230) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828759099600830600) (lf 1117009263874179096) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979607107) (lf 7822338331533634011208) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192090855) (lf 6493929535256949604372) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456909) (lf 15033491552) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 9150539909450900865052) (lf 3691405331) (lf 3691405331)) (node (lf 1080987069563076752) (lf 9372062998708729348180) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16577781943) (lf 7010528442413815775254) (lf 16577781943) (lf 16577781943))) (node (node (lf 85231410240267290920763402) (lf 1117002668079775816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956079) (lf 126457528238156) (lf 69823350956079) (lf 69823350956079)) (node (lf 122060489179290) (lf 5534689829625983565832) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326231) (lf 828753601639006240) (lf 3326231) (lf 3326231))) (node (node (lf 87045020344130017658339344) (lf 1035913683047514136) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55530505183301) (lf 8412670160794827784246) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427989127207) (lf 909801898499457032) (lf 65427989127207) (lf 65427989127207)) (node (lf 3293511) (lf 8191264187117543702566) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 101166881767472) (lf 1335429)) (node (lf 2885984291) (lf 900819985864507416) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 9372062982216054931510) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 6272568601973985820684) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1946263557) (lf 100064886702104) (lf 1946263557) (lf 1946263557)) (node (lf 3288686605) (lf 1080992560946429976) (lf 3288686605) (lf 3288686605)) (node (lf 182524098150412) (lf 8855419050058031251528) (lf 182524098150412) (lf 182524098150412)) (node (lf 9372026984762097385646) (lf 7453232284685629177876) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013756563) (lf 954863182198259723) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 116560447045686) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295908500) (lf 9371999954911015813216) (lf 14295908500) (lf 14295908500)) (node (lf 140204243271902) (lf 891795196571336726) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1279039888305635348) (lf 1144030862645379156) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551833775) (lf 126458870415456) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587355) (lf 7453178234893030866952) (lf 17114587355) (lf 17114587355)) (node (lf 3162411) (lf 891800694129475616) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 111063023288394) (lf 4630585349)) (node (lf 1315106069256880132) (lf 900825483422728216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13490512067) (lf 8486457139288823463994) (lf 13490512067) (lf 13490512067)) (node (lf 1630363545429098538) (lf 828752500785184780) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385055) (lf 131950455947288) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 131951865233436) (lf 7449468967) (lf 7449468967)) (node (lf 1958095) (lf 8855491107652069310536) (lf 1958095) (lf 1958095)) (node (lf 811059) (lf 909808495569223700) (lf 811059) (lf 811059))) (node (node (lf 954848892909928580) (lf 1080966174479351866) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 128655343566906) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568218308758) (lf 909801899371872264) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3547567) (lf 7231862351899992031258) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 1035953267681312868) (lf 2214846491) (lf 2214846491)) (node (lf 12953575585) (lf 139653681234026) (lf 12953575585) (lf 12953575585)) (node (lf 6913024067) (lf 7305658325498614562824) (lf 6913024067) (lf 6913024067)) (node (lf 3424567) (lf 855785095276511268) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 3539313) (lf 1071964470836527172) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 1144024264971190296) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899512329) (lf 8412670166292385923136) (lf 4899512329) (lf 4899512329)) (node (lf 69826572574823) (lf 909828289194442764) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695903) (lf 12885426187) (lf 1695903) (lf 1695903)) (node (lf 11216124835161333678096) (lf 9371783744745506291740) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16175079629) (lf 8412724220483030745172) (lf 16175079629) (lf 16175079629)) (node (lf 8121147447) (lf 720658410730946582) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768329) (lf 954873077803057163) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550758555) (lf 119860189937736) (lf 12550758555) (lf 12550758555)) (node (lf 52232909840411) (lf 909831586185822270) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 7453340374375221149722) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 1117021359777448042) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 7822320307239519846454) (lf 14161584323) (lf 14161584323)) (node (lf 13134604253569890156580) (lf 909828288926007304) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440961) (lf 891813892429758502) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9731907717) (lf 3416479) (lf 9731907717) (lf 9731907717)) (node (lf 101166882275464) (lf 1080983764853276696) (lf 101166882275464) (lf 101166882275464)) (node (lf 120410416455883) (lf 8486421118188385828936) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735783) (lf 6051225691885624573972) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187977) (lf 15301959780) (lf 1187977) (lf 1187977)) (node (lf 12282388643) (lf 8634058096983858167836) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 8486529214475047567450) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583272) (lf 765694407004733462) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 87421711769747) (lf 981896878281670732) (lf 87421711769747) (lf 87421711769747)) (node (lf 96111964126363120197550110) (lf 139651667968076) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034767) (lf 7305577260705321746440) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 7305676353091263610912) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919787536) (lf 12214255640) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926090784102505085681668) (lf 9150539923744552026166) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 5682263784414951669772) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342667) (lf 7231916403891613597738) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p38273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123e04b848e8fe7018c062875710ee1d0c03c800722051d6e06287570eb621dc43487430fe601dc0048434a3d70cbc1d64493812e124a8f4c06f058a038a8f2c1c9011647928f3c30f2229479608691e3861e459a8f0c28b002205da8efc3112111473607784ad2399477607784b30bf247323b0c7610189476e3d188690ee2474a8ecc70d0b19475e3868384a3ab03143ab88770e8601e28e9c06302be05228e8c63b08f9470606580d12381473e1b881f6a39b116c8a8c06322a1472e1a79088a333057c8cc51c98eae0312881d10304951e6e3cd88250eea053a8e3c059026d46f603191bca38b0d341bf51c38e8621dc3b68148a383129c05351bf80c601f28dec03d00e946ee0af80ed056244528dcc063226946de031803f08c201da8dac3b105bd44560319147104a1e6c1248011000e44528a3c0630e961dd48a3513fa27e09328d9c06302be05323eac8510fa946c608681c7011a0d341878177234246be8a0877ca243005c06291210e5946b641287a6a24f025489351a98392022c8d447eb90d21faa8d5c11122f91fe63ec87f8a3530dfc0bb87d7104a1e028d3c7590189448e1a680c5224605da8d2d17103ed468e8b78752a34304340a3518d8da646328cfc37307654676062857f03f9466e44687c590fe1f128ccc06301da07040fb8147232f45043c6519590a21e928c9c09101ee455a8c8c86f0fbd463e37f887d8e1221b443f887ca31b1b6c37f481790fe205a875d1410f4521be438886e8ebf1d7c06247c3876643ac3e1518b83ba0eb2840c61f21014626179837d06a544e607a9138a30f1d9443c8744a30b12fc071518385b209fa8c0c4cb0b5545fe0798734a1f7032c06890faa2fb01b40f0832302ad45ee1e180fb041d45e606291210f411e7e43b879ea2ef057c03a5175875e0b7a8b9c8690f2d45c63c6916f90d21d1a8b1c06722c545b62d681fca2d7057c0fb516780ca459a8b4c88b0f85459e062875b0e631cc43b8814ea2cb013485f5163807601d28b0c8790ea142263618709211221820bac7570f3e03140ba828aa2bf2224389515d8da643c2885c6c3221620ba8add0b50bb9456607c915780aa02928aac8790f4144fe89f8796a277019c8a5474f837e066406280a30eae21dc3a747358122012c052472b8f261e6c39587350e861fdc89d51538eb603128a8c0c50eae1d6c39587310e861fcc89dd13b00f1453e43487f2a29b1e6c41287f6a2970884125514987ae10f28a3c075000a051a8a2c097228712e4071513da27a03128a0c8690ee144fe434875aa27b1d7485d81468f731cd43dc513b801210da89cc091036643ea89bc8770ed9446e032911aa26b01d487ec0c521fa1d0a899c8510efd44c62328424a22344443c9512f838e051a896c2d1067544ae43b8792a25321e43bd512784520a6a3f7c8770fdd449606291238ef6448643c8758a23f1e240fc511d83ee031487e87888323024c0c8511b821a4466062875b0e621dc40a451178222055a3b9c77310a21e6288ac14700ea444e3b6911190ee1d0a887c78b221b21e43b2510b91162182880c095220142c604b90b0a2131cd43cd51078b7618f43a0c74110854416446884590fe2112881c79b018a1cd43af5101859a0a5a0c9c093032543fe1108248832704640c950fd90ee1d5a87dc0530149216e354873d8e7a216a87cc8890e2121ae0498192874f1b6c43543a5874e03741d250f7897e1a8287ac67f0e411f06207851c8e7f1cfc3e050f3846208cc36850f191121b6c389509190da1ce639c887d21211cee437873b0fbe0eca440c8812121439638485b121ca21f2877c6ed0e01222644487418e8221ee43d8708a1db42cc01a50eb8e821f6a874c6e30e251eee3ed888b0f75439e4408708a1cb21fc41450e383e643861da90df8fba437639c887d0e110fae22483eaa1b70d14382486390c61b0a405c871101543663738720902b222c40a50d78e761efc18b50d58aca1b0c40c887110c5434e36890d1805e00c42e950cf846e0b3c14a50cd859a0a4a27bc2cb052913b627680cf09ed432e37183750629432600e80310845431e1148292a18b14bc2938122a187045409b50a187c6428266ac09709820f8c2494cd3822204da668ccd10c3a18a46694cd199aa187c66847cf90ee1f3a85cd0b90a75430603886f5089942fe03580fb010942f63fa90bb90a21dca85cc1d90de216aa85bc0d501b600d285ac709106621c444050b3845608b436845378dea14dc03884c1089942c62618492a15f1bac38050ad81f642ae0ea820ea153132c07150a78d8a1b2c29c50a58b0216c240fc0fb03aa084210cc877103d084e10c80cb0425428e1e5810105dd428604b84c1091514f629e86c70a6d427e29c85370dea427284ac09707ba425284ec4bb00e211941ed844ca13707642d984bd0b55426603584bb08d2113284bc06b01fe11ac0425095894212e424550938e120ecc43e887f0fb942463698708a11f11d4846c56321171c2440a9089911621ea843c2cf052d42161178292a10711d432050818da61bfc2ee907f90da20c643f8830854b0a9483ec7090f5a2174441507b88ea15a283cc60d20d541de26984e701c521ae37f871110d641d64458888a0e704840c750718a0e142401a506f85ba1ab2836c2f306e20d42835c22f05960982834c2dd0549) (ReplayFast.packedGroup 6 0x43ec34f819520ce16140bd4ff783c6044402981c9056636bc6fa80f1076203141c084b30b0a37bc0bd852b032a04e48e0851c8ef70acc0468221069a0a2c3d088790eb21e8c43487970e8e1cbc0e48067021648ec0cb8daf01de00ec062914b002e01e425585ef07a210bc227844d1f391986159808d04420d3414587a110f21f443d987590f4621a43cb81c900ce01b46c08e9501de0ec4062914b236a0e0425585ef0d4619843858ec10d3e033406e927302ad160e04682b300da37047a38f7b01de07241a683b124fe3a7c08881570196078c7fb858310f21dec3d0828b22ae0044908458380c61d643c587d1018a0e042c1816b03fd49fe0b2819723c207da93dd27b0cc549f60779162a4f707540368157003a49e60db9274a33b03d48ce5277807603bc03181d5011a0ebc107819502ee1df4434874702d201d293ac0f5014b02440525273820e0074159919d812248ec0ca80a48e6b198c39a8f531fb240048ce8e5905423eec139901ca4df01b40ea8156a4b3022c083811102ee066c754519da0020af40458221069a0a2c3d188690f2e012c079806700da02148a5902b0bf211a481247358cc649648ce926f0e6a401a938c4b308d2404239ac0f30e6a0dac92f526f9ca249b6803926b84e60a8c7d8525fa15e0d1a8ced25f233a4996932829f1cbd49a608381112476499e9338199032e384a933ce3d03363a52932c29f24c70a741398e42a33b48f4110808d00ce0acc0e4834d05161e843d38879104a1d643c58781238648ec0bd8107233a0acc0368f8f01e20ec40fe8157018a078c2bf903ca33b1e8443c878b0eb2023403382b300da055c14e827303c63dd47e580f1076246728e1c0f3238549867c781971d59497e03681d502ae041c088925f24920884159923b032a42b41e48e5f03363ab292fc06d03aa055c08382210566496c0ca923b24794976139829d1e8148ee04681c9069a48ec0bb525b81f61cd292ccfd524ab49547f051e1811a1e3c3c5885110f21e943bd91e0a4ab09cc14e8fa8a34303ec0db87348cc7198c8d09253a042491480552519f8a09cc8185245a06248b6139829d1f8946868d08f531fb240047828731811607241a6810d00ce0af4110830f0e614686159877f249a491491691a124930a7c71951a1861e0884046806705660d34924477f85661dfc8d092459e963bf40e4830f200e04343cdc0670f364826033827324123ec28d0d1a1247b0a74917cf4104e63d628e1c1950e694686110808d05660d3414587a310d21e5c03382b321fe48941878273248945de0e48067061e46823bfcf471de204340e48fd5069a0234159917f032a05dc3bf88510f4a0a2c10f8fa904e63f82331d22f0cc63fac8108f5f2016379c789816322ee470c759805300ce06cc7ca876d01f248e23b6c10d038e1d0c43b876d23a548e60778075007e411c8edc091094e02a28e1c10d038e03bc03391c322c545de048829d22b23f123b8c08b2479198e91786631fb23f546e08f471de202341a681c9021a45dc0bb81950ee23dec8ed82b323ff03e48ab4771832a018c15980f522ae1e8c434877124a1455e04680910516087c8ab8fa8a2ef03bc031834d011a0acc3be877f10d221443a387a50516001c8ff91771ef547fe031913923fe3a7a8fac16322db07240778063069a0acc8d0876d10ee1d0c031808d228e20943d391f505153c5e8b3814f0b0a1dd43eb83848cc748bc0488067057a48e41878ecf1e0a364c77e808b039203bc1a6822105161e8c3d087a710d221e441287470f2e1d643c587b30fa21e0412580c50bde12ac929855d1e2e3c8c92a8edd076246d41c086a30cc61c2c14e8f271dd21a7c02a80cd01ba02942d5819522d9495e0458195036605dc0858e7aa4ab03bc89c8e7b02d2458a78bc0ef018a12cc78d909d1e2e00fc03c84611e49494e045817d02f6041c08581951cf6493e0298136a48b0a747745239857a48e46cf8f531d9e03bc0e691bb222a3cd40ad9241a2723a22917d245248248bc927525182c60522920d241248a48e4927cfd9249b3f54925c29f1c9548e60e4808b00ce0af491c90011e0a0d34110810d0e630a2c39887a2a4730af4033808b24720d34110924985161e8c434879721fd48e615e81c924723bf2923d1410fa54916810900b24870a7c73352419ea648fe719829f1e9548f60be923ba32a0a2a91ccdcf01de48de0b19114a46b16ac919c50b0af148c633c8724a32b46543bf522f861e3c1477e922d853e3892915c10309e1489e8a387d7904a1f5a8e2c2bd00ce07248e2922721fd48a615e81c9069a43fc1c292278f2e21a43e952259fc20c3c78647ff8fb21ffa911c8770ef148860848159028d487e04981df241548760898034a43707540715219806610a290bc4470a7545e68bc828aa10f0254843509780a2425a90ac5ad01e6012c03581fd032a029c26c8084a427019c125475d8eba0312908c19502ed46c603391b0a41f0414906c4bb01c5482e0828ad7897a038a562cac506ea2b5a904c21d0491481e17080e2a40b0b8c071476990a21da2901c3b103ed48060469166a3ff056c03a51fd8fde1d0a42fc85f0fc61f841dc51fb832a083a8fcd19703fd47de1eb91d0a3eb001c03a513fa27e03128f9c2b721fd47c608291eca3df1fc43fec8790ff947b604a82c301c5)) (q (ReplayFast.packedGroup 6 0x21fe033922890f30acc8da4877811e4742438c08f23ed21a625b91d890cf0af48f24863895e452242ec1c124412156038920e90a707048e94851838246ea03cc06300f101d6031807480f7018c03d407780c601da2efc6d50bbd05de04581768493019c1244179811605e20bec08b02f910e60348438886f01a421b447b811e11ea21ac069086910f6034843c887701a421d417b811605ea127c067049d0936033824c829f01940a7414980ca05220a5c06502950536032814c828f01940a34479811e11e2051c0890145146636b851885170234145447d811e11f237fc6d30dfd178636a85e08bb71b542ed45dd8daa1772426c87110c520e643888388f7f21c43df483390e220ca3d5c87f0f551e0e43f87828e5f21a4397483d90d220f2408c86910211d9e4348766905b21dc8e4472990ee1ca23fdc87710991f8e43b87fa8fc31f8c3f047cd8fc61f323d7c7e30f5d1e1e3f18786905720b4415481d905a2072406c82d1019201e41688068f0b20b43c243d990ba0f62424c85d109120ee42e883a900b2174402483590ba20d239bc88b0e6d210e44588428fb31f6442a48418fb22102413c7d9104d1fb63ec87ec904b2094429483f904a20fa411c8511045204e42888128f1f21443c7472d90f21cb23f4c8790fd11e4643c87908e13221c3844865910a1c22430c8830e111b0e43386c28fcb2194361473790c21b0a1ecc7e507b1005e39b80168e671ccc00b472f8e5e005a396c72d002d1ca639480168bef03b403185f694fb0d340e482b906fd27be03181bf01de059401d81970bed1e9e03391f28f430434032912e8f2f06fc8ce479380ae47023c0c1d722f51c1637587048ef7025486744f7812a13da3bcc09521991d9602c90c28eb30254863448b812e122a056c091015902a604880a88eaf01bc83c448d812e1232248c0970921098603782608537025414d4293812a0a4a14ac09505290a5e04a82968ea302548424299812a0a62226c0710899055e0368156810b01ac04240a78122029a055c09101551d1e0499072831f024c0c7418d8126063239ac6e90e01198e037906a8ab7012c111c1b324e905d616a918480fb198c03e8feb2042402c921902102ea3e547af81bf2016357c9298de7018a3acc088805300ce01b40ab80cb03c6414487d819502d603c491c874710d21e342d781f8818b03c40df822101160ac4033810b02ca065c01d91630e8621dc39487790f26005c062919c82eb402c8109243249e3acc7af92531bce408407781d52016088404582b100ce01b40ab802f003a047408d9275032a15e411180c10396414429886d102d2458c3a1887702ea29f414e85c3048a3f12111c169007603bc085822101160ac40338d5f22c61d0c43b87290ef21e4c00b8177018b05e48a590ff0b7e13fc1a786e5211101f6331806d0e6a01f41118f531bae3f648008e590116072403182bd069a0884073828b0f421e9c43c88250eb21e2c3c080c524b249bc7c4819902f6055c0f1927b2051088e111923f03924934033855b1b9e39447c080ef00720ec40cc816b0bef469403a455b80ce022c159806d069a08843bd926905161e8c4348747049603bc2ad85f7247600143a880748bef03bc0ca85f70ea30a7c0b58e3c8bef019c03a8037026d156e14f8e1284970a7c6b942238f2e3d2c7288fd51b9e493c752824b044608940b4819b1faa373c07780670392022c01d810b1aae0acc8b187430e8a1d1c3a4887710f221a442887570ef21e4c3a887650f6a204c062817702f2028c09784fb0ab60b7c1b89089049a17dc80b455b892a12ac6ab86a3020613c4279844f0b5a09fc92f820b0ab6422436f89ee849705a40cd80ef00ce0724045803b02160acc8b1874310ee1ca43bc8793002e05dc0bc84ff0696092a3cbd249249e0754036924b02ae0acc046834d04420a2c3d088790eb21e8c43487970e8e1cbc03381c90062041c91d927f01de03148a584ab0bde4a040cd803b002e01e4219844f089a39aa940c5ef0956384c01c801700f210cc227844d1d7149fe6c0819b1ae5493e0ea911780da445a03ec7350cc601f47a98dd71fb2400404581c9069a018c15e822105161e843d38879104a1d643c587810b063e2407680c5233a3aa408880ed011601b40ab81e3249e40a40ca817b24f715fc939c16b03f14676045810b032e05da2c1c06d03aa055c00e8107233901f639a86630b063d2c7ea8dcf0392019c9398f81076249ec752811100da055c0b581e3202a037c06583b101de01f42d781fe80fb03bc159878d0f1e21a442887470f6e01f403a91b5089e00fc351900d094e13c293dc0ef02ca065c8d29162a4e707547ea806d02ae007493a81d500da055c0888ea5032a041c0b492118076477e077916322b31d143d6c8790eca04b2330c85d0f59092e0338d57002e092412585bf23bd160e39a866324f601b42c186611b3e3cd43d98e890222055c065811100a60244054813d0a06129c28e4ff782d607da3d9c3b1038603bc048816522c61d1c434878d03ee0a740ca91591e8119861108067011a0acc03681c9069a0a2c3d187a10f4e21a443c88250e8e1e5c3ac87b30fa21e043bd86610222055c0f18ff701de03148a585ef24220ec47d084b31f3a42747cc803f08be01e2908c5ef01be03740e482b307020b7c38586690d46) (q (ReplayFast.packedGroup 6 0x447a92ed25d00e61da294dc2d50d3d4a660178244a52f145c0975237849648dc025808504f202a426d9269148a059c7564a45948a0b7454f51dd875a0d9c1d547699aa6092c3b481b91aa6092c8ee8768a52b06e405252938afe4a460a491af02f11da607c8768a51f0c24191920f1b251da69478768a4b349641d1528fa51e059c6c0528f84e60a740b38e9a8ed30884033808d053a1da46dd928d80aa49a450947698096021484b917f04e611a47e381951d363f24023851702160f4c09787690e6549a632985c30ba20912922c1b3041d092e93492450206092a945c1691c254a2603a80391cbd4a1e110912b0f3e4a0e124828b06120d241d1424ba4d2092c03e9283053e4a1c72f91ab02c63892943c29f01de397c8d58e25038e0434738928588c649d2941c07d24d2092c6a9829f1c264a0c18487a722121d2c93e8e5f02b60c8c712528380fa0a7c9348e5f2503075c1e1820f06d20e941a3926d8dce1c02934c0f924d2092c936927b82d23a5493cc1b924ef014c052526da4e249b293ad021237d49c60dc91dca32b05dc8ca828aa4db49a4125829d1eea01546a98e95021649f401d8745221a04b40ca91d8a4d3092c03e919d00e609fa932d0b3048949261ed844ca4230a7474d810b2421092e92492650495497e38e83a8a49349246d78f8f04e60a747ba524980fa4924917517b83ae0f0c8bd525985aa1c7a92ad03f0bf240da929cead02ba3c32926c6711bf1492603e8ff72491492e378871ea49309e40db8780a48b0a7c71e5243838e04340a4523d85aa48ee26480e2a47306e48bf523786d645fa917d19d1bbd48b685d8148a453071c0a452218e3a0b541d55215a16a177a907c7a70ee61e82904c8150ac547fe89b87a0a34b20542bf85629aa746947bd807d24aa37049258d531fc147de8b78074a3e706fc0cb803b0bed354e6a98e9f23563bc40af805301e21db403a803f1fe2479607c91daa3bb014c8ecc0f90149474e0af810d00ea47463a1913710a5354e03180f1037e354c157808d032e0594085803b00ea1d0c3a28749244620b4886878f02f204bc0fc84fb239b15fc84651c9a28205228d2d1a52495471e0b191b4a3831f841da51bb87c20f7c36851b580ea444c3d051a59fc201f48cec3c301ea075c8bdc1b7041d458e37885950e3d421603a90218e86088e89b814880fb01f484282231ea6400481082210572440e1a6879b8612431a19ec19b225d088e03e9085067a3d2c1118e510f3649b46e79103200d452e08184eea20700e4075910322121d2c8a55149893244fe4038864a2070c7c19382b10612092410d8011043a3ec4881913f1d4a044402c813d0a064524368514b80f2118c80b51498a0609142f1851ca27f00e4075913f0e8a44340b4812ca27f05a403a5103832a066c3bf8ea48f37402c19a8efd061203ac15881c9021a1e6c91b8dcea1ff45040a7506b849227be3cc90bb029d1e6e158879a8eff04448e3433da10a088c03e830924920884158833d05160d349214223a10a01f4184822321fd156e0af87a08447156c842807d0efe3d2c8058dcf0392088c7c083b113de3a940b5906aa0f30654052506b8612214477e900b07620ac483c8249000e087483585f6a0f30c244288efd20160ec4077879922121e3c3a581f7237a41ae0ca906b1f61088e1848223043a3ec47fbc05524f1088e89c8ea505620924884874b02d203bc93e80751d4a00dc11147b38df20cfa3bfd0850ab601f4184877f0f66379c6af8f5f1f2a03143d38eb322121d2c029816b01f241e23e8c28b22aa1f423d9c22105620c243d387950f3245543c7828b069a0a746cf8f351e8203bc3d983b110a2070c7448ecf20d606547fb506b8222015409b477f86121dfc6f387a722121d2c89c8eb302d249f23bfc30901ea088415887a70f2a4554145834d053a3d0402a81b70149156e842807d061243fc2ad908500fa0c243bf91031f02402c80380f3009602147a5808b01e206fc1d882b100ce09cc7d8821d04921e64884878f0faa1d7c1c184ab24e21c2c80a81e320d648d2881d103247944be0858882a207088415887a70f2a4554145834d24891dfe03e877f066a48b4805455ba10a01f4184855b21ff40847a9900105720d3411090c785160cf63d1917304910cd619a86c90679156e02580f3210a019c03e83090562431c7a5900b011607243bf81d524b6065404290ff0ab60ebc8038217241244243af92710b66405287fc44f056202d484b8469201a405c80883d30bf2433e12690cda29a10da2adc55b1d4a042c079804b010a401c0e4808b0562019c90487950f32442489487d50ebe05e41c192710aba1c2c84d9014a18f4214158807d061208843d3879522aa0a2c14e9245069a48ba842cfd51fb2421492550c3821a053a842cf471fd607247ea82b9069a3f6403e8309210a37048618f7b07620dfc3e89155051600448d4819523fd430e7a391f51de207540e4834d218e430c0d98e9ea1873d1c1a681c923ea3bc40ea90c3218f03d415c820f22ae0ebc3d287d506fd430e7a3810b01ea47d477881c905720d340ca9277235142167ea92551fb141e603192389e2f074478b50738396446a835c091242940a603391029117019c89f474f81d21d3a443c08f2399221615891dc8e5701a439545378a6e14e2441c2b92475) (ReplayFast.packedGroup 6 0xa2c6c08d930f464abc92752518542494415b8221069a220c14581070f4645cc6f790a924dd42ae04c82b7044206540cd92ad1bce49fc1a6828b0f461e948a087d522ee3fac8558d92a55b4ac415b8221069a0a2c3d187a522e61f546f790ad079a3fac7564def84ea219e91287a68aff3bc415b8221011a019c03e8867255a49dc95c8de71ae636bc1a691b1012247841458d9303f21e948aa806d2266469c0bd84ab0afe37d40f1852f01c637bc16484b51bf14ae603e92b31de201f4958804b056e08841a6828b0f4645cc13a92b7810a44ec2349254a56b09d478652ad90ce3bc415b822100fa4ab46f38d73069a220c8d8828b0216364c3d28d8103aa1f540d98feb041d4ab64338ef1056e08849568e67069a220c8d8828b020e38943d1926f255f45cc85452ad90ce3bc403e8275255e06cc8e1d0310442220c0858eac90cf01f443392ad23864ace13a8e5ea56309d4818486790ce065477882b70442023403392af1bce35cc1a681c901220a2c3d191552282469c8bb84ab1b26486e036921aa55f3bc415b822100fa45fc733834d05161e8c8a091771c4a0f2c856529d8392071c7894867832a3bc403e8867253a4ab67378d72a53b49dc16482b70442023403391c31cce39cc933834d009a0a2c8aa91a7096a39ac2348084a4ef07240df8f949cdf06548bf80a51b5e014c0cb8d8090cf01f416480dd056e0884046806724ee08542d988671bce37e46fa834d039212dc8bc486780fa0b2406e82150b6642b48bf8e671ce639bc71284b710cd49de1e68e5f22fe377a7d4c49501453bc603e8fd51de2392c1508fa904de3f82938c3c503ae083a92ec2bb22a53fee07084ee9fe715740be4ff18b6608527f5c3af079a29f4184924f24493bc603e80f7012203146e08f471faa3fc47bd80ed1fe63fe47f582c71de200f401d8fa91d3e06e48c94ef181da06fc031808b00ea1d0c8b791371ff6497477851cd83ca0e8a7fdc06d03c2038c2559153057605d47fd515780c647344164ff99ff21d0c03a8005000e220a7fcc34d0572488c3cf928500220a2a7f9c0f7032a065c93b8e9e9fe33f849388091018a37047ea8f4700fa3fc40d98e9f021600ec8ab874300f64a744418feb058e075c42a8ff308b63fe294ec21f251b09bc7d451579e8e042c7ea922322ae4a161a681c902ed49c60ca8fe11fe301f47a38fd5018a3fc48abd19d1fd53fc66e091931f5200f407b82b9069a455c3d1916f00f63f8407b83cd1ff211847f88793041d03160628fe0a4d70b1c0f2920aa4c70794754523f8d3e1a7491bc5c90ca5484628187c0a3b70f4c21a501d8cf6038a062c27500fb01f4062901ca2b30174211417583c201b40ba50a986121e9a842c1f9014645843c540c580fa0314803502d807206642fb4637899618da812c30904994006199832b0da13eee15885f50d4a19ba7a9c3d90fc93aa616a90a89aa7170c329430d8ece1d4a125c5c90c2d031614f807d1eb201f472f824b1aa601f41868ddf24e203123b6d17103f103166ad80c51d5918de38e929a861b48e4079923700fb01f418686370ed9396691181788edb3d4c72c876d1bae039c01c8fbb1d5246ac78281c702c642127ddc1690336042c01c80e722b201d23b6d0011cb209cc1508fba8c6f0c3403e8d530c6e48fc812876d1ca240b40b2815f1d4a46ac77e502d807206646ab81bf01e217dc03a87430e8a488c88687090f9a352475291ab1dfa0434428906d02ed3526085812c8edb0a7c6a480c51c2646ac0788e2502be1db47385025a04a39449358dcea04b0a7c9318d728c6f0c3491f830d00fa092c7288f8124d6373c31b81631dfa46ac522c1691d4918de9358dcf00720f0c07580750e9620fc8128efd064649bc017801d023a046c15183471f621bec3758245202e1b442ea85e30b86403452284610d4618da812c03900ea408e3a18fd9a26e490a6a9cf471aa63f52186c07d204a0c347ec8f532002375c8ce8f8901f2484407681bf01160adc110806701220dbc81180750e861d14911912b0f3e20b488687a722760a2c25582f30dca4214782831700da07848d587bd01c63aa440b82d50216065c097902d0e5205e427e84b70ac542160869084a04703e401b803f23b6408a908c16502be3aa48d58f04a3bf05248bdd0bb0e6540ae810807a8ed312ec277430da04a01f41868fd51e96373c3b48ea523563bf40e3810d22723e040af901723563bf407792849a9b40848de47699e96042c01d919d1f02065c0b291de861b03e494e8221055e409403e836f205603c43b48d4d1b3e4844744805323563b3c0af8851061a02a42538f61007e01d43a1879f25560a2a3b4c0f920564a743b4927102d64a348bd52ab86a64aa68b4887aa54f4a1c3a152a587b6108a951c03308491db63b692a188c646fa92ec10d10a5484611082af02ca00ec93e829d0e861d147a0912b0f3e443402a824922760a2c37282f3014a0d4c0ca87c7025a1efc0848316a2f70a7490881971d3540ae03e824b22f63cd2812d25d1fb2400415b804b01e6021484b8273089e11a4811902b1f7640942ec80490bf20f4c89d879501521fa424a8400a4bb012c079925d1faa0ac49505197a32e0522950c085212e09cc2278469201a405c7d89011043a17e41e99213253f1e743fc8438a53b354c7a3511f905a)))) (q (q (ReplayFast.packedGroup 6 0x2440e581bf256a3e84036926a89ff06fc0de82c7056e46f43a19287078a3e3a218c23f037a0b1c15b83c1250e1d0c8de8f53237d08fe11f84ff08620dbc16c8e5f1f1e40b46ad909289ff08fc21882c7056e0f140eb84fda50e1d0c944443184420adc218828b06920b1c1e092b309fe09bc15b8d61011a019c6a487430e9220b4943878f03ca3dd427e8ee91ec23f2a6b0c03d054238948e98e3c9a9346f403a80391c8513fe95983c1058e0adc0eb9287074609bc3a18309237a483c774423f9cd60adc75a874304421e7c14583490e921e3c89587a7061208fc7c78d491d5a356c27f4d49858e03dc02980a5032a07dc1d78fc907451e4603681e101c508fe75a874322561e9c18482b7227608843cf828b06921d143c8910d01ee0b1c1e082ef074609bc7e48ebf007635240ca81971eea35840528057047d35867d18d6109fd08fe0858221025a065c11f8f989f9306e487d4f6183f204349494ebf9d7e17d43578ec09d6b46f403a91bf006e00fc01d8f5301ee3f048c980a90372129c75a4f5384de118c7e64e6b858e0adc1e281d7254e46f47358e9b9fee3f02735d1bd03ae0f1407b8091058e4a0c8df84ab01c601c41378fc908b63f323c0c5b3042d05be087816f00fa3bc43c08d5f9c660a847a0826f1eb11e067af878103863cd46af8743237a01d47a0803b232606cc7444d5f856e0884895879f0f4e0dec14547819ebe1e0479a8f59056e08846af8e6b0e861d24895879f0f1e1e9c8e7828a9cd746f41378f409abf03dc110819523263d048de8745014a1e4402b8f611ed208fe01e85d9047d1e067ac83cd01ee3d7c15b822123ce3b3c0ea8173042e06cc744803b00ea1d0c895879f0f4e0a2c1b8837d149616fe37885950e4505be0878ef100fa05bc07b81010b7e399c1508fc504de40c2394c0770d87468c05145bfa4ee0adc110834d08620a2a27ece4303323dd2219d29d1cbd05ce0ea8172867b390c19e8e9a87e3389419e8e7a87b3078c0ab4173879a083a0b7c10f1de20adc110808d00ce01f43c081430866072493b8d5f0d86399c01c80750e861d14895879f22c244343d3913b05160c24372834f02de05cc92780a30e523acc2df812f09fa0fc43f283d90bf2414a361c1c91abe49dc15b8221011a019c89c8eb3021600ec03a87430e8a44ac3cf8729221a1e9c89d828b0b7e1b941a7816f025e13f4361873f062d10ce03e8ef1021e1e0415b8221011a019c219843105160d341a78d5f1cce00e403a87430e8a1d24895882d22c244343c787a7227612ac18486e51cd23acc9278f950332028c0fc84950b5a13cc35790550bea414a734d2231ea510c615b808d00ce1e8c8aa916f22e6469c03a91bf227612ac01f8039089e10c42f78e69249239aa219c07d1de2043c3c08ff920623fe42198f951abe050c16c84ff1d66014c052819520964b2415b8221237a1d0c895879f0f4e44ec14586e5069e0c5c3dd83b2a09717dc137803d1f8913fe15b8221011a019c085803b032e01d43a1874924461ca43c7817903f213fc8ab4433812201b415b8221011a019c0ea91391d66042c01d80750e8644ac4168729227612ac21980e320960b2482a852f096e41427fcc2b704420234033834d1ff20a2c0ca87a322aa464c8b79173234e46f403a91bf227612ac01f844f086217bc7e392491f913d4e085819b0e5205e4051812f0b7e10cc27f83f11ea54b2e11091c50612397c927929d867a3ab23c0c2b704424a74789834d1ff20a2c0ca87a322de46f403a8ee900721e0294ec2b7253a44541879031021a3534964c26f1f891e068c98e24821f3bc403e810f0f0246c2963c68f0e3d3dae25b86af1ed51e060828780a58b364c6ef91ab256636041a4810b232941ce1e083a28f030adc110878120e64b0e6c98ddf258307841e091ab256636041a4828b0f4a44cc3cb8daf06d2083a839cddf20e64afe6b982a104de36ea95cc3c103ae46b68fd92b0a0e70f0408681c7058e0adc110808d235a46541a482ef251e0e8c0f28df520e612dc3578df8a35b0f0473781c7058e075c95881952506075c04882c70956038c00c80a48f034ae43c0511d8b8617923c0c781235a4472959c1e1058e0f0419183a2a35b1e048d692b2a57b19e432851ad80d602448d681bf039649ac7d051ad80d60784163809101c612ac1de9282a23b4acc04892b500d60b1c15b8221011a019c73792bf1dba447495e91530ebe1d748b991ad104a1e3c3d3828b03ee0c241a483af074a0bbc38586a30d5e19c479352bd83ca3c8c06f82c7096e4af479352bf84ea024495a806b058e0adc0468f8f223a037c0f2903d20e612dc82092bd8d5e0bbc1c9923ea23b0adc046806701c612ac94183af22394ad60df81c71db91e063c092b525654aee1b483a8a56b0f140db90aca5070adc110808d00ce454c3af9173235a4a0a3c0c781032a4ad4958c1d7078a0b1c15b8221038e04348ca834907460c2490747818f0247868bf8e5e821f01f4082807d021e46c62bf8d9ea34b019c42e877522121e9a69fc3cd1eb115fe13a8f58821f3bc415b8221011a019c03e857f236249dc95892b91a7e379c6d7834d11064784145810f03f21e948aa9133234e21ec8d2817aa5730a8413882751f814ac60cc8daf04e249461508f74a3630adc11090ab24a2379c1a6833d2362) (q (ReplayFast.packedGroup 6 0x390c0b58f7a9c873f8403e810f018a37040b48e9f2272392c150928c9abf0da49594793811a0ae48914431811a0ae41a6917884474554145410f80fa3bc408780e50166088c2188dcf01da039c7c08e5122723d2c3c98fb104de401a3c9cea50076024410e8793058e075c42a9011202e116c2fc807b0f3744449094793843a402c3978efd0f36401a397c30f22ee1dcc124443180fa05bc111c10f016202cc0728ef100fa10c407680e704463cd47199241012200ec39782c7078a075c42a92871eca1d0c03d845b1ed11cbe7af83f11d9e1e6c7ac43f1861e04243d38773028d088e087843101ce03b405980e51de201f41118e3d07e21cbc7338e5f03ae0f148d591ad1c491cbe110834d05161e8c8a0917322ee39a471243f19c26042c1f88e6703ae0f14163803b250e1d0c03d84631ce10fc6110834d11060a2c0ca87a3228245dc1f881730865088e111810f01ca49e211fd2252061088e08784311de201f411f80ed016202cc3978e951f1e00ec08582211f461e4c0ca919506924acc76e82230e861d8c03d812f089e118422d85151f323e7402b84a725491e4e16383c11f461e4c03d902b0e863b740f092868f270244230845b1f323e743c988548e5f467475682c703ae024442a80b3078a4a1c3a1803b00f6113c0858763044202c46af8195256246540978f0d069240dc28a83a308aa0ccc195872f2069357e0eb83c501ca083a397c057094e10be8dd8422847f043c21880ed1de2088405780b300ce08fc7ca8e95069a042c01d828b0f4645bc8b9872f07a201ec89d844f085e17bc27e8f9c847f043c21880af01663bc403e823f1d5a042c01d90310442019c1a6828b0f4645bc8b9872f00f644ec1e8844f085e17bc27e9036847f039411f879b836e05ca2c1c221069a1e6c2c1423f816602bc11f810b0076357c78980b120a6390c02b904708c240aa721c1b701ca02926afc22100ce0d3414587a322de45048b9872f00f645dc89d83d1089e10bc2f78f1b09fb12ec226423f9d6608fc73d443180fa46c408780e51de201f421884fd1abe390c6b980e91b5e377c8d592b91b25390e13a8e4301ca0f14737c1d7036a083a6fcc5030a39357e27e92391bbe03941e091ab1b2637e408682c70782088405880b301ca4a3c73791950692357a6fcc1d7248913f611080b301ca13f46fc927f1ae603a46d792b1258537e613a8df91c8539ce0748e5e9c87397c0748f8e9bf309d416380b5016603941e281d71bf242b413892bb0e160da485183a30d460c243d3879d0fb219c47218e7305423f3a721c6790d0a22f43c84df983ae0f1407291fb25623c3227ec4fd1b0248bc2fb8ddf01ca02cc058922f1b5e042c110919506920b1c1e092c11b2646941848d5f874a1c2c8e48d49816a02cc072884f05de1a8c357924c89fb03948d0827501220b1c27e879100960b1c05484d1077a0bba27ec0af016a02c405980e504e23f049308f0d058e0884086920f232a3ab41848349008a13f442783bd074a0bbc38586a30d5e19c482044fd8442019c8b9872f22760f442f7909924a910c60878ef100fa10c46a484fd1abe37e46b980e91b5d37e602682751c8513f66a484311de2043c05a80b1016601f474d8daf0442379c1a6828b0f4a208c3d1917309fa04443d3913b0612055c06e80df03c637d46fb85ef0bea37e4357869f0e1616bc2c54e9b80a609d48188e43844202cc1a6828b0f4645cc05980e5256d3526218807d1de2043c05980e51a92390c6ef80b304e237bc735ce6705423f126f7c221069a0a2c3d191731bde39a63d38309249d390e11080b304ea379c27e834d0f36493a6a4c12503664ab46a48dde9abf399c0748f9488633bc403e810f01ca10c46af91c29ac340c411084329abf3bc4110807d021e03942188d5b84ea35366f3912f1b0135260b9827509fb08846f38d93069a45dc875828a886313f493084fd1bbe06548558431215a0ebc8bf92cb1ccd10c68f0843089fb13f413a85f79b02065c6d744fd832a05cc13a84319bce364c11fc30f241d043e03e810f047e10c427e900689ff1a1438f44fd9e9613f475291ab1dfa04340e3826f1a9a3ec227ecf4b007601d43a1922309fe39440cd85f709fa3bf22fbc10b07820b1c0f0832325660eac1a4879702ee3e040e58101202a165410b44ff807601d43a192231e9613f477e919d25663e041a4879689fb00ec03a8743226e042c9144431821e401c0878ef1047e01f47a5900b0862394401c80750e921e3c3a2910d22c20724033808b057a1d0c416912b23ce3bf46ab826f1f62087427e921306120c2c1888e691d4a044492781571f02078c0cc81f90b5e4052218d00b08623d2a27ec21d237a4444124443181ee024415e81c923ce3bf4036808b00ce09bc7d89017043a00f48de8743225620b490984ab0bea406416480e303aa3e0435782ef075e17dc8f9819521f63a9211fc10f00fa373c0b7c275200d043e778807d021e05bc11f8d5f047e3d6407b82c7056e0f041378f41237a10c43a181bd250d10c616382b7011a019c8de874305de20b49438f6b03ca3d9a11fc23f039606fc0de82c7056e088427f8431256a38f47d0803900ea1d0c895879f0f4e44ec145830906920eb438e8fa50bfa14bc7ce443189fe10c411f81bd058e0adc1e284fc89ff10c411f84ff1d36) (ReplayFast.packedGroup 6 0x147a786c4190bd53bc632d86409dd3170c3264edd890a15ca760c5c50bc93afe20985e49d7b171c01a4eb98d6e176a75ac5c70b8a00d2759c5050ae53ab628585749d4b023c04686409d371a1c0714e95a3220ed2104c209040a038a73dc2dd054d39ce16a869a9cdf0dbc1da4e6b8f0e1c22734c5c30bcd399e43d916906ad397e2cf87229c9708a414a4de7811e02346f34e438daa218271ec86f108d389604580891beb07cc0d04def897a13ac0714de78b76190a6e0c4fb0ad136be16683612315367e37887269b27019c3fb914f2212454c00692129b03023c258882c9ae7015c0534d61869a0e126afc1031fe1356e1eb845b1a9b10dc6a4d1fd00f134fe0ec810315ad29160328863217a053a1bfc2b307620dfa441c03f01de118403c48678b9219323e8c2b307621d7c3eb837e8f4b00fc22a84370f4747f403b47718096029a2fbc2c90d5e12fc34d459d8b3a160e28585728aff076c08c818c864f1bc439042238da242cc01a85c5048905ce0e6830f028d05be285858f0ae5043e08981d3034e0632062c18d032204842b9407d80fa043c0628fd502de373c0b9816b1f0105ee07084f082e7401c0bd810104463bf40da817284473d2c0bd83cd0202071c0868327044639bc8054223857a088a193c21d04de3ec2111c30f20d505ee0b78a451b9d031608780c502f6039411180ed01ce0c9c93d8e3c86670da40524327864e0ccc89c8e5e886707541e2821686670c9c0b48eac864f0c9c719913902d23a22193c2b704420c9c89c81631c4a46ac92791031ccd0c9e6f7928b056e46742c181691d65088e03e91b1044605ec062810f00fa0c9c1998ddf02f601f413892391ce6390a199c0e504ea36bc07492791ae50c9e15b82210bee09d46fa422384460c9c4338dde84470c9c7ac832702f60394062810f00fa494c0ea83331bbe3584025808508d2088a193c0c5056e088403e8dc10afe0c9c92791ab04ea0c242198de6864f01f40bd80e5018a0adc110857f03aa0c9c13a92c08aff05ec05880e5018a0adc110810f00fa0f342bf88671b2604343b882c703ae083c0ca92bb232a1c2c1a48d49255e0e8a3b8c10d056e08846f3834d061e0a2c87f87a28aff15fc0ae82751b2515fe13a8d80864f039411083cd041e06546ad417b821e15fc0bd832702d63cd219ed0a902ad0c9e0bd857f021e0c9c19e807d021e03142bf817b02d60adc1108f95069a0a2c7c787a322de3e8c13784631eea00f403c424b8d3e092c34e433d867a46ac0b58f8e867b05ac19e47318c0618243684433869a431a19ec1631db90c9e0b4816b1d2905ee2bf810f00fa05ec0b48e891a7e0c9c0ea81631d9d0c9e7ac8101041e06cc1378e9a82f701f4080857f018a043c19e84331cde01f408780c50afe0cf4219832702f606f40ea81d920620adc1108067011a0d34912903d0ee23c320bdc101041e085c0ca85b302c63c349278309206205ec2c2c2c90b090c9e080832701ba06f40ea81d90e62058c78947318442019c21887311e4612dc79385858d5e0bba193c1010442019c1078217032a06cc2d981630fa2493c18483270e4635340e4843102f612ac16486af247d05ee15b822100ce0d340e4843105161e8c3d2917322661f54127817b070a1614334906688670adc11083c508651f4671282a104de3ba2219c3cd0fa240c219ec101067a392c0ea843306670b1c1e2820f042e4aec2d9836921460e8c35783330e3d10ce19e8e4b03aa367c08082b70442019c818834d039210c414584ab0f4a44cc1e58e69110610ca19ec101079a0cf40eb820f1abe37be0b481631cf50cf61e681010442019c6f7820f1cd60654048826f067937be0de81d503b205a415b822100ce02347598e7b1bde3af23b8c10d0ee139ae7348101042e21542d981691d663af475c81c9096610c2734c10101ba0b2410b85b302d23acc7608ebd039212dc2184e4b9e1a367e0ad8eac9a9b09bc73548838122083c071806d24ad15fe06282b70442043c03e88830afe367c2fb8ddf1a9a03dc95f4d4d9a9a4a5495f4d4d80a601646b982a11b7517de6d781bf1b0217dc0ac92c51a99390e9288e3c84470adc1109255206244ec1a682230f2937d675681671f1d15fe03e810f018a15fc13a82712472390a2bfc0fd0afe09d47258df503760b1c048836b1f1e494c0df879103c212ac9414e4b84e209d48bf8e429beb49848e14883818a0adc110810f00fa040444188671b3e392c73482b70442019c04681bd03ae07540ec8de71b2637d46f7c34d021a0c3c3b8cf170ee1219e062807d04e2459443381b31d4a39ac6f78e9a9d4b040416383c503ae085c27282ee90cf09c491c88671d3738cc1508f409107040415b82211d36367c6c08883032a35341e281d7042e16cc6fa815d03964b12441cddf020205cc4414e9b8afe040474d819504ea470c16383c503ae4aec10b85b306d2428c1d186af1d3f1bcc38f4e9b820209d474d820f0426075c6b0804b014e13640424e9b878a45fc6b04e69841e06cc6b982a11b7609bc6ef4e4b878a379c3e8c34d0fa23faa721ce5f05423f026f7c2b71bdd219e13a8271020248e443392711cd5219e15b8221069a390c14583af0f4642b48b988669c874b2c91291c49b8309d46cf488382ba364a19ece6b11060cf408582a11c25031608780c51b82))) (q (ReplayFast.packedGroup 6 0x684142812b024e45ec42e409d895e05c444a8091010e025404984df12660dec497828908ee38ac7638d4b013a027c0e786bf05f60be431f872d0cba469a44ccf37124605c404b8091003602540498f491c5a0a24150892f24d23cea03ed25711420dac03e88c911323cdc47948998da6024404a809302e20bcc7a48e2d1d920a7c15087091e9e3cec3e68353061e098c7a145b18a0616542b0c6f10a7101f6450836b119201f414482f3012200a400d80951a9639340cd81391d4501f61bc88fb11420dac46480970122024c03e899506f625f40508e2d02e2263471a898080fb01f42a588bc80fb22841b588c906f60bcc36f86d3012e024404a80930ca2194c32b86cb0b6e15e42d8807d014238b433c887b02e249144da90750e210dee04b80951aa60244016801b1c4d01f61798091012601f44c188d306f501f636f86d301a6025c04880950056024c6a986530b6e1724130807d0b62028487390891c5a20cc2b0898d135e269c314882b87f6176a2d8c97d211213ec4bf437986f20dac2a8889886f322842a1837912423cdc4918171032a16b406880c70126448444f43798a8606542d686d31142495c17983790e121f342d888ad132226940b888cf23120dbc41589a29323025c0498f551303142c4d191fb0af522b636985510e121f341798f37130222b41a949819e6e15444c088ad82e222b24c0d2571142150c2d8837906fa0dbc2a888c510570bcc6a585d524ae034c048801b0056024c37887210d1209841228e2e8b631b4c1bc855105e61b7c2d88f37117a21ec42182f3051216ec8d88d4b0c7e0dbc0b88657064e49122d8c87b012e024c4ca82890b76352c39b817109f215e44c643798b5a1b4c04b8091010e02540498865105615442a683791376354c4c889691e6e140c4d387c102e226041bdc0a11c590de6179828923623d2477a8e4d200e0dec1bc809d0332446c25785b0937706540488093137625bc79b850311a61f0473f8e2ca42f19dc3584e859d1e3a140cc8e0aa24308440f78f2e9f6f0dbc2df4e278952136421348a1868a245471388a0926f1bd490b48a18052006c450836b026e152c78989369c4f0dac7134fa3896219cc79ec8250ebd3a0e36987089c4f0f247134e7f8142260a713c8c90052006c09b92570122024c4d58f3d1cfe3a0c70d8e2702b2227279ec171241e23ca762c47108e64482741c29f05420674796826f1e5139fe04880931bfe0a7c1508e8304de39fa717ce2f05423b1479e4e2f9c3638a41878e2e9d173e8c384492b8dbe1b744954e5785420a7472b4e419c820a7c7db4e81851226aa71ac097012616442bb49ab812a3a044d5819903363a2a4d5ce810122025470381971c69234e4d588d2a4e311d42b14f37812e024c79b500b9192227409488ee9fab0a2423a900b1dfa0c3c7ea500d851211d480652618b760a2423a86429e6f14142bc4ec59e6e0c3c762525781a200a40ab525590c21cf43534d4b812a024c1ab8d4b2551494e14483570c7e1f2642487c890b7216c430525190c220d42ed4f2b851205c47a64e81812202540498e2b1e560674740524d909218fa922c9b506fa248a6adc4ad1ab5474e2e086d0a38b1d0431f50d785e646c24d5c17113553d5604b80930a16167c2bd4e91812e025495e4e87a38a3d5271cce8723a63a440cd8e389e63435c4474e879d0e3cc2920c4fb247f422c2b248cf8da6150c91788cea4731b4c917c171255548a620c8244a44b16042b2520f812e024c91949a5931a150c4d249bb932a150c4dd51fb8afa0df48ae51f38d5647be86e8856a3c316542da4e879d0e067471751d3832e066470651cf8ac216dc84451c59cba06647c551c380ae02a28d8c28910f645a41a851ad846a08dc36851ab895a0f5c21e91ef08f9469608284f2a34712c41eb85fd087946862fe843aa33b3ab42495195811e12bc4165193857a07448a9518b82c605328c3c1dd06c206328bcc6e10e21455e080913f83ae038a897c10103b2038a891c2c30eb144660278084a22318b43148cba9967188c313861f1965440e37a85cb0c25178631485e120ff41fc37f50ff887e00d2851c06d2145177e2dd85dea1d71b2c30b50c785ba424a856c6a921571cf443947a38f4610d2854c1631bf9428e038853ca0d7132438f4eef9e3e3c842fa8eee8633352421d431386261aec18c506780b204f282ac60d04c1414e0e3810d02ed3ea607380391abe16cc27781951f5141460239296a097025416680e2a08f03bc03a504188be40f628b8556a06b117c28b903500ed40de084810d1bfd40d68c3812ea0631f741da501980ca446280ac109033640460e391c90efa05da7fcc05d00693fc625a85f3086d3e962608fa49fd707741b082cd07453f3e1b087789f9b03dc05445dd8b7217727e5c3450e0d3f2637687028283044c0c6413b8282007409d4fc5882217927e0c5050a393ec616787589c8721247214fa587c611327d1c787034510ae2ed8833108d1086210802108553e86430873d0d593e7607c80a89f1f0f742114f7b83ce16d27b5c5050a3d3da689f849c9ecf1414291435586e60d5273dc089011a39ea320c87b108619027b0c6f90a7d3d7e37c83389eb30ba43584f538a0614827a0c4130a493c9e2be870e9e47218442486429e2f1b2c2f385e500ba0f7c2114f138a06) (q (ReplayFast.packedGroup 6 0x1ac038806d1b22035c01181cd038e37946ce92b983560d6c0c6485d80d601c40368d91038204240378dbf01b2035c03092b903f21e343c59141225221740b983091bca0eec1d1834906b61e5c6ce52b980e201ac0ce8d71256f032400c9078a56b125c051430d808203a4186528b8d96148a6eac2a11baa09bc6dc528380e201bc37a8616a46f0c3c428476d82be1db403a5229843a09228bbc28920d944ee1b4818ea2371b3c364853e8c3318642be90a2a0cb03bc1589053905a40643a1800500e937ee1e485b49aeb117c23190588c33186422c8d749be308848144d7f856e44ea6bac61900e24a7430c846308be35fc6ba85b300e201b47cf8f1f20b203b40e08df120a641349458dfb0b224254830505380da01c478f81c102be03b403792ab1fe937ee03780711fea036406b83bb074648841ac9065202612c431d92829be301b40388f1f0382057c076806f1fea0364064830910a2409c6f883c705dd37c6038806d1e3e01bc7fa86af20ca0afc88a4dc393c60b744a84d7580e2118c83146199afe186485185b32526113c06d80c900e201bc036806b245213c46ba84571b2236fc6d6923702c235c46e186af0c2a37cc2fa88b89b8701ac03885b31b5a008c00c86b12566370c6ce81af026d370e074806b00e201b46c881c100de36fc06c80d7033207e43c6878b228244a48bb90531bca0d2492f4d759b8601ac91b8d749b8701bc0358dc300e201ac6f8844f0192036c27880890b6601b403580611b2a36c40b081c101d2446c3578dfb057e12d42fe92b4a23701ac2d98db101d201b46ca81610d62376488d829f1ba1446e06c802505260a541af864922354ad680c92b5002610f291bc0191f3948a6914807100d637b46f4845d1be137b6035845108ae37b2914c619256e00640129229246d4ade30c8d7f2566137c06c80c925720bbc038806b256d4ae6037806b2241446e037806d00d6115c6ca8dc31b6237dc6d082b10382023c256911aa56f376422b8dd49b0705840e081fe937b0a7c1518db2931f4a4c85789bd0a8e263a6bfd293215e26f42a988ae8c33360c03580710c3235fa6c1c4591b0547468e891bc9b0701ac22b8d82a56b1fd48a790bb22a6002c0a452b380460064958c36b026d4abe2e085e6a55b1b2c362853a8e9f022c3a752ab857a479a75dc6f524f118662318eba8c2b18643628614a54f035c0648216a53b118c22c90389e67003c21e430d833a0c32718ce311e66066c71d4e31833a065c7184e9380e201b476d815b1d254a5e36d870ea52b12143265293a15e15342a788c2a51f087480350c38dde430a23cc3d708f1435606b802321aa063a945c0d901ae4a2a946c6f124f14a2e1dd83aa9ad30dac1a34d679ace35a40cd8d969acf06740cb8d66861b028c186812e9a9b00540038d4c88031004944c7e90e8949fe2dc85da8e071d0c3f7843486871bb41a187028f4b0f4c3d2527b8dd649e6038806d24ef140c29d524582c2363a91cc1591b1d48de0118019027948be917815f02ca39e2917ce8f02b63b624f7c9ef049d47ee06b80c923d7085c1b58210a3af0dd487491a7876645ee3f08890a2430b6413d50f5837643561b4886aa18701c4037867f0c31231e463889aa06301c403785c10c2d40b6324864b0c210dfe0e1837ea03f444c0a65007856240a2395c72b24253ec61e9845108693e3e10e8f4f857e484a7a4c04b01e6021279ed0b708993cee264844c9deb0b448f54e4d87ba122a697c10b033605e2684c6f30e4115be2b7886a9a07157c0be4c4183a20b048eb4bfd838e430a5e7c50d07d21b4258ac01f026d2c4e2b890a093bb0adc12749d1839a053a49fcf3d0cdd24ce36f86d90b7e458c2ca82d513a216c4499893f179e31041d089d90a8e30d2499c6d90dbe16fc8b185950b620e645fe82d512660e744ec854717d12766851907693a316fc8b182d50b2a1b7477a89d913a2273c697868f13ba3cec58949dd8b7e1b744ec8e4d1a060dbc35d923893b316fc8b18ef51c9a0dbc35d86d30d1234244ec922f162927662df916305aa1a4c34489d913ba165479dc2090b693bd62df836f0d761b4c8d84ec7820616d273fd0dd03da40c2726c5bf06de165435d86d31d5a05b49554e2f898a19141f4848c8b6316548b185bf1e2647842d8924f0656140c29a851d213a180c3684e279092206a70dc46f0c7923b65078ab902522e12463c8c7025223b26a5ca250c3e288a4ddc86d1062176a4d7c2f302e243524d3c67f134b1bbc38f49a38a06265637c86d093230fe44c6c5bb0bb5260e379838f0e4526060eb904a92ff170c6a98fb10c9925f62e085e4924f18842dc85db0932201c41b49238bce179402e8f8e923b0284469c861100a127a467c6f90a6910ae2dd842b0c79232e2c08562915b101c20b803491430dd41da4899812e025491b48959b7a3f7422a8fde90b33f447f0863b1fcd1e6e419885880fb01f446e465d888e185a23bc79b00f111ce2e090970bc902768048e61053e407a03ec07d013a24521bcc6ef21e90bee1b7872085f30a8c726412b8d9614fa093c097012615da04fc1bf20590276450870680fb228492b809706f20dac03e88cb124e226404e816f1245027649088950da602440438095012605c427d870910f61e1c40a88431b82159404e891d014211cc7158e1b0346) (ReplayFast.packedGroup 6 0x38f671e8ef092bb01844ae52c583e6067a961c1f513d94b0616786b0a57708bc165829aa5731b9c39152b7822604fa94ec1d304294a4e1be91892337466c388527d8daa49ce2dd8f22a4431b6c36f8b2ea02707cc80951fb8a82150c5b54eef8a86151450b479383921e4a218c1c90861395e2628eee9377187c4dd4e419cae3902493c3f7124d464e0339192a3ef03b49394a45839e29126b0c2b91ac11cbe15e872e8ef71b343bd4ea981223aa2219c101086546be08592c09a07072c68151a1896a4682888c61f2221455e1639156a0230434808487981e221e243bc4b110ed21c6256887090d30744434486380d2218a1d3c6d3074d3a4e0ef8e929acf077c6b345b18de216c277ac1e11de941561699054a32f0dd4874518783ca48826afc1d91abd15be0ef856e931f0b344c7475185961d428bed07d055143ae247848d0a0a43561ee8522a0c716f432150618bfa1caa823c4cb059e038a813c5bd1e45404e73581a0830f061c7884ff5a0fa0a9a721c2fd066d379e7218de69f531ba486d4f9387121c823d1c38f1a111d6e3ad8003001e1e8a3bdc77b06c93e3636686169f0f057c9554f7f81de1caa7bcc3d308713dce07c80aa9a9b131416786490d351cae6a6872a9e9f132c0f2871d0b55277611089dc9e431bc4285859f0a693c7e2cf8eac8bbf0fec2ef49f387f624724f8c9f313e2151c4fd4d278c5618943178d269e3b17043084f1b8c3a18ac3148cbc996732d46598cae8adf04842b74ea980d603cc7544f158ee605323b8c0f30ee13c4628285748283077c0a04f0b8da246ec77dc5cd00693bbe324919c9db7164c10444f7845e13da74fc3a91d3e0e8a749c4c30ae216aa736c11922f939962e784830c99393e01d90469c93044418f81569c771bd43084699844e098234bc69701c21a626f9d1af02f926ee36e85b913761bfa1f8c5fd1e9d018603083f108b201b403584571b2937b60d480a69bcb04947894dbf8cee18526b3c571031d263e1ac8758915f07046f2485d8382465c0ff461986123faa1f8c06108b21864030812507e236fc789898e87e30574038806d0a7a21742c78ded07e24354092806b1ace22ba6f4d0eb0a75379607890189aeb3c4c21143f1803247921f7c1c1070b04240a44333839e052206bc367031901861c28071253a0ccc1c2861900e20fc40308463204d01866ba83330c320e14030807100320fbc7ce40619bca04240ad80ef024a113c06d80d7019201c403780611be638ec2318ff520c20ac493e87430e8a44dc8b08173209a0f0c7d48de920c538ee01380191c63128484a8e239ed6108a6f9c4631cd937a60e791949bcb01c403684631e3d35d61c280711ae9375616e83b89b7f16cc85143f180e20494227802700320fc46ba8423084a147c3658d7184de179a1f8c3cd01b2032417784df23f50fbe2538d7486670e1430c807106663e346b88f8707de01c40648019015236fc7cf43ef80e201b476d810900de3de40928e930076113c0308027003238ec04480e71baa0fc43a980a3092a09bc7b991bd043a1d14396910d07de04bc7cb851508450fc60388e3b01ce049474983f09bab01c471d80e700da3b6c0378f79024a3a4c0ca8e311baa3e4c0e692aa9bab008c03891871efe0a841378f729ae31864038806d06663b6c084806f1ef204941c28e93004649f43a1913702e63e4c6b881951baa38ec7189187053e3dfa6eac619070a0ccc95b8d709b7f11842538f969ae301c40368edb02120494749806f1ef249f43a2910d22c203bc01d844f025e14546b88f9708c23e7a6b8c071004e00642118495094e028c71d49cd8a2a04ba457c1bb112d217694988ae8edb0704076876c8667113c06d80d901ae0324038806f00da009419981c1037e070c0e28f0b1d9a3c4478e90d507760d6c2b883a91e361c742c88f2109ea0a4c3288efb0c76430c77789cc87e300ec8fb43338666113c06d80c907e213bc24a83850c320594076803b00e201b403a87430e8a44dc8b0885d1b7e388a199c0db0192113c1f884ef070a18640b280ed007601c406c806d0032009425384a300ea1d0c3a2913706660a4c6b88f151b7f04244294d71807601c4037806d00c211847fa8f1f20c2404c0848d7087e30e1430c816501da00ec1f88d91a3ee1e321f8c5ad070a18640b280ed01ae01c4037806d004607e40ca819d256e39247188e23031a0d6c1af8e6507e2393a1c2c06b00e218641c28ddc9ae30f546b8485d833a21726b8c08d04421cb242ec0e901450e16035807100da36440ae92c30a8221741c2806b00e201b46c8815d01ae008c96288af1b3a14f42c7818e870b01ac038806d1b2204240378dbf01b6036406b802307924aec0a4876f0eea45543eb91091ae236740c692b906920d7c6f28dcd057a0c3c1c282210516093c38586650c7217bc3508df29ae301ac038806d1b2200640648dd5014a35c26ead01506920db242ec44f25861454013801900e201ac28b8de9084612542a0806d1b22057408480d9004a06549648d71008221740d58d9d038e0da40a482930ede37348b080a301d6375242ec06b00e235c46d680e910b94b2622780270032129c21152c580d601c40368d9102ba36b40cb8896a58701ac038806d1b2205740928f1311554b06020819b025d4afe3b3877ca573035c01192b8a577))))) (q (q (q (ReplayFast.packedGroup 6 0x1b429b8c86f26954d7636586c726b94dae0188021026d4d7612e861aa6ab0bf44d1534180b6109299fc0a11be94cf62e382410bcd4c6e20c851ca0270284809530d8dea1b42975c2550b9a08e20c3c35b269e061c961c5050a3a3dac02d8136a4e702845ba51058dee3c2a588c1f31141232e282805d00b2148a1adc8cb06b62e224c8c37521250d6e1ad9395119626441ad8b850daa335423784b909260fa4588933d25d52c464658991261a0d6c25c8b850daa1bec2378b87220a4dac58851058daa11bc9aa8b8e93230d9c4c8473b8e761bfa85ac2fd06c9422e32b931aa0ff41fc4c64a7199c215445384b178dba4de24c8c35b1322232c5c6835b08de2c5c4d38b8721164e545c2508b8b7a4d749a54b1786b62c5c9cb92f709a2124a58bc8cb17060d6c5c08b8f0b022e3436d92d708de2e148af9273267e21941b7828305fa20749a0836496074dc48828b9491970d6c4658cd51606124c1f386f10a692c4698880970e4a0e6c1ce84e301c52c0e37884fe95ff1b5c86e4afba16a2632556c8250fed232e1ad899106b62ab4465846f15f60da436b8b0721162bfa57dc369162d2ab6465835b272a2644237836915f64b0c5564afb8dae2c0c588908b15f5390e02e8426972b1994370870e96f3096c72148cb86b64e5446549918972137c24748cb93220d6c36b846f172a2efc5bc887b102a232c26f8ba0a61b0d6c9cb4b59825228624c8c35b13224e5c1b386d719aa11bc43d8815272a4e4c88386570972137c26d849307d22d64975938296b34e049c28b5893231b5c1ad930d272e439c41989910a86136c26f8b60a72f12e4247530d8dae0d6c237930d10f620549c99395a5ee4cc29c9cb911762232c26f8b9ca61b12441ee83e907ce335423785e50dae21ec4218bb126e24c345d4483f907e1fda55ec189073a15d4363872286b72af43788f1f06b61c8a737c1e71cdd42062dc86dd21014dae32b910726d54e3e36e8b26a6b3150c5cf4abda6b24e3c04b8abd269e136c4ae84811d7a12842f286cb0d9a1b1412182229d7b17b42f3841d1d794d6655e84df271e11bc5c7935917122e1436a91070cca1cd45c3535988de4e3c5c78b89170a2e0c5c692d7220e19945c3854d16ba142c9ac538f957a137c9c753918dee0cea9c7cabd271e136c36b846f27224e4c5d28ba110c221249b88735173d4e4e8fd87350a161bac7d28534a7232e9c2a08b6ca71f2af426d938d8a86151c5b0538b8a862e9a9adc5c10dee4d6a8e9c6f923a54e2606e820e955b0d9c55652c38dae2adc88387090cae1f8435882d925860ee24fac54b0a8627d29c3c6cf06c94e1636b87090fc2195c35882d90772424c0f99384a40b0bac902538596460dd45d353598dea111c29a4b59a6b22d624c8c62d13214e0e5b5854117494e069c0866521de2eda9c0d0ef17894dfe373871ea6c74d8c849537d8dca4dee36a93798c3e463a55ecabd268a3c829bbd0af17794dae5d48baf0b7a2184373884926af1c7c32b863ca6971b749a54abd86d22af45599373157a4d5a056c05501594d5e2378b6f170a028436a936a957b0da49ab937308de2af45588ab90bbf0fec36b886521ce49cc4038833093a0a842ef5357a6ae11bc9b98b78a6eb21844249370a6af4d5c9b9d2f726994dc62de86650c794db632b8f58a6af11bc9b6935707f61b5c7b4536f814212729abd36d08de4d1436b809716fe4d5c88386570c2a1ac425c8105091a47a41f381890ae94db636b846f16ea02849b5c865100e126a721c6f71c854b069608294a6d302848be4b798dae2eac5bc83fb1ed302847b4536780aa029a9b2d0e317054d8e16c86b0a6c307cc9afc37521c14d7643688450c7a195c925535b84b6185a9acc66516a14d5e5ba8b7726ab1994883535387d2174a9a8d2f709194d3e289818b0ae94d3625c848ca697187c37f534987324d1e3798722a5f34be45df534587c613042464891a38222429a1cbf306ea33729a0c16d0acd4cfe5c08b49163e2e0c5c68b8f0b020dd48ae533d8cae441a99dc5bb22b54ce637886d0a66f05c45765335812e41c428e851f07ba04cc01a53338c5218b45b453318972124a86ac097006a04dc86a532fa65a32942a98a84a65b15342a88a54a43b025c28e851f07ba4872995c6290c563302994c34106694c9e36986d5175d043e08785b4a64b01844ba494180c22502991c1dd07514c86018802102794c7e26e80e2a623009c988531d8a1a00d298dc6f5263314d43658e3aa62f1b8c1ba8710a62b1b7c37f531384b61852988c0db09254c3e1f48492a61b1bd429a530b8dea186a984ce270ad14c1e377861aa5ef0fa497b52c185864b0296dc62325de223e96d888ea60b150c2a38ca8a607150c2a38caaa6031b2c3628534a5ff0dbc87c52fd882225f297dc1db0232063a97cc37516514bde1ee85e4a5eb21b437f4e6b9cd60692979c5b90c3a4942845d08b11954bc642288570d4d4bbe370865f0e1d4bb60f990e4a5d71ba430852e98cb619945da48cb89f6232a973c035060a4b9628786d0a5c7143c0a98f60a5c3464437f52df888e3c8296ec0d900694b6e437918ca5b3213442352d78da61b5c5c652d58cbe45e2969c1d301c54b4686e886d23194b3e3138d0ea59b39ac96248e580c22392965c5410a8632d2964c5410a863302778c4470c29) (ReplayFast.packedGroup 6 0x52968fd8edb09ae1ac41b4947321923c5c84b836b068e09fc140822705a6178c18386a12943182c368549f89f61462a4dc86b0b1e522276dd49f23f643241b482eb2936470ca498edaa93f006401384229db70b8c174949f040a0ea476d85e70d9a1b14217801b29413b6e121826304de108c01683db1db65142a51c3732125526e17591c305c647ec864949b0486108c01680272926527ca50c4d70411527e2da921f0375286e1b98a1aa93b095c35052a5a55e170412d949904864a92a4dc2e905c64abc2f386cd0d8a171c217826100a20d1c13e54998dee185a9d8c0ff04fd2ffe9d88bfea92f1b343629178a92b074c435549380b604f2a48c30110d531366268c74a91f075c0dd548d8192036c27753e58df24f9251ecc390aa628f20d5c58f247206ac2da52398b1e3ab25e8c3a517a240bc6ed8f8b02d6116452e522fa45e36a491c8d7ca9172ee43138b6ca8df19dc32752e5a8c651b4a35822928dd3ff637a92e49f5b1d44a1c42f99ffa0be47d6545d812e5172a44cf1726e615ca16bc2d701c5521e8f28994a8871b4c86a4185830a510aa42c2c3052d26562858994a9070b0c164864ea8e751cc734548185860a4aa3fc28906a14fae06593eaa8fb3434a2a86b0a8f701742f2547984520a62a3bc289054951d60ed811902ad51ce2e1892328c551c60ee886aa8bb0f7401a4c3da8ba30bc2a38c3ca8bb150ca2e546f81c20a4aa36c5c30c9e194c33d946ba5ee122aa29c3e709154ec69d8854d28a546a615c834d235151a616a86a0a8cf131c2264c4d989a0dc460f546586e60ed2a31c5c31dd2194c114944ea8bf144c0c2945f28c34f542bc545f8ae615d42468185216d06060c08574a8a72f7c5f1854317d53436a2986b099b31bdc8f286d097b72f445ed423f983e34e466c8d0d08ea08fa5e3c373178d51762a68c2aa8b70cec08e86d0a8b32d0c1448bbca8af1be4972544f8ca619f414951e585fe513a02bc05723c9515606680cf0d41514e25f84eea89f0c0401a5065897a13ba529ca53149e15446444a538a96150c5294c2980ce41925edcc2906fa2f6a8bcc337067607841d44d058df2143c18086d099ef41c401a81330a3d339e67b944f19cd1ece7a785ab03c61eca38ac71522f234142c08d18a8a3233c607c6f90d9e0cda5ffcc0f17fd2f262a18bc899ef331c67b85411a45513e2a38543195951361b98350a8970dc451e475b80d21d6a611cc2306fa2f525e8c37506e62f42a24c1551ec1511e08a81170da1511608d853a8863088421854438a2615d2a20c59702aa14fa447c88f252d50fe288848ca87b0b8442a52d18daa4b42661c6d521a92a8e6618553154550ee504855316b92966a1d85470a962962a1dcc8f0aa629caa1cc6f50c2550de29d83d90a69307636d86df183950d630f8629176950ce06680cb075550c65e0862b16d550be2dd863ca85b09fc88c8278a8571884699542986ea0ecaa13c3ed137550961cc85bea847195c8b1541987f65062a10c595134d507e1c485bea83b0dd44489316a8370dd4863541987f23212a0ac3fb2829505e1cd86870e4150561fc8c78a827138426780e287d710241f551a9821646a2713c62d1689159e31e8e270acd50462248610a81f1bd43688efb8b963bea9e7c5cd279d50362048522a7a315f49e8540b86de4382220c6f704b6172c2208616a813112c30d473b8c521cea354c6290d51501e33f89a724d61ac299dc5a70e3d1aa636a90dd10f64cec42b88430d520a7498f5209a41220baa02c57d22bd177e23a85dea807111c989540186de431a9ffc2dd27854ff686e87dd1ba94fee1ba8c14a7f31b8c8af53f78daa437298fc5bb0c7d217e42f86aca49b21842dd924c8887169c221853c899b133498f53f59c4e18f291dc07124754fce23a8498a7e31b5499d53ef8a7214ec26385aaa7db014c09e53eb81be13ba40cc819103621bc42486ff0d6e18fa9f4c2cf064d4f9e261848ea7cb143436853e38cb642b29f0c6d325a14f7e88687f090b70b7442d51f385ba47ca9eec8ad0bc94f6e32d9316a7b30b7435453d78cbe1aa29eac4c309194e5e2be9396907721cc41d8600a7a717049e453578afa4d5a9e8c6570e3d197637a865ca79f095430b53cd8452443a9e5c6572793111c71d53c78dee19729e2c5c10cb94f0e0fa83b8a73f1bc49cf53c189f641ea9dfc01f0066108a9dec05104f5489627d9224a777090c2f6473b85ba1cea9dcc6df0dba2fe2673cce70a9a32529dbd2970aa216045354c0f981e15045f553b5a49e427a9d9c6dd177147ee8fd8b6b174a15045c651fba76647ec2a68b5ca7672d842a38b82a7632fd42a38be2a75f031c06a84f4914b01844524c1b8db61b7c36e8c1aa75b153450253ab8aa62d829d4cbbb0c5e2d9a9d3cb610c5e2e8a9d2c50326714e8e181830500694cc699884a8a7430b741d9510f85860a522f4c2430bd104be097910f03f14e7e1c48722a73b21ec40a907aa7370f7424653998606171c368488991121c3a9cbc889252d4e5637b825b0b82184a581c4751605469e8d38710a727171c2e08f3ca15b42b48c650df8142126a86ad0df07710d6e1ad86290c5e32c21adcd290c5a32fa0c3c35b030e43529c2c4190bc94c462e385e4a1ab4c441b484b9092600cc018802107ce43529c1c6d515f54e0637b93798b9a)) (q (ReplayFast.packedGroup 6 0x39dc45e8d7aaa3b017401a840d29e5546e894878aaa33178ca7955179c1254567019513853a381aa88c0310849543e0198031060e46ea8fcc1c123f2051aa86c1591c15542e15782de95c32c144fb81f515c154260268cd2aa0f013409e550581f6085aa81c5f51f1e1e744208632aa03364c21b94ff801e53f600a902893fb27f46378a4b03de2b924fec9fd161607b454649fd83ea07cc4fe54fb955a19baa7cc4850af153de2c88574a433017490c8244a9eb140c209851ca9e7017412254f184b2038aa77c57d0ae553b62e584490c2d53ae378871f0b3e53a6261848aa9cf1b3c36485389043161c0bc912910411e6e353879b0bb553962e48612a9c741c428e54e1897219ec32654df871a0f3a244c4890ae5537617492af0d62179c2f684bf0b861a84a2a82d304f601442358084a9b7143c29d54d980ba5172a6bc59f0b05493636a924ca9ab17f42fa90389eff0ac47bf4f318dc63cc4874514383a6024c08191428e670f540248732a3ab018c8ea52a58076042c0cb80ed02f24a9403b54d3839e0e12a68c4b31f6104c63b7910d0261533e07f806b03ca2b5aa66c0950596038aa65c4ad07ae10d2a64c10b037e05e2394c45f092e1ca211bc297052608dc32651f78b5e07148fb54c78232359a81ac03b206953160e7814ea98703e425c84a3014e00842454e7782ca057c73b54c18b86193aa5fc6790d6152f633c864ea97703bc03c54b98e9201daa5bc6eb11ee24442a8889aa96b08ec13d54b3937622caa58c8f7133a151446154af8c4652b636e94aba1221bfaa54c07100da529e9569282a15742ac37f54a585e60dc418a54978cf23ba2a46c41312f935860e48d6087df05641f74ea983ca3aa2762c08f1d8947260ae91c89f47023c7d1513d80ca44f23e8c1c30fa14a1e15b9286a8fb011422b83d30bb2145c20154778eb251e412282cf1dd135266a48434a19b17f486683f0a8e71e643a48075000e484a99ac4df0cee1232496c92d23c14c160268084a5cb1bbc34a8720a5bb179499e88aca46b016c211492f82064612496c92d246a2b3a496c6f10b2a1c8c38f82d5125e24b425f8208a46b1bc42ca872303ae48d40ca8103041d48d63788595246a1c8a74ace950dfd0ede16e83b69d371a1474d52358de224b4497820d2062166425f871ea25f0b24897503187260e440714ce38b1e338a2f4c30105fe1bdc81885c1088222b42f491e499c74c14647854d19c545e632787510c353cf611184df1e7942de1b991a69e7b088c472933d23f6106446285e50d96148c09994a91db7024404b84a897a3024c04b85789607054c9564aa382a614eca3385388677054c19d43398672099419f4a3da3ca515a4f5c093012e034491a812693ab1b3c7af497b88961a0471d496385a61ac248cc6c70d92048a472c41d277503ce07980a8918b171445dc40d0bc922c61b9915e847f17b42f385c50845088e99e8223047e229c458897d0b82103445d84eb06d6231467b806f00e25264a5248c5922a22742a988e8917722c4111897d081a229c11f933d1176239467b48bb818e3432458c223114e08fc99e88b10d62135c45d85e50d9617142e185230d4204cc06992dc917722c411f84d70d62088c453933d081a22ec35080d301b233da45ec16502b2363245dc223081a229c458823f09ae1ac41b4933d0b86513c76d946a9163088c453823f06d24cf4a3e86b10b86513ca469334914f107c9dd423f847e4abc2e082630d5e50e2447c88f0a9a1544453488f9162154c4b1423f86d245e4a42823f111e08e62e3824104a60bfc11c488f86d20ba4171823f147a088c48c841f081a45e4a5381330a3642dc79e9351036a06bc2da85790afa223c01a806d0df214ea447c88f13d623142a9897a911f223c4ea898913622c0c4ef488f917a22ec332888f0c4e23a245dc96d0aa622ea45ec8bd0aa625ba51ec5ed0bca098c1379496923308fc1b49179290a0bac11184ef083e103417182e901aa036c06f91e50752246406d840d083e03548f290b70df2054c7af8269067d254e36686c5067124662e3824104a608e211fc223047e1794365851c847f4b94138826f28e6090c111836904c6090411d82e9074a45e4a4282d9081a178ca5381330a3606d40d790b71e7a0c1c2da93510da215f42bc853112324c9411f803517a2254a48cc3a50da6246451e94771545246648c94a991ca00d248cc91923ae236248cc943129624644a38fd51269529e7898222a8e74b94120824305d6088ca3985e50d9617142918133216e13baa39d2e511ca090412182eb0446103467b80d509dd4b9617182eb05d2088c2f685e7083e171c1308347010a09f28bcc22306d2170c2f285e7081a107c12092e51db7239479b8cf684470da478b94731db64eec4be85ed0bca1b343629179294e52a435884d70d4251a406980d904ae0cfc0a98222a9530da4a398edb12fa45e4a3e54a786d647ec358945509ae1a8416994a5868e50b28bccedb0bca1b1436685ed06d20ba4171826304de45e476d85e50b8a25f49dd94a5027a0444a4d54a59db6179478b93bb12fa17148fd82eb01521b14a5284fd0b6614d2a52c1bb28ea526e27e92aca54b44a43a24edba192524ca5291fb254a427478b8edb0b66233a76dcedb294a0da4a3991fb09ae1ac495286a100ae0374864949b0375) (q (ReplayFast.packedGroup 6 0x96c4b688b70aa625a27dbc36700fa0ba400d82230056091406384e5010a0d0414042238052006c111820b026e0d9c03e8fb705d2559426f80d501a600b400d84e50d621a846ba897c9f6f16cc4c142238446079cac587dd11c23edc1da558b8e7255aa111c0d1018e083c26f956b0df61394111496daad618b430f896c95cf2b9c8cb55899e6e00a400d813cab0f0fb46fc53f588ea4fd42b149eb81aa27aa74cc2a1053e3a62ac2c1371e25560e1c785bea20f1b548835581881e12a224fc0a1093d3aae0ad8eaaaaff07cc86a556d88223b6a6b7d56d1ad755fc6b5829d1add55fe14f82a11b6955f606980d100fa0e8a7c6c6c91f19541600d80c7010a0344048809303761394a82557b853a3822abcce030bb2383aabbc09501260e6485a5575812e02543295573833207e2ab8c36700f955be12d86170d9a0cdaab6cd6d1b660a8c6e254778dde1724a3b556ba15e2452ab4c50b0af5559e0198031060d4a2e20c928b1e194de63779378aacb025404b8d52aac7167c92555618dba2842aaed55d17193b762be8edcaabf50d45d48623175955761fd8b7caab704240a5480f8fde203aaacd4fb087547f603d91fd2995555e25180f9097213c2aaac20b0b69442e88585daaaa716fc8b191e107220e4c4975551a3fa01ea6b9c4a71ae5553e0e68384aa9b16e4928554b8b2e16d2aa4ce9b22c5551e36f8e94aa8b169c27f52cb994a4b2c64555438cae4a5aaa0c54b14b618a452a553f8aa618b4537553d991618a4648553b8b262762a9cca8f0c462a4aa9bc5430a962a22a9ac6870d6154ce171825704fd54c6341892eaa5f1a0c358552d8dee0cfa984c56708ea420c35e93088acf11d42b3552b8dc60df487c55298b92193aa93c5c90d12193aa92c6d5231d50f61b8909287cf0f9c2b6849285f7195c17d52b1a562151ca1e55238b92544622386891c7551de3448610a547007c951546f8d121e8a2f4c5e9066d50f628e8a6c947b28f401a512f899644ba958c5470a0629b2922c6f10b521c8a904c34704f145ee37786890c2545362859452967b2cf41448bb2a19f160494b412f8212070409740f3809603ca830c4fb0b760fec2ed8475241140be789805b0a393f561be82f306a13d7632d863e822b132c08a4f458dae282242ec5c928dd07f67a281fd10b93d5e08981170ae93d4633b88669e9b0254167892e9e8b067442e4e29833a065c7144f2fa05e17e47ed4f03857a093277fd14d1ef13bae2fc82bd219d3b46046808b1e993b3637a93cf29da00d2765c649052938de25a9060880300fc1ea84970802039c03c4e2d8d2e1a6c26587229b9b0b3c14d47c3a0da0dc43e14dc7868236e612d827895df40c43914aeb87ee176a573d17b11412b663148afa92ff0d041e7485d9c6e065c71641fd83363cba0a0d0ab0d5900061b58000822b0b5434e403982d64912000d09710ba00e4000816102d60f1c6c740018072217484b8d8d1b72079c84b8f130b6a016c00083cf06ce079409b802f2a3209fca2382d106621c6c1d6400180023c4c42e851b00b6045409b802f022653cc1a082650832104c5648ae71b9a0d9ca3b857915b225fc1dd8aeb1faa2bba000c1e7212e3c4c42e80390b6a12f428d81150b5a113c6e6814100020f6c8608d8d03fa36e26c6c16b02c236320fec76521665464368414180b603a41d783c7077a0d9c09b8141005e041ca8881bf03fa1e2c894817702d652046e3834d1bb537360f380e9212e3c4c42e80390b6a016c08a83af0b5a42542ae85712a2206fc0fe81370f16041c8948178800337340f385b50b5a00026dcc2a31b1305ac6c44001889e016c07483af06ce050409b9511005e00c40df81fd0f161e248b082a300020a7c6dc4dcd82c23b2a000c293053251dc15682cf00023ba40518495084936e60b58db89b1305846c44db99b9a115c6e84039822a0dac4f640018112000401c882d1b7212b46dd4ecb9b1a11647814d918b8636426d0d447026d3676086817890bb21747894d91a906482a42ec11100b64ac2408d1ad05251db601c876c822b3c4c1b3811485af0f8421241159022425c0ca8199022a079c2da83af0b5a05041dd82d70a5e21746cd4d83a35a1de242ec19908b23d5a16bc195028206646cd951108c63b4401c80e91b22360a08ac811032a425c0f383af0b5a04541e783671e26016c2da8597026e00a4a1e81950282066442e411583ce16d4789819506ce05040ca8811089e425c0cc84bd078e016c66983af0b5a04546d0840d05ae04dc6ce85e710ba170484e4d9d805e5464a238265218236747668f511eba48dc7a2485d820e044442e4da180b6113c6c2c425006204da08ac51b00b6204484b819503320f1c1b38061075e10242708115026d0b5e22c84571b41045622785ad005e00a40838111022a0b5c42ecd8502c2217216bc4bd2182427436885c90b2e180c303829905ad2176074885d1b0b361422c8ecc9d933c1c77f829d1dd520460f38f130b6a016c0ca80e9212e0ebc2d6851506ce0504a918ecb1d92360c3c688110aad3b2e0ca8cd29d930ebca918199032a03a46c2951f0e921e3c0ff81c31d963b22a91c199032a04dc08895109d970eec6698ecaaa430f5c2568436aa3f00e403b551182d605846c2539b8196037c2784e7789724e6a6bdc01d2a210d4e1798352917b) (ReplayFast.packedGroup 6 0x358c6e4c2731c1537166fe8dbb8a5e385223bc003001a11da6dbcdfd2152479a6dacd6d1c1536ce1328e0a9b53115c70b4da58e3a47726b6c1bd1ada380493781191bfe072c0e48e151c1a0f0c94080cd28660e8c2ca8369042535b60df94751bfd337e1f88e1098eb088c3528e0918df0b1c42a4c4d8bfa0f4c25a843c94a755140714a2b85d603fc14043e594a64e342a9854d14d903462a692b08093012485780d08093012430682d309923e94226803307ca098432983a10d410346024860d05a6132406883a10d423134365850b1456194a626c04903ca2f1c06847158e221b6c38a4c258a0614e221fc54b0aa2337a068c43f0c1a426403780cb01a201242648c2520620d1c30682d30d5e0602612c4c90c1a0b4c82a8233009207740f286a10ca6136c525cead214107f60fe8e848a5b149c29690f2937b286ca258a4a83031a641404049809206044de4a1b943628b2611cda902c63b624dec2d30c1a01241f18fa50992491435086451ada26f25edcbdb18992f2e5ed8bc998460dcc5e583751791308e611854317ae0df46124c6798ce31bc2a18c749b2f058c0b4816b1ce935b6068806f0bce179420b869904ca365a0c0c60d1f4a484428190a11f823dac2d084151eae060409b4d6b81da45aa6a5cd4b05420a747104d4b9c3a0a7c77149bd8c1a01247d289bd0b4228ae26d90a0937b0124264860d05a6491435086391f4a42bc22780cb0d461abc26d8469213a42848a68181178e415434c801f005e086c09f80a7137a076c2ba49bd85022f1c0c081bd068e0ebc6d188ed145636946a589bd1ad9352e0b480ef1c9e1d0c3a591370f720e1416f82b31ded28ae6b58e41007605a415c807b0e861e7c89b828b070a3b246d9837d1a9628aa6d9cac314f136967d590030bb23ffa6d1cda31d42381c1518e969b473a64a8b4d998a661b426cbc1551b1747947af4bc782aa28d637c853891630d341454049837a183416984c90d46491435086391aa6194c36586cd0d8a0f94119844d04c2113c857830902aa3d7c19c8269068209b484e85390afa07640ef8365116228d40248f751b7600fc6cb404980922f1c6e7829d1bad2f1e6c58f81178e3e5479a91f51f11362e07680790e8644dc8d98f05053a3bf251acfc71bd636647cc48b19b1622c451a8d991efa0a747c24d99807a03b403c8743226e46cc780829d1df128d67dc8f711f5e3f0c7738f3f1b1245b2458c03f116228d46cb8f6f1e522f1c07791c69b2f03b403c87430e9644dc3dc91b31dc621e47724a359f563db47708f3901e205ac8da48b1807e28d445880ed00f21d0c3a591370f7246cc77988791ded22c67c18ed50bb2058c4584a35843e28d45e38da5053a3cb251ac0ed146a0a748df88b10e86176489b918b1e0d362e6c58d991b46365c14e8dd89b470a746e94d999b6a368c6cc8d891b6e0ec41a68a2e9b2f087c2ec88b1146a365c6c38da5811e01940868bfd21761cca51ac29d1b1922c69938a95146a290454b86db1161362e6e88db31b9636946e48d8b1b8a17641d88161148138e61e98ff09c6701742144c4380b604fa3f9c2bf0fe52d662519344943b19dca724a1b94362872561cb5915852f2e1b9837517952f1e76b829d1da5271e07f93049357145c2288a4e93371764645497386ea2f1a4a5cc0118860dc46334947a906250e33e86b092770dac09d493581fa014404248ef92461082475c503261923a6957826104f5237636990929193096c13f48c185e60dc48d843a9aaea1b2c5e842238122024c11188ef2aca23041d488f3120e56240dd8e8111910ea646082232ad623cc46e8f3706d2402c46483a906ce2382460c55d11d2088c0488093037623bcab288eb288623023e1c2dd0f8523a6475890d11de55ac014801b0c5e188c09e8903291a23a2477c8eb2ad6243431488fe91d7088c0488093126a06ecac4956b0da600a400d88f3027a0da41b588dd11c223bc483828910c221ec424916920da236449d88ff116e23ac23a9083204e195c9ca8902927723bc483956b0c5a498447484db11d523beab580952aca217447f861f12050ea6ac48f3711de227437d86d3012a024c1d781ed1d1e0d1c1d488dd281642d21d4c1ed075e56244d583492b12034c0688091012604a473e834d1c723d541d44935a41e25ca466c8cd1296251c4a18935051224ea4b9c99b12e6088cab580290036025409b88ff1182187c42e8902933725cc11180290036559409b88c09277025c0488095012602847288e2b08ea05c449d48c191e62324475890708ea23024b9d56b09be136c44748c1812e0244049926711823cd40ce8e329183025c048809324ce3a2245bc4191db5088eab58223116e3edc460899b2ada154c4b9499b84463edc45b956b012e02444e3862d12e65414ac0899aaa0b088c7db956b0a9623027dbc8b71f6e55aaa21d56b121a3ede314862f0c4623fc47492fd120522de111920f03ce55ac04b80910052006c7db890d11e623ac314862f11fe23a4ab2890708ea22dc105813711923d04050900b1c2522de47082dd116d4d6e16e9442a1ab1b6c87c4fb781a2031c8f5496d888e4d6a111c0d1018e47ac0f3956b1f6e088c16c88b78da6435447042238446006c015824501a2031c7db820f036a03440638fb7041e088ca8284e5050255ac37d834704f6)))) (q (q (ReplayFast.packedGroup 6 0x2ff470080f10562385c0658e0f1e6a114c7038e11010a007c01090990bde484c3ce917310821ed4318887905be1bec70683af0ef20e5c1a3472fa176214a2fbce171efa38142fb80ed1c0207540e981d71bfa37fc706830f1f1e1e8439787752176001c88487491f5e17bc78148b18d5e13d22fbc8b11efa38140de85f71c2217e422d9501057a38347c38fbb222646fa2fbcf8f0bed3e1e0eb81e11c02057c6fe45f78bee384c04788b11efa38147c38e1508c646fc3a1916f226e464c7dd8e0c8bef3df470288b1037a3ee422784651c1e00fc7e18e191f6e0adc1588e071c12192422385f69f6f3e3c7be8e0500ce06f489a808b1bfe076c0ee8fb69f870afc23b4fb987c63df47028f8701be03747d290c10bde3ee4707803f08c201e43a1912b1afe381c7e18cd5233a142c0c48fc7a35a0a6a7e1c5c90c92184a7dccfa509424d1478985c911dd22c606f80cb016a3ee470c8f871c2a12cc2578e111c260f8c458844f08c23e9470784a127d64cd427848b19f72386405a8f871c2a12cc70888b10e863e3c8df4f879efa38140de81e303ca07646fe8f871c193ee605a80c31efa38140de84b71c2a078c0f28fb79b6e38327c4c0c31efa38142fc84b3049a38540f181e51bfa0c3c7064e578536124c1a48ff2916344dc3cf80b51efa38140de8e571c1a22c470a81e303b237f47c3cf871c01395e0eb81e103ba38046fe903710a522c605a80c31efa38140de80df0afa12bc70983e31b6e076c6ff919d1cae18e4703822111613df67c48f8f1f023df47ccc0f101de38045fe8d629efb3ee40de80dd1c1609b41328d631c2e380c0318fb71f321d2c70a87b91f86383415991951c263df46fe81d51c020ec414e8f3f1c0e38641178eca9efb382c1368fc31c2e3e6470a8fb9226e3df470081d3206e0cca7e1cfb9226e3eee0de81e103ba37f481b81489f731d0c7db8f889e7f0ad479f4fb79c2e3e0407792a09f5f01ec230845b1c1e427470847a183aa074c6fe87a11bfd3eae7208e0c9f33078c0f281d91bfa3df47004f9590461fd27c7d0a903aa05ac7004f899dd6358a7c0cf831c113df67c18f891c32358c0768e0d037a037c06e8e0905660ec46ad83091f02451c38587d70f720dfc16f83490d461d4434f8e070c1a0d3470895171bfe3df40ef8e149ab7358c0768db31c0600f414e8e07045e1d5c33182951c2217bc3248d5b1c253e266b180ed1c1a3e0c70486a510f21ed46d9916f1f0b46f47014f8384d2382a7c0c0ed0762489c1c14f7d81da06f422d84b30eb60acc1318e089e7f1a9416f4dcb80e2088c071904b055a0b441638e071c0a38241108f3f24261e743ec8fbb0c76372c7094f758be6116caa8843a9edf04147044d4988b6030c05982ad07ae3dbc2f786991c0600f46a44f6f8166356c01e8ee69dff0acc1608e091c32041425f91e8907f383c1e9883e97fb2ff4775c26d1c152ff67b78e051c2e088c07d806b212e383c22e84bf17fa38441e98eff1c0e26041678e0d1a7e486c70a8dfd09660c3c7754eff9c0a385c5fe8e110bf2425c707845d1dfe35fa5fec46917f93dc66e48f3497fb38147b78bfd1c0e03ec88c8e031c1609d4abd4f6fa12e385c7028e191c1e3dc422e8dc91edd3dc670b86a51cf93dbe70195792a053db62278461089a0f6c7074bfd899203ec035809513020b3c70680e324360af40e98dfd1bfe0c3c5fe8775221248a47714f3f844617e42fa8e11247a386279cc34d02f9093e0e68065061e27bc8a9916722e6004412749ef801600344f74f35853a380a671c08d0442401a333c73523f5150670c84b5096e12c47088e151c2654a42238cd51e26163c2cf873519ce199c6718cc11a3a150467a4f2d9e0a07fa794c1052af53c1e1e091869e0b057c0ab8dfc9e03118c0778743237e05ac77ec1031c01263e22780e5020603fc700898f1ac53be68398e0a9dcf382c1328e029dcb18e414d4d7581fe35d470884bb1dce3b9477bc5f51c2d3b9e0358799217605340a4830f206e382c706809304e607748258e0301c6381c163957a9dcb3e3c771cdc91c053b4e009801502921dcc9094d759da60afc2fe84b51db2468c626843d1c26383c1e884a100a235d276cc7f50fee42ec88481491dab00449094ed3889e11a42358e111c1e0f4c25a8c4d219a1fd4008922c9d9301ac07e80e29d430d240ca818c9d33023415c91529d2f0ac415b8e0923e2381a747d1bb1ff13a262fc8e169d0b007485f4e818566383273ece091cef09d47054e75859e1314324848d00660a52728c3251c1520fe2f98e0f2af2114c7f8883f0c65393e2f9863b23550f9e26183e69c830c847054df1811a37c2710ce071fd637fa70ec5fd096a453c8b98437002a0fc26f5ce0f1bb3128473b4dd780d603fc6e9d2631ba3088c70b4dcf8ae2335231ac36f0d4a17d411182b11f7619b425a84b70e16384470a807103ca18d400382211c0e0b3469f94cf1c02358c6e78079049a1d2c18487b922ea0eaa31ac6a50bea0ac46a092130f3a210487886349b9f44ac3a1898f82d646fa3f9c6a50bea0ac43f9808d011600347038dff24260d84166879d052e1f6431c866e8fe70ac4814928f0442380c4c78e0688ef17d423b87f29b97130403886a50bea0ac48258e071afe1e74895829d0fb21d0c701866f0c724d142508e0f1106) (q (ReplayFast.packedGroup 6 0x17f42af81eb1ac603bc0768e091c0211642168c9b09a610ca0f5cdff0972384c25e8e150abe12ec70c8bfd037618545fe8e011c0a12ec70885fd15fa07ac53d4311861638341888e0b064635b2188c4b9023237fc04580bf09560adc70280670eba44cc3b087ff062238648a9914f020e00bc709843105360d246818e15098e38442fe83d71b5210da218ce130956022c05f80670ec21ffc31c84310abe12f470a4431895611f41eb84bb1c210c462558107005e132426584c51c223854709855f1a060f5c6da430b856e381403381191bfe022c05f8107005e07247948f870f6e44cc18584ab0992132c26287611c22385470987ff0abe340c1eb834d1f2a11f2185c7b722663ca47c381191bfe0adc702811d023600bc18585ef0e62384421883111c0d10c60e480bf020e00c4110834d1be235fc0be84ad0f2a15747099155092618e41454311852a191c986430b8052008c2fb80e30f6e44cc7948f87023237fc0e482b71c0a047408d8107006200bc76585330616384c7d582952162381c2ae8f38861700c479485331f0e04646ff81c9056e381408d811d0052008c2fb80e31d961edc3ea9133020e00bc6a08431052a1a84703870b0e2e0d346b086d102fa0c4418591ce8863019c31c85310da2191c21845339e523e1c08c8dff011602fc0e482b71c0a019c018811b023a00a401185f701c63b2c3b087ff0f6e44cc083802f1c2a3edc709855f1a060d3470382950c8e18e4368847d07ae14cc7084fb79bfe3eac7d7c57509253eae03386390c9210c62188e069d973b2c70a84b3095e38447098eff9dfe3662765c52f1c223b2c2568e129d973ebc2718e2f0a621b424c7c52f1c211ede018811b023a3ca43a481191bfe072404580bf056e38140338f870eba00a401185f70956038c7d58e150f6e1e6401781032416380470483b105be1a8c4c78e11095a384c7d785ef1afe3b2c7034faf8d361a7c32287170da13eae2598e11131f1cc44c78f3a9f0f008c01485f701ca4612794c1191bfe0adc7028023005217dc70c8f2901ca038c25d84bd0972384470a8e130abe3e1a7cac639052a381a7c3d1a31f2a21a2794ce19023237fc0e482b71c0a019c04580bf1e523b943ae91531046453c7c38e110bfa3e3ea7e843c9f0f04646ff8031004600a42fb852f1c2a21a42ae855f1c2613f426690a09e531bd42f78e19023237fc0e482b71c0a047408d80bf005e1b442e482951c0e37c4772c11b023212dc25a8e15218a384215bce51056d3a062f98e16856f047408d802f04c20adc7088e4f8c0e183c36842b7823a046c01782610ef238642f781191bfe0adc7758d63096a041c01784b9097a384c70a8e1707ae157c22d84371c9e1fc470391290ffa340c6dac47d06923b9215bc023005217dc07182b701fe358a15bc029004617dc07180e5023a046c0178261023237fc05f87791c3212d42f7808b1c2e116c6da9150817f00bc15682b71e5238647c78261017e37f408d811d0ef102fe01482ad004617dc7408f291c3200bc15b8f8f04c21a2c07180bf020e3e1c07f8d630292057c77e4f8780520ab401185f71d023ca470c802f056e3e3c130868b01c6385c7c38e11016642ec3a4810301fe38046b1815f08b646fa7c7c2b71f0638241598faa9f0f3a0415b8f871c263e3c7948e189f1f00bc82a86451a093ca679482b69f0f0adc7c38fab06023a0416082b91c32381c32394569f13008c01480ff24193e1e2378e81056e0ab4017826120aa219a740c2b71d023864794c2b51f013a0625f82b7055a008c014802f0bee038c740829b1c0e3ca47734e8180520ab401185f701c60adc018801d005e4e8c287877904c21a6c35082eb07323a0470447798c0a52821acc4f706c90ade70282bd056e383470383591c0a0af470682b71c0e00bc3bc4e97857e38642fb84bf1d2d3e1638c86470da13df638f86c50c993bfe2628645233939de0e88d6d064638323e9c2ff26ba4e021c1c70b1c02070418480e5018e38242fb815f1c160c847068eff07620e0c3e9916f04ca3e126ebc2c9230935d6076816b00ed10b632b842d0c29053607f84bd029a38445fe8e0100d617dc70b822308ae038c73b8e0901e235d46eb82d3059e38347028e0703860ec42fc8d7f0f3245cc3c787b503fe542c2d686a309e935d6704806b01fe17dc6ba94cd1e2b099ca8a4d759c2e384470c85f30c2a295a0a6c14d0042259e07f8084829b131c03585f728ce05347028e17044603fca7847a1861e3c54781414d97fa3804263852f1bfa0704a3385ef00d617dc07f87a11c32375c70b8e0d04460c3c071814d059e1dd47038841a21227723d0cbfd1c0237f40e08d748bef1e8470485f71cee358a3d0ce170bee358c5fe8e011efa38140de82b101e21e84227846908d6384470785f907a6540494f8f888f43032c3d0939b1efa381470b85f71ac6037484b8085223255e42f6801f0042380c420829d1c0e0a5425486490c963864a1c86a51a4921062f785f91f0d1e862fb8d6317fa38040788f7d1c0a0ac470b8067037a032c3518dc91c061e8410e9097010a55e42f6802112ce295442087b50f6245cc41692131f1217bc7c3d0991c21210670080f11efa3814158887905be38340f681dd03762bb23d0c6a30bee358c84b8e172af23df47028e03043a0b6413c85f71ac6) (ReplayFast.packedGroup 6 0x10ca23ec249028a381412c8023005217dc072920c88670eb4385871f0ce6131c3ec80e301ca1d82216c11f0242393a0a2c47d1ac609242f7814b0612019c6fe830f0866383470580b10382071c0a28e011bfe0f0c7f58e071afe44ac3a1842c886700a40338dfd02960c3c70680bf049217bc21885330bee10cc42a8e088867019c6fe814b1c160c3c706847d1ac609242f780bf020e3e6421983c31c02057c9169472886709242bd86030c1202fc21885ef00ce37f40a5830f1c1a14cc1848031003a008c014802f0bee10ca2bdcf990862019c6fe814b061e383470c87f31c2d14ce16382cd1c12381c7cc8df088fb052c0338dfd0a6617dc124843100ce37f45fe8e0103823e242f782c704b20b347048e051c0e3e6467144318862358c0a580671bfa11f4299ce0d061e14c67758e0488fb10c46b184ab0492008c01485f701fe038c82582d50a8110c603390a9086110ce97383a2886310c405a842c886303040338dfd020e408215bc0671bfa008c01485f7086109260338dfd020e00c425d844d08d2358c85482b7018202d40a4911304910ade01884bb089a11a46b184651c1e00fc03390a9089e37f408382b71c2a073c81542b78976052c0338dfd004600a42fb82b71c1210c693581051c1a47a41878e04856f00c425d844d08d2358c70b80671bfa008c01485f71f320adc0e081cd1c02383408192631b96386215bc0310976113422780671bfa02fc08382b70292406485d800329710ade03390a882e702fc3318e07011a47520a5c4bb003a0adc0a589671ac5052e0b98e091f32019c854814b21761d24216d2a11c2d0ade033844f056e42ec3a484691ac605cc70490a91f3246fa124c4652152385c8db8e0e800f52ec0038248856f019c6fe82b7038238045fe8d630297019c6fe81072152052a15bc0671bfa041c0a7417380ce37f40838031056e0b2416282c7058638647028e0d1c0e10b470b85f513ba442423487751ac642a40b9442d889a17bc4e8830b8ee6277215bc0290bee21520f5cf831c090476187824880cf02fc08380310232046c08e8dff011607ac15b830b1c320b2416a82cf05a638247068e071c0a3e641a68067085a38442978e151dfe384c68184af224910b60f5830b1c320b4c70282cf1c0e088405f842d1d12484a216c1eb061638641698e0500ce04646ff82d51c1a0b3c703834d04420b247048f99056e038404580bf020e00c43ca917322aa44a48a9828b02fa12b431c842c861707ac1858e0905860b147038e0508621e5421985ef1afd10ce218879503d60c2c70482c51c0a0b0c703822119be07ac1858e09058a381408c8dff058e38341618e07069a046c1b28657218a367c70a8e170e1a17d46254431823237fc0f5830b1c120b1c70682c31c0e0d341628e0504420adc07080bf020e00c48aa9129051605f431c863b085b15742498e12861711f4708830b1c0a10b46b18063023237fc0f582d11c1a0b2c7038f99056e0384066808b017e041c01885f704b23b94226875f22a61e4c22787b922de06548df843102d60ebc219447d861638142168d6300c604646ff81eb05a238341658e071f320adc066808b017e041c2fb84b50ebe1e4c3dc819508620ebc1d88433841e3802218cf991e7e385a216c1eb061638141658f1486173e6415b81191bfe022c1858e15096e10b46b18ef71f324a3c771442d856e0c441f8c4631c2d0c467e18e1686173b940338f99056e07ac08c8dff011602fc3af87b922120c2c70683111ac62ff470088790d4a385a188c2b700ce04646ff808b017e454c2978e1108b23872185c2cd1c0e08841f8898e856f07ac06681191bfe02fc01180290162072c0df81c91c2a3804706926317fa0b4470c8d631c0a14bc70884591c6d07ae01480230bee07ac0718efd0622386477281191bfe06fc218842d1c260c4470c8029004617dc0f580e301ca0adc7028067011602fc0838031005e1d743af9133104a0c2c6f886751c0e18e472b44318622386415b8ef71c090c2e08c8dff037e0adc70283111c321c2c77b82b71c0a019c08c8dff011602fc01480230bee07ac07180e50eba44cc2188e11085a384c1858e0d023a046c0838031111637c41848e07075a0d240be855d0926192c6cc44318622386401480230bee07ac07180e5056e381408c8dff011602fc2fe84b5020638040df8d931f1d10b61888e190052008c2fb81eb01c6039415b8e05023237fc05f84b1085a38442fe8430885b10cc38583111c3212c401480230bee07ac07180e5056e381403381191bfe022c08d80bf218a38540e5842c88670c4470c84b10052008c2fb81eb01c603941858e0d056e381403381191bfe022c08d80bf020e10cc7088153218a0eb470a83490396449468144338622386415b8e050bfa10ca188c5f706163834188815323b910ce01480230bee07ac07180e5056e381408c8dff017e12b4218c431037e3bf2218cda92a010c4601480230bee07ac07180e50616383415b8e0500ce04646ff808b023a046c05f80310e161c6438e86d11c2a072c1888e13095e10b62af875d10461632188c6451f5d07ae0f583111c0e12ac067830b1c1a0adc70281191bfe02fc01484bb02ea12f47088e191c2a17f40e58df083d70c2c70682b71c0a04646ff811d1f0e386425d84bd0972384470a857b1c26))) (q (ReplayFast.packedGroup 6 0x3834703833d1b6d05361848156829717dc70b822300e212dc70c80bf1c1212bc70980b508ca383c01f844f00f21d243c78743018224bc2668e01268a05ac2d786390c9207fc70383af07624a1c706405f87c601c405f8465097609ec02f82d30c1a00d407184cd046608c4274914d26721a7a05fc1051bad019e7008d6302be02d406080c3017e01bc0338e051c12382c0a58e0d1e0e0c2488a414b816a03040378145a556381205fcdd10bee052c164920a80cf019c0af80b50182003c2fb806f00e238147088851246e12b403083091c1a384c8df91870e3a1d241d780bf075a1e3c81b8dff06923cb42d68144829738046b18e0900ce057c05a80c1095617dc071814b1c0a053470683b103060c241c1814f0b5a37bc8fc81ff0d3e00143c6860d22de384422c8d74829f0c2470083b11ac6019c06084ab0bee16ac0a786f90aba142c81b8dff236643cc3b7877522521f5c0be8a7d0692381c14d8647132a0c7470541839ac6019c6ad8e16829f12ac2fb85ab1d26384c2568e110c1a14b413081830d3d05367008d630296381425585f700ce038c38e814d1e9e053c7498e13095a3844306852d04c24a6c0c1cf6b09d205ce87791fa829f17dc38e8067206e37fc0a283491c820eb20a6c143095617dca098def0c6e18343058e11095a384c8a6853a8297019c2fb8851246e0c246d28e0c828b03047a7855d1be6214a05fc36b1acd019e16982d51c0a48dc706400f8bee00a4011803100ce37f40a28e11049237fc08f8121001e12ac25a84b3095a386470a8e130ae2124c24586450da21c5c84d8e931c02504c26c82d305920b540b08e051c1238340a692371ac5003e1248dff00ce37f405f8107004600a42fb800f1c2a053c0a58e190862132c0718103243e03fc7008e091ac6057c457414b828a38440b98e050bfa003c70a814f0296019c6fe80bf004600a421681c11a7e38020a7c1731c0a051470880671bfa02fc0c1814f04d238642fe824f1c1a0b347038d7f0f3a1fe48d18c4d1c264254707414f81c205cc702800f1c2a051470880671bfa041c0588f991c120adc16482c3029e386470387750bfa2102134c1731c0a019c6fe80bf020e0b541678e0d1c0e07341879200830705cc702800f1c2a09246ff80671bfa02fc08385711c26023c0c182691c320b5470681cd23c509a60c182491bfe003c70a85711c2615740b98e05028a38440338dfd017e17f412791ab1c1a18ec1668e06830703840078e1500ce37f408380b11f32382415b82c90586053c70c8e070ede1ff4134417382e60b2c703808d017e0b147048f9900ce37f403282d11c1a07348a99141020e060c700901910a654341368d6284d309246ff81451c2215742b888711c25060e5fe8d6302e60b147048f9900ce37f41688e0d039a0b2c703808d017e041c854901882e7003c70a814b00ce37f401180290bee34fc25e8e0101c6070407f8d6302be003c70a82491bfe051470880671bfa02fc08390190eb6023c22a8e131c1e15c484a414b804600a42fb80e515ad003e0c18e05001e3e647c0400f849237fc2be8173001e0c2401781831c0a0b441308121023e1de40a58e07011a17bc0338dfd039e05147088065017e041c01190190ec21fe421d886304ea384ca8691431c01052e4d28dae801f060c702817305a2019c6fe81cf028a38441248dff0242047c05f8107005e53143bb87f90296459c046808f001e381c709843d06c217bc95d82610c960cc4368414b828a38447c3814a82e7060c70281451c22008c01485f702e609a40728f991c12375c162814b9c323a040a542699c1a09a40a28e11020e019c6fe8173298a1ddc3fc9141030638140e782491bfe047c03280bf005e459c74c800f1c0e10f416585ef1ebe0982134c173028a384408380671bfa53143bb87f9030638140e780bf04d209d470484351f32003c8b34173830638140338dfd039e051470880bf06123e0c7048e0b1f3209b413282751ac6380c01e80790e9a05cc8ea87f90bde3cca13ac26d1c2e116c6b14183830638042998e09028a38441e28e190bfa019c6fe80bf1c160c2c07682748617073c21641838a6638240a28e11078a38642fe830b00ce37f42fb818308fa052c184830f1df23832185c0671bfa041c16182c71c0e3834187830b2989060e1e28e190a6638241248dff00ce37f40838349030616341638e0d061e310492394c48b1b14cc7048101028a38441e28e190bfa019c6fe85f708fa052c1878e0d1c160f0410743c58a6638240338dfd039e09246ff80bf020e17dc1648f870862459c2c68309061e380470683c502020e8c0c1820e886309246ff8031005e02340478e070862384a2c6c5331c120b247c380671bfa073c05f81072032057ca86827584ea358a2bdc5fd085914ce7cc847d80ce37f40e781451c2202fc219ce89085910c626286490536062c249442d9b2653fc21e424980ce05b448c814529b5052e0a28e1100ce37f40838023005217dc07280e3097a12e470a8a451c2505160338dfd00ca02fc0a582490bde10c40a28e050c1a386470b842d1bfe022c0e3847d0ebe1ee441284331c1a3e0c70486a51e7e0dd4339443380ce37f4032843104920514702842d1bfe071c05f808b1c2e183470c82590c1e181c2f7814b061200c400e8023005200bc2fb8c7525ce) (q (ReplayFast.packedGroup 6 0x9c13490a91c1a412c70382490552386484e8e0f007e01d43a18e17225617d46bf42a98bee00247088071049212ac0f582251c0a0ac47cc828b1ac6009c1348e0d20961502124c2491c2a07ac1128e0505623e641458d63004e09a470680091c2201c46e9424983d6089470282b11f320a2c6b1802704d238340048e1100e217dc25b84af1c32384c16a9144804f002470880710516358c0f582251c0a003c2fb8157061214ac2978e15096e12bc70c8e131c2e37441f1914508c60b3c70387a722561d0ca5d8883006e383c8f291052139002601380c10011009e1458d6303d63e641128e0505623a2415b8e168013009c0368249095a0024709424983d6089470282b11f3210ca004c28b1ac617dc8a2845903d6089470282b10516358c7cc8e371c32385c16785f91c0e35fc3ce912b0ff21d0c21c80092975009e0f582251c0a0ac41458d631f3237f470580270bde092470c8e170446116c15b84b31c2a019c2d982a91c1a498c1e192a685530c3c7818799225642ec3a189d1000a52ea124c1eb044a38141588f990491009e0f582251c0a0ac47cc80271c32092625a857a804f37f40f582251c0a0ac41458d631f3217dc70b85f908b624047bf8887110a384c70a8067004e381c6bf912b0e8642a48df40279e9a3534324802712d6136c9ea4225844a0b2c70381eb1b663cd2112c06f0bee45147098249044a3842124c06f0bee12ec124422580de17dc1128e15097a09266e880e2844b01bc70b81eb0516358c2fb822301c612fc70c85f3056a221c7058e77039e37f20f5c1eb1c11088625084f083d707ac70b42179e0a38020f5c1eb042e088c2fb85f50bf2386470882c92475085e1458d63042e01b4037807104923814708845b1c1609bc701821d007a01e43a187ef2256484c061843a842f0aa470c82230516358c2fb830b0622381430a822123da038c7038225058e35fc706879922561f544118743042e0a2c2318d6286230c2c111828b1ac6003c2fb91e90896384412d82631c060c440ab824886170c2c0f543118516358c22d803d09560c62185c2a91c32088c1458d630bee0afc11091ed01c6381c11282c71afe38343cc912b0faa208c3a1830b1c2212d415b430b8516358c7b6828b1ac6085e8df82172151088615f82230516358c2fb80e10956088415b88551c210ade22d872a84430a2c6b1800f0bee092411087f7221240940ab42a9844617dc05f428b9cfa372470b82a91c32088c03580ff0bee0a2c25d80e31c0614c470b86a5055a2ff470085f5043a484c8b9829d0f6a381c43c82cd1c190aa670b822300d603fc2fb82a884eb09d40c6428b81fe385c111806b0bee0a2c70c82a9897e038c1678f711c0d0a2e7088e170d4a372484b883e84eb0d241bf4231807a039403c414d84620cb4130400785623e6400785f722de45cc8df8007029a42a2134cdfd039a36da126c5c30bd509268548dfd04463e6470485f700e6089442a8e1108b602d405880b304923854905806f1c0a17e47698ed9086d09268548dfd04463e6470485f700e6089442a8e1108b602d41248221087601bc2fc8e048493116c3fa87f921761d34199800500f508966b18f991c120b2416282c31c32381470385f51afe1e743fc82251c22116c8d042259ac63e6470482c51c0a0b2470c85f50586381c6bf879910461f541638e0d044a085e00785f702ae14bc1848e150e1a3104434887f0692157410b42259bfa42a47cc8e09058a38141638e0d059238642fa80b10f4108862fb80e504463e647048dd71c3221540718e110972053c1eb8e12842f21ac6ff414f88b63fc202fce17044611947078d6300c601c400785f71c0a3a5c02f8e13029e386405f8e0911061d0c89582171c1a08847008f4d1c0e1e9c184830f24de37f2110cf9900c6070c0c18dbb1b6d085e2fb8e17044601c405f8e091f3212ec16a892f01c6380427481831c2a111c31b4183838a46520a7c05f1c2601c47028e971ac611947078e170446113c25d85f70962053c071885501ca040c13f83111c02070c0e081bf1c1a37f47368dfe829f385c70285f509620f546b1803f0bee03346e58e0d029e381c1618e0904fe3e6444183110e8607348958dfd049a0c246b6414f8bee08846bf863b0f2a44ac8aa87fd0e860a2c43b807b06920d342ae90a9032637fa02fc0711c0a3a5c6b184651c1e00fc70b844f0bee11bc02f8e190bea053c06681831c120b0c16382e11c0e38346bf87992256208c3a18d7500f2380405880b50f02085c70a85ad0e1a162a0c1ce171c0a17d46b182d91f32220c352827b0e861d2c11d912b0ff61ee46bf9213049a3cfc7038225059a0aa470687a906ea210c321866c829f1194707803f1c2e088c22784bb00e217dc0718855099a03940818e09268a01e470086a50c721d0c3a587fb0f7218d443c8e0c80bf0f8c0388e971c2e088c2328e0f1ac612ec00785f7017e017c70488830e861e7c895814f01c61334274848b268a38bc31c86491c0e08846bf87a7051617bc18483490d3e142c378933921660c1a0a7cd631c2e119470785f7044601c405f8e0911061d0c895916f1f320b541678e0d1c0e02343d3830f1bfa14bc70a91931ac602d42328e0f007e113c03c8743225603040618e170446003c2fb84b7095e3864709805f1b6638140a582d5059e) (ReplayFast.packedGroup 6 0xaa48b143198b965042154c2a905950c468199009069a3d6a165c6db15061b6c36e8d070dbe301c12d89b513661b642a9854b194633742238503205e49dc0a98ecc85530b2c33f82a90dfa0c2a187c54b14a10c2e32b82d78da64952165c6dd0dbe26a46028cf90b6216fc66d82d5056e151c64d42b78b7e0e842ca89d8855324cc67d428b8b52512213acb8b02522afa134cb8102522ad2127c4b90946123a124d35914e1003e0078e5b1c8a0a74729423193aa3d82112c2fd2921085e10b8e7902d2363a10bc16302ba35f20ffca6114c6150c53440d786d6035a0f5c61d0b721e6a0e6cee905ae19320afcbb30c462eea01cc0391845052e281931a828f103c29241458d8a3afa08ec65729810406086929081870a247ea4079890a194a033d1d90951017e36b9240806f1b343628336804f0b5489f4015943626f41ba837d145d003e007900305423ef2007c2a3053e3eca004c1dd291d001e65991111e363312002c6970d3e13143294003802a38147c180270612005470280071bfa0a2c6b1800f1c02057c00180c30012039470482b5055e001470c8e071c22385c3318d490bde182c70987a5205a37aa013c0151c0a001c6fe828b1ac6003c700815f0006002407280671c120abc15980051c0e38347088e17045e116c8df8fcf0e8647fc6ff4015800600240648e96800b000c1598e0d055e381c15a8e19056238147208756800700240818003051600547098e01004e38440038dfd1ac601e470280050e8644dc895805f1f4a17bc76a8852802b001c6fe828b096212bc00a40059c0201e470280071bfa0a2c6b1815f001200dc00180271c22039403a814b000a383c84e85ef0e5e51ca03ccee7000e37f41458d6302be019c704800901ca46f4a89874b0f721d0c3fd80671c1200dc00180271c22002407286630eae17bc70c8e170d4a3cfc43c83af1c1a50cc27b870b0c7219b2033c105001100de0018309006e381406080071bfa0024072828b1ac642a488a4037861203040038dfd001203941458d631b66380c0818e0102be407c8de4027800e37f4004828b096a12cc08180159c32019c70a4003802a051c001400f82060022001c0270006381408080791c12001c6fe800901ca0a2c6b18063226a00dc002803f007a44f47078e030612003a080c08d0116381c6ff822f1f9d000e003828b1ac642a401380071bfa0024072828b1ac6018c6a0811d075e000c3a18749028a1e3c70081c11ad620b40458e8a80070024072828b1ac601d40a38003020105161e18e0a823b009c0038dfd001204740a28100828f00240038dfd028b070477e4101820238240038dfd051630a46b1411d800e37f400480e50516358c046808b016e381c6ff86192229040601380071bfa0024072828b1ac6040470081c1222a382c18483c100f202340458e2080f3001c6fe8009020238040e080e50516358c0319052804f001c6fe800901ca0a2c6b18e0d039a009c70481011c02057c0a28f81004f0024072828b1ac6018c0038dfd1c1a073403c915322e645040138e05061e047400889d0804f009c0038dfd1c1a07341458d6300c600240728079105a1d0c0a58e0f028e00dc01e8e03001f089c00480cd0192031c1458d63001e09842f7803528ba0f6c7098e11110e385a0a3c027000e37f470681cd0516358c031800901ca01e400785f7028e44d20a5c28b1ac600fc0a54079804e38340038dfd0006003403c8e0302961d0c895811d1b6638120a5c00901ca0a2c6b1800f0bee01d40a3c103042d01e60048efd0516358c00580071bfa0024072815f23a1009e70680091ede009c0458dff00160c240038dfd039a00241458d63001e17dc0818e0102be0ec40a391990eea06543eb8274804f0c240038dfd039a0024072828b1ac6018c41691530f1245040038dfd039a0024072828b1ac6018c00785f7020604147008e090ab60ec43e88dff1d4235aa00ac28b1ac642a4003c009020a00241458d631c12001c7808e16800f0a2c6b183f10516358c70480271c0a001c3c68219002a38442978e151c12009c70282b10516358c00480e5019a018c0818e0102d607142d7818303fe384c70583af0762383419194330e16162c2c484b70296157470c8fa50d12335200ace09004e381415880790e861fbc8958da91d12484c00a843880f3003c2fb81570516358c70480271c0a002407280c9018e003c37c81eb1c2a14a422c823100f2380c01f82a921663a3c70741eb8562002425981eb038a3bf20f5c00901ca10ca013c00f0bee39440ab4009804e0024708807103d6089470282b10516358c7cc80630bee12ec1248e170446038c1678e07011a093c8a98df122de17bc441909d1c1d093e12480091c2201c425d85f71c2e088c07182d5049d092670b82491c26023c70c80091c2212ec01381eb044a3814158828b1ac63e6403185f70d4a17d46e58e0d049e3e8c6c0888b06ea1ec479f424f9c1a07340e88dc48493386401380091c2207ac1128e0505620a2c6b18f99049238341278fa5089e385c13484770a5e074470a424f8bde08940048e1103d638641248e0d004e3814158828b1ac63e641278dfd0a5e38540e88e1708c611da154c00f0bee055c18f8e0a8493002470884bb004e17dc6e58e16804f0024708807103d6089470282b10516358c7cc85f70956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3586a23851b10c5356e37889dd0a7535362e382270bcd352e34383269a930e84922460f8c1e40c41934d4187320f0269bcf9b1ec6065c75b435b86b634ac9958d369a77024c9694d398982453269ac29d1c7d34ce38f83ac8adb15b42619452947b4f9451e4d318a2e1502201c517008e100a289c6d10a23144c28880349a5f170c5d98774947730d42a98a3a9a5b058c93a4d279d56376a691d13b06c92b7e8539438958f02548234ac5958a2b1c56f4d1d830e3aca68cd04529aa3f92683c27514291e8601d80ed02ca01d23cfc7a10f3d224644892d49a071b543844cf99d6612349b590ea99c713147264aeb8c4216e45754cdf8de616443914cdd8a3a149466dc509026d1cbe39783b49967077c0c849dd8de20f6c4ee844c9947104488e4c758da62c5a626c9731871312e8f280350ba2268a620d2a90ee530a60b88b148a631bc42ca872323c2075c2984c238b2e2f1a603c1611aed30161b990e097fb0ed48c8918c95872b0c5c74bbf8276263c09b4bbd8cb649525ddd2af0b821034a23886297671a344334ae5a142514c29d4ad581a647945d94ac5958a2b1e56a8ac715c92ece37c912d1b152b1e1be8ac684d309a45054bab940204a459a4ba19d8e083c2da4b898de2165438f8b678e46009c8f04b53942e2b040948b8c821f043c7894b0b974e154450c4af99616150c57c4b3f8a1614e2594c6cd28712c56954918895fb4ccca184ad586e60dc456a4ad783e6519229bc50b0a6d2af6366830127b92a0e630866518c529f668c8d1d172a348a538cb9d157207cc5a745378a6e15ca15ec50b0b3e3c7c378857f0a710ae615e82b91fa1298ea5b92788a6f142c756857f0a6d2946331826105a65302522d09d255928be50d8b9c90a33d5c428410fa472163c0874a1b8aa2283a509c6c90d9e3f1a3b9c35306a2490c3b98d7e93bb169c8354853837e214a013c103004d18d60df8634895700fc255478183b21e02458c02f116122be457837888f312b423c479d820a1e72165c5ad05950c6637a83188b0b04142c241158e3a04524ecc5c922f508b6116951893a3039ca8f49bd8dea53b24dac15d29a526ce0cb94c893531bc4aa2498f8a0640ba0c9c1db0325246607c8d72920f04248e449058602516a3d9c4cb0f6522c600e945e915f430ca03488b87224fa2443c6f9288122162e293929107169455e487985fe4e020c0c18104fd21c63698b988ed311943b448699a5e4afc8d740f581ea37b2431c05921d9214e074957290a304dc09d805b1f81210602c803520ce091420694e2844312e4110483f83ba412a412c5712161208e16786491c951ffe2298e388fef04d40998efa8fe70f6c8984589934e16241bc47d18c3e32e20afca13215e2ef40af855117411e9e32b93948bd3167c79093451d6513fe2d184fe82bf057c9bb41eb84ae096c34d415f83d61e9c3e88bbb0da607ac2be870b27c2057c3148bab0bd22d4c86390dd25f22234aa193948bd307ac2be87d117764f849d4815f0c522eac2f48367167d17a6483915d06de0df459486f704b60d042f447bb89961a723d4c6f50e33111c98c46ed8cbe0e9a374c25b265107ae3748b530f521c6450987d117762efc3768bb30a961eec5c48bab2b0e07aa376ca130dda154c5b387d9888e1bd428185348ddb284c2a58b888dd31c645df87d117763dec3ec8bbd0e021bb43748b291766197ca0e47d9a6b62eea3ebcfc11bb23aca38cc905120e1c64aa98b528e331f4438c85b51d8e241448380270fae4dfc5de47d7920e241476385b5004e1c7c36c89a50fa21f5c0af92e0804f12fc01347d79cde16d238ccbbb25721c8c3928533177a1b6432b815f0e311f563af851c8fa3284c2728b67215e154c5de47bb8a96154c5c494f516cd1ee625f8e3a8f6f0e7c68447b1883225f23d4cfcb17791e9e2ca8bbe8f4b3b1c27847a18f4234cc3328d368f43196c32f8d308f3f34d469d86591a711e7625f88b08f371bd429d42ab814241f415547998d12219a3cac6d50dae322a3c9c11b060d1de62e18fc51e791dd6329864d059e1a7a0f5c65f03d5172e2e58d4b1c3d1d866ec816e8ebf4ed42da475d8a760444a1b47579fa20d347ed474b85a209821f0c5031e26147402d842500620f841ed85350a76078c0ab8e4913451cbe3dd83148e571b7ca554719a1561a9a38bd0dd22ba1f742d783b48ce701e436594f88cdb00dc309464b9916191e2a58a5484971bd41254645838207e231bc16720a118d60b292a48c331b3418082ff27b9174e9b585d321a22c52307d031248a3a6a304c6ef0b32181e349871e8bef28d4467815321fd172e04c8d4b1dc20a8c779458d81320a7c17c458985a247322bdc0cd2711156e55d8b87025228422a0c4b30b5e10d440785568a671bbc3914531a4b21c8a296c37106fa3152266c5d900f64a2420144b18972122a255c45f23ee45c46ba4493821640d223ec117263911de31f87c906a110de2f2911d0b8a4cc2219c113031d10c633c8326800f001c69384310c5a189c69244319a4e34b42ea8d272855106e019829305320b3c73243f1890a4af21e2c629074d0f0e1b0856e878319e439043b19ea22174850902c87070b8ca9a437fa5ba4cf475a88ad27750cf633e901c8663106c29142a985960aa436f8c030dba33e4a018c97063b154c50642cb8596) (ReplayFast.packedGroup 6 0xd2c3ca858b19261c243e68b17191a269c7a8837910ba15f4237836f0506423436083508b1715841fd834b0f2a15b423791488adb006433c94bf1d223df4326926b0d8a0f022b0c47106961e546458cb518a213ec2b08cb108ea4e74847857d134e32bc36e85bd2396409a2b0c67912d252fc16c8511287a2f92288c0190de63424935871e88e30d2c6188c37185a11c461984750a22441a238c6790f490d6e426857d05e6260c5ef434ba4da0d2c1ad8c851906320463b8c7d0d52195c2f0435b86960d6c6438c8f191611d4883865722c613b21adc34b0f2a11c42b0856d06b6327c65f8565198915be23a83fb0add15962dd847509f60fec57d939d24fa1bf48e5435b8f2a0d2c23885610ada0fec1ad8ca115b232721adc795069611c42b0856d07f615941ad8475229115961fd8afb1982218441a85648adf41849e8842a8adb32c464c84fb10f6423c8b488430afa0a240124561986630c46168c35186e11d41fd86290856144632b87a488e3001c1e683fb08e2327c65f8cc508ea10aca11930288e30fec6b68cb915b232f21e6c64719690d2e93686e70696064c0b683cd18f2321463b8c7d18fe19d49be805f17ba15f451a43cd800e14441a58007032605b4210870b079a0fec78c856108e1159641586b7295511c61fd8c9f197611c493f456183260fec0b685610d8e15bc09094710e4511c641b880d105e205427d8dc10aca146423881cf136a1ddc413858b0b5a13b22b0cd6d1936017c2be8560869749b41a585fb0d121e6436586c728a642842b680e101be4c1c393825b1a651e968b18c3c8dcf51dc85087988bf7001c2fd86e68ceb00644ac86c70a86178463d859516cd17ee00385fb0a21195636394530ada4b1a2fdc0070f2a225c1fd85fb2a9a32ea2fdcd6d197a12262a58a56869749b41a5846f0f2a122463c8c8518ee13ec2a1908d0bc231ec2be868f0f4917862a1916318f512261a590a128ee0d2c003851108de1e5444b83fb22910d2e936834b0bf6001c37385fb084212242f045fb8b921a2432a44898f2a001c44b85110c721c2c27d83fb201e12247b1905b08e2226c1a6834f20921c7432a905f0b6e173c15d910b28ce41642fd86752a41226e61b85430b2a30ba44bc01912d2322c65a854317123292373cc85295a31fa1e6c007196a52b4657434b879a0d2c37390d9235a1a44149434b879a0d2c6428c770a8616fc63d434b879a1e642f0879908421e5400388970a2213ec1fd90491ec6226c1a54675955a19d21a5cc35198a32ec1a586dd0b72442a44dcd6d16c9225e6458cb50a8616fc65245e19932321c64f8c9b282a35b2288cc93295a3232244d05d20b6157c7b143cd859a0a4c11b82351f090d1600c85c3090a194c14883450a22107488e4345890a170c329835f29f10a9e3f08e8284031bc4064411d9926506465a40db803214442448034819300642c88e3516ce02962c8871e80e3173ca74406f85060472036c6791eb101ae34489a480c30a0c15340258dde14cc38f836f0cae0d4435f863e8047102428e401980c200641a28705003322cc4888025114a254401288a5112e006401181370192029445588c70a86000c47b80a109b222a2012c019004604dc789802500c20064011813700da01ac4638217079a1782012c06f00d609fc48882011136032453188f700e201ac236806f04f6036c01284f3128215444554025804a1044a79489b89ca22e40308dfb0afa2514451889a917301c4035846d00de09ec012841329e508061008f1325660182459c36b00c108064a6932483f7080405881fa9147152c4cb899f25b652a44c945e19b2e301c4ce424b8aba122a06cc55d02f10186459807100de01b403080d90dde37a206cc06f00e2185406d80d90495018645988a300c201c4035896b139e11b446188b90bc2264c2a590af13a517864eb83ed00c225ac20989bf0bc249ec4e945e180de01ac36d85e10c5208ec8908140918722e493689d30a964a344c948b3914622cc45180611186139499288a512d6152c75d895c918723dc451807100da529c45c855113a522ce030873512d613944b848a3a15e2594459806111460364064806d00d625d446189c303ea23dc27282ef1b8636324e1c9c900d6228c03789c304f60b6466149c380d601c4030897508da0094a79499d80da01ac6cb8d8702ba35e24b2c8b31146036c064807100d6259423684130822270c27989e3215e267436b90a30b2a27a432f91f293c742bc4f149c392ca01c4035846d082622cc27294b112e352dc3804965916642bc99248bfa0ae3fbc2fc904e91671b744518c75116622fc31186ff10e61cf483748b398ea01c4035896508da250427288f70aa222cc20988aa92cb31d4452854b0df601844b2895d12e2008c00c8f130b623cf409b49718aa223da45fc06100e201ac45f8971138611b4209854b132d35de32c815e9ae702c403b4955a04627424a8cdf91d7653d41f694b311712536452854b12b925062a184e511ed20ee2dc883a9147228c4aa90a3215e25443788595128223da4a4c4132239250693c8940928b165485148a3914601c403690a3255a15f44a290af12a1251694192db129125062a18944914725348578951128223dc2a888a2928313944a04d6d8daa4bca6b5d1b11961359e3268653059e20426b1d39925cd)) (q (ReplayFast.packedGroup 6 0x4374179837d0dbe1b4c3de886d062e0c549a58c408ebf1b4c3af8b14833f2ba42a589f08003067c00081a2946343840f38ad48ebf05b491c8a5c8e7f0dac4c68b1b1662005c296873f12e62d1417985031e2637e43af857d1e622b9c0b08a0492e7005c5b6473f9462005c2968b1b0e7e25cc5b14ad5a80a16d24b9cb5d05e61b4c2a592d10c3e25cc52b4a319856152c518473f802e30e465b8c9518aa1b4c9be87090e7e1f341f94ac797c6154450f4abd90f60df483a916921d215f41a9816d1e212ab63698c2886b7005c5f68be506b64f82531cc950a96297a52ed3371931296eaa0953c92e71b8c86e915f0f7a22342be8315062e1c4412381430d1b195c56f468b8d161a34071452d92e62f4c4b9852d184125ce626837112e62fb2529d1ad0531293617e81e303be0d6419f4a3f8daa4942038c67900e20f0251ecc2f0aa228c24f4c6f11cbd278e144931e8697146438f4071869601c24ebce2d0e41274e1e6851e92e325c438f49cf82e241ea198c123066200d20bdc0cd02f527262d380e293870e3cabe889a937f166c4d2c69b0e49267e2cd87228c0f1bc42d3860690d751c4922886a802f49b400b499daa1e10924cbc39f25c9264e3148a5b0aa232aa00bcb6b002e26365b08551140924d609a87f71221230e65a932d19491e5684391010e4d03f613e80fd04f1183e13e893504f103f607e8084802f16c400b412984f23b2413e4017802e0d9c09445659352183a1a8c2e7118504a6936812919160d443ca8564930303dc0554129a4da04a48fd4019803235824bbc019158d25d600c8d3a8a270064289497180322d9a4b7c019147925ae00c8d6292d3006462548638032218a4b2c0191775258600c8ad492bf006455e47f780321fda013c019004d20fe00c883e90830064420495d8032481230cc0190c3111f600c847c92b3006477d49518032503a2fbc0190bed0cf600c833c8c1f0064307494d803245124a2c0191d1d250600c94d8817f006405f492f8032294a488c01919b123de00c8eb4918f006497348c38032481a45cc01915dd22ce00c8d90915b0064a8e48ab8032538a454c0191d99229600c953091470064aa4489b803240c244bc019125d213600c91429073006474d4835803244ba1bfc01906fd20be00c945c90570064a434827803233da40dc0192825204600c91e4901b00649d147e580323af23e8c01924391e9600c8f0a8ee70064456473780322602360c01923d91aa600c904a8ceb00648ab42098032082232ac0191bdd191e00c8d3e8bff00649314519803249aa071c01901c50ff600c9076806b006401a43cd803241c2094d26d02520ff4629412986a20f340948a5d09be1462094c35109be17fc0944519949a0feca1089bb14ad04a63ca88650f0a20342a5811d15e204a40f68519033e13e427d816d29ee32821a8d0af06a118f60948a048c030fec52645ff86d2005a2fdc23b27e117c62c894f7287e15da1f8c679090a0fc494a82370d8a178616683c08bbf19e4918871f0d8e1b1437985751fd652f22eec2dd2afd03160628576802f49b48fd8201002d162e00c86ef0c122bba2b0c59f1305005e936801723f5149e29388108a230a6c6e682cd0e4111c62e49178802f005c26f926d16ba11c4aa08afd19691406377838f13060d04ab7852f0dd111c65b5835108e2560c8fd44718e562c6a1a8cb5d079a2bf45b5835107fb152c51f435186a252ac499930286a31e541a8916323f50fce17983710dbe529418b854b0ee50d6e5f4862917d50d4632b885a869f096c4ec434b859a08dc32a8d82802f49b400b4071a57a01c4a5e4017802e2d6a187c6bb2361087628894be802f0d2c210879508e20d3c2b080170dde19fc4d383790f460dbc1a893e7043a327486b8be0843b0de41b7867f0f46087464790d717bd08764d3857d09f6087466084750ac6206c4249260843b0fec1bc83910726269c1878223052e403400c821c861f00641bc83910726269c377856f12de08762a18def1951005e00b8c87061e328200bc5610f2a01b42c58c8f1926323430f86dd002e1e8c5ef82f3064e0dbc8d84017991e16ec23a895b12be195c215942f07e60ff44238833107217742ff8601043a0d6c28080170ff210d4259856702e20dac574435b86b64fd22c5c4fb0b16330465e85bb0bbe178432b85f10f462fac17992d924c117862dd847527ea50bc2be884713062fac17986e51099177e2dd84fb07f626342b7882f0db21bcc39b82f317d5162e2c5861f0bbe32e22c5c4fb0b161bc42b7458b87f632e42dc86dd2216150c1798ca92b062f9a2b0c7951932322c0368cb10ac232bc33f83790f460dbc5f282f31ad5158623a84fb196a16f436e85610cae1e8c5f282f30fca212414486428ac311d49fa863d0afa211c4c1884d05e62f921a8c5c91ea24284308434f86961e541a78c99190e3284a0a8561193a2bec30f8c9b28420d422b0c67922c60d462a18c96869f11c41a587950ac20d441a7856592c2324c58b88af19190d3e3ca834f0b1615944bb88ae8b1733042a1942119510d3e3ca84fb0b1617846608cbd0b7611d47919107273a0d3c2f890888bc315943e8458b89f60fec2c584750b7641844c6842b0afa20bc41a86570e3e205442186d92782190c1a787e48b17553465c442b88ea10aa1a8c56108e2) (q (ReplayFast.packedGroup 6 0x137c2758f1715d2038c22488868bef04cc29141238c0601fca7a812300fe180c616822306fe00c400e933d09b6186437c81530a1e27f445885f727de079419c8d05148a17b24fec5c31a091c4e0f285aa82471bec301807f04460dfc0a9850f0df214ec29c857d0dfa048c30c86d321ba1f74446871306de0ce423285ec8e271c4c63389fd0769048e111837f0c320d0417484e917760f3c1b5813b042207540e989d5024530b6301896d00fd19ee33d8e4c84bf1bdc341825f0c25180e301807f267a1bec11191fb118a229c1e68aa3006930ae78b88630a7617941ed8ae895471be45514a8795c207b40f98a869843329c2a18c8c980f0f6c2f24ae98bca45642f34a1ba7aa061a4cfc2230bda179c20f88f6914700d447b840b881617923f2c2230bda102c3f248638b8a526a268c4e309a2038a301c07f12fa4abc02e85c10446180c4be92af00ba088c205881100ba1704111824112dd180e30188c50c97140c48846038dee108c78b89bd0632112430185348c231bcc1d0899e8517352427588a280ff01fc308828b09ca137c2818c231bf2263c37c83e1084a0f6c29a84df254653cc07e825710c512269398ab880ff0a2c30884e5091201fc313864a80ff01fc2448caf0a8e33a2244c62d00fe187c646862d00fe187c244492f8c5a4b3a308c28b0c2201fc50d8ae91a1e189c4974beb8cae386a574c6110a9a2ba210ec67904392f961c1822317bf35244d48b6789c6038a574c0170e2e0a2a50dc28b0c2218b4497c0170e2f1bcc6a48223070613a4497468196ce0f02308c611173a184450d443f887e2a142a18a6e8c2301fc30f8611153a154468d46118c3e01fc5cf87170c3e01fc30882490aa201fc340836913ed28d620288268d03140c0ca81f30d0215f42c08a3514f6054c96147178c3e01fc5cf861f00fe1c5c2a88a9c8e2f187c03f86d30c22154451b83730e2d184630f861100fe15445214a57994e154452b46818da64392308c36705161844340838b071a088c7ac84bf0f651a06308828b04460d0417486b1079e12fc08184e5040e038c169942c8c230a2c34086110df60d04174838d07162f7c28186f9044612fc07180ff145609fc574832f1e9e30925efc223177647ea340c61105160d0417483cf06d6040c10881d903aa4ca44ea8751009251222e9c5d31b4118467ac828a846f08dc328444b8d02112c3084bbb871a0e2c56a4b6787420e7c56a4afb879a244256ac4d51629264e1cf80e2872b0e541cb80e28fa340bc3e84863844619523d9c4eb01c51cc62228afa8c071834302879b02aa0cb44ca9180888b152c2a38a0480ff0a2c301825b00fe1854225822328721b2c6118b8880ff0a2c3019421088a096c4de86d30cae218c9cb828b04b626f422286032842218c32b86fd0da64bfc12d86f700fe54b45b387310a6901fe12d89bd0446204403f94e68c071114145825b0dee088c1f285030c0650e459486150f66112c297833f03ca257428e822d16f1180e222828b07ca1b4c32b867f13264e5c281825b137a1bdc11185390a6a180c3988911200201fa4c9cad50aa2264a5c4c95d0d6101fe18f807e90c7218c4c94a5f931e297a431c863131e137c52fc4251bf1218e2a58a5e8f67096c30a844b28721b2c4de86f7044614e45e3815312ba25643d98f53026a218ca84827a96f3425c13d4b678d9614aca4c4b1790c6148a3d9c05d277901fe341868104b6088c19a815501c6257403f88c8888b0a2c12d8223088e500c2228f8d0cfe1a0c58b8b150b2e16843d94b17a8061a0c4ec86cb04b61114223822328922c5627480e29607389c5a744458d02111430a4afbaa7e2d72576cb6d0c5a2ec256acd150c5a32b252fcc950c5a33ba4c9ca970c5a297a3ddc65721f111062828ae886770794071428b867650d437d833b05161eec57e428b867618b44c989d90d96096c2238f8d2806088c2208b0315aa1a54145895101c60204236810515f5296e4c184cb0f450cee19d8bac856f16fc1cf82b6926b11d49ba433b95da24d40ca862f0df2088c58a825b137a2c5c628834114b63c4c4c78811067604da58bcb150c5e295449a81ed26b525c62ca8970926b24d4576c623175124d63178b1515da295412d89350a9654f249ac9bd0446140c49a8f12962b28bc3ddc441088e16fc2ca93010a7a0cbca4c4441888e1be4111825b08822764a0193cf0b922c0c98080350f760204164846d15f7017413d4af1841a0d0417383ce95df33bc2a58a968cdb1bdc16382c90cd9097612e949895d3232c9324adf8fee3c4a1c3c38706822de256ccd130c46343a56ac4450d264c4a55ec36f08ed2ab61c680e294bb0b74a5149d984b64f1a3eac9d90ea2549a1adc50d12a105661ad872b15fa2d8a097c159025d1d7e2e488ea8e7f0da434640019e2637e409280008d1b050c5b542478cee3d620a1c6d3163625cc0a1824716622af45568b5e848f1cfc557419f8a061f54789414392e62c6c39f8b31033e4b2c179837d0dbe1b4c3af90dd0f7a21b44468317062a4d2c87487110286091c3468c8c8ebf0bcc1be86df0da6150c86e87bd10da223418b8315269643a43888143048e329c346c57d0d19067e0cf8b310ebe0bcc1be86df0da629745568c8721ba1ef4436888d062a4d2c8748711048e32342be8657220614da52ec6d30a96) (ReplayFast.packedGroup 6 0x2b6a4a5c6f50a06111c3ae8f1286e30dc44a58543188d26f638884470afa422a4d3cbd70a862f523b0c54314191cc611188af056e1d8449787310da6437444684e5056e26f45d38b4d134e465a4dec6d30aa2286451d8a02925f0adc0af8731125e139436987090f9a26f45d380c306ce2ce24dec92f0aa228642a886d30e121f34061836714011cc6272807f0e61269e2be87d8925f0de41c9892e8ec30adc36989bd15661d841bc89a706de079449784e526ca2d223b0c15f00fe2c7c15b86d3171e1c243e680c3166a0d9c27287609453150c4fcc54b141927de2a58a0e937b150c2a582b709ca28324c6c543164524be111839115a91f9626d82b68ec32e3c5a48a3b17051cc6591855113fd17a637a93c4856f1f9449787310bd22d6c15b8b650c3e2d8c0af86d3137a16c43b0948b126a2d7a497c73113191f9639882b716ca187c3f28b62917713e428f47318c4e18bc15b87310aa62a62398c5e90e621bec45d892f0b623cf2497c6270c5a0adc2a98a8e917717a43988223148a23143018c228e630adc39884df0c4e1b4c22e855313ee247453247318e62189c15b86d30fca11742a68b05123a332a3f2c14b0bd11cc6313862d056e2c342a6892f08ba137c5188ccc8bd317a42228b5c8bd30adc3138547170d14b61c18260856f1cc44fc87e5056e28a429685b1117514b603f86fb02b21b4c1118a6706de16fc5ec852c856f1b4c4fc87e5145221ec8b485e906d201fc51e8ac702be45dc15b4a6797d2431c5e94a2986d617a651489f90e6201fc37d87e502b21ec43698865100e057c5ad8aaf21be17a423a8b5e945328a445dca8913f21cc403f86fb0fca05642e08223048622ec5334a8993f201fc37d87e5255e0562514c73113f201fc37d87e502b21ec43698be715922f744328785100e028424d891d08de11d41f68be11ece14142bc812502da068a3f2c6fb04461f944578f3d13f21cc43d8897d083e0fb4462807f0da628a4533c5c10da621ec8b4815f16da030c37a850312d62cc2514cac9123a2f723f2c07f13f228a43f286fd1636005c3698b03110e2bb2523cf1326d6297a514c9f90fca28a44fc80170da62c0c5b08aed147721ec83a919706ea16bc8704a2980fe2c6a3f2c07f13f21bec3f249f9959a18bc3168731044627e42a98bd9152527e65338a89159a18bc316873100fe1bec1118553152627e451d8a47153e28a414486f50b62140c789898f1bf20dc41a383a50266103480291ad006927e656687310c5a18bc544855315261ec422e807f0da62b444de85b10ec22a9c53f8a3b185227e2533c36b159a18bc2a9845d0c5a1cc43698a670f622a4a533ca67123a27e2568cbf1123a2b425ecc5c10dea140c4c78df9081a25aa544cacd0c5e154c2a68a88977713ac0718b158b2e067a3d9c2230f652b36566873112fa23142e092af04461bd428180190a3d2b363988a4500fe137c224c6f50a063c4c52f84490eb92a8e5ec8acd21c63022522c54d0aa618b45424731888a2d7422287310c5e2e2a518c6d31239257e09d8002928b16fc270889a8e631cc4957897d00ba01fc1f284df0846432478b897d07b61bd4a1b488786ea28c23f2c36702850cae2a9854714dd0c964ac8612856f2d143178b54844b089419f414d8c8e0f3a091d4c11aa61a3c245407f824601fc36982b7110e0f7c192814d0826484419585e90bca057c1cc87e50b6e3c8c59e862305122d023f2c15f15d2188c5bb847517251c5e8e08e828a5314a419f42b7829a048c1118bbb064a0adc197c2490c4629d2190c281064209ea195c2230656054c1bf432b8de6088c2f6824112be0ce2192c14d0e2e048a191cd4913521a1c58a414d829a140c03f8c2f083e088c2068811134623dc5dd8aa2829b01fc5dd81230de6088c617814d0b7e16544ee92e3064609044cf89450a1a0cac7b04323a5c61f941918f171ec10c8e191832f0c1d05365dd814d14890c7e2878aa2829b30bc5dd81230de601fc1118d4913521a1c5f2933d12ba038c86480ff18560c944a2814d063e09fa192ca2b064a09ea617c07f0bca17b411185c5133e2eec3658aa28d0f0e7c3438d08847f103411f4c2d882626f611185088247048c03f8223137a53d46fc8c21883e10346108c23a67a209a610c50315465612284c51d0bda141c284899e977726f403f4123977601fc4de81230c462e1a5ddc07f137a048c3118b178a962842091c1231716048c57dc54b142929d6a9b8ce50aa229d2574cb7b02be11d45cb43df8df2088c2e18e69223a27f499e899f128225141ef82fd1acd291652286230c5e3082522ca451956150c6484a458c4e153468b49bd8b82096c4de8d0504464abc4cfd33d048600d211fc5c1083e2bea091c12309ca08fa443c60304464cf41e688c51489180e00e841f110e267a11fc07f047e231437d8f3d04464cf445383cd0c06291611185c11221221e46282230bca1b2c3628b168c0723142818f13131e112e5518136885f140c611423f80fe048c22584df047e090c26b84eb04461be4301888702a6021407188f72a66179418f842e910f0554301423f80fe048c22584df0bda39a411f8051110e1ac413d84d72939221e03f82e305d617b4091844b09be3c5c11184d7213a221c071461989d6135c3c846038df2137c615444b8b82097c37c844b0446)))) (q (q (ReplayFast.packedGroup 6 0x25c406a8a668b5316a44e4463d8c7a2aba431c0171929183e11d860e81a3154c068472981ce1ca2336c5c110c50b16162866c872f0e5c52641598df605620a1c6fb028525c6378897093870e244e149ef817227ba217c42f16291e0608187809403005c65b440b8b8a102a266c507281900f601e84cc93f312d47ba472980861ca2410c1cb1041163616c858c892705a424949ef816e27ba399c08f0e6522ceab288b293e70fe41fb8a6092c71bd42238503286d1c662a3855314f11a76a4282788d27483c28589508bd31cac604431d8a9a0c722d3c2dd233d12260ff872a865f111c377846d010613cc34984bd0e310c9e22386f50a061d747a942b783fe52aa14cc3270b4e226a0ffc2b70d3a188c19781ff00fe30b44b18489056e0cbc14c85e892c72fe42a58a24891301fc0ff898d13e60cbe34e807f03fe18a43118c13056e288c2a5894b17ed07fe15b8299065e07fc54c432f83fe2a2424481ff0d3a18a414c82b704461b4c1b5896321ba2234197854b19d6317c9ed8cee865f2a4452093db152d07fe0ff82b7291a0cba0ffc6d3056e21ec421916913f20cbc244836925fa1bec9e9865714522e0c2a881ff146629cc061828914f2420c96f8a6a865f0adc6168299065e27e614c82b713f217a611185e893f30adc61684890d3a188c14c82230da621ec38490750fc2258c500836b13f250a4352931694430da40c9469d856e0a64510869d153301fc4a5955e8d3b0adc6168a208bd317a49e989630d392a3e0ab80310919288614c89f595f62e2a244ca21091216c44fa4a2194422a3c31189a6951f0a64522cba30aa22852510c9f5056e48444fa848905320adc5108629291a28ba510c6d316f62afc43280a125be201c574849a93eb0a6415b89f509b20cbc15b84d925fa2a224fac48905320adc11189631442188c24482b702be092452289f5156529163698865100e26f42a18b6f21be4b7c23a8b809443122414c82b7044628844b1c4d3148a299a244c2b712c6484424482b712c610442f285b70532136497e86d314ea188c43d884302be2ee49748f5d23e62cf41b38b5093e753d415b4963856e1224a7a89630c460a6424482b713e62c5c5c349f3a7a617a434ec2d30d39258e14c8a750da621944038b7b157e028424d846f02de2ba2244c2b712c64844244496392c60adc24484d9150512264b186290da6219440389f302be2dd4244849b08de11d40b78b9093e7258c3148a2e92c7258c54789f292c727cc03f8299183a1b4c43d886520ea201c0af8b7b175a2afc5e1891d0142176424d936915d218ec793896293e70a6415b89f309b228824f9c6d316f62eb45c589f3157d139e26984e71136162c2cd92e507f92a4e22386f52ad251d429f4a8fa4220ada544ca21150718a421f4a678b7e39cc8b14a4589ce111c2df859522c605d429e4a3d9812150c5fb4a21853229d24e7c2230d8e4f3c1e649639d6612e467c469d897e1a722e9c5030ba522c620985ec915300bc3c8c447115117de2d4924a8b131b7c36e8c1285a306242bc4299853226a415b84e90b120adc14c88b10bee01fc37d82230de2140c2b287e5205e174c1a3926505c60b4413c458991620a6415b82230b123afc27484d507061b2c2e9c7e50de21e422c4c8b1053216242e9479181c61e442d485388ba71bc42818f13205e174a458c2b709d228f415b822306fe0a6426a83830a1e1bc407185a902a214e2095c12b0bc91f969228839064d1c5617992528c070e7492243718dbe4e3a14cc2b709ca0adc1b889cf0bee0a6452245f784463afc20986030d9617dc47b4299856e13943f289cf06e20da403f858918360adc37d86d304460924274837f267a007401888b1053202a486e888d0e2a0e941a38bc90e22397480285f5053e0a847ed901b04c63efa38acf590cae1bec36990dd111a258c38a8a2106fa2ce2510ca210a962fd24e7c2b709ca273a51ec2b709ca28f2532c4fb24e128f62c48a398492187c21f4371856e13941b84a0199e6152c54e49f998c2152c5214371856e0dc461689cf8b12269c30f8a2e934f28442a88b9e86e3291415b8589134e1f944e782490da64374446837104460dfc018807f143626344fc850f1402315c5418c63126a4a5ca778c5c9403150c5a649f9a62e19940af498d931a2c7a4e7c9a700fe1624124861f0da643744e787dd111a2e545ce85430b5e2fdc4508c5e939f27e49fd8c70934f0d9c1b843f39816150c5fc437180fe1bec36989cf07e62be451e8c6706e21c2487187cd1a3e45dc62343f38df6273c03f858918361b4c5e590dd0f7a223438883f30cca17d44d3831505e6309c51c8e7f15b9269e36989a7159e438c60649f99546344451d8c7087e71bec60d8bcb0da6437444687110e121f343de89f91402438c6058ce107e631124fccc6b0a862a0a4e7c589056e088c26d82490c3e10fc7ac837f0cae12fc2879351148a1b4c86e888d252e15f42b98963137b27e45c149638a864eda497c4fb139d1cc6174828104fe258c34c4589856e162403f894a8b13162427282b68b131cc415b807f06d224bc2c4892f0e6226f4522d38b171d28f66088543180126f6369887b20ea1bf41b482b700fe1bec5e589bd22b928c60f281e10a79162633f85891de1280643d916921ba1f7456283b522be16bc5658b070186) (q (ReplayFast.packedGroup 6 0x15bc5fd955e8adf15bc44789f08adf11242b780c8925f081caa5456f8c5227d2064c88f01922fec44789c30b5a1b4c0af93e1295621ec43182010db21b7c1548815283e15bc5558b1f125e2c724f8c9f71709270e06493e1162a218e50c854b171d1a362d88c1a87270dc4a5540c9944a16c45128b330892223c37d813b0de2507c1c984bf245603240c8868d08420cac4f8855313e634da1c9c5bf283e0e441c9807d07f91126224868583fe135c7ac867d044613ac07182070d0a17fc2da468585d207fc26b8f590cfa088c27580e3040e0f3c2cb8dfa88931a147ac867f09ca223c22493e110c51a165128b330d0a16fc27589c29667458c5124aef8a3e40bc6c2851c90c7223c09d8ac315de108475b84cd16fd0d16ab28344899b1754431431f80620c7a011c507004505160a2870086631334198496592ca25f22e9c9a90ba52a1e1d78a8681b7049c06d4aeb81c234ba01ec461007921464288f6a906320c45bf8bb915d625ca2b7cb37166a2cec2b78b3285cb15b4a5f82e505da25341c992310b4a0d9c59e46a78d4e3492567c3fb171d296656794aa946f2ddc1fd8b8690c70fec1fb88629393559c5e7423f9e6e14147e08879047d223e957888e91631a1c6a480e2911f28dc4e48bb3116216c44474a3797f2305a2f8d565049a170c20f85f08cf7170c329867b298127267348bf9146e2fbc4e48c16946f28dc5fc8bee946f39a45d98bf909ca1b4c52c8c17295616fca1286bb0dba0dbc8d88a370a9630fa336c66d0bcd305ea5586db276529063658a410a4508960c98224911f223c61085ec951b15342a98a8c982b107c20689a288973c4c4c7850326d6112a2cec38f0f4616747164c138da643524cac2fd132917c620685f098234eb450640a58c121a243778799014a3932606c6792981302e91094aa9813143c3789445267130060ef80e294c71bd446347198e32298a5fdc94b08912fe673481fe97ef5304774829301c239325fac8f70a252fbea56824897db1bcc06e83a113ad2fa634494c093270e844c94691950211d4534468f8d221a3c0714be7a3620bec8e24a9380aa3f32547c171261114468d685108c0f0e44972453f8c0e111c378850b0b3e1c8c0358a930a7e0e4c54745e18cf24af432686c50bc12f9608284ee97c744740ff49bf81ba037c1c989be9117222c3ac4be189b212c2552c659238922f674884d08bc32f4c2f088bc9537031c04243f595362a9208ec3f502392f7636a921497af094c12b8ac4924f11d449348bd8cf222f41e04a338ca6193434887589447143c519474b84c21d2c5114b3d8ada01c459e86c529792f5600f826097a7421c880872083bb193c32885cf091506460c881dd1797077c391447d806a11f40888538917b473438f415b917a3a346d3815b1dad2f262be8888976739a41934b7b8dee096c50e4b61867a193a213c02d1db6136c2134acf8d6e2b3a419c4cb0ee9176e369872b21ce52ac41986b70dba4ee42ed83fb17dd0fce36e86df07e52cf6a5f9481006612c2038c67900e21c7a598c6791d2226a42fb895d297d2c5e33c9162962b1a248b14b0d84de52fa584c6d3218d2c1e0b083b4960b1b4c51d4ad18cee2bb2524cad1149207d45844b038a163b72542cd4f26bd230e4618553150929265248ad115c52bee57f87dc95f3188ca554af781423fd2576c5c92791184e2e4864f0ea2184a566cf130841172e2e5815b1add2a2e54589fa95973e9456680331595295627591188c03293c3008a5495d31c1c8fd4add87ea0cac2a989f2955317245d987590ca52a6e54d865f155128f62fa85f31fd1120e3958a3c8837173c20d84829597173c56542ef85920bba56dc58504fd0fd656d83f519d90fe63298a730c990fd61fa83f9199d2b6e1fb83f919912b460f781ed18d92a2e54581f314912b3e36a915a959b113479d8fa501c208da54ac85d0b9219dc7d64a85952a4cb45424acba89e1932521ca8714851c560b8871495931bc4347933a958f1a2c30a4ac585260012553c16b1f2116761708a908907120c3294487890e1672551cd271e11297e6fc83db14bd2a7e9a2885d1f492a760868d2c93e327c42a4855315ed2a662e4835b9ffa0d6c01a4a979f4a3cec7744131821204c41c24a9194020f3a544c1631dd929e653c85f50bf240ea53ccfdf0be63f9a002c0050c9d29ce167829294d73e9c72382a11fa1280606680dd0421269620c84ec8a6714cc4d2469b85921a6a284c4130a11268e47b85f19022268a2c8ca010aa62a5a062c6110de629ac2c880a5018a131424685f100620632535c39919bd28b636d8a18944f439ca5588331d71289660d94aa94470b4c3904a1f83fe5492490c1ff27c1227e28294611e210c9e1938489144e154c2a58be717f637e44a594f507da30644dd8c14864f07fc2448921064e263444f93e112e228b2193c489124207fc51194ab27c21b745168a250b620c7450f8413064d288e244892103fe288ca5586dd0db6289451685b1063a287c19383ed270524862a5848914d626340ff892112e24f846004a6b83fe12242a9855114d629cca7a85b127c22fb2539d4f517c529ae0ff84890aa615445358df90b620fb49f09383182d29ae6048be3129637e4a138c0a8ec31d845044a618b8223aa526d28b1e1a290609a813311ed28ce86893389393) (ReplayFast.packedGroup 6 0x37e4789842f074a005484b8057222e39747848ddb036a1db47c545e987e6136422245d7906619321f9c5d507e618b40ac86290bad0fce1f985d5242205642a98c1087e71a1419386fb29561b7c41883f281b7061406d45d7a42229d229fc36b03d10e6e3b0854b0aa22e0a1c9c17124490a9e82685fd1fd907a619382a7072618b42ea81590dce0e6c29f82a70c520e4c30f81e9064d0e6e153862d0c52187c1cd41e98c72242c55f890903d22f0a29fc2a7072618a429f8b5487270a9c31683930baa175c26d80168baf0c9c2eb8ad10a7e0c9c153861f0c5a18a431c8b4516362abc5b688e311ce07a22ebc39309b60a9c30f862d16c90e6e3468b2a854f1cac1cd853f0d0a1b5458c8b2b15560a9c6ea885b03e6195c8b18b2287370e4c29f83270d0a0db433c84310bee0e6c45e453f8a7e18b41c985d50bd2175c1b392110285175e29f862914ea175c1f245e986ce0e4c29f862d0baa13640a1453f8bd214fc9f083930baa52ac36f9211164615344b945e98bd214fa2ebc4db072514fe1b3853f0bad20c6a918bfe8f772b244a24685a44254922f4c5b11815175e395898c8a7f01f44b88c0a8727175434283af0bae17a429f8393266517a634283af0bae18b4062823b210217a441894348bd30c9c06286770bd11a162eb862d0c521a145aa8b4509ca14fa342c5d70c5a07fc34282e5002e1b9ea9194348d0b175c342861f0c5207fc3dd943526661b9c0ff47bb848e269a342c5d70c3e18a40ff89f30d0a07fca1a85c90c522cac99986d30f760d9c5a047bba79654aa33bd2170cee172413194388d4f4a6409b45dba54653ca2ebc0c5047629621fdc74500f507c623782830ca503160f881ff07f603144478a2f0b624f845d845d39bca06920f8c1f1018a223c51741f187f616c40f8888f018a2ec49f0807f0da62c9436f85d32abe2eb458a862f1762175c5b145d3962e174c5d845d786ea1eec57644cd8b1252aa1fdc88f018a27c20f8c0c9111e2d3c062c0c503e22dcc2a88a0683e303141fd81f10b622dfa1fdc0c516de152c503432f8de635020f8c9c303e103160f8807f0dfa0fb46fc885f03e2176c1cc870b00fe03243698a590dfa0fb41fd85d7099a2d24353815f295621ec36e8843146e03141bc832e8d4f2acc1cc86f300fe0f045c582dd0d4e50945c145db83e2217c17e807f111e176c9f086d30dfa0fb41fb897329561ae436e8bb91f821f643af8b9b0afa423c0af45db83e201fc2ed40c58d721bcc36985ad018a0aa423a9357211d22662e48910910f561c37e485f81920db2353c1f310bd176e9f08acf0df9174e36f86d3110d07c606483270c72223c37d85d303e2176c314861f0c5a334462c8bf115e6261c4c281590b9207a4a888cd68bb7176c0f8c5d303e20324447862d02b20e4e30f8629064e18e4a1a8b2b12122afc5aa890b0b9207a4a888bc283e31cac2e9888f03e21bf41fb815907da4f84597832f0725174e2e986a70c5a187c1938b7715a22d6a353c1f10ba603241938b47163a2dcc55881f32a8e0dbc1ba843116fd174e2e980c903e2223c29fc62d0c3e088c19386a30c721a34353889911b214fc46148d98c3e088c46188af0491230e5688bb891331a8c31c8899160a2adc47a88f903d122665688b508d4f25cc55788e711c607a45a2468d864e2c6c5688b268ba74f8444786fd07f60fdc4b9868d0e562364597853f870613a42e941f18a7e07c22edc72b163907c62ed86a7111e032441841e98da64d7c1ba909303d207c4609915d056a12dc49f48318c5a0564314832716562d5458a8aed1786195c1ba8c128d4f1a9c2ed46fd8da6289a353c3272a4a2c54910468d8e562c7a2edc88f2abe176c34695248a7f14fc353862d09ca2d6a353c3270da61a9c42e8f51242e0a0c23782d910ca201c24c85d905491a9e316861f0bd313945b2453f864e4f8429f8899115e17a229fd3e109ca14fa2f4c72b165d14fe193888f162e306c41892f4889315342f440c9911e032422486a70dfa223c29f80c90d4e1bec21f894b11851a9e064888f0a7e1124369893700fe0d041c787a30cae49144ec90dd10ae52b435349d985d20f3c51591ea926f223c06484490a7e162449b94ab2a72154456c49378b120b94a554851814211d473842e585ca07fa29fc4490192223c49b853f0dfb0e3c1a0825b006e0c744ec80168a7f223c0648449126e1bf418e80170a7e07fc31486e790a229d229fc937111e1124064831d002e1bf4197853f07da1b9c9c1815e926f112449b81ff0c52187c1728bb4926f24dc22486d307261e8c32b89f70aa2495450a49f78192258ea568b9e926f0ba422480c907260d041c78983079e076451582108dfb0ba433f86b0889303244478a2f13ee07fc30f862913e603244fb861f0c5a28940ff807f08921bf4428c503126e258c08d875e8dfb187c447955f0da621ec83a86fd01923d6432b88890afa21445cf8551219e29ea512c07f03fe223c0ac824714ad27de9f080c9161527ce5e182471771112606489f3111e11245418a7493e70324447844903fe3d6433b8a38888b1114a1d460193e61802064c9f701920d0451289619bf210bc4c78f13080a04dc014811112c20ff2512c9f7111e291a4fbc0c92b06032403f8448938701fc9f0456f85d2371a224d3e110c50326224888f0192))) (q (ReplayFast.packedGroup 6 0x1df4170914f1fae10e414f8a79059e3f42455c1611eee14f425e90b8903f04ec09b81170a39059e0b08f770dd2057477681d523d503460b08f77036e05847bb816702c23ddc7a4804b0ee21364068813b103e3a740ae8eec9077157c7f0416782ce44e474e48238cea09fa410c2231fc91f066de84670109059e0b48dbc82c305843e081671d391f060b58dbd212e04440b58dbd1bf2541a0b0c1611dd91e4e2978eec8ef336f47ef876d88b63f923acc4631fc90a8e151829f1f4e208c7e846e9820a4ec2346c3611fa10d461a083508d0b4b7c8fd425184a21d2a31ec63d16b918b63168a428bfb16f455245f18ef251b22e5c6e30f25143660986a511b9132637286e1183d0ff60258f9d09b2259a1f9c57129d10cee25e833a878b1b543b6438d96ae4bb4560437f969a0b745d143378c3a2eba188c6dd10764d2a13bc553073648444b942378b96368a0c6c08d24b90596ab288e30686170cab2800506ce1be44fe8165133e14346b3956506fe0d0c002816525ee267a0b2c5f123f505562af8820800b05541de833702aa0e2c1c7834106ce0dac2fe831102ca170c47188ab000a13243ac87c082cb0cdc37c8155071a0e2c0b280e3031a172412d8684831b0d040aa836f071e0e2c1c6833706d617f4188816501c61c1c09d818d2a760fca0c6c3c516a50596188834106d60cdc2fe813b02aa0e341c5838f06ce083406786f90e0e206c1fe80ff031a031413b825b02c906363ac818d24d24534932418d803a00840c69239046e12c45544311866e0d9c0aa838d071613ac346415595e20d0437c83370622055410386e92652275429d82570982038a374c34106d60d9c2bf923902aa081c19b83112b062bc41e5894d04ae303c84d88cf07c62f84a1643f3800e3aba0aac341066e0fcc188958315e20f3c17086e902aa2532374c34106ce4ca44a986e917ad0cde01583412aca006c122870706d617f41bd80c512290c4637c836706221b3c3668d6686230d041b585fd02760fcc0b786f906ce0ebc7af8337032605543a88d5304ae096c38383fd000e3abc1888bab127d251e23085e692833ba48508f1c916712dc15a81c505b6447a42ec341029911de1be84768fa31b7415b479381860df48cd473f80362a6a363c80d06c919569b9911d1cd201741ee84b91c9a170c04b882b012e12e49b9911d1c9a0f743638655223a39a402e85c30e7e2034115473f8482144a115c22b0f2519569b9911d0d8e195425c8b3f1c991b1e39f9373223a39a432a824108ca1b1c25c8e4d128215d408c853c8e7f4dcc734824126e6170c88e84b91c9a23bc28286550fa23c42387c6d12166047c4a046558b86025c42e870f128e1952387c4b9223a39342e1898d11de3dac4fb83dd012e39a400c86d90e7e42bc42e88b307da15f43878b7d0a9a2dca387c46f0d62195c24c880120ea1c3c5468bc493ef44744c6873f215e3cf41f689f388de2dac5578b5b0da63da24c6c85d0b86025c4a38ad490bb12e488e85a11c991cfe39f92310cf2130c88e86b11c9a1694459473fa5ee12349ea84c50e4918b65708a8703de31aa1d8c5d50df6221c11181ff00fe18b442e86f5143a08bc39f801507611cfe39f85050d15250e6f0855f1b35177e0b081631b6111861b4829384520a4c891894328f1114e4c6845308c236b21e0c2290489077633c8e910ada52fc08284b903ba177ca5e86c506960f022efc6c10b4a177a0eec56d097252fc08286790962077401982c30d820a4c1ce843093b3354c5758758938708ec5ee49a7888e1bd43ae498d9f2e116c6d5400f8c42003a4c2c0cd1ff525860b581611b1236341518d6487eb038c90d81d713a90596003869f1bc641147578f9102ca0fd234fc4bf0d3d1a76a3c869c8193136c06443c591da2b0c683855b078924fe184903320123abc8d48f5a926f00bc00e824489673f7c2598fe2921701fc1d3455b9a0e2b0c32f855a92130b543584905882629042f247c18b861f04126477597322b045be8b4302be516454744c986ce560c2e189fd099e13243ba84a1262102b68bf8981015a0a022cec36b0b39238e88e8e6913fa101c4cf4833a67a170c41988e291474cf447288a291c74cf473489fd28c6250488e48d98b7a47120a6c68705d20e3c0a6898291873f0411f8c20917b53040af44c9883600d44cf841d04990d462e0939504b6526426488ab066a0d42455c25b0b821bdc48294991b72301c4cf485f8b864a52419c2fd106317942f3805d12dd1f069df8ac48edb1b5c5c247618dee21743a88a1c85ff1b3c17f8301205e147c0ac8136866b0e340aa833487e7091c272836715960ba41f98af1079e1a3412b85b328a11b9e0b88b98846305540ec82308b9f2f3c24842378d3e08dc24580330b9e2b12346c0e3067a12e411b468b82b2148e09a84150a451a1634594088bfb1a14789898f0bfa04da342c36b12c2112a340c6f30d0117f618081110bf918765e0861d176d015602a91d88c9f30442a893aa8bfb096c9c845e980b209122f0c68b0c9d0e861d084d087e7081ca6f43f181ba037c3504159946a22aa068c7c119b6051a00ac01509b607a42ea81590d0a07a41b4801509be14fc19385d509b6005c1f885e1212a03420acc62d06d2050a00ac3f30b5a14fc0f481950df617541a385e909b205642a983690b62) (q (ReplayFast.packedGroup 6 0x1ba44a684b900463a743be879703663f5c36082c70ead06ce0118e9d021606fc3be81790aba1ba44a681b31fce034407881f9212a3f740118e9d021603440ae90510b5e1d8c7f187ef0a5e3f7c25a8fb08367034416482d51fae04347ed41af87ba01442358e30835b008c74e815d01da47dc2498fe31fba14bc84a8fdf0aba116431a415d837e008c74e810b1dda05746de80ed120e124c3be8fdd02f205862ae909482bb008c7768e9d0216034484b8fdd20a204fe7ec8762821b03c49014101a9a24f7c82840998dd202542ff8fe300463a740688027097e3ddc41f80f1038a3d0c0cb855f03f2546c4d9407b80a2103a021c45d1fc900fe01f8d74804704046fc80991fbe425c6de8459212e36f402189191c8e016c06889d10e861d2489b88130046145403d813e8047008c2d680d10aad026602d86e90f82026402d804300e6427437a8c430a36043498d926504f9043604c80431886146c84e86f500b61fcc41089648133010c04c89191c8d02660888eed02263d0c0688099089e119c4aa8dbc8133044477681131e86071c08380230b5a03440a4914121761e343a488531eee459404c8dbc820304ec021c0430372391a021c043058902d67e8829f1fad010e0da8f77008636f401185ad01a2214c3c6916f01331d644e840438086014e84b8fdc8087026401186e90086039c07580e91b7a3f5c7bb820522ca09c426986c114d5010e1f6819500a63bb40d78043016a36f2021cf430086008c2d680d108be04e439489d1092a3f843a484b90f1e214c7bb85b3249e1be48a69239214214d205acdf90c79014e011836b0086065406880b50fea1d5402980a31fbe125424b8fe1214215740d78f43038e040205ac195004616b406890bb0f1e490c3228f43034e3dda029c3d308a2010c2d680d129a210d4a658fe3096a3f842d98fe71eee19143c591610b0a028c7eb8495053e39d47e8402381a2008c253844f02ba3f740298555032a043424a84a31c8e010c09c8dbd0c7a3bb405a80a30ea6450419e40b5894e03442278555032a043424a80530946391c0ae8fdd008604e46de84691fbe008c31e8eed016a03a47d88f770fea069c85d82748273274407386c2821b155408681b51eed04360ae8fdd0046129c0298555097204e40b08fdf07a601a47238fe5008602240ca844f01a211b431e8eed0382453429e853b0de23a4c7a1810d248640448ef876f0eee44a43fc8d9d1fe215741428fe727ce19247e841619c8e065422780d108d242846de855d13a212ac3a18fe324462c4c7a181bf1b3a1e4a09cc1b90aa901ee08881130961014e0ae8fdd094e113c0118fe100f6044431e8dbd1fca06b409c805300b2058472341ad82ba3f74011807b0c7a36f401f8fe1094e113c0688195035a391c4e880e7092e1b0a0d6c07b0222008c9f6407b9fc205747ee84a7089e3f9403d8053009a01647238dbd02c33e9c2ec840080f73bb47f0815d1fba129c22780d100f611a47ef94cb0fe21fd48b090bb24863d0c0b08195034e06b47bb8e47008603a495a416181a2129c22784691fbe532c3fa90bb24863d0c01192b680f73bb47f0815d1fba129c227802301a236f401f816100f61d0c89b9243256e3d0a03dcdbd01a201ea0b0c15d1fba00fc253844f01a206543948e47036606b47bb8f43204635d20aec4a7089e008c068805b08d611946de8fdf0e7e3bb40b08fe102ba532c72387f5123242ec0d6827482c336f47ef81611fca1ba46ec83dd097210a4279865514620b3a39fc02300b6044409e47038fde44dc21a8013029118f608895068aab008c09d44b184ea3bb2253c02315d110e63b6815c82c3034425384a11c8e05847f0440f8dd2021219ed243058b06bc7a14185a9963f7a011cdf900461ba428d8769030a113c23584051fca0b1484a8dd9097213cc167833d1e22076c84f433d837a36f41f98f4303b2078c7bb8eed01da2a72167c6a30c72088c7ef86e901c60cf41568fe714f212d4aac42c5830a11ac6de80230dd21da47ef805b1fc203440b08f9d1c8d07364078558830b008c374876900b64fac4c284ef129a12fc0e68fe50e0e185453c81ff176d008e01181851fbe12ec6fc840f00b6146c20c90c124ca425c13e41859bf2034425384a11c8e3f8484b818484eb490c7a141859b7a058622c815d87ae12b438189d081a305847bb80d11b7a2a240b48e9d022206d45df40d1a12e057406881678a4a013440f40d182ba05847bb80d10b663f8c84b8fdd02ce113c23484e50e0e3f947ef83d329a21fc43f4813b1d3a09d4201862916a5059e0ae89c71d3a18f42a9870716a505760b08f7701a216cc84b8fdd0dd2081410581671d3a14940ae8eed030a1cfc042801d0042055c4b88707059e426425d8209058a50b2167c5171fbe5144228836f192a313c649807f17f9061684b8fdd02ce3a7428b80d10a4a05847bb82050b663f8c2d686e9089e11a42728fe51fbe088c1e994d10fe21fd43f4881328fa100c2aa81ff210218a45638cf082cf06540b08f7701a216cc7f190971fba271c0d3846909b23d0c7ef81cb29a237e43f89507264244a40838f57096220ec0bc40d1a12e3f740688e4702c23ddc0b38e9d138e013422784691fca3f7c11183d3103e06540d38f431bf2541c083811702223bb40e388ab0aba06140bc87810c8e) (ReplayFast.packedGroup 6 0x29c6de806308be03b401f87430e8a45bc3f187e907fe125c72380910bfe3f9c0c68877037e07042ae8f431dda064c08c839507b1029e0118e9d00263f7428b8fe300ea3f8406886e9014e3f9c75485ff1c8e024c24b830d0153042c7a140a780463a740098fdd008e3f8c0f286e9097a1aa47e881e700ea3f8415d80a70a32024c0488f43037607f47238893092e1d3a053cfd71fa20aec03a8fe10c76195c0118e9d1fba145c7f2845d0d4a029c7ef84690a4a194464740a78ffe17cca7d401380e61d640118e9d1fc6079437484bd0d52015c723819d14d6004c7f24075804602d472380750096029c0548fdd094a119c1ee40a98162065405383e3098203047a180a91fc6072c0118e9d021602d472380d120a21d8c91181790aba128c24540b1816a391c8bf8074814f02d4723807500961ba405884a3014d02c60548fe31fbe008c74e80c11e86042c05a8e4701a20654080833d1fb901d60548fe3016a391c2378dbd00ea03bc0768fd71eee128c0968a931fbe11640db80231d3a034448c80c51fba145c0e694d0815302d472384a30986008c74e80c11e86042c05a8e4701a21ba406b8fdd015602a40798195004236f4828849309161d8c058855d1cb1035e05a833d1c8d030605a8e4709463dcc05a8e4701823f8c251846f03523ddc0798dbd01da01d2060c5710362530a05ac0231d3a034402080b51eee03a40ce81391fc612e40608f430ae242547ee851701ae3bb4084812f061a16b424a8e930de22b9206bc5711442531a060c0b51eee04e47f180231d3a067408581bf02ba078c06087670c6e06b47ee878b212a44a406c40c18f1a06ca05ac09700463a7406880c11b7a039c06b8fdf08b227440908f430336124c05a81611fb904860608dbd01a2035c7ef845913a21d2440987450fd21d0c3f7846f037a3f8c0118e9d0ae242547ee851707a63ec47bc8559080612d430f831081af11bc06081bd1fc61ba46de80d71e86373c0ec80970b663a4c34782990f01035e1f180e700463a740cd849307e609f47ee40c180463a7406886e901820f8c0bb8fdd0a2e11a484c80d7029e3bb40908f43027e46ba090ccd50b92025c0e9884d02421784147949482430f8c26090c11f4a025c017801d0242047c29c8a991b9d05de01181ae81833f7c06080231d3a0344374808500a23f747a989aa81833f7c0118e9d01a2113c0d78fdd1fca145c0608eed02ee3f8ca6887f10fea443440991af0ab23d0c03f947482ef1e04383852514ee01fc0ff853f223a29ba060cfdf00463a7428b81e7008203446a8817703563ec406081308357145c3fa881321ca155a0bbc9b5217a53420a7c0231d3a034437480850a5601442908fdd0a2e282209cc46f037a008c74e804101a21ba407481c5033a16bc84281f9092a06bc3c68fdd229e53447ef84690271035e0118e9d0dd204e42508fdd0a2e0f8c26090c11f4a053c59f8ead02ee13d408c81db0356035c5d041bd9b7a039c03a417780463c4c26f8666829f15740118e9d01a214bc2b88eed1e86071c434413987c613048608fa5268a428427884ef1a72172454f92390b1e1b441b181ab0a6d04b60968f77094606dc7b9412d87c6130407680e91b7a391c234909916b2555c8608a1c80eb3f842be80231d3a36f401d80d10dd212e403a812d09de13cc22780770e861fbc89b87fb136a3bb409c8dd90ed23f7c2598fe5059e10ec0de81e114f21d6c7ed8649057104e625c86e909e6008c74e80d11fba145ca688fdf268a42847b581391eee16bc53641398c721a8c04b86e924360ab433e8fe7096e19c438688231fb504b625c80231d3a00ec06886e9092a128c2508e471fba117c03b81390e8606540ce819b0f9e44dc7bb8f43136a25d494e8eed055a0ebc1e583bf0afe3f5c7ed8349054607441c0870d1fcd01d60118e9d1b7a034403a84d9094214947ee845f0a2e293a03ac5ad00463a746de803b01a201d43a18749226e086440989b51dda04b48208fdc825b16b46de8023212a37647b5812d09ca23bc2e18420825b42542ae857d012e008c74e803b01a21ba41108fe508ca3f7c25989f90b0e3f9c0e881751fb5004e0098073a12e36f2009c22300463a7402080d10dd201cc073813913a212543a187450e921fbc911910d0f1e460c7eb80131e8646bc28a822d243204b425f80bf0d5e0bbc8d281bd075e081c0fb8f76825b008c74e810b0dd20b2489193cd05860d24326894d037a05da009cfd700ba088c0118e9d01a204b40fd8fe705921fcc7ef814f07a2004c4e68e3285933f9c2f194c11bb23f841648fdf28724272164c3d7029d07ee06886e9097e1abc16482ef234a25d41d785ad03f63dda096cfd700ba008c74e80d107824f3411485e3025a008c74e8107021220bc776864d03b602fa1eec3dd1c4642821f9c09700463a7402080d113a204e424a90a107e6157405a8f42867b1ba425291c2858b338c5fb428594f23f9213ec27d089e0f7426090c11f4a008c25093451a72172438792af159909f613e84a1149509f622786e9212a12842b8923920c902d60118e9d0336042c3a1922302f21ba40e581c91fc63f6c26187370cea02d213aceed040b008c74e8109033a010406883ef0f5a1dba0dcc3ef1dd906d601187a11d3906b60118e9d032e042c06881ad20a236f40d78fdc8367))))) (q (q (q (ReplayFast.packedGroup 6 0x443453b905100fe041c93740439fbe36f43b680231d3a00ec03a8fe11fbe03448fe4041807e004c7bb80410b663f8c02180751fc2008c74e94751e2605bc7a1855f04d1010e0098f77008216cc374803f03aa083c4c180231f923a749808f1328a21be48058ac316a60dbc1c586191216185c2ad404180263ddc01f81d50dd2084201fc043007e008c74e8eed021201d47f08fdf07ae12b403480131eee023c02394cb00961dbc3fe916108f211ec2ae863900a63f8c2af8f4300c606540d48e470082028c075872d1fae086c143910f1fa1018e0098f7703a6113c742818e80a73f7c03a8fe107ae12b4776803f008e10f4025876f0ffa11ec31c84790aba458489485ef0086004c7bb86e903b2018c4bb8fd100ca014c03b8fdb00f63d0c1b38cb280f7004c7bb80231d3a03441a6901524b6391a03bc4cb0e3a51a2032c0131eee076437489771fa2008c74e8109032a01dc7a1928500ca3f6c1058f4e80ef06540098f7700463a7404981a9106a391c7eb804101d6028a032c0131eee076437489771fa2008c74e810901a2404494283491fb60b5492f40639fbe01d47f083d7095a3bb401f8047050a10f2029c0131abe3dda025c0751fc23f7c776803f008e0f5c256843d00463a7408480d10dd20ccc921954f1fc63d0c7ed80930bfe0a12023c0231d3a042403a8fe107ae12b406886e90fe21fd43fe90bb08f6556c19992432a9e18e41848fe31e863f6c04985ff10b20f0c6d783610e361442021ceed1fbe01d47f080231d3a03446de803b0ef2012ca65403f80463a7477680751fc23f7c25680d1092a00fc7ee84971c8e010c6de8895008e476c025c7f50ff242ec3a68d730709010e0118e9d021201d47f084ad00263ddc068804b0ee203d40ca8f43038e114482887030ec500fe24a8fdf00263ddc37480571c8e00fc6de846b0a7a16cc832403f80ea3f8406884388027014c7ee80231d3a145c01f85250086004c2d7857d03ce16d4644403f80ea3f8404780531fba004c25781c500c600fc6de80231d3a145c1ea80d1089e11a42a08fde80c702cc02980631b7a01946de80739fba008c74e80d10a2e117c2928a4e80cb008c74e80531fba011c00980d1089e01dc3a488130b5e40f2031c0751fc2014c7ee83d50026008c74e80d100c6113c2348d311fbd018e0328eed002615f403a80231d3a01cc0858f4303b6018c2c1819280e7019477680731fae09c47d380bd0166014c7ee8013038a01d47f080231d3a0344374807b1fa20ae415d821f1fb63f9c39981750f3a1e3c04980910b5a38a40fc407b80ca3bb40398fd7055a014c7ee801300463a74068809500f63f9c1608fdb03c221547ef810100463a740ca819d22fe391a03dc0751fc2004c25780231d3a02fc3ce81db0b5a3d0c0cb815480e71ba415982af056a3f6c7e88fe7012a05d2032c0bd055a01d47f080531fba0f540118e9d008e004c25781c5011e034408483ef23be1dbc3fe80651b7a0814723807b00e63f5a03dc04b043601d47f082711f4e087c7e88fcd052a125431c847a80e7004c03a8fe105660abc15a8fdb1fa23f9c2d7809880cb42ec3a481b480c7024c37482ad01c612fc7f382c105761a347ed405380a6425c3ac8dbc80a7014c7a1809300ca076c03980751fc2004c0118e9d01a21ba4031803b01da01dc3a187ef03060ab407184bb030901960298f4304ea391c0d8891880a7004c03a8fe100463a742af863500e5004e03a8fe100463a747f18013095a3f7c02980651b7a00ec6ba8743226e14bc0dc40659fc601d47f08013095a3f7c23490971fba14bc0118e9d0a2e01d47f080d11dda04247a480b51c8d014e3ac8dbd212e010c7ee401380261d646de80530086004e03d8fe700263f6c0e18fe300ea3f8404780231d3a1ba40328dbd007603b46ba80d90e920ae43c78977014e077c7238f43032e124c060406580f63f9c0098fdb1fc601d47f080231d3a1ba406b806501620acc15c8fd712ee09c40ef8fa71e86042c0cb90971fca3f742ec83d50c6e100c3f6876a80cb3f8c0348fdf00ca1e4a06bcfe30996008c74e80d101d203c47238fd70d5e3f94138909707fa3e9c2f68f491fba46942ec81470a2e29ba058c07b1fce004c7ed81c300ea3f8404786e9105a1e240538e47009641e40e180751fc2023c4168789014e391c8a987eb01a2447c08685ad1fae1e742358fe501623f72053c1c300463a74068819d021a07dc7eb83af0b0901ee0098fdb038601d47f0808f00463a7416080a71fba035c723804101d201ec03980d980c6036203dc0231d3a035c72380e900263f6c16081c31fc601d47f0808f00f636f4031845922a63f7c483879280f7113c053807b1fb9036687e8d7481af029c060c0571fb9029e0098fdb0582070c03a8fe1011e008c74e83ed0a2e00fc6de80a700d23f7c021852508d2256a05ac4970619029e02180751fc2023c0098fdb03860b0401f8dbd00463a7428b83ed014e03a40788e471fae3f9405887e70fde1ffc7ef846904e23e9c2f68525133502c603a8fe107aa008c74e8517008e100c1ff85d9092a2a4c7d340a780ea3f8404781c3058200fc6de83d500463a7428b804722a61fac1ff8495092e03cc723403f80c6117c07690fd007d004e7f180751fc2008c74e86e903ca12f43548fd100263f74023851707aa) (q (ReplayFast.packedGroup 6 0x28143ec921125be15f4503908f141503c650b86dd143d03be50b892101de18a430f8a15008f011c50840efa5a2285a076c0ed17c6281c4f6888f04761b4c92a936910c2195c14188052982437c31d815e81db28341cd8413275903aea7a85b1140a2864074c62f27c1039e2098f4101b3016440f40d581aa53d450240d78cae197c9e98a1081ab035c439873d01a9035e317844f088a193c2d8918d1431035631786ad05ba0dac50140c182961112058ca07242213641cd402d805a05bc97b80b0817f17b42f285c5133d02c626f80b1269902f63488aa0813f52b4481402d818200b42da4037a8f6179a016c4e5267a030405890af0b2e164c2ca8f3d258200dc35884eb005a038c2ff8683013e0c7c0c780bf12fe0db204fd0af0b2a027c01b86b109d6164c2cb802d01c602c426f8f3d05a6195c2be942d068e0d9c3ba409f81620c9a016c4df215e165479e80b1006e1ac400d8029005a02f44be9585084500de99e80b109be42bc2ca8f3d2582164c2cb93e701820b64171895d13021ecc04980e70da6223c193826f04e2098c86e830920123d6c7c88de31cc200dc3ee93e110fe05ac1d9809e81a3057c3328bc4818316cc85781e70162137c27284d726e6035406b836f077e036432b802705aa030479e942101a2240c11186dd1d2a2382060c3bf06de03047fb90af03ce02c411180e7064e0e9c38b88cd2692255a073c22311aa277c4c488511361036606b83bf03ae1ac41638e9f06d22e8206bc0d70162139426b8ec70182446406c820707960d9c35880e700fa229439840e7930654cc46486a081b30364272836d215e16fc79e40d981821394763911901ae135c7fb84df215e02c41b4857b041e03ac4ba81d506ca42d43678765064e147c10b80b3014d035e26b84e51d8e42bc05883c9068e4d1c99e8f3d25820db42bd8975216903563eb948881a717142f540c1a55e17b42f386cb0d8a16cc06040d1922a0822060d09d0a6902f606980d50d4102c626f80b0816729a405089fa816302cc05886af1dd102c605980b12aca02f491c8189090e257205ec4d728d502ce05885c329c202cc275946b0b86559491c818906be2d82059d217016602c485785c30ca60a3c2f2909706ce02d61a381808167559441940b18b8617942e185e709ca170c059858f021e142c05840b3852619ea033ca791a3100861b480b300ce121406c83450782008446580e680cf03a403380b3017a0084412847f01ae03ac0608441078a138c05f83270e0202d205fc395216902d623f80d7017e137c26d857d01a202d2075c2292581019e074857d017a035c059802109be039c1b388cb00ce1104116882b0dd60c9c5d29327071903a605980bd0042061c68e80e789b6390c02a84a8817b02f4093934f114502f605982412582142c20580b304862f4440688a3031615e41b2847f03ca25744848b66816702cc1a285e70bda239436586cd0d8a171c5e88bf5031637642bc40b3816602f406cc485075219cc32881890cfa134205ec0bd0706220c26880d780363cdc21340bd817a137c4f580d705c613440c4923281af02cc1b480bd09be27ac35880d701b21344169827b22fe2de425440d983124e1c16840d789c617fc16a85770312134205ac87b20ea2edc53e80b5172a339a05ec0b3012e11fc24081870ae2030405e801f06064bac363807703ca2e22060c187012e1b241b281e512ba030403b86b0817b061c23f8097017a03462d080c196ce2574a9740bda6a6061c1f386d105fa0c1405e40bf8b4a0e0c5b340bd87ce120426d84fd286d02d69648cf4816702cc242818725820a3404a85a109a102ce1af9232816315cc2f284a1124502a632b82831179029e5a9895e814b166444d404b8d12181c03586ef0095028e4fa8099948a02640518bad1bf20fb42d88bc30db602943af890d142a154c5b482ff129502960af81ff20fd028e04c890d111e17046fc8f130dea103400c4099976a1b74369809929ea2da4313918e81331bec5da86dd008652aa03dc0a5223901d60ab811b144501a64908a1680a7014c8778053113a01cc33f8a11142e1b7403440738d0e0e84684406980a6285c032c07f2955014e0298063a4da285a029c015064e283c33c885f0ada425488e404b97d2149c23840478b922dec33b85e7141e07a41d88a090a8e2b445024021806600841224043aabe0cda020c375234d00fe14482f308ed00f614c924a80472edc5ed802280771b7426440239e5e40ca009c037007e004c2328fdc802700dc22780231d3a01046de803b01a20fec0118e9d0a2e03440208dbd00ea3f841ea80370076113c7f2803d1f4e004c7bb86e90fd244341ff8495092e391c9b38195035202a48284037808236f403980411b7a3f9401b8eed00ae391c23180231d3a04247f28223008236f406889d10e8644dc0a4954f039e3f6c7f1851904fd00de01f909d09763f9411183db00463a740208dbd0076004c7bb80751fc2023c06886e903aa14bc231921b1fc61c1415684af00863f6c0e88037017e3f5c07791b8806f3f6c7f1803f21823f9ca1c87270e1a172401b8327198d010e01f84bb1fca088c020801310463dda020d0970046149474e8fdd0a2e0344504403f80263ddc03a8fe100463a740688fdf095a00fc02081950086425c7ee85250a2e3ec43f88fe50e0a) (ReplayFast.packedGroup 6 0x4f49b994d702aa03e4081885d02a630541b6949321e901de03b812a827b02543438bde812b04f445b809f02e502461118091012a027209ec0c7135213bc04fd0af027a24544b68223013d04f61918147027a37e20bbc0530aa203ba0a3c1470b86170485786f302ee4b5c02980ef025a43743ee839b27fe2d5a0a3c5e5027b060c20b8407027a05e42e3882b028d05e620b840710221bcc3b981530a1e0cfc29c82570b51051e0bc86f3082e101c40885c70da204f40a38239257614a43ca4179805e060420b8407102204f40bc8147030a2fb469141858de60a344eb4183830204f40bc81470de603344eb4181882e101c40884470b8204bc1ad417989d21f920bbc3410b3904f620b840710220e6409e896f0472051c880413d873e0e3c1b790af08264b5c20b84110de61b2c47b85c30bc6054c44785390afa167c2d4808321ba21943ee881d06420b641d98c6518d231cc5328c5a822f032c06680c715a9013613c804d050103ee29f843e80a309ac84b8051009a0f241b586b1077e0b4c25f813d01f627541fa95090a4a045a09ec51d022e191c5e38896822f04ec111900b1d5d0146026836b0d6203fc16984bf06ce0d043a8917f29be038c111809c809b01341368fcb06d60d9cab88751022e05dc130805105a63d64169826b04ce04f42f3888f1cd21b145a982510f3e3ac20bbc3670ea20dac026826b04ce3f2c6a6813da2fe368c06a90970a49045e12a811680a3149402889d2822f09ac13392af06ce1d441b5917f009a3f2c09e8525022d04f61358267255e0d9c3a8836b22fe55c40268fcb00a2274c08bc0d51b4501360268177022e140c09e41779276425c28e416b9b2a05ac76f411b82363ff20bac5030eb9017602e926482df2524193415d93b2223a0aac9a91161053e03f86fe8163114c0584147aaca238a09fc1d7046104be2e6825c825b028c5e0412788263082090c7ab021f53041419068821b2314413410780fe4632078c5031e26263caaa8cd30a7103be078810d020e0484087806d01de2e7c36e8126821f048408380ef173e1b745a6810f025a04bc5d18623023204e611d888e825f170c5cf8679181a0cbc7e28e650cc62a5c2f38b0d00cd04b609080ef173e1b74a55810701de2e7c31181dd1745043e087836c824f2be45d1412183fe03bc4b141198dfe21b443987ab0e7a01be834806f27b1043e0778b9f0dba043c5d1810d056e041c6068461111d04360778b9f0dba0432087c0ef295e2e7a083c0ef173e1b74083810da6f62e72083c10d223a043a080c9051e7903be36988f511f204645ce80ef164607a429f86df032a2d340808ba706ea1cec5d183b11706457c4c890f921c2152c459410191f622bc08c8b9d01de14fc59186df17460dfc314814081df23ec08080ef115e043c080c07f069e041a077c119173a057c5d1807f01de0dfc9f1810104ee014a077c119070e0dac07741198242046408741218232043488e411982420464344812715da4e9a093c1270e562c8a025c6890dde3e4c025412782321a249ca4119824e04845d181ff0b821bec369811921ba0d9c42b8b4d27b24d5432b93d323f5049e2448b22824323ec457810d12f904660ff86d302be2ce4873886f02324c5459141198da60a2437994ab0d6e1aec5f340ef821e07fc369815f16722e740f486f30e122184a5587cd10921aec077410d821a043e4908ba6821b0fb436985c3021a2adc0878b73111e08ec084410d821a2dcc087c4110c9d043624a810d021e53046718657111e01745d386db0da609045e480da821f223c11d85c3174e1b4c14189470e120a943e6837f02ca2c8c1b48fd51671043644785c31aa61934120836914e504269b481f11ed1041e9f08ba682031b5492a90ef174a04042fd80c4820319645cf865711f6193c4de84470fa603d6281868a81e342bc5d240ef93c60beca3f40ed889a277476040eb8cbe188c85640d796a63aba06acb5303d223b2060c36b06ce0af2058cf9f1f3611546d840698b46131475940639aee2f02029c0b1008e018c0298a0e80c701a444e804700c628544578a11215e52b450b4069a15e285c0238063142a0b940ee81fe80c7018c0608069008e16fc1b794ab0dbe27fcac18b0914050306034804703fe188c03d8a1080d303541cd4047a15e03040778a15142e011c50780eb142e3044060889d00d2285c0238509141d035606a80ec80d303040a28068818301a40588a071e8a03c406b8fcb142e2f8c1b583ed0181035e07880ef142a286450180f5142e1b6c222807f05ba035c02089fe81eb280c7a280ef142a2864877941b13fd03c60778a151e8a28640788a110cbe03d442d8a0281eb28640788a110dc23f2ca558a1681e328640788a031f524f8450b40f181de28547a28a1910b60b7432b9395132227fa060c91d13d902c68578495142e011c50780b1018103be0778a0500c6011c2a68a0f005a2832077d0af142e011c507802d29ea0e6a034ca0f008e018e8578a1680a7018c023c6fb00d21bec0778a19008e14fca37807f01e1011e36a8a03008e285431482dd1f41011e37d80ef143222740238053140e1bf439583f713fe1a0450240f1aac252aa023c61f008d01a650b8069143203c450880f50cfe285432b81ff05ad03d68b181ff02be1b4c506873910da1bfc35c854d0736))) (q (ReplayFast.packedGroup 6 0x280432340678276178c0098059026e1d94a2386d90826178c20c86f5063e4e941a383bb078e0d9c03386551eb23434a31945480cf104c20c83ed00ce02044f989d881030adc5b5406781de00862a78052802704ec01680e70042036420c85e30025008609d876514c1004e02c813b103e09cc09b81130efe112c2d89239068e37ec84a8f730bae04ec089936b113e124400981ff0896008405f4013976e2dac0968625002602f404a844b00430f241a340139ce23c946fb81630165002e033808510da002c083891700ce0214436800b029e1b744808021001b2c540bb400b80ce027404287dd11ae002c16e886d28521b7c37f8623120218bc01089172a46239a005c08100ce002c006804f1251003600589310042019c01689250a9a150c48d8949123d002e042888d10da0084033809d075e1bec36f86ff010e0dd498b8657001617bc2fa80892982198c1a380128017021404e87dd0f7a008431c800d001602ec05b80b90cde213c8a0917324260c4c58381488113019c042886d269623f2043c067010a21b436f86ff010e24043138089004202741d7891703ba136c47340898146019a043c0670146021c45789168103053403340378a96014a010c0211bce057a010c067013a0c9c010808b011a02bc4f0810710da1f141aa89390f06270401b89db005a26e471280d6806f019c010809d064e02bc4f0810710da1eac73d4021815e019c193808f01120084423884b10de201c083814f13961b7448080370936262a01bc06725fa052c4bc8547134100860578067064e03744808021015a3a943d389ca8043019c19380af01ba24043698021010200dc4e5887d020d00de03383270dee07fc047808d0b824abc12f80e105fa00dc2e78e4b202d038603381ff013a0ebc047808d224e405c76893230ca900de2e0803712fa4abc03383270dee07fc043808f011a0bf48dd8513143608a480b40818042019c04e83af064e02bc06e89010116023c04689c5130e279c2e081070c8621b435e87c5102e41ec040899513590086033809d075e0c9c05780dd1202022c0478021138a279c083886d0f8a205c04082fd23a6142c4d68dc114c22662010c067064e022c047808d01c21adc35e86bf029e21b43e288170ad20d5c478802111b50386047808d0c850376047808d20c503560168076815f03540338327029e1b74480814701ba02bc17e806701c2027c09f40e187ca298499740dd8df64b7c342823f265d02be05781530116023c044808d1c56093c7a540af80ce0c9c37992bb015e038406e839f044903860c992bb0536284c0179471067d02be95d829700ce0c9c0a786dd12020c2405780bb016e02e4045808f01c20e7c34a8d9f02aa3d1c4f78ecf085a14bc7b2415599aa4c3c985415380ce0c9c0ff86f3011e02340c9886b29b6335480b4147810e25c204ec8df00ce03540a3814f0a7e1bfc04e88fc828f019c0a388df0116023c04686b90dbe1b6c36e890111ae01fc47889170f46260ca3786570afa057c40c856a828f237c1b38067028e0536369808b011a235c46d82f31ccd02760338bf9047602720a3c0d500ce041c48b856111bd04fe4db85511169035e1b488d081ab21bc4408066815b019c047808d1c7a041a04ec0670da60224046917c810b1ce403340818116023449e8355129d019e8578912809f0da40f4404d8c5204b2024c55100a5006e1b3801b00920014272824705d21ac43988a5509d619f40428bd504f101261b5801b048e0ba4382804d0d62035403382e900a2136c056808104462b5419a804f0ea20122040c09d212e020466e881f01ad027613f875101390356382824705d201fc03384db015a0314149809c80cf112c8fd405187162a42027c13f29bd013600d836b0e0a091c1748731212e45fc88e804d02ce0a4c09d80d51d4e3a8c14f8002804f0e2c556401b80ce009c239804f0056006c03e82450add013e03382e9004e425c07f897d00a209e4a16804f11520912028c051004f019c174828104fe232412a807d115e3d643058605004e0f3c45281d5042e511c42040279dea009c01c406785d21ac403387312a6643dc09ec2e901220532033c2e902a60ba4382813d02aa136c07981470106019c048856480cf099c0b5808308d2139403383f123d505ae17483cf0d621354a34415582aa03fc88c415585d2054e0288278828f2edc0ff809c827b13dc34e412b87b64d02093c34704263e4401481e914e104563738b4281f335b409640edaabe52aa018c137003b00740a986f908ca536a014ca4915150076076801d02a60c0437c8338803b1be40188029003a00bc23e815329b6131c18f80ed027603e408a88c3005a22bc3894115805e53ca07cc01d005200c428786f9063e2264017847d022a03e400e8031063e4e5421240f9805e1064a7940eda12e0c0409d844b02a61be4a6d803100520074017847d04b60cfc0f28c6f04f502fe02980958bbe05aa03bc09f0de626a46a48095115e257407686b1297e03e42f285ed017e1b340a98077067103e604a8155135235244ae80f901fe1ac432b94bf267a43bc09e92c1024e0bf41cc934906d220c43bd857d0b3e16dc2f1816d08664bec4478237028e29a2093c095115e049c09541479542159c540412b8256027c04a88af027a3c5c6ad412b935202546a4895d297e) (q (ReplayFast.packedGroup 6 0xfb42088ab5093e2dc205bc62f0a8e1cac5f940a9813653d40278ab5007a18bc04d800717363f2c438814b018a2dc411d9369177a02a492a409b83d22e42048c00727c22e6a01ecfcb172e2e640f48b91005a05da006c0e9009d002e18481e9169e0c2437d800d0016014401e80910b62049a048c0510c4e4844027403d80160c2401e400b80160c240f48bb080231534027400d861207a40058bb106120c9c006830903d22ea2005c6df0da6463c184832703d2002c048801105b2485c5d440118d460dd431c830903d21b7c8eb80412852195c3ef87bf00220afc18a82f11752026c3af832b009d004625b83750dbe19bc427914122e620f43198553016e073c0a4801105ee484c86540b786260c5c17a921281231b4c4c883750122028a04dc57d0f51002e184800b0136013c313872a81370dd404f86fb09ca04b2005c6df03d21cac55c837514e22b9c45087dd0fbe1f6c3c187bf20ea1c442fa866b0cd21cbc18994a505ee073c07785510a86160400581490ede44a40be8df5258a026c09840afa792013a04fc6230dd902463528c128067183482a80330899013e857804e811f0b7485b404f96d601ec0478b6b009e02fc5b5408f96d602fc5b5808f00da3cf401691fb0b861b4c2f2938507da2abc48e8b5a811f023c5b48b6b0da602da047cb6b0da621f45b58b1b0dbe1bfc5f1808f08321112047cb1b0dbe1bfc5fc823b17c60fb42e186d3011e2d6c0848aae811f0dac5a2404f96c6013c0a140818486223a03dc0bf064d0146028817680eb19e474880e080ab0154111897080ab02fc8488327162a1bfc495897080a302fc0288369000e14c2028c0bf00a20c9c1bd897080a302fc193803d00a252ac58a837080a300b437d812d0b86031411d86d317c6188c03d83ed16ee042455d403d83d20c9c062823b000e1b4c5a78ab916ea0aac16c82dd297e028a012c5b90b7a34aa00bc2f9011e34d472a4007800e005c012803d14b60e3c3d180d52b06027c1a081eb181e4c6c1f2403d86ce005c03e803d0097133c4a2403d800e005c1b3807d00960dac0608051007a12fc27a841100aa223a028c007002e052c26e83e48097138c2b24025800e05941b38007111e001c1208007002e009420d95650a1e267a012c0170836001c02585c30de21b44183822b1f8a2a5ca6d4017802e0d9c012807d12e10096ac18017817e001c01280510b82005a028c6f1000e223c120836704860e6c03e83cd0da20c1ca238f12804b0304003888f06ce222c37885c31466048c0b289c8802f1f44069400786d602fc00b8007004a045c7488564804b005c00395230a7e1624076401783fe005c012853f0999009600b807514b61e8c34d86f3071e275c012834100a101d60578025000e03ec06486f10255009600384e52b06005c4df800714ce01d42214017800e005c1c780250b2a111c29e925709cd009600b838f0a7e1bbc0ff800709064844281805d0189005e37787210cae0de41b380c1032207fc84385010a7e0b5c09e400786ce0204003802500fa13ac2b240078da61bec012853f002e001c2c4918e8103009429f932e804b0e3c4c19583004a0244040897e8123560c3ce87a2804b560c3d1879d0682024200bc50106ce14fc09b868903fe005c09f80250e562f3209fc1ff0e5624b2012c6d310c2212438487cd05121654012413d961e34046248f2b1a5104de8b180178a0214fc09e8389002e1f5409b413d802e1bbc280853f0e421a2409bc1ff089104ae281805c8233182430386ef09c2206c2cd88b8821f1c84271889a820f251c2f840c7818e22fa02ac055086d03de1d2865528c50386358834b0e4103762d2934681a7034c077854d049225245b240d38da607fc873886f017a0dc437f40c7947a0a9a05ad54501c620e435882c70e410166016814b135253d402c80c709dd01de20680d280b3016437888af005a01dc1c190af01ba0bac07f80b481bb26a43f285a901c6078461240d9952603dc8e185ec80b30164209802d00ee0d9c03e80d9115e15944ee82ed01fe4cf447488ad0bc6302202cc97d06d600b41b380dd00ee01f42b28f530bda03fc86d80590e61037636285e480db170c2f2806d292e4bdc33c8c0d0b86559401686f1086201dc2fb94eb059a0e8c20e8291118d03661c88d4a81af1b6c16e811927c6057a05fd091017b02fc05e81771bf20fb42d8814f0d6e01fc8c68a3f176102fe05e81770b6201fc8c694f516da154c05e81770b6228b40a740bd806e02f403f918d171d02f605e807f029e05dc499830b22c502f604e80bd00fe463405f871900fe221a05fc0bd02ee00b403f918d0b2102f60bb802d00fe053c35b84e50b62005c26f832b0aa6180451f405da16601742f485208017002c80c40bba45e014a05cc213007102de8f988611cd2195c330823b021d02b69368b9a8093012405680b3a15e2e62057c341027902b65cb8b5f013b13940bb409790e24372024cb9b215e2e645af804903fe18a4311809717222e4c97e86ef128101268578b99013a0124154409da15e52ac5cc409783fe188c3448b92812b0b2ca55408f85f216341508fb481170f8c04b846509423764045805b0256221400c8e68811b0f8c1f4861a8117128491a4089897a3002043c6e3252501e62e48078810b2df40508ac080b30164033881e8103) (ReplayFast.packedGroup 6 0x2b5444b80ff009e00cc951800f0161016630180590de2505a02cc059297e15b4082894c80b349b402c4071831e1d1c08f90d280b3038c06d807115aa013c07380d702be01f408280e900b247ea074c00b0c4252d49f8407d80e213440718ad500f9036e071807109a22b5407f807d907241949254071a4da02ca007ca71001e18b2028d26d00a22cc40af405181ce035c31c85bd00e201fc04080b705e601f437892d700f603a42be805101ce035c37285bd09f626bc041c36b007901f6040807f05e618e405b807100fa039c06b85bd01da016400589a90de2020c074804f0b3e001c06d89270131036e04080e701ae16f41b5810f007a195c06d92528107016417486f10aca140c041805d04f501c6038932701ed01c604080e701ae16f431c80590de24b5c03f80b700e103ee0738663297a1b142e8874a81db03ac99380e70cc60e0c1308233297a057c07682e901ef01fc04088c1012d03b607580e7070609843318233297a4c9c358865702be039c06b80b711b103ae073933d0a5903a638f87230cae2af2073c8af0e6a02ca071cb1724da00b400584e502be013c2ea820122c650842d880070cae035c31084df15ba10ac04c40dd805a040c56a8f3d0429002e0058bae804b002c01240858016021206dc00b0229018e00580628053002c01440238016008a068c00b01a1029e00580a681af002c5db40d380162e92064c00b0c390316005955c8183002c08e40bf80162d4a05ec00b0f3d02e60058bda816f002ca2c40b380162452057c00b121d028e00586308137002c4f2409980162df204bc00b16ad02060058b4280ff002c596407b80162e32036c00b1a4101360058bc4808f002c571403d80162b0201bc00b15a50056310804e801b002c5e280150259002e01b8047009a003400580bf1649003605f800d02de00f2028c59f000d00de01e803700a20134517405189ca0da4006804d006e014459d88ff013201b44b88bb080db1b4c52e4051809a2d3c023c0bf001a00f4ab88509015e3c4c4c7836b0d4e031201bd4f5001b0144026800d170a152c023400d80da0034062823b0102170c03f86db0da652ac5f183ed006e01ea006c08100fe026c651800d01450206490807f80a2218a036c05110c601b405180b301021b4c1b58b4905ba03ac5c392af0476035c03f8991163d0206059805100da020449080a327c218bc0278369012d020651480b30b1e248404080db0482223a059c06d00a20dac0268b4f1762028c05f8b2506ea14349f0406d809a01b401689f080db0dac026843f017e01b2057d211007902b64c980dd01c502a602c81008137136c01e406d864e170c036803d1f8a026a04ed569000d01562b98006809b02740bb80550099027e4cb86111035027604e803c809b02fc60586fb0099026e734836901ed01ee5b78109156501c61798be680df46ec9a040658402001a024c3470171010612082430b863d4454a92f714c500f6027855300a5005632d815e802318940274007a15e00445cc800700822e6c0bb8b2111e60a2a003c041173200445cd805100b20c241938e91002a001c4578cfe800f0054003804100222e6c5cc805107622e4a00ac00700222e6c0208b9906120c9c1b4804900ca005403886c5297a0a0c03787c7007a26ec83683f7187500f601e8b4a80df2e649b8806580222e6c0208b9900a201645c8401180822e64003870b00de0c9c00880651721004603d800700822e6401e806f064e2c841798b4b06d22a545c9934b0022420203dc00706d22cda037c0bf17310106020807b173101065cb8041173200f45a5817705ba0b2c0a04041973201043148b90808300f45a58b9700822e6459080bd00fe21b443987ab0e7a04e4037404197320204ab28041173601444478241021a001a020cb9706ea2e6436f809f05ba2e4c9d08041255e1f7432b823b0241025e2e1888f1f8a057488e8241058902561fb84e5009d01962e18106807b0dac003c00700a5004643a87e110da1f148cf829d2899001e008804f0166001c01e9211018a039c5c8403d8166152c5c04007816607a403f8095000d004685785531731001e8578007002205dc634401181de2e6400880bf0135004601e806512920042032c065007a025c2a18af4812f01b44388543017e4d0c871403d807a0c9a032c007169603bc0328b9b009215349368b9880cb03bc55a81f300ca2cdc04b88711809025e55a8065166e03bc0f983730e16001c87783a51642084c542406581de2ad4032809701522e5c0af80ad00a6001c5a5837503e62c4444887db172641d42e493170a9e195c05740a9956a019404b800716962e5c0f980a9076a1f6c83a926d27b62e6a054c00716960dd4056406580ca2c8204bcab500ca025c6858cfb0aa229fa04bc0071696025c054887126c203ba054c8710bba300a04bc049063a2e62032c0bf00ca43bc5804065817e019404b8007173203bc5a585dd0daa1b5c5c88b81028a013c2a78046812f02fc8778d0a80cb02fc3858065015a342a032c0bf00ca43bc67e4065817e019405490ef012d02a61cc87dd10ae37540f98b0121b20b7432b86aa80cb001c8778c68807b02f404b886c800f02a45cc800717361b6c032803c81530d0c01ecfcb007a2e62048c54f009d00f601e80a901363f2c4388861100a02dc027809117c6)))) (q (q (ReplayFast.packedGroup 6 0x23aa02ac037044611ac20a846500aa056412a812f0c2a1abc6b4827e80ab104c9088037082a11944e7932709d2135420284e508d6088c1f680710a3e01546ec824716f636fc12a803502220126024805280ab023c02a811300fa09643c8407184963d440af8861013220149f940478daa036a01bc0b1011600dc0608042806f00dc058800f009900de01b808b01dd00de058808b006e031400a84190182005401989190e1642741f68071008e0262038c015267a00cc4c280d7012e02147ac82e91a8e12fc3508d0d01aa17e40b28a5101fe34f2023c033130a1c2c432891d100e011c24c8f5900ea11bc25f86a106ce01c2062c03701620fb420992110132025c908800b0daa0dac06340378162035c1f680c5006e11ac20a84132422088c06e8159001616e49fb8bdd0fba01fc12994b505b2038e9e1805281bb4c9c06dc099018f021446940378162005420c80990162005420c808b018200cc9f58223075e1c2c4c280dd1232031c20f933d079a031406b86e107da00dc0af8dd9126a1994444857d00a9031e01e808503e6350a01bc3df123a00da062c37506120ebc38580b101ae022c84e80c5002a10644c293eb07564cf413080c7097e1e7427780ff068e09fa062c0b108264c9c51d40c188262692058d09d21de3c4c37581748117022c2728413215e010a045d0af01ae0054008802d0259005606b8015001500e684b804f0446014c05880c11bba12ec1ed924921823c4c4c78503018a00e4297811108fa022c43c80551bbe51d44a140c58a06263c78985b3033e21e423e404f80a6425c6f1804f154e05a40b190390b663abc78784bb07b643040cf90430a360444018808b034e40fc02a855f1eb5025604c802d012a002a000c14b06ce0094040804d007a002c9938d030f0e0314044817100010316a95802b800a01fa013c007012e00f4013802b025a031426c805301b6013443d9075015e4b5403f80d70dee03c405a807a81b7133c059894480b7016c04c40c59ee60214013803d0e121e1c0d281251e26029a015c03d005a137c272800b01320214015849f10121e1c0d2809d824a3c4c05f4025801a0092022c07f008a0202013c09d005a002c01380850132139401588d2813b009c04c8007012e0274026803d025a21ec83a92d501ae24741f68df907da03144be800a804f001c04b809d009a079c01e80b309c2137c09684cf10c221ec39e907525aa035c057807f004e1bdc1c380db05b225fa06dc12d0d56195c309800c815f01343718711011230a4050c36701010276059805b0096026202dc98300fe00f40508045273e0202022c065007a05c41a987cb0f0a068c2d880be800f00f406d800727fa04b2003c05b010a0264003803d015e003c016804d00164fdc68188610fba1e1c40280e303420694870816d02160dbc0e4837306ea0ddc040807f216a0ee414182db26d21394022823d00564dbc2378ec50139039e32b94010e490226026812d0cae003432f80d70112219a02dc05b025a4ff4071c03d01b707b4029405b89be001e01e80ef01b6020400380e310f64b3440a812501ce04b4007804d00b61604912923f117601ea02dc0e900b60152074c089030d039e07785dd0079038e01e80ef20260262070c0890139001e0b680e100b6001a070c03d01de07cc86e87dd01c2375409640e1807a07cc86e8829001e429402640db807a03bc0f990dd0e121f743c380db28ca013206dc0ef03e6003c034812d01320edc16e8af7069a4cfa027c459009d035622d804e8183115c02740b58a92013a058c463009d02b6315804e815315742d540938aba123a003c575000d023e2bc80068113121400340838b1e001a02dc50b000d00c602d803080fb024c0444079a15e02a203ac00f29b901ce28383ea80e3518c4ec406980d201648fd4069a42200be03d8eef01dd007e040887b102a41d400f80070726020a00fc01f01ae2c0c977401f890a172403c83f9003e00bc11a869280b303bc90880218042013a028c0b702be02642d88051000e01640294051825a420c23a884b108a190440e88570d6a158c355857d05ba260c04b4025809a057c04085cb00fe02dc0af808100a20204096815f009a01a404b80b701660d440124069811e0dcc359830e80b31bcc31c850514a604b407780b7057a016403486570f46025c16e81f507721f749fb9395001501a6926823f00150166096863901ae018c46c8d5900d21a6c6aa836b05ba025a028c639001a013409680d70d2e1b8446c8d5d011e0d0404b4033801e3cf2015c3f7009d0096926800a801f003c02890ef004a001c0078b31016e014401580b302be002c99380e701ae16f48e2927d0cae11d403980988057003c0154025801e0094015c0d500a100960078051004a3cdc01580cb0d0e13444f4800f00a21bcc012844100663cdc01580cb043a13fc343871d1d6612345e78329063604a2019c00f004a01443798f3701c100ae37984ff0d0e02b2012c00f00a2035400780510de601d434380e72ac635247aa89e90d5e134456a80b501fe43bc19080d70016009406089c2801f039c02c800f0de60354abb839905fa08749a4835906d20e5c4f48070801f016407380fb06d21bc4a0b874b06060d9c007839d17960d62007c0e70e9600ac07086af2a8a007c8ec80eb0d32198c07180b509a2) (q (ReplayFast.packedGroup 6 0x2c0af85bb0166011406b801500c604b497880b70c7d011612d8741026a1fdc488807317d60232020c0251e2604d409980270016140c0208df9080a0fb405980f505fe25a4022800f26f203e406b40458166002c12987910087035c0af80b701a24932020c6f907c23c4c01281350df2140c6fc8a5f0bb614ec037832d01f900c61b58024804f0da4012cf13006237e2008c1f51809001636a85d5025a0b7400280431f4100160028099025a4fdc3ee86d510f6210c16e801101c603ba008c065162a49840af40058022001200fc6ef01ad001636a812d009a001452e8096800b0d24012804d0daa04b400280ef00b2007c03d400586921b5486e888d004a01341b5803d000a01fc1be80ae802301a402080690daa21ec42185950daa04b407389e310b6057c03580c8801b01a4096800d0afa011496b86f10e3e1c8c32b836f004e0dac8f98096801b004406b87b100d2004406b806501664b5c006804908de1e640af804b012e027c384807f0f9a45da025c0b3023100461a48069025a011496b801102be02dc2fe401180ca003496b80b3009211bc26c8ee90022195c42d804b012d01268468064808b16c4034403f809a00b401f802706d2011487c865706d64d8c04b4045809a1aec37086e30092035c022807e808f21ec83a90e922be01fc35d86e101ae0124022c76102bd00fe01f80418002025a01fc00706e600ae1b48080802701fc1ba8096801b13ec03d4003898a024a000c01900020dac00680031f9600ac007805b00260dbc06680cf0a6500ae7e5800106d6000c029803f009a00b400d93270682009c02a807e80333f2c000815f00a600ac026803f005a006c9b6800b0032028201fc367004900ae00184e11f9600041b5800d0027260c032800f02be02cc03f812d0b16035c2de86590e2a0282000c36b1f96000c00280132ae2137c03f87bb06ce02040268001011203840b68086802700141b58f7306d6000c7e58085033e029a006cfcb0079000e7e58003005a002c007802b001a0d042be803f013201fc026801302be020c23a804106d2020493087c90185010604c8095005a021424e88031002202c40a949f0ac601ec27c84e515dd004e04a8099005a002c272824706d6035c00a803d24fe20dc403849e800716541b58fcb0166011c015800d06820104029803f010a011496b8f730a12000c009817b2736191c4e3911712c2350a022cfcb001a0d0403f804d0afa011402ac37d0141011e2ca83671f9600341a08047009a01fc1be8080808f3f2c2be800d06824c9c022c04d27f201fa015c36b09be3f2c006834100fe16547e5808306ce000601e804d010230a400092d6801b16541b58fcb00a6006c006800100f6136405a400d8082003406680cb041a0f3c1b3836f1f96014c00d836b00560e3c0428044805701541d6400d80820dac7e58053003615f4023836f016617fc052804d015602146a28e6322be0034371802a808f0dac01f83cf0156079c01e80851a8a39aa020cfcb007e0b6417382e1008e0f1c020836b015600f40428d451fea1c243c381a50346079c0b6805d1d0e0d9c1a6808080bb02cc19d4055800a0092020cfcb00821bd4078804705ce0dac0558070808f24bc1708fcb0166206a020c041077a16fa020cfcb0082011c02e805501b23f2c1b58071810a029a02ac0d700aa1364008405d81ae30b4008805585d204b2023c0411f960b8417382e9008e1a7c02a80bd129244741108ee880ab0f1c8224047808200fc023836b0b8604ec6b88eae808f0ba47e580bd0d2e00fc1b5813b1d8501067e582e905b2035c021932723de01349eb812c807f3f2c1b5809c806f130c04940198b7600fc1a0807e8013263c02080370b821034111864b008210640048037082605ec9cd80190446011c02a85b117b20eb202ac41300ba00dc082810300a9017600c8057868e00e202ac36b079e4abc0338f12808f00240208419082600dc2e084f109761ee2020c00b008202b41f68055001602b4908804680ab1194202846b006e088c413812f04aa18541b5834715b50106004812c8033002400c80c115fa002a00cc037082a101423282230a061bd43cd8f130222256401a90f30cb900264c7805700aa00dc00486f500ba00642e0899c8033015402b800900ba00dc37a899d006e25ec02a80570012017437a800f0d4617bc11185d5005a103495780a327d626148a584ef17ca267c0209479107a0eb407280ff0f6a006408d80bb04ca02ec029834702b60ebc16f950b05620acc7e9405d806e1bd4281822300ba10342e0896a80bb140c0078037044635ec95184250fe625644178951063225ec3418bbb27d601740548157223501761ae808e80934c9c8d88080801300dc2508f510832137c20480570012246411186f500ba096412a84d1006a0544029909700920ba47ac92c1126e1814a23823680bb00dc02a800900ae10642508f510016057c2dd958500160174174893716f101761f683470c1e2f7202bc00900623c4a004c98f006e1bd401b805d04aa096c12c822300f20154007805700a6425c0388425006a13440a8813302fe0da400481bb04060d1c05c8aa280e30da4a87405d8a06088c03c8055006e01c425d83db21821fcc26f909700ba09ec3ce895d28722ca419285cd0fee05440bf833080e300dc7c6822315be) (ReplayFast.packedGroup 4 0x5400c90af068e004c00d8013009e37e200cc019002f004c00d90af002600546fc805706d6005a00cc0190026006e0128052802f00240098a4680133c4c00990af0a06005c029801d006600b428e80670036084c01480091f2100760a58df9003a42bc0098015018235a401c401da15e005c0098df90012019c02784ec802f005c009866c802f044400a850324ae01dc00b8419149a0934a3a911707b243ec06f8faf0951005e0098015222e10bc9f54013a9ea3c4c0098503002a269a009d0af01ae005c011801d001e0054857800b0daa00ec0268097002650140034023a15e005c00586d52422000402980ef007a02140f788650f0a174a00bc36b0a06147c0998df9080a148c857800b242202cc01a801d001e0da436a8015068e02e400b82d92126025a00bc3a5002e089c011846704fd005e9048281045e03cc00b401d9e26005428189a729ea140c28e90af01ae0fb485780f9001500568778015114e3c4c0138133003a37e2013c0151bf2103405989a2804b02440774015a1de3c4c37c85030016009c0128133026a010402280b3002a37e42d8840910221e940214015804e00c40298015264e03bc040809700220132022c41b016625a200ac04124223c4c01281350266009c37c8503001e005420d93af12d100560079211264e))) (q (ReplayFast.packedGroup 3 0x3bc04b806502be026423a8013069202dc00787c300fe1bcc3088bd300364b5c6ab8051000600dc00c87b71d3d006e32090c706de006632b8659003e1c82002c00f000a025a00ac015002f0004077401581de004c1a4800f012e001400585c300ca39a488e81611465004e040800786d20d9c004803d25ae025c0038013001e165409685dd01dd004e00492d7012e001c2be807b007a01343848aff0fc21e1c3d7888d232e01fc009812d0bba0b748638dd501de0dbc041805f02da066403090b48027002403d803d00a602fc0f68545034a03bc26f8084801342bc004800b002600540568017025a137c01080d2802b) (q (ReplayFast.packedGroup 2 0x4b5c04b8a5d009900161b48081001e0014006800a802304b4007c00f25ae025c00990dd0fba00541b4800f009a4b5c04080ef0022014a00ac0ef009a00f40038ad70101004e04b92d7001e0134003808106e6003c026802d007e15f402340038012000c2d6802e8007003c001809b12e201b2001c015002e) (ReplayFast.packedGroup 1 0x10af001200bc0008003000e0db2001c0050006013404b83690022020403d8afb0b4d001600880050056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38273 : (runProg 6 (evenMask 217) (s38273,get4 s38273 0) p38273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h22 h26 h28 h30 h44 h46 h54 h61 h64 h76 h84 h90 h94 h104 h107 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s38273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3671,Z7637,(R u1 Z3 1)⟩,⟨Z784,(R (R (R Z4785 u26 26) u76 76) u90 90),Z784,Z784⟩,⟨Z1735,Z5472,Z1735,Z1735⟩,⟨Z2635,Z6886,Z2635,Z2635⟩⟩,⟨⟨(R u84 Z183 84),Z3876,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4881 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1902,Z5659,Z1902,Z1902⟩,⟨Z2857,Z7056,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4295 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),Z5034,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z5825,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z7240,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z629,Z4532,Z629,Z629⟩,⟨Z1577,(R (R Z5374 u26 26) u90 90),Z1577,Z1577⟩,⟨Z2404,Z6742,Z2404,Z2404⟩,⟨Z3447,Z7428,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3752,Z7699,(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R Z4806 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,Z5509,Z1759,Z1759⟩,⟨Z2669,Z6906,Z2669,Z2669⟩⟩,⟨⟨(R u22 Z267 22),(R Z3996 u76 76),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1082 22),(R Z4899 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 Z1951 104),Z5685,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2877,Z7107,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z431 65),Z4332,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R (R Z5319 u26 26) u90 90),Z1372,Z1372⟩,⟨(R (R Z2186 u108 108) u122 122),Z5850,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7277,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4587,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1598,(R (R Z5399 u26 26) u90 90),Z1598,Z1598⟩,⟨(R u107 Z2440 107),(R Z6777 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3519,Z7476,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R Z7758 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),(R Z4832 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1794,Z5548,Z1794,Z1794⟩,⟨(R (R Z2743 u54 54) u61 61),Z6950,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4040 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R (R Z4950 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z5703,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z7162,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4422,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u84 Z1425 84),(R (R Z5337 u26 26) u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2253 44),Z6029,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3341,Z7314,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),Z4679,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,(R (R Z5415 u26 26) u90 90),Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z6812,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7525 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3833,(R Z7821 u116 116),Z88⟩,⟨Z969,(R Z4849 u76 76),Z969,Z969⟩,⟨Z1834,Z5612,Z1834,Z1834⟩,⟨Z2831,(R (R Z6999 u28 28) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4264 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),Z4986,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2071 104),Z5769,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3029 57),Z7203,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u44 Z553 44),Z4476,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1487,(R (R Z5356 u26 26) u90 90),Z1487,Z1487⟩,⟨Z2313,(R Z6665 u116 116),Z2313,Z2313⟩,⟨Z3390,Z7371,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),Z4719,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z5446,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2586 u54 54),(R Z6845 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3619,(R Z7591 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3679,(R (R Z7650 u28 28) u116 116),(R u1 Z7 1)⟩,⟨Z799,(R (R (R Z4789 u26 26) u76 76) u90 90),Z799,Z799⟩,⟨Z1743,Z5488,Z1743,Z1743⟩,⟨Z2656,Z6890,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u22 Z1032 22),(R Z4886 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1914,Z5665,Z1914,Z1914⟩,⟨Z2862,Z7062,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4301 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5040,Z1341,Z1341⟩,⟨(R u121 Z2119 121),Z5832,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7248 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z641,Z4548,Z641,Z641⟩,⟨Z1583,(R (R Z5378 u26 26) u90 90),Z1583,Z1583⟩,⟨(R Z2424 u43 43),Z6750,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3469,Z7438,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,Z7720,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z4810 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z5519,Z1763,Z1763⟩,⟨Z2677,Z6919,Z2677,Z2677⟩⟩,⟨⟨(R Z296 u86 86),(R Z4006 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),(R Z4903 u76 76),(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5689,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7122,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z453,Z4347,Z453,Z453⟩,⟨Z1378,(R (R Z5323 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u107 Z2228 107),Z5857,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3317,Z7293,Z3317,Z3317⟩⟩,⟨⟨Z680,Z4632,Z680,Z680⟩,⟨Z1603,(R (R Z5403 u26 26) u90 90),Z1603,Z1603⟩,⟨(R u107 Z2446 107),(R Z6783 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3527,Z7495,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R Z7774 u116 116),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R Z4836 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z1805 107),Z5574,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2761,Z6964,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4060 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z4954,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z5715,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R Z7178 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4450,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1447,(R (R Z5342 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u44 Z2257 44),Z6077,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3355,(R Z7333 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),Z4686,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1644 94),Z5421,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u121 Z2544 121),Z6820,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3594,Z7546,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4857 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1851 104),Z5630,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2842,Z7010,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4268 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1226 84),Z4992,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2075 104),Z5774,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u121 Z3046 121),Z7209,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u44 Z561 44),Z4492,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5360 u26 26) u90 90),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6716,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3417,(R Z7386 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z761,Z4730,Z761,Z761⟩,⟨(R u65 Z1704 65),Z5451,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6856,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3633,Z7598,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,Z7667,(R u1 Z15 1)⟩,⟨(R Z806 u76 76),(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1750,Z5493,Z1750,Z1750⟩,⟨(R Z2660 u116 116),Z6894,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3886,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,(R Z4890 u76 76),Z1067,Z1067⟩,⟨Z1922,Z5669,Z1922,Z1922⟩,⟨Z2866,Z7073,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4306 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1359,Z5046,Z1359,Z1359⟩,⟨(R u121 Z2126 121),Z5839,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7258,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z649,Z4568,Z649,Z649⟩,⟨Z1588,(R (R Z5391 u26 26) u90 90),Z1588,Z1588⟩,⟨Z2430,Z6757,Z2430,Z2430⟩,⟨Z3489,(R (R Z7451 u28 28) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R Z7735 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4814 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,Z5526,Z1771,Z1771⟩,⟨(R Z2688 u20 20),Z6925,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4024 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R (R Z4941 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5694,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7136 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z464 u26 26),Z4359,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1385,(R (R Z5328 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u107 Z2234 107),Z5864,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3322,Z7298,Z3322,Z3322⟩⟩,⟨⟨(R u94 Z686 94),Z4644,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1614,(R (R Z5407 u26 26) u90 90),Z1614,Z1614⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6791 u116 116),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3545,Z7506,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z7784,(R u65 Z65 65)⟩,⟨(R u84 Z944 84),(R Z4841 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u44 Z1820 44),Z5592,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6976,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4107,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z4963,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2059 104),Z5744,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7186 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u107 Z532 107),Z4462,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5347 u26 26) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2261 44),(R Z6409 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3373,Z7346,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),Z4700,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z5429,Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R Z6827 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3608,(R Z7568 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4863 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1873,Z5639,Z1873,Z1873⟩,⟨Z2849,(R Z7025 u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4283 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5000,Z1235,Z1235⟩,⟨(R u104 Z2079 104),Z5780,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7221,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z609,Z4502,Z609,Z609⟩,⟨Z1554,(R (R Z5365 u26 26) u90 90),Z1554,Z1554⟩,⟨Z2336,Z6724,Z2336,Z2336⟩,⟨Z3425,Z7403,Z3425,Z3425⟩⟩,⟨⟨Z772,(R Z4739 u76 76),Z772,Z772⟩,⟨Z1717,Z5461,Z1717,Z1717⟩,⟨Z2618,(R Z6867 u116 116),Z2618,Z2618⟩,⟨Z3644,Z7606,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,Z7677,(R u65 Z19 65)⟩,⟨(R Z810 u76 76),(R (R (R Z4798 u26 26) u76 76) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1755,Z5499,Z1755,Z1755⟩,⟨(R Z2664 u116 116),Z6900,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z247,(R Z3976 u76 76),Z247,Z247⟩,⟨(R Z1074 u86 86),(R Z4895 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5681,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2873,Z7084,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z424 65),Z4320,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1366 u28 28),(R (R Z5314 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2161 u46 46),Z5845,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3255,(R Z7270 u116 116),Z3255,Z3255⟩⟩,⟨⟨Z654,Z4579,Z654,Z654⟩,⟨Z1592,(R (R Z5395 u26 26) u90 90),Z1592,Z1592⟩,⟨Z2435,Z6765,Z2435,Z2435⟩,⟨Z3503,Z7462,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3787,(R (R Z7752 u28 28) u116 116),(R u1 Z36 1)⟩,⟨Z859,(R Z4822 u76 76),Z859,Z859⟩,⟨(R Z1789 u43 43),Z5531,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2719,Z6937,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z309 7),(R Z4030 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R (R Z4946 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5698,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2940 57),Z7152,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4407,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1390,(R (R Z5333 u26 26) u90 90),Z1390,Z1390⟩,⟨(R (R u107 Z2238 107) u108 108),Z5871,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3331,Z7308,Z3331,Z3331⟩⟩,⟨⟨(R u94 Z695 94),Z4659,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5411 u26 26) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6799,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,Z7514,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R Z7801 u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z950 84),(R Z4845 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u44 Z1827 44),Z5605,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2826,Z6986,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4256 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z4967,Z1182,Z1182⟩,⟨(R u104 Z2067 104),Z5752,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3018,(R Z7192 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z547,Z4472,Z547,Z547⟩,⟨(R u94 Z1475 94),(R (R Z5351 u26 26) u90 90),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u44 (R Z2266 u43 43) 44),Z6489,(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,⟨Z3384,(R Z7356 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),Z4710,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1680,Z5437,Z1680,Z1680⟩,⟨Z2576,(R Z6837 u116 116),Z2576,Z2576⟩,⟨Z3613,Z7582,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4867 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1893,Z5655,Z1893,Z1893⟩,⟨Z2853,(R Z7043 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4287 u26 26) u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1253 57),Z5020,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,Z5818,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7230,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z621,Z4511,Z621,Z621⟩,⟨Z1564,(R (R Z5369 u26 26) u90 90),Z1564,Z1564⟩,⟨(R (R Z2346 u110 110) u125 125),Z6733,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3441,Z7416,Z3441,Z3441⟩⟩,⟨⟨Z780,(R Z4748 u76 76),Z780,Z780⟩,⟨Z1726,Z5468,Z1726,Z1726⟩,⟨Z2623,Z6873,Z2623,Z2623⟩,⟨Z3651,(R Z7621 u116 116),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3674,(R Z7641 u116 116),(R u1 Z4 1)⟩,⟨Z787,(R (R (R Z4786 u26 26) u76 76) u90 90),Z787,Z787⟩,⟨Z1736,Z5481,Z1736,Z1736⟩,⟨Z2651,Z6887,Z2651,Z2651⟩⟩,⟨⟨(R u84 Z186 84),Z3877,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1023,(R Z4882 u76 76),Z1023,Z1023⟩,⟨Z1903,Z5660,Z1903,Z1903⟩,⟨Z2858,Z7057,Z2858,Z2858⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4296 u26 26) u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1279 121),Z5036,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5829,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7241,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z631,Z4540,Z631,Z631⟩,⟨Z1578,(R (R Z5375 u26 26) u90 90),Z1578,Z1578⟩,⟨Z2409,(R Z6746 u116 116),Z2409,Z2409⟩,⟨Z3452,(R Z7432 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3754,Z7706,(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R Z4807 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1760,Z5511,Z1760,Z1760⟩,⟨Z2671,Z6910,Z2671,Z2671⟩⟩,⟨⟨Z269,(R Z3998 u76 76),Z269,Z269⟩,⟨(R u22 Z1088 22),(R Z4900 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u104 Z1954 104),Z5686,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2878,(R Z7108 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z436,Z4340,Z436,Z436⟩,⟨Z1373,(R (R Z5320 u26 26) u90 90),Z1373,Z1373⟩,⟨(R (R Z2187 u110 110) u122 122),Z5852,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7280,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4588,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1600,(R (R Z5400 u26 26) u90 90),Z1600,Z1600⟩,⟨Z2441,Z6779,Z2441,Z2441⟩,⟨Z3521,(R Z7477 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,(R (R Z7766 u28 28) u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R Z4833 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u107 Z1796 107),Z5550,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6953,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4042 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R Z4951 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z5704,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7172 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z493,Z4428,Z493,Z493⟩,⟨Z1427,(R (R Z5338 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u44 Z2254 44),Z6041,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3351,(R Z7322 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),Z4682,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R (R Z5416 u26 26) u90 90),Z1638,Z1638⟩,⟨(R u121 Z2538 121),(R Z6816 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,Z7531,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R Z7830 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),(R Z4852 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 Z1838 44),Z5613,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2833,(R Z7000 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4265 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1215 84),Z4989,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2072 104),Z5770,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3031 57),Z7204,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u44 Z555 44),Z4488,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1490,(R (R Z5357 u26 26) u90 90),Z1490,Z1490⟩,⟨(R (R Z2316 u46 46) u61 61),Z6713,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,(R Z7375 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z749 71),Z4722,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5447,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,(R (R Z6846 u28 28) u116 116),Z2596,Z2596⟩,⟨Z3620,(R Z7594 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,Z7654,(R u1 Z12 1)⟩,⟨Z800,(R (R (R Z4791 u26 26) u76 76) u90 90),Z800,Z800⟩,⟨Z1744,Z5489,Z1744,Z1744⟩,⟨Z2657,(R Z6891 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z4887 u76 76),Z1049,Z1049⟩,⟨Z1919,Z5666,Z1919,Z1919⟩,⟨Z2863,Z7070,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4303 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,Z5041,Z1352,Z1352⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5835,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3211,(R Z7250 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z644,Z4551,Z644,Z644⟩,⟨Z1584,(R (R Z5379 u26 26) u90 90),Z1584,Z1584⟩,⟨(R Z2426 u43 43),Z6752,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3470,(R Z7444 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R Z7721 u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4811 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,Z5522,Z1764,Z1764⟩,⟨Z2678,Z6920,Z2678,Z2678⟩⟩,⟨⟨(R Z297 u86 86),(R Z4010 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R Z4937 u26 26) u90 90),(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R (R u22 Z1102 22) u30 30) u54 54)⟩,⟨Z1977,Z5690,Z1977,Z1977⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z7128 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z458,Z4352,Z458,Z458⟩,⟨Z1379,(R (R Z5324 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u107 Z2230 107),Z5858,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3318,Z7295,Z3318,Z3318⟩⟩,⟨⟨(R u94 Z681 94),Z4636,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1604,(R (R Z5404 u26 26) u90 90),Z1604,Z1604⟩,⟨Z2451,Z6785,Z2451,Z2451⟩,⟨Z3528,Z7501,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,Z7776,(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R Z4837 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 Z1808 107),Z5580,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2764,Z6965,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z320 71),Z4064,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z4959,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z5733,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z7179,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4456,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1459,(R (R Z5344 u26 26) u90 90),Z1459,Z1459⟩,⟨(R u44 Z2258 44),Z6245,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3357,Z7337,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),Z4691,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u94 Z1646 94),Z5424,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2547 121),Z6821,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z7554,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4860 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1857 104),Z5633,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2843,Z7016,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4272 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1227 84),Z4994,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2076 104),Z5775,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7213 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u44 Z564 44),Z4494,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R Z5361 u26 26) u90 90),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R Z2321 u61 61),Z6717,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3420,Z7387,Z3420,Z3420⟩⟩,⟨⟨Z769,Z4732,Z769,Z769⟩,⟨Z1706,Z5452,Z1706,Z1706⟩,⟨(R (R Z2611 u118 118) u122 122),Z6857,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3635,Z7599,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R Z7671 u116 116),(R u1 Z16 1)⟩,⟨(R Z807 u76 76),(R (R (R Z4795 u26 26) u76 76) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1752,Z5494,Z1752,Z1752⟩,⟨(R Z2661 u116 116),Z6895,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3898,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u86 86),(R Z4891 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1923,Z5670,Z1923,Z1923⟩,⟨Z2868,Z7075,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4307 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),Z5048,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2128 121),Z5840,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7259,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z651,Z4570,Z651,Z651⟩,⟨Z1589,(R (R Z5392 u26 26) u90 90),Z1589,Z1589⟩,⟨(R u107 Z2432 107),Z6758,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3498,Z7454,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R (R Z7739 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z4816 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1777,Z5528,Z1777,Z1777⟩,⟨(R Z2689 u20 20),Z6926,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4026 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R (R Z4942 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z5695,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2933 57),Z7139,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z473,Z4360,Z473,Z473⟩,⟨Z1386,(R (R Z5329 u26 26) u90 90),Z1386,Z1386⟩,⟨(R u107 Z2235 107),Z5866,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3323,Z7300,Z3323,Z3323⟩⟩,⟨⟨Z689,Z4646,Z689,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5408 u26 26) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2489 104),Z6794,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3546,(R Z7510 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R Z7785 u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z945 84),(R Z4842 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1821,Z5596,Z1821,Z1821⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6980 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4108,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z4964,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2061 104),Z5745,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7188,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4464,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5348 u26 26) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2262 44),Z6425,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3375,Z7347,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z733 71),Z4702,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z5431,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,Z6831,Z2556,Z2556⟩,⟨Z3609,Z7569,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R u84 Z1010 84),(R Z4864 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1876,Z5648,Z1876,Z1876⟩,⟨Z2850,Z7026,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4284 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z5009,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2080 104),Z5782,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z3057 121),Z7227,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z611,Z4504,Z611,Z611⟩,⟨Z1557,(R (R Z5366 u26 26) u90 90),Z1557,Z1557⟩,⟨(R (R Z2342 u110 110) u125 125),Z6725,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3427,Z7404,Z3427,Z3427⟩⟩,⟨⟨Z774,(R Z4741 u76 76),Z774,Z774⟩,⟨Z1718,Z5465,Z1718,Z1718⟩,⟨Z2619,Z6868,Z2619,Z2619⟩,⟨Z3645,Z7612,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R Z7688 u28 28),(R u65 Z20 65)⟩,⟨Z811,(R Z4799 u76 76),Z811,Z811⟩,⟨Z1756,Z5502,Z1756,Z1756⟩,⟨Z2665,Z6901,Z2665,Z2665⟩⟩,⟨⟨Z258,(R (R (R Z3986 u26 26) u76 76) u90 90),Z258,Z258⟩,⟨Z1075,(R Z4896 u76 76),Z1075,Z1075⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5682,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2874,Z7089,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z427 65),Z4323,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,(R (R Z5315 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2171,Z5846,Z2171,Z2171⟩,⟨Z3256,Z7272,Z3256,Z3256⟩⟩,⟨⟨Z657,Z4580,Z657,Z657⟩,⟨Z1594,(R (R Z5396 u26 26) u90 90),Z1594,Z1594⟩,⟨Z2437,(R Z6769 u28 28),Z2437,Z2437⟩,⟨Z3505,(R Z7466 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,(R Z7753 u28 28),(R u1 Z37 1)⟩,⟨Z864,(R Z4823 u76 76),Z864,Z864⟩,⟨(R Z1790 u43 43),Z5534,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2735,Z6939,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z310 7),(R Z4032 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),(R (R Z4947 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5699,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2941 57),(R Z7156 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4408,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1391,(R (R Z5334 u26 26) u90 90),Z1391,Z1391⟩,⟨(R (R u107 Z2239 107) u108 108),Z5872,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3333,(R Z7310 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z700 u110 110),Z4660,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u94 Z1633 94),(R (R Z5412 u26 26) u90 90),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u57 Z2512 57),Z6800,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z7516,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R Z7806 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),(R Z4846 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1828,Z5606,Z1828,Z1828⟩,⟨Z2827,(R Z6990 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4259 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u22 Z1196 22),Z4972,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u104 Z2068 104),Z5763,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z3019 57),Z7195,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z548,Z4473,Z548,Z548⟩,⟨(R u94 Z1476 94),(R (R Z5352 u26 26) u90 90),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u44 (R Z2267 u43 43) 44),(R Z6545 u28 28),(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,⟨Z3385,(R (R Z7360 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),Z4711,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z5441,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2581 u54 54),(R Z6839 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3614,(R Z7588 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3873,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4878 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1894,Z5656,Z1894,Z1894⟩,⟨Z2854,Z7047,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4288 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1254 57),Z5030,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2089 57),Z5820,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z7231,Z3071,Z3071⟩⟩,⟨⟨Z623,Z4512,Z623,Z623⟩,⟨Z1565,(R (R Z5370 u26 26) u90 90),Z1565,Z1565⟩,⟨(R Z2347 u125 125),Z6737,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,Z7417,Z3443,Z3443⟩⟩,⟨⟨Z781,(R Z4749 u76 76),Z781,Z781⟩,⟨Z1729,Z5469,Z1729,Z1729⟩,⟨Z2630,(R Z6883 u116 116),Z2630,Z2630⟩,⟨Z3661,Z7622,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R Z7643 u28 28),(R u1 Z5 1)⟩,⟨Z788,(R (R (R Z4787 u26 26) u76 76) u90 90),Z788,Z788⟩,⟨Z1740,Z5483,Z1740,Z1740⟩,⟨Z2652,Z6888,Z2652,Z2652⟩⟩,⟨⟨(R Z189 u76 76),Z3878,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u22 Z1028 22),(R Z4883 u76 76),(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨Z1905,Z5661,Z1905,Z1905⟩,⟨Z2859,(R Z7058 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4298 u26 26) u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1280 121),Z5037,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z5830,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7242,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z632,Z4541,Z632,Z632⟩,⟨Z1579,(R (R Z5376 u26 26) u90 90),Z1579,Z1579⟩,⟨Z2415,Z6748,Z2415,Z2415⟩,⟨Z3456,Z7436,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,Z7712,(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R Z4808 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1761,Z5514,Z1761,Z1761⟩,⟨Z2672,Z6911,Z2672,Z2672⟩⟩,⟨⟨(R Z294 u86 86),(R Z4002 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),(R Z4901 u76 76),(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨Z1957,Z5687,Z1957,Z1957⟩,⟨Z2885,Z7112,Z2885,Z2885⟩⟩,⟨⟨Z440,Z4343,Z440,Z440⟩,⟨Z1375,(R (R Z5321 u26 26) u90 90),Z1375,Z1375⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5854,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7281 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4624,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1601,(R (R Z5401 u26 26) u90 90),Z1601,Z1601⟩,⟨Z2443,Z6781,Z2443,Z2443⟩,⟨Z3522,Z7478,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,(R (R Z7768 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4834 u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1797,Z5567,Z1797,Z1797⟩,⟨Z2757,(R Z6957 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z317 7),(R Z4048 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z4952,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z5705,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z7174,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z499,Z4430,Z499,Z499⟩,⟨(R u84 Z1438 84),(R (R Z5340 u26 26) u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2255 44),(R Z6061 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3352,Z7325,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),Z4683,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R (R Z5417 u26 26) u90 90),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z6818,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,Z7533,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3839,(R Z7832 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R Z4854 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z1845 104),Z5615,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2836,Z7002,Z2836,Z2836⟩⟩,⟨⟨Z334,(R (R Z4266 u26 26) u90 90),Z334,Z334⟩,⟨Z1217,Z4990,Z1217,Z1217⟩,⟨(R u104 Z2073 104),Z5771,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z3033 57),Z7206,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z557,Z4490,Z557,Z557⟩,⟨(R Z1499 u125 125),(R (R Z5358 u26 26) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6714,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z7377,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),Z4724,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5448,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6849,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3627,(R (R Z7595 u28 28) u116 116),Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,Z7661,(R u1 Z13 1)⟩,⟨Z804,(R (R (R Z4792 u26 26) u76 76) u90 90),Z804,Z804⟩,⟨Z1746,Z5490,Z1746,Z1746⟩,⟨Z2658,Z6892,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,(R Z4888 u76 76),Z1060,Z1060⟩,⟨Z1920,Z5667,Z1920,Z1920⟩,⟨Z2864,Z7071,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4304 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,Z5042,Z1355,Z1355⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5837,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3231,(R Z7251 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z646,Z4560,Z646,Z646⟩,⟨Z1585,(R (R Z5380 u26 26) u90 90),Z1585,Z1585⟩,⟨(R Z2427 u43 43),Z6753,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3471,(R Z7446 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,Z7722,(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z4812 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z5524,Z1765,Z1765⟩,⟨Z2680,(R Z6922 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R Z298 u86 86),(R Z4020 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1129,(R (R Z4939 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z5692,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z7131 u28 28),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z461 u26 26),Z4354,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1381,(R (R Z5325 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u107 Z2232 107),Z5860,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3319,Z7296,Z3319,Z3319⟩⟩,⟨⟨Z683,Z4639,Z683,Z683⟩,⟨Z1605,(R (R Z5405 u26 26) u90 90),Z1605,Z1605⟩,⟨Z2454,Z6786,Z2454,Z2454⟩,⟨Z3531,(R Z7502 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R Z7780 u116 116),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),(R Z4838 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1814,Z5586,Z1814,Z1814⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6972 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4072,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z4960,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2057 104),Z5738,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2962 121),Z7181,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4458,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1461,(R (R Z5345 u26 26) u90 90),Z1461,Z1461⟩,⟨(R u44 Z2259 44),Z6269,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3359,(R Z7341 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z722 7),Z4694,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5425,Z1649,Z1649⟩,⟨(R u121 Z2548 121),Z6822,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R Z7555 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4861 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5636,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2847,(R Z7020 u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4274 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,Z4996,Z1228,Z1228⟩,⟨(R u104 Z2077 104),Z5777,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u121 Z3048 121),(R Z7217 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4496,Z599,Z599⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R (R Z5362 u26 26) u90 90),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨Z2332,Z6719,Z2332,Z2332⟩,⟨Z3422,Z7399,Z3422,Z3422⟩⟩,⟨⟨Z770,(R (R (R Z4735 u26 26) u76 76) u90 90),Z770,Z770⟩,⟨Z1712,Z5453,Z1712,Z1712⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6861 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3641,(R Z7603 u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,Z7675,(R u1 Z17 1)⟩,⟨Z808,(R (R (R Z4796 u26 26) u76 76) u90 90),Z808,Z808⟩,⟨Z1753,Z5495,Z1753,Z1753⟩,⟨(R Z2662 u116 116),Z6898,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3914,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u86 86),(R Z4892 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨Z2869,Z7076,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4308 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z5051,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,Z5842,Z2136,Z2136⟩,⟨(R (R Z3235 u61 61) u64 64),Z7265,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z652,Z4576,Z652,Z652⟩,⟨Z1590,(R (R Z5393 u26 26) u90 90),Z1590,Z1590⟩,⟨(R u107 Z2433 107),(R Z6762 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3500,Z7455,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R Z7742 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z4820 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u43 43),Z5529,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2691 u20 20),Z6934,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4027 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R Z4944 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z5696,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2936 57),Z7146,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z484,Z4372,Z484,Z484⟩,⟨Z1388,(R (R Z5330 u26 26) u90 90),Z1388,Z1388⟩,⟨(R (R u107 Z2236 107) u108 108),Z5868,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3326,Z7301,Z3326,Z3326⟩⟩,⟨⟨(R u94 Z690 94),Z4648,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5409 u26 26) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6795,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3547,(R Z7512 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,Z7786,(R u65 Z67 65)⟩,⟨(R u84 Z947 84),(R Z4843 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1822,Z5597,Z1822,Z1822⟩,⟨(R Z2771 u125 125),(R Z6982 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4116,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z4965,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2062 104),Z5750,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7190,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 Z538 107),Z4466,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5349 u26 26) u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 (R Z2263 u43 43) 44),Z6449,(R u44 (R Z2263 u43 43) 44),(R u44 (R Z2263 u43 43) 44)⟩,⟨Z3376,(R Z7353 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z736 71),Z4704,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5433,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6832,Z2560,Z2560⟩,⟨Z3610,Z7572,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3864,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1013 84),(R Z4865 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1879,Z5652,Z1879,Z1879⟩,⟨Z2851,Z7038,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4285 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1250 57),Z5013,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u104 Z2081 104),Z5784,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7228 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z615,Z4506,Z615,Z615⟩,⟨Z1560,(R (R Z5367 u26 26) u90 90),Z1560,Z1560⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6729 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3428,Z7405,Z3428,Z3428⟩⟩,⟨⟨Z777,(R Z4744 u76 76),Z777,Z777⟩,⟨Z1723,Z5466,Z1723,Z1723⟩,⟨Z2620,Z6871,Z2620,Z2620⟩,⟨Z3647,(R Z7616 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7691 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4800 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z5507,Z1757,Z1757⟩,⟨Z2667,Z6903,Z2667,Z2667⟩⟩,⟨⟨(R u22 Z261 22),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1077 22),(R Z4897 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5683,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2875,(R Z7097 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z428 65),Z4328,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R (R Z5316 u26 26) u90 90),Z1369,Z1369⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5848,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3257,Z7275,Z3257,Z3257⟩⟩,⟨⟨Z663,Z4582,Z663,Z663⟩,⟨Z1595,(R (R Z5397 u26 26) u90 90),Z1595,Z1595⟩,⟨(R u107 Z2438 107),Z6772,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3506,Z7468,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R Z7756 u28 28),(R u1 Z38 1)⟩,⟨(R u22 Z871 22),(R Z4825 u76 76),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R Z1791 u43 43),Z5544,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6940,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4036 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),(R (R Z4948 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5700,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2945 57),Z7160,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4411,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1392,(R (R Z5335 u26 26) u90 90),Z1392,Z1392⟩,⟨(R (R u107 Z2240 107) u108 108),Z5977,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3335,Z7311,Z3335,Z3335⟩⟩,⟨⟨Z705,Z4666,Z705,Z705⟩,⟨(R u94 Z1634 94),(R (R Z5413 u26 26) u90 90),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u57 Z2518 57),(R Z6808 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,(R Z7520 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R Z7815 u116 116),(R u65 Z71 65)⟩,⟨Z958,(R Z4847 u76 76),Z958,Z958⟩,⟨(R u44 Z1832 44),Z5609,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2829,(R Z6992 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4260 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u22 Z1197 22),Z4975,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u104 Z2069 104),Z5767,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z3020 57),Z7196,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u44 Z550 44),Z4474,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u94 Z1479 94),(R (R Z5353 u26 26) u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2295,(R Z6565 u28 28),Z2295,Z2295⟩,⟨Z3386,Z7363,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),Z4712,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z5443,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2582 u54 54),(R Z6841 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3615,(R Z7589 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3874,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4879 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1897,Z5657,Z1897,Z1897⟩,⟨Z2855,Z7053,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4291 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),Z5031,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2091 57),Z5821,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u44 Z3079 44),Z7232,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z625,Z4516,Z625,Z625⟩,⟨Z1566,(R (R Z5371 u26 26) u90 90),Z1566,Z1566⟩,⟨Z2401,(R Z6738 u28 28),Z2401,Z2401⟩,⟨Z3445,Z7426,Z3445,Z3445⟩⟩,⟨⟨Z782,(R Z4750 u76 76),Z782,Z782⟩,⟨Z1731,Z5470,Z1731,Z1731⟩,⟨Z2632,Z6884,Z2632,Z2632⟩,⟨Z3663,(R Z7633 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R Z7646 u28 28),(R u1 Z6 1)⟩,⟨Z794,(R (R (R Z4788 u26 26) u76 76) u90 90),Z794,Z794⟩,⟨Z1741,Z5487,Z1741,Z1741⟩,⟨Z2655,Z6889,Z2655,Z2655⟩⟩,⟨⟨Z194,Z3879,Z194,Z194⟩,⟨(R u22 Z1030 22),(R Z4884 u76 76),(R u22 Z1030 22),(R u22 Z1030 22)⟩,⟨Z1911,Z5664,Z1911,Z1911⟩,⟨Z2860,Z7059,Z2860,Z2860⟩⟩,⟨⟨Z387,(R (R Z4300 u26 26) u90 90),Z387,Z387⟩,⟨(R Z1282 u90 90),Z5038,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2117 121),Z5831,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z7246 u116 116),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z635,Z4543,Z635,Z635⟩,⟨Z1580,(R (R Z5377 u26 26) u90 90),Z1580,Z1580⟩,⟨(R Z2423 u43 43),Z6749,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3458,Z7437,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3757,(R Z7716 u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4809 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5517,Z1762,Z1762⟩,⟨Z2674,Z6917,Z2674,Z2674⟩⟩,⟨⟨Z295,(R Z4004 u76 76),Z295,Z295⟩,⟨(R (R (R u22 Z1100 22) u30 30) u54 54),(R Z4902 u76 76),(R (R (R u22 Z1100 22) u30 30) u54 54),(R (R (R u22 Z1100 22) u30 30) u54 54)⟩,⟨(R u104 Z1963 104),Z5688,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z7118 u28 28),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z447,Z4344,Z447,Z447⟩,⟨Z1377,(R (R Z5322 u26 26) u90 90),Z1377,Z1377⟩,⟨(R u107 Z2226 107),Z5855,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3263 u125 125),Z7282,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z679,Z4628,Z679,Z679⟩,⟨Z1602,(R (R Z5402 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u107 Z2444 107),Z6782,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3524,(R Z7491 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,Z7770,(R u1 Z44 1)⟩,⟨Z917,(R Z4835 u76 76),Z917,Z917⟩,⟨(R u107 Z1799 107),Z5571,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2758,(R Z6961 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4058 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z4953,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z5707,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z7176,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,Z4440,Z514,Z514⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5341 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u44 Z2256 44),Z6073,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3353,Z7326,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),Z4684,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1643 94),Z5419,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u121 Z2542 121),(R Z6819 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,Z7540,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,Z7841,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),(R Z4856 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1848,Z5616,Z1848,Z1848⟩,⟨Z2839,Z7003,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4267 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1225 84),Z4991,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2074 104),Z5773,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z3045 121),Z7207,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u44 Z559 44),Z4491,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5359 u26 26) u90 90),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6715,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,Z7385,Z3415,Z3415⟩⟩,⟨⟨Z758,Z4727,Z758,Z758⟩,⟨(R u65 Z1703 65),Z5450,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6850,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3632,(R Z7596 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R Z7665 u116 116),(R u1 Z14 1)⟩,⟨(R Z805 u76 76),(R (R (R Z4793 u26 26) u76 76) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1749,Z5492,Z1749,Z1749⟩,⟨Z2659,Z6893,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,(R Z4889 u76 76),Z1064,Z1064⟩,⟨Z1921,Z5668,Z1921,Z1921⟩,⟨Z2865,(R Z7072 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4305 u26 26) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,Z5044,Z1358,Z1358⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5838,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7255 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z647,Z4562,Z647,Z647⟩,⟨Z1586,(R (R Z5381 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u107 Z2428 107),(R Z6754 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3472,(R Z7447 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R Z7734 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4813 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,Z5525,Z1768,Z1768⟩,⟨Z2683,Z6923,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z302 7),(R Z4022 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R (R Z4940 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z5693,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u104 Z2914 104),(R (R Z7135 u28 28) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z462,Z4356,Z462,Z462⟩,⟨Z1384,(R (R Z5326 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u107 Z2233 107),Z5863,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3321,(R Z7297 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u94 Z684 94),Z4640,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1606,(R (R Z5406 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u44 Z2461 44),Z6787,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3534,Z7504,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,Z7781,(R u65 Z64 65)⟩,⟨Z943,(R Z4839 u76 76),Z943,Z943⟩,⟨Z1818,Z5588,Z1818,Z1818⟩,⟨(R (R Z2767 u118 118) u125 125),Z6975,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4084,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z4962,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2058 104),Z5741,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2963 121),Z7182,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4459,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1464,(R (R Z5346 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u44 Z2260 44),Z6313,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3372,(R Z7343 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),Z4698,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1657 u128 128),Z5428,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2550 121),Z6823,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3606,Z7556,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4862 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,Z5637,Z1871,Z1871⟩,⟨Z2848,Z7024,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4276 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1232 u86 86),Z4998,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R u104 Z2078 104),Z5778,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z3055 121),Z7220,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z602,Z4500,Z602,Z602⟩,⟨Z1553,(R (R Z5363 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2334,Z6720,Z2334,Z2334⟩,⟨Z3424,Z7400,Z3424,Z3424⟩⟩,⟨⟨Z771,(R Z4736 u76 76),Z771,Z771⟩,⟨Z1713,Z5459,Z1713,Z1713⟩,⟨Z2613,Z6863,Z2613,Z2613⟩,⟨Z3642,Z7604,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7676 u116 116),(R u1 Z18 1)⟩,⟨(R Z809 u76 76),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1754,Z5498,Z1754,Z1754⟩,⟨(R Z2663 u116 116),(R Z6899 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3974 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u86 86),(R Z4893 u76 76),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨Z1931,Z5680,Z1931,Z1931⟩,⟨Z2872,Z7083,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4311 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5053,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2151 44),Z5844,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3254,Z7266,Z3254,Z3254⟩⟩,⟨⟨Z653,Z4578,Z653,Z653⟩,⟨Z1591,(R (R Z5394 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u107 Z2434 107),Z6764,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3501,Z7461,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3782,(R Z7748 u28 28),Z35⟩,⟨(R u65 Z856 65),(R Z4821 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z5530,Z1788,Z1788⟩,⟨(R Z2692 u20 20),(R Z6936 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4028 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R (R Z4945 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z5697,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z7150 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4384,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1389,(R (R Z5332 u26 26) u90 90),Z1389,Z1389⟩,⟨(R (R u107 Z2237 107) u108 108),Z5869,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3327,Z7307,Z3327,Z3327⟩⟩,⟨⟨(R u94 Z692 94),Z4651,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5410 u26 26) u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2507,Z6797,Z2507,Z2507⟩,⟨Z3548,Z7513,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R Z7796 u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),(R Z4844 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u44 Z1826 44),Z5598,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2825,Z6983,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4255 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,Z4966,Z1177,Z1177⟩,⟨(R u104 Z2064 104),Z5751,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7191,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),Z4468,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5350 u26 26) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 (R Z2264 u43 43) 44),Z6469,(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3382,(R Z7355 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),Z4706,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z5436,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,Z6833,Z2570,Z2570⟩,⟨Z3611,(R Z7578 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,⟨(R u84 Z1017 84),(R Z4866 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1888,Z5653,Z1888,Z1888⟩,⟨Z2852,Z7042,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4286 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1251 57),Z5019,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u104 Z2082 104),Z5788,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u121 Z3059 121),Z7229,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z620,Z4508,Z620,Z620⟩,⟨Z1562,(R (R Z5368 u26 26) u90 90),Z1562,Z1562⟩,⟨(R (R Z2345 u110 110) u125 125),Z6731,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3430,(R Z7413 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z779,(R Z4746 u76 76),Z779,Z779⟩,⟨Z1724,Z5467,Z1724,Z1724⟩,⟨Z2622,(R Z6872 u116 116),Z2622,Z2622⟩,⟨Z3649,Z7620,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R (R Z7695 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R Z4801 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z5508,Z1758,Z1758⟩,⟨Z2668,Z6905,Z2668,Z2668⟩⟩,⟨⟨(R u22 Z264 22),(R Z3992 u76 76),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u22 Z1079 22),(R Z4898 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5684,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2876,Z7101,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z430 65),Z4331,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,(R (R Z5317 u26 26) u90 90),Z1370,Z1370⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5849,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7276 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4586,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1597,(R (R Z5398 u26 26) u90 90),Z1597,Z1597⟩,⟨(R u107 Z2439 107),Z6773,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3517,(R Z7472 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R (R Z7757 u28 28) u116 116),(R u1 Z39 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4826 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u107 Z1793 107),Z5546,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6949 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4038 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R Z4949 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5702,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2946 57),(R Z7161 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4412,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1393,(R (R Z5336 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u107 Z2241 107),Z6005,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3339,Z7312,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),Z4674,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1635 94),(R (R Z5414 u26 26) u90 90),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u57 Z2521 57),Z6811,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3575,(R Z7522 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,Z3832,(R Z7817 u116 116),Z87⟩,⟨Z961,(R Z4848 u76 76),Z961,Z961⟩,⟨(R u44 Z1833 44),Z5611,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2830,(R Z6995 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4263 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u20 20),Z4978,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2070 104),Z5768,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3022 57),(R Z7200 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z551,Z4475,Z551,Z551⟩,⟨(R u94 Z1481 94),(R (R Z5355 u26 26) u90 90),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2310,Z6577,Z2310,Z2310⟩,⟨Z3388,Z7364,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),Z4716,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z5444,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2585 u54 54),(R Z6842 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3616,(R Z7590 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3875,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4880 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1899,Z5658,Z1899,Z1899⟩,⟨Z2856,Z7054,Z2856,Z2856⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4292 u26 26) u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1276 121),Z5032,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z5823,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7236 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z626,Z4524,Z626,Z626⟩,⟨Z1574,(R (R Z5372 u26 26) u90 90),Z1574,Z1574⟩,⟨Z2403,Z6741,Z2403,Z2403⟩,⟨Z3446,Z7427,Z3446,Z3446⟩⟩,⟨⟨Z783,(R (R (R Z4784 u26 26) u76 76) u90 90),Z783,Z783⟩,⟨Z1734,Z5471,Z1734,Z1734⟩,⟨Z2634,Z6885,Z2634,Z2634⟩,⟨Z3670,Z7635,Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38273 ok38273)
